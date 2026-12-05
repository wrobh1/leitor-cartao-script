// ==UserScript==
// @name         Leitor de Cartão-Resposta (Prova Fácil)
// @homepage     https://github.com/wrobh1/leitor-cartao-script
// @namespace    local.leitor.cartao
// @version      3.22
// @updateURL    https://raw.githubusercontent.com/wrobh1/leitor-cartao-script/main/leitor-cartao.user.js
// @downloadURL  https://raw.githubusercontent.com/wrobh1/leitor-cartao-script/main/leitor-cartao.user.js
// @description  Lê as bolinhas do cartão-resposta (nominal e não nominal) e da lista de presença e marca/confere/corrige os checkboxes automaticamente.
// @match        https://*.provafacilnaweb.com.br/*
// @grant        GM_xmlhttpRequest
// @grant        GM_registerMenuCommand
// @connect      strtec.s3.amazonaws.com
// @connect      strtec.s3.us-west-2.amazonaws.com
// @connect      amazonaws.com
// @run-at       document-idle
// ==/UserScript==

(function () {
  'use strict';

  /* =====================================================================
   *  PARTE 1 - LEITURA DA IMAGEM (não precisa mexer em nada aqui)
   * ===================================================================== */

  function otsu(g) {
    const hist = new Array(256).fill(0);
    for (let i = 0; i < g.length; i++) hist[g[i]]++;
    const total = g.length;
    let sumAll = 0;
    for (let t = 0; t < 256; t++) sumAll += t * hist[t];
    let wB = 0, sumB = 0, best = 0, thr = 128;
    for (let t = 0; t < 256; t++) {
      wB += hist[t];
      if (!wB) continue;
      const wF = total - wB;
      if (!wF) break;
      sumB += t * hist[t];
      const mB = sumB / wB, mF = (sumAll - sumB) / wF;
      const v = wB * wF * (mB - mF) * (mB - mF);
      if (v > best) { best = v; thr = t; }
    }
    return thr;
  }

  // Marca como "escuro" o pixel que é bem mais escuro que a média ao redor
  function adaptiveBinarize(g, W, H, win, ratio) {
    const W1 = W + 1;
    const integ = new Float64Array(W1 * (H + 1));
    for (let y = 0; y < H; y++) {
      let rowSum = 0;
      for (let x = 0; x < W; x++) {
        rowSum += g[y * W + x];
        integ[(y + 1) * W1 + (x + 1)] = integ[y * W1 + (x + 1)] + rowSum;
      }
    }
    const half = win >> 1;
    const bin = new Uint8Array(W * H);
    for (let y = 0; y < H; y++) {
      const y0 = Math.max(0, y - half), y1 = Math.min(H, y + half + 1);
      for (let x = 0; x < W; x++) {
        const x0 = Math.max(0, x - half), x1 = Math.min(W, x + half + 1);
        const sum = integ[y1 * W1 + x1] - integ[y0 * W1 + x1] - integ[y1 * W1 + x0] + integ[y0 * W1 + x0];
        const mean = sum / ((x1 - x0) * (y1 - y0));
        const v = g[y * W + x];
        bin[y * W + x] = (v < mean * ratio && v < 200) ? 1 : 0;
      }
    }
    return bin;
  }

  // Engorda um pouco os traços para "fechar" contornos finos que o escaneamento quebrou
  function dilate(bin, W, H, r) {
    const tmp = new Uint8Array(W * H), out = new Uint8Array(W * H);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        let v = 0;
        for (let dx = -r; dx <= r && !v; dx++) {
          const nx = x + dx;
          if (nx >= 0 && nx < W && bin[y * W + nx]) v = 1;
        }
        tmp[y * W + x] = v;
      }
    }
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        let v = 0;
        for (let dy = -r; dy <= r && !v; dy++) {
          const ny = y + dy;
          if (ny >= 0 && ny < H && tmp[ny * W + x]) v = 1;
        }
        out[y * W + x] = v;
      }
    }
    return out;
  }

  // Encontra "objetos" (manchas conectadas de pixels escuros)
  function labelComponents(bin, W, H) {
    const comps = [];
    const visited = new Uint8Array(W * H);
    const stack = new Int32Array(W * H);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (!bin[i] || visited[i]) continue;
        let sp = 0;
        stack[sp++] = i;
        visited[i] = 1;
        let minx = x, maxx = x, miny = y, maxy = y, area = 0;
        while (sp > 0) {
          const p = stack[--sp];
          const py = (p / W) | 0, px = p - py * W;
          area++;
          if (px < minx) minx = px;
          if (px > maxx) maxx = px;
          if (py < miny) miny = py;
          if (py > maxy) maxy = py;
          for (let dy = -1; dy <= 1; dy++) {
            const ny = py + dy;
            if (ny < 0 || ny >= H) continue;
            for (let dx = -1; dx <= 1; dx++) {
              const nx = px + dx;
              if (nx < 0 || nx >= W) continue;
              const q = ny * W + nx;
              if (bin[q] && !visited[q]) { visited[q] = 1; stack[sp++] = q; }
            }
          }
        }
        if (area >= 12) comps.push({ minx, maxx, miny, maxy, area });
      }
    }
    return comps;
  }

  // Agrupa números próximos (acha "colunas" e "linhas" de bolinhas)
  function seek1D(vals, win, minCount) {
    const n = vals.length, used = new Array(n).fill(false), out = [];
    for (;;) {
      let best = -1, bestC = 0;
      for (let i = 0; i < n; i++) {
        if (used[i]) continue;
        let c = 0;
        for (let j = 0; j < n; j++) if (!used[j] && Math.abs(vals[j] - vals[i]) <= win) c++;
        if (c > bestC) { bestC = c; best = i; }
      }
      if (best < 0 || bestC < minCount) break;
      let m = vals[best];
      for (let k = 0; k < 3; k++) {
        let s = 0, c = 0;
        for (let j = 0; j < n; j++) if (!used[j] && Math.abs(vals[j] - m) <= win) { s += vals[j]; c++; }
        m = s / c;
      }
      const mem = [];
      for (let j = 0; j < n; j++) if (!used[j] && Math.abs(vals[j] - m) <= win) { mem.push(j); used[j] = true; }
      out.push({ mean: m, members: mem });
    }
    return out.sort((a, b) => a.mean - b.mean);
  }

  // Monta a grade (blocos > linhas > bolinhas) para um tamanho D de bolinha
  function buildLattice(cands, D, Kdom) {
    const sel = cands.filter(c => Math.abs(c.s - D) <= 0.15 * D);
    if (sel.length < 12) return null;
    const cols = seek1D(sel.map(c => c.cx), 0.35 * D, 4);
    if (cols.length < 3) return null;

    const gaps = [];
    for (let i = 1; i < cols.length; i++) gaps.push(cols[i].mean - cols[i - 1].mean);
    const sortedGaps = gaps.slice().sort((a, b) => a - b);
    const pitch = sortedGaps[Math.floor(sortedGaps.length / 2)];

    const groups = [[cols[0]]];
    for (let i = 1; i < cols.length; i++) {
      if (cols[i].mean - cols[i - 1].mean > 1.5 * pitch) groups.push([cols[i]]);
      else groups[groups.length - 1].push(cols[i]);
    }
    const blocks = [];
    let total = 0, cellsN = 0;
    for (let colsOfBlock of groups) {
      // Se sobrou coluna além do nº de alternativas do sistema (ex.: a coluna dos números), fica a janela mais "cheia"
      if (Kdom && colsOfBlock.length > Kdom) {
        let bestStart = 0, bestSum = -1;
        for (let st = 0; st + Kdom <= colsOfBlock.length; st++) {
          let sum = 0;
          for (let j = st; j < st + Kdom; j++) sum += colsOfBlock[j].members.length;
          if (sum >= bestSum) { bestSum = sum; bestStart = st; }
        }
        colsOfBlock = colsOfBlock.slice(bestStart, bestStart + Kdom);
      }
      const K = colsOfBlock.length;
      if (K < 3 || K > 8) continue;
      const members = sel.filter(c => colsOfBlock.some(col => Math.abs(c.cx - col.mean) <= 0.45 * D));
      const rowsRaw = seek1D(members.map(c => c.cy), 0.35 * D, Math.max(2, Math.ceil(0.4 * K)));
      if (rowsRaw.length < 2) continue;
      const rows = rowsRaw.map(r => {
        cellsN += colsOfBlock.length;
        const cells = colsOfBlock.map(col => {
          let near = null, nd = 1e9;
          for (const m of members) {
            const d = Math.hypot(m.cx - col.mean, m.cy - r.mean);
            if (d < nd) { nd = d; near = m; }
          }
          if (near && nd <= 0.5 * D) { total++; return { cx: near.cx, cy: near.cy, found: true }; }
          return { cx: col.mean, cy: r.mean, found: false };
        });
        return cells;
      });
      blocks.push({ K, rows });
    }
    if (!blocks.length) return null;
    return { D, blocks, found: total, cells: cellsN };
  }

  // Confere se o contorno é mesmo um círculo (números e letras só cobrem parte do círculo)
  function ringFraction(g, W, H, cx, cy, rr) {
    const bgv = [];
    const r1 = rr * 1.4, r2 = rr * 1.9;
    for (let y = Math.floor(cy - r2); y <= Math.ceil(cy + r2); y++) {
      for (let x = Math.floor(cx - r2); x <= Math.ceil(cx + r2); x++) {
        if (x < 0 || y < 0 || x >= W || y >= H) continue;
        const d2 = (x - cx) * (x - cx) + (y - cy) * (y - cy);
        if (d2 >= r1 * r1 && d2 <= r2 * r2) bgv.push(g[y * W + x]);
      }
    }
    if (!bgv.length) return 0;
    bgv.sort((a, b) => a - b);
    const bg = Math.min(255, Math.max(150, bgv[bgv.length >> 1]));
    const lim = bg * 0.86;
    const N = 36, offs = [-1.5, -0.75, 0, 0.75, 1.5];
    let hit = 0;
    for (let k = 0; k < N; k++) {
      const a = (k / N) * 2 * Math.PI, ca = Math.cos(a), sa = Math.sin(a);
      let mn = 255;
      for (const o of offs) {
        const x = Math.round(cx + (rr + o) * ca), y = Math.round(cy + (rr + o) * sa);
        if (x < 0 || y < 0 || x >= W || y >= H) continue;
        const v = g[y * W + x];
        if (v < mn) mn = v;
      }
      if (mn < lim) hit++;
    }
    return hit / N;
  }

  // Mede o quanto cada bolinha está preenchida (0 = vazia, ~0.5+ = preenchida)
  function cellScore(g, W, H, cx, cy, R) {
    const ri = Math.max(2, R * 0.55);
    let s = 0, c = 0;
    for (let y = Math.floor(cy - ri); y <= Math.ceil(cy + ri); y++) {
      for (let x = Math.floor(cx - ri); x <= Math.ceil(cx + ri); x++) {
        if (x < 0 || y < 0 || x >= W || y >= H) continue;
        if ((x - cx) * (x - cx) + (y - cy) * (y - cy) <= ri * ri) { s += g[y * W + x]; c++; }
      }
    }
    if (!c) return 0;
    const mean = s / c;
    const bgv = [];
    const r1 = R * 1.25, r2 = R * 1.6;
    for (let y = Math.floor(cy - r2); y <= Math.ceil(cy + r2); y++) {
      for (let x = Math.floor(cx - r2); x <= Math.ceil(cx + r2); x++) {
        if (x < 0 || y < 0 || x >= W || y >= H) continue;
        const d2 = (x - cx) * (x - cx) + (y - cy) * (y - cy);
        if (d2 >= r1 * r1 && d2 <= r2 * r2) bgv.push(g[y * W + x]);
      }
    }
    bgv.sort((a, b) => a - b);
    let bg = bgv.length ? bgv[bgv.length >> 1] : 255;
    bg = Math.min(255, Math.max(150, bg));
    return Math.max(0, (bg - mean) / bg);
  }

  // Acha objetos redondos (candidatos a bolinha) na imagem para uma sensibilidade (ratio)
  function getCandidates(g, W, H, ratio) {
    // Binarização adaptativa: "escuro" = bem mais escuro que a vizinhança.
    // (as bolinhas impressas são cinza-claras e as faixas cinza do fundo não podem virar "escuro")
    const bin0 = adaptiveBinarize(g, W, H, Math.max(15, Math.round(W / 45)) | 1, ratio);
    const dilR = Math.max(1, Math.round(W / 900));
    const bin = dilate(bin0, W, H, dilR);

    const comps = labelComponents(bin, W, H);
    const cands = [];
    for (const c of comps) {
      const w = c.maxx - c.minx + 1, h = c.maxy - c.miny + 1;
      const s = (w + h) / 2, ar = w / h, fill = c.area / (w * h);
      if (s >= 7 && s <= 90 && ar > 0.78 && ar < 1.28 && fill > 0.12 && fill < 0.93) {
        const cx = (c.minx + c.maxx) / 2, cy = (c.miny + c.maxy) / 2;
        if (ringFraction(g, W, H, cx, cy, s / 2 - dilR - 0.75) >= 0.8) cands.push({ cx, cy, s });
      }
    }
    return cands;
  }

  // ---------- CARTÃO NÃO NOMINAL: ignora a grade de matrícula (10 colunas x 10 dígitos) ----------
  // A grade da matrícula fica só na metade esquerda da folha; as linhas das questões
  // chegam até a metade direita (blocos 3 e 4). A primeira linha que tem bolinhas
  // na metade direita é a questão 1: tudo o que estiver acima dela é descartado.
  function cortarMatricula(cands, W) {
    if (cands.length < 12) return cands;
    const ss = cands.map(c => c.s).sort((a, b) => a - b);
    const D = ss[ss.length >> 1];
    const rows = seek1D(cands.map(c => c.cy), 0.35 * D, 8);
    let first = -1;
    for (let i = 0; i < rows.length; i++) {
      const dir = rows[i].members.filter(j => cands[j].cx > 0.5 * W).length;
      if (dir >= 3) { first = i; break; }
    }
    if (first < 0) return cands;
    const y1 = rows[first].mean;
    const corte = first > 0 ? (rows[first - 1].mean + y1) / 2 : y1 - 0.7 * D;
    const corte2 = first > 0 ? rows[first - 1].mean + D : y1 - 0.7 * D;
    const out = cands.filter(c => c.cy >= corte2);
    out.corte = corte2;
    return out;
  }

  // Cartão não nominal: algumas linhas saem bem clarinhas no escaneamento e as bolinhas
  // não são reconhecidas. Como as linhas têm espaçamento fixo e os 4 blocos ficam alinhados,
  // refazemos a grade completa (linhas que faltaram entram com a posição calculada).
  function completarLinhas(lat, total, corte, cands, img) {
    const D = lat.D;
    const mean = a => a.reduce((x, y) => x + y, 0) / a.length;
    const med = a => { const b = a.slice().sort((x, y) => x - y); return b[b.length >> 1]; };
    const sel = (cands || []).filter(c => Math.abs(c.s - D) <= 0.2 * D);
    const ys = seek1D(sel.map(c => c.cy), 0.35 * D, 2).map(r => r.mean);
    lat.blocks.forEach(b => b.rows.forEach(r => {
      const y = mean(r.map(c => c.cy));
      if (!ys.some(v => Math.abs(v - y) <= 0.5 * D)) ys.push(y);
    }));
    ys.sort((a, b) => a - b);
    if (ys.length < 3) return lat;
    const diffs = [];
    for (let i = 1; i < ys.length; i++) diffs.push(ys[i] - ys[i - 1]);
    const ok = diffs.filter(d => d >= 0.9 * D);
    if (!ok.length) return lat;
    const minD = Math.min(...ok);
    const p0 = med(ok.filter(d => d < 1.5 * minD));
    let steps = 0;
    diffs.forEach(d => { steps += Math.max(1, Math.round(d / p0)); });
    const pitch = (ys[ys.length - 1] - ys[0]) / steps;
    let y0 = ys[0];
    // linhas que faltaram no começo (logo abaixo da grade da matrícula)
    if (corte != null) { while (y0 - pitch >= corte + 0.4 * pitch) y0 -= pitch; }
    // Logo acima da questão 1 pode haver o cabeçalho (quadrado preto + letras A B C D E).
    // Ele não tem bolinhas, então não pode contar como questão.
    if (img) while (y0 < ys[ys.length - 1] - pitch / 2 && !linhaDeQuestao(lat.blocks, y0, D, img)) y0 += pitch;
    let n = Math.round((ys[ys.length - 1] - y0) / pitch) + 1;
    const nb = lat.blocks.length;
    const rpb = total > 0 ? Math.ceil(total / nb) : 0;
    const lastRows = rpb ? total - rpb * (nb - 1) : 0;
    const usaTotal = rpb && nb >= 2 && lastRows >= 1 && lastRows <= rpb;
    if (usaTotal) n = rpb;
    const blocks = lat.blocks.map((b, bi) => {
      const K = b.K;
      const xs = [];
      for (let j = 0; j < K; j++) xs.push(med(b.rows.map(r => r[j].cx)));
      // deslocamento vertical deste bloco (escaneamento levemente torto)
      const offs = [];
      b.rows.forEach(r => {
        const y = mean(r.map(c => c.cy));
        const k = Math.round((y - y0) / pitch);
        offs.push(y - (y0 + k * pitch));
      });
      let off = offs.length ? med(offs) : 0;
      if (Math.abs(off) > 0.35 * D) off = 0;
      let cnt = n;
      if (usaTotal) cnt = bi < nb - 1 ? rpb : lastRows;
      const rows = [];
      for (let k = 0; k < cnt; k++) {
        const yk = y0 + k * pitch + off;
        rows.push(xs.map(x => {
          let near = null, nd = 1e9;
          for (const r of b.rows) for (const c of r) {
            if (!c.found) continue;
            const d = Math.hypot(c.cx - x, c.cy - yk);
            if (d < nd) { nd = d; near = c; }
          }
          if (near && nd <= 0.5 * D) return near;
          return { cx: x, cy: yk, found: false };
        }));
      }
      return { K, rows };
    });
    const curto = !!(usaTotal && img && recortarCartaoMenor(blocks, D, img));
    return { D: lat.D, blocks, found: lat.found, cells: lat.cells, curto };
  }

  // A linha na altura y tem bolinhas de verdade (e não letras de cabeçalho)?
  function linhaDeQuestao(blocosLidos, y, D, img) {
    const { g, W, H } = img;
    const rr = D / 2 - Math.max(1, Math.round(W / 900)) - 0.75;
    const med = a => { const b = a.slice().sort((x, z) => x - z); return b[b.length >> 1]; };
    let boas = 0;
    for (const b of blocosLidos) {
      const celulas = [];
      for (let j = 0; j < b.K; j++) {
        const x = med(b.rows.map(r => r[j].cx));
        // procura a bolinha com uma pequena folga vertical
        let anel = 0;
        for (let dy = -0.2; dy <= 0.2; dy += 0.1) anel = Math.max(anel, ringFraction(g, W, H, x, y + dy * D, rr));
        celulas.push({ anel, tinta: cellScore(g, W, H, x, y, D / 2) });
      }
      const aneis = celulas.filter(c => c.anel >= 0.8).length;
      // linha muito clara: sobra só a alternativa pintada, com as outras totalmente em branco
      const pintadas = celulas.filter(c => c.tinta >= 0.4).length;
      const brancas = celulas.filter(c => c.tinta < 0.06).length;
      if (aneis >= b.K - 1 || (pintadas === 1 && brancas === b.K - 1)) boas++;
    }
    return boas >= Math.ceil(blocosLidos.length / 2);
  }

  // Cartão com MENOS questões que o sistema (ex.: cartão de 75 numa prova com 100 campos):
  // a grade foi montada pelo total do sistema, então sobram linhas onde não existe nenhuma bolinha
  // impressa. Se sobrarem várias no fim dos blocos, o tamanho real é o do cartão.
  function recortarCartaoMenor(blocks, D, img) {
    const { g, W, H } = img;
    const rr = D / 2 - Math.max(1, Math.round(W / 900)) - 0.75;
    const temBolinha = c => c.found || cellScore(g, W, H, c.cx, c.cy, D / 2) >= 0.3 || ringFraction(g, W, H, c.cx, c.cy, rr) >= 0.6;
    const sobras = blocks.map(b => {
      let n = 0;
      // uma alternativa bem pintada já basta para a linha existir (as vazias podem sair muito claras)
      const pintada = c => cellScore(g, W, H, c.cx, c.cy, D / 2) >= 0.4;
      const existe = r => r.some(pintada) || r.filter(temBolinha).length >= 2;
      while (n < b.rows.length && !existe(b.rows[b.rows.length - 1 - n])) n++;
      return n;
    });
    const antes = sobras.slice(0, -1).sort((a, b) => a - b);
    const comum = antes[antes.length >> 1];
    // 1 ou 2 linhas sem bolinha podem ser só escaneamento claro: aí nada muda
    if (!(comum >= 3)) return false;
    blocks.forEach((b, i) => {
      const tirar = i < blocks.length - 1 ? comum : Math.max(sobras[i], comum);
      b.rows.length = Math.max(0, b.rows.length - tirar);
    });
    return true;
  }

  // Procura a grade de bolinhas na imagem para uma sensibilidade (ratio)
  function findLattice(g, W, H, ratio, opts) {
    let cands = getCandidates(g, W, H, ratio);
    if (opts && opts.nn) cands = cortarMatricula(cands, W);
    const corteNN = cands.corte;
    const candList = cands.map(c => [Math.round(c.cx), Math.round(c.cy), Math.round(c.s)]);
    if (cands.length < 12) return { cands: cands.length, lat: null, candList };

    // Tamanhos de objeto mais comuns (um deles é o tamanho da bolinha)
    const peaks = [];
    for (let s0 = 7; s0 <= 90; s0++) {
      const cnt = cands.filter(c => Math.abs(c.s - s0) <= 0.1 * s0).length;
      if (cnt >= 12) peaks.push({ s0, cnt });
    }
    peaks.sort((a, b) => b.cnt - a.cnt);
    const chosenPeaks = [];
    for (const p of peaks) {
      if (chosenPeaks.every(q => Math.abs(q.s0 - p.s0) > 0.15 * p.s0)) chosenPeaks.push(p);
      if (chosenPeaks.length >= 6) break;
    }
    let best = null;
    for (const p of chosenPeaks) {
      const near = cands.filter(c => Math.abs(c.s - p.s0) <= 0.1 * p.s0);
      const D = near.reduce((a, c) => a + c.s, 0) / near.length;
      const lat = buildLattice(cands, D, opts.K);
      if (lat && (!best || lat.found > best.found)) best = lat;
    }
    return { cands: cands.length, lat: best, candList, corte: corteNN, candsNN: cands };
  }

  // ---------- LISTA DE PRESENÇA: uma coluna de bolinhas (cheia = presente, vazia = ausente) ----------
  function findPresenceColumn(cands, W) {
    const peaks = [];
    for (let s0 = 7; s0 <= 90; s0++) {
      const cnt = cands.filter(c => Math.abs(c.s - s0) <= 0.1 * s0).length;
      if (cnt >= 2) peaks.push({ s0, cnt });
    }
    peaks.sort((a, b) => b.cnt - a.cnt);
    const ps = [];
    for (const p of peaks) {
      if (ps.every(q => Math.abs(q.s0 - p.s0) > 0.15 * p.s0)) ps.push(p);
      if (ps.length >= 8) break;
    }
    let best = null;
    for (const p of ps) {
      const near = cands.filter(c => Math.abs(c.s - p.s0) <= 0.1 * p.s0);
      const D = near.reduce((a, c) => a + c.s, 0) / near.length;
      const sel = cands.filter(c => Math.abs(c.s - D) <= 0.2 * D);
      const cols = seek1D(sel.map(c => c.cx), 0.35 * D, 2);
      for (const col of cols) {
        const mem = col.members.map(i => sel[i]).sort((a, b) => a.cy - b.cy);
        if (mem.length < 2 || col.mean > 0.5 * W) continue;
        const gaps = [];
        for (let i = 1; i < mem.length; i++) gaps.push(mem[i].cy - mem[i - 1].cy);
        const sg = gaps.slice().sort((a, b) => a - b);
        const pitch = sg[0] > 0 ? sg[Math.floor((sg.length - 1) / 2)] : 0;
        if (pitch < 2.2 * D) continue;
        // O espaçamento entre as linhas pode variar dentro da mesma página (papel que escorrega
        // no scanner, linha mais alta). Por isso cada linha é comparada com a ANTERIOR, e não com
        // uma grade fixa contada desde a primeira bolinha.
        const chain = longestChain(mem, pitch);
        if (chain.length < 2 || chain.length / mem.length < 0.6) continue;
        const score = chain.length;
        if (!best || score > best.score) best = { score, D, pitch, x: col.mean, members: chain };
      }
    }
    if (!best) return null;
    // completa linhas que faltaram no meio (bolinha toda rabiscada que não foi reconhecida),
    // posicionando-as entre as duas bolinhas vizinhas que foram encontradas
    const m = best.members, rows = [{ cx: m[0].cx, cy: m[0].cy, found: true }];
    for (let i = 1; i < m.length; i++) {
      const a = m[i - 1], b = m[i];
      const k = Math.max(1, Math.round((b.cy - a.cy) / best.pitch));
      for (let j = 1; j < k; j++) rows.push({ cx: a.cx + (b.cx - a.cx) * j / k, cy: a.cy + (b.cy - a.cy) * j / k, found: false });
      rows.push({ cx: b.cx, cy: b.cy, found: true });
    }
    return { D: best.D, pitch: best.pitch, rows, found: m.length };
  }

  // Maior sequência de bolinhas cujas distâncias são compatíveis com linhas da lista
  // (1, 2 ou 3 linhas de distância, com folga de 30%). Objetos soltos ficam de fora.
  function longestChain(mem, pitch) {
    const len = [], prev = [], err = [];
    let end = 0;
    for (let i = 0; i < mem.length; i++) {
      len[i] = 1; prev[i] = -1; err[i] = 0;
      for (let j = 0; j < i; j++) {
        const r = (mem[i].cy - mem[j].cy) / pitch, k = Math.round(r);
        if (k < 1 || k > 3 || Math.abs(r - k) > 0.3) continue;
        const n = len[j] + 1, e = err[j] + Math.abs(r - k) + (k - 1);
        if (n > len[i] || (n === len[i] && e < err[i])) { len[i] = n; prev[i] = j; err[i] = e; }
      }
      if (len[i] > len[end] || (len[i] === len[end] && err[i] < err[end])) end = i;
    }
    const out = [];
    for (let i = end; i >= 0; i = prev[i]) out.unshift(mem[i]);
    return out;
  }

  // Procura uma bolinha que ficou de fora ANTES da primeira ou DEPOIS da última da coluna
  // (por exemplo, com um risco de caneta encostado nela). Sem isso a numeração desanda.
  function completarPontas(g, W, H, col) {
    const R = col.D / 2;
    for (const dir of [-1, 1]) {
      for (let n = 0; n < 2; n++) {
        const base = dir < 0 ? col.rows[0] : col.rows[col.rows.length - 1];
        const achou = procurarBolinha(g, W, H, base.cx, base.cy + dir * col.pitch, R, 0.3 * col.pitch);
        if (!achou) break;
        const row = { cx: achou.cx, cy: achou.cy, found: true };
        if (dir < 0) col.rows.unshift(row); else col.rows.push(row);
      }
    }
  }

  // Bolinha = contorno circular quase completo, com papel branco em volta (texto e assinatura não passam)
  function procurarBolinha(g, W, H, x0, y0, R, folga) {
    let best = null;
    const passo = Math.max(1, Math.round(R / 7));
    for (let y = Math.round(y0 - folga); y <= y0 + folga; y += passo) {
      for (let x = Math.round(x0 - 0.6 * R); x <= x0 + 0.6 * R; x += passo) {
        if (x < 2 * R || y < 2 * R || x >= W - 2 * R || y >= H - 2 * R) continue;
        const fill = cellScore(g, W, H, x, y, R);
        if (fill > 0.05 && fill < 0.25) continue;
        const ring = Math.max(...[0.8, 0.9, 1, 1.1].map(m => ringFraction(g, W, H, x, y, m * R)));
        if (ring < (fill <= 0.05 ? 0.8 : 0.9)) continue; // bolinha vazia tem contorno claro
        const sujeira = fracaoEscura(g, W, H, x, y, 1.4 * R, 2 * R);
        if (sujeira > 0.05) continue;
        const nota = ring - sujeira + fill - Math.abs(y - y0) / (10 * folga);
        if (!best || nota > best.nota) best = { cx: x, cy: y, nota };
      }
    }
    return best;
  }

  function fracaoEscura(g, W, H, cx, cy, r1, r2) {
    let n = 0, d = 0;
    for (let y = Math.floor(cy - r2); y <= cy + r2; y++) {
      for (let x = Math.floor(cx - r2); x <= cx + r2; x++) {
        if (x < 0 || y < 0 || x >= W || y >= H) continue;
        const q = (x - cx) * (x - cx) + (y - cy) * (y - cy);
        if (q >= r1 * r1 && q <= r2 * r2) { n++; if (g[y * W + x] < 190) d++; }
      }
    }
    return n ? d / n : 1;
  }

  // Há algo escrito na linha de assinatura desta linha da lista?
  // true = há escrita; false = linha em branco; null = não achei a linha (não gera alerta)
  function lerAssinatura(g, W, H, cy, pitch) {
    const x0 = Math.round(0.57 * W), x1 = Math.round(0.90 * W), meio = (x0 + x1) >> 1;
    const folga = Math.max(2, Math.round(0.035 * pitch));
    // procura o traço impresso, em cada metade separadamente (acompanha página inclinada)
    function traco(a, b) {
      let melhor = null;
      for (let y = Math.max(folga, Math.round(cy)); y <= Math.min(H - 1 - folga, cy + 0.4 * pitch); y++) {
        let n = 0, soma = 0;
        for (let x = a; x < b; x++) {
          let mn = 255;
          for (let d = -1; d <= 1; d++) mn = Math.min(mn, g[(y + d) * W + x]);
          if (mn < 180) { n++; soma += g[y * W + x]; }
        }
        const f = n / (b - a);
        if (f >= 0.85 && (!melhor || soma / n < melhor.tom)) melhor = { y, tom: soma / n };
      }
      return melhor && melhor.y;
    }
    const ye = traco(x0, meio), yd = traco(meio, x1);
    if (ye == null || yd == null || Math.abs(ye - yd) > 2 * folga) return null;
    const ca = (x0 + meio) / 2, cb = (meio + x1) / 2;
    let colunas = 0;
    for (let x = x0; x < x1; x++) {
      const linha = ye + (yd - ye) * (x - ca) / (cb - ca);
      let n = 0;
      for (let y = Math.max(0, Math.round(linha - 0.38 * pitch)); y < linha - folga; y++) if (g[y * W + x] < 190) n++;
      if (n >= 2) colunas++;
    }
    return colunas >= 0.03 * (x1 - x0);
  }

  function analyzePresence(imgData) {
    const W = imgData.width, H = imgData.height, px = imgData.data;
    const g = new Uint8Array(W * H);
    for (let i = 0, j = 0; i < g.length; i++, j += 4) g[i] = (px[j] * 0.299 + px[j + 1] * 0.587 + px[j + 2] * 0.114) | 0;
    // Cada sensibilidade pode deixar escapar uma bolinha diferente, por isso juntamos o que
    // TODAS encontraram antes de montar a coluna.
    const cands = [];
    for (const ratio of [0.85, 0.92, 0.96]) {
      for (const n of getCandidates(g, W, H, ratio)) {
        if (!cands.some(o => Math.hypot(o.cx - n.cx, o.cy - n.cy) < 0.5 * Math.max(o.s, n.s))) cands.push(n);
      }
    }
    const col = findPresenceColumn(cands, W);
    if (!col) return { ok: false, reason: 'Não encontrei as bolinhas da lista de presença nessa imagem.' };
    const R = col.D / 2;
    // Descarta nas pontas o que não é bolinha (letra do cabeçalho alinhada com a coluna):
    // em volta de uma bolinha o papel é branco, em volta de uma letra há outras letras.
    for (const ponta of [0, -1]) {
      while (col.rows.length > 2) {
        const r = col.rows.at(ponta);
        if (fracaoEscura(g, W, H, r.cx, r.cy, 1.4 * R, 2 * R) <= 0.12) break;
        if (ponta === 0) col.rows.shift(); else col.rows.pop();
      }
    }
    completarPontas(g, W, H, col);
    // linhas do meio que ficaram estimadas: tenta localizar o contorno real da bolinha
    col.rows = col.rows.map(r => {
      const achou = r.found ? null : procurarBolinha(g, W, H, r.cx, r.cy, R, 0.2 * col.pitch);
      return achou ? { cx: achou.cx, cy: achou.cy, found: true } : r;
    });
    const rows = col.rows.map(r => {
      let cy = r.cy, score = cellScore(g, W, H, r.cx, cy, R);
      if (!r.found) { // posição estimada: procura a mancha um pouco acima e abaixo
        const folga = Math.round(0.2 * col.pitch);
        for (let d = -folga; d <= folga; d++) {
          const v = cellScore(g, W, H, r.cx, r.cy + d, R);
          if (v > score) { score = v; cy = r.cy + d; }
        }
      }
      return { ...r, cy, score, assin: lerAssinatura(g, W, H, cy, col.pitch) };
    });
    const mx = Math.max(...rows.map(r => r.score));
    const T = Math.min(0.3, Math.max(0.12, 0.5 * mx));
    rows.forEach(r => { r.present = r.score >= T; r.weak = !r.present && r.score >= 0.07; r.estimada = !r.found; });
    return { ok: true, rows, T, D: col.D, pitch: col.pitch };
  }

  // Função principal: recebe a imagem (ImageData) e devolve as respostas lidas
  function analyze(imgData, opts) {
    opts = opts || {};
    const W = imgData.width, H = imgData.height, px = imgData.data;
    const g = new Uint8Array(W * H);
    for (let i = 0, j = 0; i < g.length; i++, j += 4) {
      g[i] = (px[j] * 0.299 + px[j + 1] * 0.587 + px[j + 2] * 0.114) | 0;
    }
    // Tenta achar a grade de bolinhas. Se o contorno estiver muito fraco (imagem clara/borrada),
    // tenta de novo com uma sensibilidade maior.
    const dbg = { attempts: [] };
    let best = null, bestCorte = null, bestCands = null, why = 'Não encontrei as bolinhas nessa imagem.';
    for (const ratio of [0.85, 0.92, 0.96]) {
      const r = findLattice(g, W, H, ratio, opts);
      dbg.attempts.push({ ratio, cands: r.cands, found: r.lat ? r.lat.found : 0, cells: r.lat ? r.lat.cells : 0 });
      if (r.lat && (!best || r.lat.found > best.found)) { best = r.lat; bestCorte = r.corte; bestCands = r.candsNN; dbg.candList = r.candList; }
      if (r.lat && r.lat.cells >= 20 && r.lat.found >= 0.85 * r.lat.cells) break;
    }
    if (!best) return { ok: false, reason: why };
    if (opts.nn) best = completarLinhas(best, opts.total || 0, bestCorte, bestCands, { g, W, H });

    // Numeração: bloco da esquerda para a direita, de cima para baixo
    const R = best.D / 2;
    const questions = [];
    let q = 0;
    for (const b of best.blocks) {
      for (const row of b.rows) {
        q++;
        questions.push({
          q,
          cells: row,
          scores: row.map(cell => cellScore(g, W, H, cell.cx, cell.cy, R)),
        });
      }
    }

    // Limite para considerar "marcada" (se adapta à intensidade do lápis/caneta)
    const rowMax = questions.map(x => Math.max(...x.scores)).sort((a, b) => a - b);
    const ref = rowMax[Math.floor(rowMax.length * 0.7)] || 0;
    const T = Math.min(0.3, Math.max(0.12, 0.45 * ref));

    // Limite para "marca fraca/parcial": acima do tom normal das bolinhas vazias desse cartão
    const vazias = [].concat(...questions.map(x => x.scores)).filter(s => s < T).sort((a, b) => a - b);
    const base = vazias.length ? vazias[vazias.length >> 1] : 0;
    const TF = Math.min(T, Math.max(0.08, base + 0.06));

    // Toda marca identificada entra em "marked". Se houver mais de uma, ou se a única for fraca,
    // a questão é marcada no gabarito mesmo assim e sinalizada para validação.
    for (const x of questions) {
      x.marked = x.scores.map((s, i) => (s >= TF ? i : -1)).filter(i => i >= 0);
      if (!x.marked.length) x.status = 'blank';
      else if (x.marked.length > 1) x.status = 'multi';
      else x.status = x.scores[x.marked[0]] >= T ? 'ok' : 'faint';
    }
    return { ok: true, curto: !!best.curto, questions, T, D: best.D, blocks: best.blocks.length, W, H, dbg };
  }

  // Exposto só para testes
  if (window.__OMR_TEST) { window.__omrAnalyze = analyze; window.__omrPresence = analyzePresence; }

  /* =====================================================================
   *  PARTE 2 - TELA (botão, leitura da página e marcação dos checkboxes)
   * ===================================================================== */

  const LETRAS = 'ABCDEFGH';
  const MAX_W = 2400;

  function fetchBlob(url) {
    return new Promise((resolve, reject) => {
      if (typeof GM_xmlhttpRequest === 'function') {
        GM_xmlhttpRequest({
          method: 'GET', url, responseType: 'blob', timeout: 30000,
          onload: r => (r.status >= 200 && r.status < 300 && r.response) ? resolve(r.response) : reject(new Error('Falha ao baixar a imagem (código ' + r.status + ')')),
          onerror: () => reject(new Error('Não consegui baixar a imagem do cartão.')),
          ontimeout: () => reject(new Error('Tempo esgotado ao baixar a imagem.')),
        });
      } else {
        fetch(url).then(r => r.blob()).then(resolve, reject);
      }
    });
  }

  async function blobToImageData(blob) {
    const bmp = await createImageBitmap(blob);
    const scale = bmp.width > MAX_W ? MAX_W / bmp.width : 1;
    const w = Math.round(bmp.width * scale), h = Math.round(bmp.height * scale);
    const cv = document.createElement('canvas');
    cv.width = w; cv.height = h;
    const ctx = cv.getContext('2d', { willReadFrequently: true });
    ctx.fillStyle = '#fff';
    ctx.fillRect(0, 0, w, h);
    ctx.drawImage(bmp, 0, 0, w, h);
    return ctx.getImageData(0, 0, w, h);
  }

  function pageImageUrls() {
    const imgs = Array.from(document.querySelectorAll('img.zoomable-image'));
    const vis = imgs.filter(i => i.offsetParent !== null);
    return (vis.length ? vis : imgs)
      .map(i => (i.currentSrc || i.src || '').replace(/^http:/, 'https:'))
      .filter(Boolean);
  }

  function domInfo() {
    const info = {};
    document.querySelectorAll('input[type="checkbox"]').forEach(cb => {
      const m = /^(\d+):(\d+)$/.exec(cb.id || '');
      if (!m) return;
      const q = +m[1], k = +m[2];
      (info[q] = info[q] || {})[k] = cb;
    });
    return info;
  }

  function setChecked(cb, want) {
    if (cb.checked === want) return;
    cb.disabled = false;
    cb.click();
    if (cb.checked !== want) {
      cb.checked = want;
      cb.dispatchEvent(new Event('input', { bubbles: true }));
      cb.dispatchEvent(new Event('change', { bubbles: true }));
    }
  }

  function rowOf(cb) { return cb.closest('.question-row') || cb.parentElement; }

  // Destaque forte (com !important para vencer o estilo do próprio sistema)
  function mark(el, color) {
    if (!el) return;
    const props = ['outline', 'outline-offset', 'background', 'background-color', 'box-shadow', 'border-radius'];
    if (!color) { props.forEach(p => el.style.removeProperty(p)); return; }
    const bg = color === '#fd7e14' ? '#ffd9b3' : color === '#198754' ? '#c9efd5' : '#bcd7ff';
    const set = (p, v) => el.style.setProperty(p, v, 'important');
    set('outline', '4px solid ' + color);
    set('outline-offset', '-2px');
    set('background', bg);
    set('background-color', bg);
    set('box-shadow', 'inset 10px 0 0 ' + color + ', 0 0 0 4px ' + color + '66');
    set('border-radius', '4px');
  }

  const precisaValidar = x => x.status === 'multi' || x.status === 'faint';
  const juntar = l => l.join(' e ');
  const letrasCartao = x => x.marked.map(i => LETRAS[i]);

  // Explica por que a questão precisa ser validada
  function motivo(x) {
    if (x.status === 'faint') return 'marca fraca/incompleta';
    const max = Math.max(...x.marked.map(i => x.scores[i]));
    const fracas = x.marked.filter(i => x.scores[i] < max / 1.25).map(i => LETRAS[i]);
    return 'mais de uma marca' + (fracas.length ? '; ' + juntar(fracas) + (fracas.length > 1 ? ' mais fracas' : ' mais fraca') : '');
  }

  // Marca na tela exatamente as alternativas informadas e devolve as que o sistema não deixou marcadas
  function aplicar(campos, indices) {
    for (const k of Object.keys(campos)) { campos[k].disabled = false; setChecked(campos[k], false); }
    const cbs = indices.filter(i => campos[i + 1]).map(i => [i, campos[i + 1]]);
    cbs.forEach(([, cb]) => setChecked(cb, true));
    cbs.forEach(([, cb]) => { if (!cb.checked) setChecked(cb, true); });
    return indices.filter(i => !campos[i + 1] || !campos[i + 1].checked).map(i => LETRAS[i]);
  }

  function avisoTotal(res, nDom, risco, pergunta) {
    const n = res.questions.length;
    if (res.curto && n < nDom) return 'Este cartão tem ' + n + ' questões e o sistema tem ' + nDom + '.\n\nSerão consideradas só as questões 1 a ' + n + '; as demais não serão alteradas.\n' + pergunta;
    return 'Atenção: detectei ' + n + ' questões no cartão, mas o sistema tem ' + nDom + '.\n\n' + risco + '\n' + pergunta;
  }

  // ---- painel flutuante ----
  const AVATAR = 'data:image/webp;base64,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';
  const AVATAR_FULL = 'data:image/webp;base64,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';
  const panel = document.createElement('div');
  panel.id = 'omr-panel';
  panel.style.cssText = 'position:fixed;right:16px;bottom:16px;z-index:2147483647;width:370px;max-width:calc(100vw - 32px);background:#fff;border:1px solid #d9dcec;border-radius:16px;box-shadow:0 12px 36px rgba(40,20,90,.28);overflow:hidden';
  panel.innerHTML = "<style>#omr-panel,#omr-panel *{box-sizing:border-box}#omr-panel{font:13px/1.35 'Segoe UI',system-ui,-apple-system,Arial,sans-serif;color:#1f2540}#omr-panel button{font-family:inherit;margin:0;text-transform:none;letter-spacing:0;box-shadow:none;text-shadow:none}#omr-panel .omr-head{display:flex;align-items:center;gap:10px;padding:12px 14px;color:#fff;background-color:rgb(39,34,98)}#omr-panel .omr-logo{width:38px;height:38px;border-radius:10px;background:rgba(255,255,255,.18);display:grid;place-items:center;flex:none}#omr-panel .omr-ht{flex:1;min-width:0}#omr-panel .omr-ht b{display:block;font-size:14px;white-space:nowrap;font-weight:700;color:#fff}#omr-panel .omr-ht small{display:block;font-size:11px;opacity:.85;color:#fff;margin-top:1px}#omr-panel .omr-on{display:inline-flex;align-items:center;gap:4px;font-size:11px;font-weight:600;background:#16a34a;color:#fff;padding:2px 8px;border-radius:99px;margin-left:6px;vertical-align:2px}#omr-panel .omr-on i{width:6px;height:6px;border-radius:50%;background:#fff;display:inline-block}#omr-panel .omr-hb{border:0;background:transparent;color:#fff;font-size:18px;line-height:1;cursor:pointer;padding:4px 7px;border-radius:6px}#omr-panel .omr-hb:hover{background:rgba(255,255,255,.18)}#omr-panel .omr-body{background:#f3f4fa;padding:10px;max-height:calc(70vh - 64px);overflow:auto}#omr-panel .omr-card{background:#fff;border:1px solid #e4e6f2;border-radius:14px;margin-bottom:10px;overflow:hidden}#omr-panel .omr-sec{display:flex;align-items:center;gap:10px;padding:11px 12px;cursor:pointer;user-select:none}#omr-panel .omr-ico{width:36px;height:36px;border-radius:50%;background:#ede7fb;color:#6d3fd1;display:grid;place-items:center;flex:none}#omr-panel .omr-st{flex:1;min-width:0}#omr-panel .omr-st b{display:block;font-size:14.5px;font-weight:700;color:#1f2540}#omr-panel .omr-st small{display:block;font-size:11.5px;color:#6b7194;margin-top:1px}#omr-panel .omr-badge{font-size:11px;font-weight:600;color:#4f46e5;background:#eef0ff;padding:3px 8px;border-radius:99px;white-space:nowrap}#omr-panel .omr-chev{color:#6b7194;display:grid;transition:transform .2s}#omr-panel .omr-card:not(.open) .omr-chev{transform:rotate(-90deg)}#omr-panel .omr-secbody{padding:0 12px 12px}#omr-panel .omr-card:not(.open) .omr-secbody{display:none}#omr-panel .omr-three{display:grid;grid-template-columns:repeat(3,1fr);gap:8px}#omr-panel .omr-two{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:8px}#omr-panel .omr-secbody>.omr-b{margin:0}#omr-panel .omr-b{display:flex;align-items:center;gap:8px;border-radius:10px;cursor:pointer;font-weight:600;font-size:12px;line-height:1.2;transition:filter .15s,transform .05s;border:1px solid transparent;padding:9px 10px}#omr-panel .omr-b:hover{filter:brightness(.96)}#omr-panel .omr-b:active{transform:scale(.98)}#omr-panel .omr-b span{flex:1;text-align:left}#omr-panel .omr-b.tile{flex-direction:column;justify-content:center;text-align:center;min-height:82px;gap:6px;position:relative;padding:10px 6px}#omr-panel .omr-b.tile span{flex:none;text-align:center}#omr-panel .omr-b.tile svg:last-child{position:absolute;right:6px;bottom:6px;opacity:.7}#omr-panel .omr-b.main{background:linear-gradient(135deg,rgb(39,34,98),rgb(78,66,170));color:#fff}#omr-panel .omr-b.row.main{width:100%;font-size:13px;padding:12px}#omr-panel .omr-b.blue{background:#eef4ff;border-color:#bcd2ff;color:#1d4ed8}#omr-panel .omr-b.green{background:#effaf2;border-color:#b7e4c4;color:#15803d}#omr-panel .omr-b svg{flex:none}#omr-panel .omr-clear{width:100%;display:flex;align-items:center;justify-content:center;gap:6px;padding:8px;border-radius:10px;border:1px solid #f3b9b9;background:#fff;color:#dc2626;font-weight:600;font-size:12.5px;cursor:pointer}#omr-panel .omr-clear:hover{background:#fff5f5}#omr-panel .omr-fl{text-align:center;margin-top:8px}#omr-panel .omr-fl a{color:#6d3fd1;font-size:12px;text-decoration:none}#omr-panel .omr-fl a:hover{text-decoration:underline}#omr-panel #omr-msg{margin-top:10px;background:#fff;border:1px solid #e4e6f2;border-radius:12px;padding:10px 12px;font-size:12.5px}#omr-panel #omr-msg:empty{display:none}#omr-panel .omr-foot{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:10px 14px;background:#fff;border-top:1px solid #e4e6f2;font-size:11.5px;color:#4b5173}#omr-panel .omr-foot span{display:flex;align-items:center;gap:6px}#omr-panel .omr-foot svg{color:#6d3fd1}#omr-panel .omr-brand{white-space:nowrap;font-weight:700;color:#3b1d8f;font-size:13px}#omr-panel .omr-logo{width:54px;height:54px;border-radius:50%;background:linear-gradient(135deg,#e8ecff,#c9d3ff);overflow:hidden;border:2px solid rgba(255,255,255,.85)}#omr-panel .omr-logo img{width:100%;height:100%;object-fit:cover;object-position:center top;display:block;pointer-events:none}#omr-panel{transition:transform .15s}#omr-panel .omr-full{display:none}#omr-panel.omr-mini{width:130px!important;height:auto;background:transparent!important;border:0!important;box-shadow:none!important;border-radius:0!important;overflow:visible!important;cursor:pointer;filter:drop-shadow(0 6px 12px rgba(20,20,70,.4));transform-origin:bottom right}#omr-panel.omr-mini:hover{transform:scale(1.05)}#omr-panel.omr-mini .omr-full{display:block;width:100%;height:auto;pointer-events:none}#omr-panel.omr-mini .omr-head,#omr-panel.omr-mini .omr-foot{display:none}</style><img class='omr-full' src='__AVATARF__' alt='Assistente'><div class=\"omr-head\"><div class=\"omr-logo\"><img src='__AVATAR__' alt='Assistente'></div><div class=\"omr-ht\"><b>Assistente de Auditoria<span class=\"omr-on\"><i></i>Ativo</span></b><small>PROVA FÁCIL &nbsp;•&nbsp; v__VER__</small><small>Ferramentas de leitura, conferência e correção automatizada.</small></div><button id=\"omr-min\" class=\"omr-hb\" title=\"Minimizar\">–</button><button id=\"omr-close\" class=\"omr-hb\" title=\"Fechar\">✕</button></div><div id=\"omr-body\"><div class=\"omr-body\"><div class=\"omr-card\"><div class=\"omr-sec\"><span class=\"omr-ico\"><svg viewBox=\"0 0 24 24\" width=\"22\" height=\"22\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><circle cx=\"12\" cy=\"12\" r=\"9\"/><circle cx=\"12\" cy=\"10\" r=\"3\"/><path d=\"M6.5 18c1.2-2 3.2-3 5.5-3s4.3 1 5.5 3\"/></svg></span><span class=\"omr-st\"><b>Cartão não nominal</b><small>Operações para cartões sem identificação nominal.</small></span><span class=\"omr-badge\">3 ações</span><span class=\"omr-chev\"><svg viewBox=\"0 0 24 24\" width=\"16\" height=\"16\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m6 9 6 6 6-6\"/></svg></span></div><div class=\"omr-secbody \"><button id=\"omr-nrun\" class=\"omr-b main row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M4 8V5a1 1 0 0 1 1-1h3M16 4h3a1 1 0 0 1 1 1v3M20 16v3a1 1 0 0 1-1 1h-3M8 20H5a1 1 0 0 1-1-1v-3\"/><circle cx=\"12\" cy=\"12\" r=\"3\"/></svg><span>Marcar gabarito não nominal</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><div class=\"omr-two\"><button id=\"omr-ncheck\" class=\"omr-b blue row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"5\" y=\"4\" width=\"14\" height=\"17\" rx=\"2\"/><path d=\"M9 4V3h6v1M9 13l2 2 4-4\"/></svg><span>Conferir respostas não nominal</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><button id=\"omr-nfix\" class=\"omr-b green row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M14.7 6.3a1 1 0 0 0 0 1.4l1.6 1.6a1 1 0 0 0 1.4 0l3.77-3.77a6 6 0 0 1-7.94 7.94l-6.91 6.91a2.12 2.12 0 0 1-3-3l6.91-6.91a6 6 0 0 1 7.94-7.94l-3.76 3.76z\"/></svg><span>Corrigir marcações não nominal</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button></div></div></div><div class=\"omr-card\"><div class=\"omr-sec\"><span class=\"omr-ico\"><svg viewBox=\"0 0 24 24\" width=\"22\" height=\"22\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"3\" y=\"5\" width=\"18\" height=\"14\" rx=\"2\"/><circle cx=\"9\" cy=\"11\" r=\"2\"/><path d=\"M6 16c.6-1.5 2-2 3-2s2.4.5 3 2M14 10h4M14 14h4\"/></svg></span><span class=\"omr-st\"><b>Cartão nominal</b><small>Leia e processe as respostas dos alunos.</small></span><span class=\"omr-badge\">3 ações</span><span class=\"omr-chev\"><svg viewBox=\"0 0 24 24\" width=\"16\" height=\"16\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m6 9 6 6 6-6\"/></svg></span></div><div class=\"omr-secbody \"><div class=\"omr-three\"><button id=\"omr-run\" class=\"omr-b main tile\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M4 8V5a1 1 0 0 1 1-1h3M16 4h3a1 1 0 0 1 1 1v3M20 16v3a1 1 0 0 1-1 1h-3M8 20H5a1 1 0 0 1-1-1v-3\"/><circle cx=\"12\" cy=\"12\" r=\"3\"/></svg><span>Ler cartão e marcar gabarito</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><button id=\"omr-check\" class=\"omr-b blue tile\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"5\" y=\"4\" width=\"14\" height=\"17\" rx=\"2\"/><path d=\"M9 4V3h6v1M9 13l2 2 4-4\"/></svg><span>Conferir respostas</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><button id=\"omr-fix\" class=\"omr-b green tile\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M14.7 6.3a1 1 0 0 0 0 1.4l1.6 1.6a1 1 0 0 0 1.4 0l3.77-3.77a6 6 0 0 1-7.94 7.94l-6.91 6.91a2.12 2.12 0 0 1-3-3l6.91-6.91a6 6 0 0 1 7.94-7.94l-3.76 3.76z\"/></svg><span>Corrigir marcações</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button></div></div></div><div class=\"omr-card\"><div class=\"omr-sec\"><span class=\"omr-ico\"><svg viewBox=\"0 0 24 24\" width=\"22\" height=\"22\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><circle cx=\"9\" cy=\"8\" r=\"3\"/><path d=\"M3 20c0-3.3 2.7-6 6-6s6 2.7 6 6\"/><circle cx=\"17\" cy=\"9\" r=\"2.5\"/><path d=\"M17 14c2.5 0 4 2 4 5\"/></svg></span><span class=\"omr-st\"><b>Lista de presença</b><small>Valide e corrija as marcações de presença.</small></span><span class=\"omr-badge\">2 ações</span><span class=\"omr-chev\"><svg viewBox=\"0 0 24 24\" width=\"16\" height=\"16\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m6 9 6 6 6-6\"/></svg></span></div><div class=\"omr-secbody \"><div class=\"omr-two\"><button id=\"omr-pcheck\" class=\"omr-b blue row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"5\" y=\"4\" width=\"14\" height=\"17\" rx=\"2\"/><path d=\"M9 4V3h6v1M9 13l2 2 4-4\"/></svg><span>Conferir lista de presença</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><button id=\"omr-pfix\" class=\"omr-b green row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M14.7 6.3a1 1 0 0 0 0 1.4l1.6 1.6a1 1 0 0 0 1.4 0l3.77-3.77a6 6 0 0 1-7.94 7.94l-6.91 6.91a2.12 2.12 0 0 1-3-3l6.91-6.91a6 6 0 0 1 7.94-7.94l-3.76 3.76z\"/></svg><span>Corrigir lista de presença</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button></div></div></div><button id=\"omr-clear\" class=\"omr-clear\"><svg viewBox=\"0 0 24 24\" width=\"15\" height=\"15\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m7 21-4.3-4.3a2 2 0 0 1 0-2.8l9.9-9.9a2 2 0 0 1 2.8 0l5.7 5.7a2 2 0 0 1 0 2.8L13 21M22 21H7M5 11l9 9\"/></svg>Desmarcar tudo</button><div class=\"omr-fl\"><a id=\"omr-file\" href=\"#\">Ler marcações de um arquivo externo…</a><input id=\"omr-fileinput\" type=\"file\" accept=\"image/*\" style=\"display:none\"></div><div id=\"omr-msg\"></div></div><div class=\"omr-foot\"><span><svg viewBox=\"0 0 24 24\" width=\"15\" height=\"15\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><circle cx=\"12\" cy=\"12\" r=\"9\"/><path d=\"M12 16v-4M12 8h.01\"/></svg>Pronto para uso. Selecione uma opção acima.</span><span class=\"omr-brand\"><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m5 12 5 5 9-10\"/></svg> Prova Fácil</span></div></div>".replace('__VER__', (typeof GM_info !== 'undefined' && GM_info.script && GM_info.script.version) || '').replace('__AVATAR__', AVATAR).replace('__AVATARF__', AVATAR_FULL);
  // Garante que o painel continue na tela mesmo que o sistema redesenhe a página
  function attach() { if (document.body && !document.body.contains(panel)) document.body.appendChild(panel); }
  attach();
  setInterval(attach, 1500);
  const msg = panel.querySelector('#omr-msg');
  // Clicar numa questão da lista leva até ela
  msg.addEventListener('click', e => {
    const sig = e.target.closest ? e.target.closest('#omr-sig-btn') : null;
    if (sig) { abrirAssinaturas(sig.getAttribute('aria-expanded') !== 'true'); return; }
    const li = e.target.closest ? e.target.closest('li[data-q],li[data-t]') : null;
    if (!li) return;
    const botao = e.target.closest('button[data-acao]');
    if (botao) { acaoNoItem(li, botao.getAttribute('data-acao')); return; }
    if (e.target.closest('.omr-acoes')) return;
    if (nav) { irPara(nav.chaves.indexOf(chaveDe(li))); return; }
    if (li.hasAttribute('data-t')) {
      const el = alvos.get(li.getAttribute('data-t'));
      if (el) el.scrollIntoView({ behavior: 'smooth', block: 'center' });
      return;
    }
    const campos = domInfo()[+li.getAttribute('data-q')];
    if (campos) rowOf(Object.values(campos)[0]).scrollIntoView({ behavior: 'smooth', block: 'center' });
  });

  // ---------- DOCUMENTO: ir até a página e a marcação do candidato ----------
  let locais = null; // { tela, total, porNum } da última leitura da lista de presença
  let docAtual = null; // { num, local, img } em destaque
  let janela = null; // visualizador próprio, usado quando o documento da tela não mostra a página ou para ampliar
  let preferirJanela = false; // o usuário pediu para ampliar: a janela acompanha a navegação
  let zoomJanela = 1, giroJanela = 0;

  const semAssinaturaUrl = u => (u || '').replace(/^http:/, 'https:').split('?')[0];

  function imagemDaPagina(local) {
    return Array.from(document.querySelectorAll('img.zoomable-image')).find(im =>
      semAssinaturaUrl(im.currentSrc || im.src) === semAssinaturaUrl(local.url) &&
      (parseInt(im.getAttribute('data-page') || '1', 10) || 1) === local.pg);
  }

  // área da tela ocupada pelo desenho da página (considera "object-fit: contain")
  function areaDaImagem(img) {
    const r = img.getBoundingClientRect();
    let { left, top, width, height } = r;
    if (getComputedStyle(img).objectFit === 'contain' && img.naturalWidth && width && height) {
      const e = Math.min(width / img.naturalWidth, height / img.naturalHeight);
      const w = img.naturalWidth * e, h = img.naturalHeight * e;
      left += (width - w) / 2; top += (height - h) / 2; width = w; height = h;
    }
    return { left, top, width, height };
  }

  // parte da tela em que o elemento realmente aparece (desconta caixas com rolagem ou corte)
  function recorteVisivel(el) {
    const c = { left: 0, top: 0, right: window.innerWidth, bottom: window.innerHeight };
    for (let p = el.parentElement; p && p !== document.body && p !== document.documentElement; p = p.parentElement) {
      const o = getComputedStyle(p);
      if (o.overflowX === 'visible' && o.overflowY === 'visible') continue;
      const r = p.getBoundingClientRect();
      c.left = Math.max(c.left, r.left); c.top = Math.max(c.top, r.top);
      c.right = Math.min(c.right, r.right); c.bottom = Math.min(c.bottom, r.bottom);
    }
    return c;
  }

  // rola as caixas do documento (sem animação, para não disputar com a rolagem da lista)
  function rolarAte(img, local) {
    for (let p = img.parentElement; p && p !== document.body && p !== document.documentElement; p = p.parentElement) {
      const o = getComputedStyle(p);
      const a = areaDaImagem(img), c = p.getBoundingClientRect();
      if (/auto|scroll/.test(o.overflowY) && p.scrollHeight > p.clientHeight) p.scrollTop += a.top + local.y * a.height - (c.top + p.clientHeight * 0.4);
      if (/auto|scroll/.test(o.overflowX) && p.scrollWidth > p.clientWidth) p.scrollLeft += a.left - c.left - 10;
    }
    const a = areaDaImagem(img), y = a.top + local.y * a.height;
    if (y < 80 || y > window.innerHeight - 80) window.scrollBy(0, y - window.innerHeight * 0.4);
  }

  function apareceNaTela(img, local) {
    if (!img.getClientRects().length) return false;
    for (let p = img; p && p !== document.documentElement; p = p.parentElement) {
      const o = getComputedStyle(p);
      if (o.visibility === 'hidden' || +o.opacity === 0) return false;
    }
    const a = areaDaImagem(img), c = recorteVisivel(img);
    const x = a.left + local.x * a.width, y = a.top + local.y * a.height;
    return a.width > 120 && x >= c.left && x <= c.right && y >= c.top && y <= c.bottom;
  }

  const marcaDoc = document.createElement('div');
  marcaDoc.id = 'omr-doc';
  marcaDoc.style.cssText = 'position:fixed;display:none;pointer-events:none;z-index:2147483645;border:4px dashed #c026d3;border-radius:8px;background:rgba(192,38,211,.08)';
  marcaDoc.innerHTML = '<i style="position:absolute;border:4px solid #c026d3;border-radius:50%;box-shadow:0 0 0 4px rgba(192,38,211,.25)"></i><b style="position:absolute;left:12px;top:-13px;white-space:nowrap;background:#c026d3;color:#fff;font:700 11px Segoe UI,Arial,sans-serif;padding:2px 8px;border-radius:99px"></b>';

  // posição do quadro (linha do candidato) e do círculo (bolinha) sobre uma área de imagem
  function geometria(a, local) {
    const alto = local.alt * a.height, topo = local.y * a.height - 0.42 * alto, esq = Math.max(0, local.x - 0.05) * a.width;
    const d = 0.42 * alto;
    return { esq, topo, larg: 0.965 * a.width - esq, alto: 0.88 * alto, bx: local.x * a.width - esq - d / 2, by: 0.42 * alto - d / 2, d };
  }

  function desenhar(el, g, x, y) {
    Object.assign(el.style, { display: 'block', left: (x + g.esq) + 'px', top: (y + g.topo) + 'px', width: g.larg + 'px', height: g.alto + 'px' });
    Object.assign(el.firstChild.style, { left: (g.bx - 4) + 'px', top: (g.by - 4) + 'px', width: g.d + 'px', height: g.d + 'px' });
  }

  function limparDocumento() {
    docAtual = null;
    marcaDoc.style.display = 'none';
    if (janela) { janela.remove(); janela = null; }
  }

  // acompanha rolagem e zoom do documento
  setInterval(() => {
    const d = docAtual;
    if (!d || !d.img || !d.img.isConnected || panel.style.display === 'none' || !apareceNaTela(d.img, d.local)) { marcaDoc.style.display = 'none'; return; }
    const a = areaDaImagem(d.img), c = recorteVisivel(d.img);
    desenhar(marcaDoc, geometria(a, d.local), a.left, a.top);
    // corta o que passar da área visível do documento
    const r = marcaDoc.getBoundingClientRect();
    marcaDoc.style.clipPath = 'inset(' + Math.max(-20, c.top - r.top) + 'px ' + Math.max(-20, r.right - c.right) + 'px ' + Math.max(-20, r.bottom - c.bottom) + 'px ' + Math.max(-20, c.left - r.left) + 'px)';
  }, 80);

  function mostrarNoDocumento(num) {
    limparDocumento();
    const local = locais && locais.tela === location.href && locais.porNum.get(num);
    if (!local) return;
    const rotulo = 'Candidato ' + num + ' · página ' + local.pg;
    const img = imagemDaPagina(local);
    if (img) {
      rolarAte(img, local);
      if (apareceNaTela(img, local) && !preferirJanela) {
        docAtual = { num, local, img };
        marcaDoc.querySelector('b').textContent = rotulo;
        if (!marcaDoc.isConnected) document.body.appendChild(marcaDoc);
        return;
      }
    }
    abrirJanela(local, rotulo);
  }

  function abrirJanela(local, rotulo) {
    janela = document.createElement('div');
    janela.id = 'omr-pagina';
    janela.style.cssText = 'position:fixed;left:16px;top:16px;bottom:16px;width:min(620px,calc(100vw - 420px));min-width:300px;display:flex;flex-direction:column;z-index:2147483645;background:#fff;border:2px solid #27225f;border-radius:14px;overflow:hidden;box-shadow:0 14px 40px rgba(20,16,56,.4)';
    const bt = (acao, texto, dica) => '<button type="button" data-j="' + acao + '" title="' + dica + '" aria-label="' + dica + '" style="border:0;background:rgba(255,255,255,.18);color:#fff;font:700 13px Segoe UI,Arial,sans-serif;border-radius:7px;padding:5px 10px;cursor:pointer">' + texto + '</button>';
    janela.innerHTML = '<div style="display:flex;flex-wrap:wrap;align-items:center;gap:6px;padding:9px 12px;background:#27225f;color:#fff;font:700 13px Segoe UI,Arial,sans-serif"><span style="flex:1;min-width:150px"></span>' +
      bt('menos', '−', 'Afastar') + '<output style="min-width:42px;text-align:center;font-size:12px"></output>' + bt('mais', '+', 'Aproximar') + bt('girar', '↻', 'Girar a página') + bt('ajustar', 'Ajustar', 'Voltar ao tamanho normal') + bt('fechar', '✕ Fechar', 'Fechar a janela') + '</div>' +
      '<div class="rolagem" style="flex:1;overflow:auto;background:#555;cursor:grab"><div class="folha" style="position:relative;overflow:hidden;margin:0 auto"><div class="giro" style="position:absolute;left:50%;top:50%"><img alt="Página da lista de presença" draggable="false" style="display:block;width:100%;height:auto;max-width:none;margin:0;user-select:none"><div style="position:absolute;display:none;pointer-events:none;border:4px dashed #c026d3;border-radius:8px;background:rgba(192,38,211,.08)"><i style="position:absolute;border:4px solid #c026d3;border-radius:50%"></i></div></div></div></div>';
    janela.querySelector('span').textContent = rotulo + (locais.total ? ' de ' + locais.total : '');
    // abre por cima da área dos documentos, para não esconder a lista de candidatos
    for (const im of document.querySelectorAll('img.zoomable-image')) {
      if (!im.getClientRects().length) continue;
      const r = im.getBoundingClientRect(), c = recorteVisivel(im);
      const esq = Math.max(8, r.left, c.left), larg = Math.min(r.right, c.right) - esq;
      if (larg >= 360) { janela.style.left = esq + 'px'; janela.style.width = larg + 'px'; break; }
    }
    document.body.appendChild(janela);
    const img = janela.querySelector('img'), giro = img.parentElement, folha = giro.parentElement, rolagem = folha.parentElement, marca = img.nextSibling;

    // redesenha com o zoom e o giro atuais e centraliza no candidato
    function ajustar() {
      if (!img.naturalWidth) return;
      const w = Math.max(200, rolagem.clientWidth) * zoomJanela, h = w * img.naturalHeight / img.naturalWidth;
      const deitada = giroJanela % 180 !== 0;
      folha.style.width = (deitada ? h : w) + 'px';
      folha.style.height = (deitada ? w : h) + 'px';
      giro.style.width = w + 'px';
      giro.style.height = h + 'px';
      giro.style.transform = 'translate(-50%,-50%) rotate(' + giroJanela + 'deg)';
      const g = geometria({ width: w, height: h }, local);
      desenhar(marca, g, 0, 0);
      janela.querySelector('output').textContent = Math.round(zoomJanela * 100) + '%';
      // com zoom, centraliza na bolinha; sem zoom, na linha inteira
      const alvo = (zoomJanela > 1 ? marca.firstChild : marca).getBoundingClientRect(), c = rolagem.getBoundingClientRect();
      rolagem.scrollLeft += alvo.left + alvo.width / 2 - (c.left + rolagem.clientWidth / 2);
      rolagem.scrollTop += alvo.top + alvo.height / 2 - (c.top + rolagem.clientHeight * 0.45);
    }

    janela.firstChild.addEventListener('click', e => {
      const b = e.target.closest('button[data-j]');
      if (!b) return;
      const acao = b.getAttribute('data-j');
      if (acao === 'fechar') { preferirJanela = false; limparDocumento(); return; }
      if (acao === 'mais') zoomJanela = Math.min(4, zoomJanela + 0.5);
      if (acao === 'menos') zoomJanela = Math.max(0.5, zoomJanela - 0.5);
      if (acao === 'girar') giroJanela = (giroJanela + 90) % 360;
      if (acao === 'ajustar') { zoomJanela = 1; giroJanela = 0; }
      ajustar();
    });
    // segurar e arrastar para percorrer a página ampliada
    let mao = null;
    rolagem.addEventListener('pointerdown', e => {
      if (e.button !== 0 || e.pointerType === 'touch') return;
      mao = { x: e.clientX, y: e.clientY, l: rolagem.scrollLeft, t: rolagem.scrollTop };
      rolagem.setPointerCapture(e.pointerId);
      rolagem.style.cursor = 'grabbing';
      e.preventDefault();
    });
    rolagem.addEventListener('pointermove', e => {
      if (!mao) return;
      rolagem.scrollLeft = mao.l - (e.clientX - mao.x);
      rolagem.scrollTop = mao.t - (e.clientY - mao.y);
    });
    const largar = () => { mao = null; rolagem.style.cursor = 'grab'; };
    rolagem.addEventListener('pointerup', largar);
    rolagem.addEventListener('pointercancel', largar);

    img.addEventListener('load', ajustar);
    img.addEventListener('error', () => { janela && (janela.querySelector('span').textContent = rotulo + ' · não consegui carregar a imagem'); });
    img.src = local.url;
  }

  // ---------- NAVEGAÇÃO entre as divergências e avisos do resultado ----------
  let nav = null; // { chaves, pos, barra }
  let resolviveis = null; // preenchido pela conferência da lista de presença antes de mostrar o resultado
  const moldura = document.createElement('div');
  moldura.id = 'omr-atual';
  moldura.style.cssText = 'position:fixed;display:none;pointer-events:none;z-index:2147483644;border:4px dashed #c026d3;border-radius:8px;box-shadow:0 0 0 5px rgba(192,38,211,.25)';
  moldura.innerHTML = '<b style="position:absolute;right:8px;top:-13px;background:#c026d3;color:#fff;font:700 11px Segoe UI,Arial,sans-serif;padding:2px 8px;border-radius:99px">▶ ATUAL</b>';
  let alvoAtual = null; // função que devolve o elemento em destaque

  // acompanha a rolagem da tela
  setInterval(() => {
    const el = alvoAtual && alvoAtual();
    const r = el && el.isConnected && el.getBoundingClientRect();
    if (!r || !r.height || panel.style.display === 'none') { moldura.style.display = 'none'; return; }
    // não desenha fora da área visível da lista com rolagem
    for (let p = el.parentElement; p && p !== document.body; p = p.parentElement) {
      if (p.scrollHeight > p.clientHeight && /auto|scroll/.test(getComputedStyle(p).overflowY)) {
        const c = p.getBoundingClientRect();
        if (r.bottom <= c.top || r.top >= c.bottom) { moldura.style.display = 'none'; return; }
        break;
      }
    }
    Object.assign(moldura.style, { display: 'block', left: (r.left - 6) + 'px', top: (r.top - 6) + 'px', width: (r.width + 12) + 'px', height: (r.height + 12) + 'px' });
  }, 80);

  const chaveDe = li => li.hasAttribute('data-t') ? 't:' + li.getAttribute('data-t') : 'q:' + li.getAttribute('data-q');

  function elementoDe(chave) {
    const id = chave.slice(2);
    if (chave[0] === 't') return alvos.get(id);
    const campos = domInfo()[+id];
    return campos ? rowOf(Object.values(campos)[0]) : null;
  }

  function irPara(pos) {
    if (!nav) return;
    clearTimeout(proximoAuto);
    const n = nav.chaves.length;
    nav.pos = (pos + n) % n;
    const chave = nav.chaves[nav.pos];
    alvoAtual = () => elementoDe(chave);
    // lista de presença: leva o documento até a página do candidato (antes de rolar a lista)
    if (chave[0] === 't') mostrarNoDocumento(parseInt(chave.slice(3), 10)); else limparDocumento();
    if (!moldura.isConnected) document.body.appendChild(moldura);
    const el = elementoDe(chave);
    if (el) el.scrollIntoView({ behavior: 'smooth', block: 'center' });
    const primeiro = Array.from(msg.querySelectorAll('li[data-q],li[data-t]')).find(x => chaveDe(x) === chave);
    if (primeiro && primeiro.closest('#omr-sig')) abrirAssinaturas(true); // o item atual precisa estar visível
    msg.querySelectorAll('li[data-q],li[data-t]').forEach(li => { li.style.background = chaveDe(li) === chave ? '#f5d0fe' : ''; });
    recolherRevisados();
    const caixa = panel.querySelector('.omr-body');
    if (primeiro && caixa && nav.pos >= 0) {
      const a = primeiro.getBoundingClientRect(), c = caixa.getBoundingClientRect(), topo = c.top + nav.barra.offsetHeight;
      if (a.top < topo || a.bottom > c.bottom) caixa.scrollTop += a.top - topo - 20;
    }
    const li = Array.from(msg.querySelectorAll('li[data-q],li[data-t]')).find(x => chaveDe(x) === chave);
    nav.barra.querySelector('span').textContent = (nav.pos + 1) + ' de ' + n + (li ? ' · nº ' + (parseInt(li.textContent.replace(/^\D+/, ''), 10) || '') : '');
  }

  // grupo "bolinha x assinatura": começa recolhido para não poluir listas grandes
  function rotuloAssinatura(n, aberto) { return (aberto ? '▾' : '▸') + ' ✍ Bolinha x assinatura: ' + n + (n > 1 ? ' avisos' : ' aviso') + ' (' + (aberto ? 'ocultar' : 'mostrar') + ')'; }

  function abrirAssinaturas(abrir) {
    const b = msg.querySelector('#omr-sig-btn'), l = msg.querySelector('#omr-sig');
    if (!b || !l) return;
    l.style.display = abrir ? 'block' : 'none';
    b.setAttribute('aria-expanded', String(abrir));
    b.textContent = rotuloAssinatura(+b.getAttribute('data-n'), abrir);
  }

  // Recalcula o resumo conforme o que está marcado AGORA na tela
  function atualizarResumo() {
    const res = nav && nav.res, certas = msg.querySelector('#omr-certas');
    if (!res || !res.itens.size || !certas || location.href !== res.tela) return;
    const naTela = new Map(presencaInfo().map(x => [x.num, x]));
    let resolvidas = 0, mantidas = 0, pendentes = 0;
    const agora = new Map();
    for (const [chave, d] of res.itens) {
      const it = naTela.get(d.num);
      if (!it || it.name !== d.name) return; // a lista mudou: não mexe nos números
      const presente = it.cb.checked, igual = presente === d.cartao;
      agora.set(chave, { presente, igual });
      if (igual) resolvidas++; else if (nav.revisados.has(chave)) mantidas++; else pendentes++;
    }
    certas.textContent = +certas.getAttribute('data-base') + resolvidas;
    const quadro = msg.querySelector('#omr-resumo').lastElementChild;
    const restam = mantidas + pendentes;
    quadro.querySelector('b').textContent = restam;
    quadro.style.color = restam ? '#1d4ed8' : '#15803d';
    quadro.style.background = restam ? '#e8f0fe' : '#ecfdf3';
    const linha = msg.querySelector('#omr-andamento');
    const mexeu = resolvidas || mantidas;
    linha.style.display = mexeu ? 'block' : 'none';
    linha.textContent = resolvidas + (resolvidas === 1 ? ' resolvida' : ' resolvidas') + ' · ' + mantidas + (mantidas === 1 ? ' mantida diferente' : ' mantidas diferentes') + ' · ' + pendentes + (pendentes === 1 ? ' pendente' : ' pendentes');
    msg.querySelectorAll('li[data-t]').forEach(li => {
      const chave = chaveDe(li), a = agora.get(chave);
      if (!a || !li.textContent.includes('| tela:')) return;
      let nota = li.querySelector('.omr-agora');
      if (!nota) {
        nota = document.createElement('div');
        nota.className = 'omr-agora';
        li.insertBefore(nota, li.querySelector('.omr-acoes'));
      }
      const mostrar = a.igual || nav.revisados.has(chave);
      nota.style.cssText = 'display:' + (mostrar ? 'block' : 'none') + ';font-size:11.5px;font-weight:600;color:' + (a.igual ? '#15803d' : '#9a3412');
      nota.textContent = 'Agora na tela: ' + (a.presente ? 'presente' : 'ausente') + (a.igual ? ' ✔ igual ao cartão' : ' (diferente do cartão)');
    });
  }

  // marcação feita à mão na tela também atualiza o resumo
  let esperaResumo = null;
  document.addEventListener('change', e => {
    if (!e.target || e.target.type !== 'checkbox') return;
    clearTimeout(esperaResumo);
    esperaResumo = setTimeout(atualizarResumo, 80);
  }, true);

  // item revisado vira uma linha só; o item atual continua aberto
  function recolherRevisados() {
    if (!nav) return;
    const atual = nav.pos >= 0 ? nav.chaves[nav.pos] : null;
    msg.querySelectorAll('li[data-q],li[data-t]').forEach(li => {
      const chave = chaveDe(li), recolher = nav.revisados.has(chave) && chave !== atual;
      li.classList.toggle('omr-visto', recolher);
      li.title = recolher ? 'Revisado. Clique para abrir.' : '';
    });
  }

  function atualizarRevisao() {
    if (!nav) return;
    atualizarResumo();
    recolherRevisados();
    const total = nav.chaves.length, feitos = nav.revisados.size;
    nav.barra.querySelector('#omr-prog').textContent = feitos === total ? '✅ Todos os ' + total + ' revisados' : feitos + ' de ' + total + ' revisados';
    nav.barra.querySelector('#omr-prog-barra').style.width = (100 * feitos / total) + '%';
    msg.querySelectorAll('li[data-q],li[data-t]').forEach(li => {
      const chave = chaveDe(li), visto = nav.revisados.has(chave), escolha = nav.decisao.get(chave);
      li.querySelectorAll('button[data-acao]').forEach(b => {
        const a = b.getAttribute('data-acao');
        const ativo = a === 'revisado' ? visto : a === escolha;
        b.style.border = '1px solid ' + (ativo ? '#15803d' : '#c9cce0');
        b.style.background = ativo ? '#15803d' : '#fff';
        b.style.color = ativo ? '#fff' : '#27225f';
        if (a === 'revisado') b.textContent = visto ? '✔ Revisado' : 'Marcar revisado';
      });
    });
  }

  // ---------- avanço automático para o próximo pendente ----------
  let avancarSozinho = true, proximoAuto = null;
  try { avancarSozinho = localStorage.getItem('omr-avanco') !== 'nao'; } catch (e) { /* ignora */ }
  function guardarAvanco() { try { localStorage.setItem('omr-avanco', avancarSozinho ? 'sim' : 'nao'); } catch (e) { /* ignora */ } }
  function rotularAvanco() {
    const b = msg.querySelector('#omr-auto');
    if (!b) return;
    const dica = 'Avanço automático: ' + (avancarSozinho ? 'ligado (clique para desligar)' : 'desligado (clique para ligar)');
    b.textContent = '⏭';
    b.title = dica;
    b.setAttribute('aria-label', dica);
    b.style.background = avancarSozinho ? '#27225f' : '#fff';
    b.style.color = avancarSozinho ? '#fff' : '#a3a8c3';
    b.setAttribute('aria-pressed', String(avancarSozinho));
  }
  function avancarDepoisDe(chave) {
    clearTimeout(proximoAuto);
    if (!avancarSozinho || !nav) return;
    const atual = nav, i = atual.chaves.indexOf(chave), n = atual.chaves.length;
    for (let k = 1; k < n; k++) {
      const pos = (i + k) % n;
      // pequena pausa para o usuário ver o que acabou de decidir
      if (!atual.revisados.has(atual.chaves[pos])) { proximoAuto = setTimeout(() => { if (nav === atual) irPara(pos); }, 700); return; }
    }
  }

  // ---------- revisão começada e não terminada ----------
  function pendentesDaRevisao() {
    return nav && nav.revisados.size > 0 ? nav.chaves.length - nav.revisados.size : 0;
  }
  function podeDescartarRevisao() {
    const n = pendentesDaRevisao();
    if (!n) return true;
    return confirm('Você ainda tem ' + n + (n > 1 ? ' itens' : ' item') + ' sem revisar.\n\nSe continuar, o progresso desta revisão será perdido.\n\nContinuar mesmo assim?');
  }
  // recarregar ou fechar a aba: o navegador pergunta antes
  window.addEventListener('beforeunload', e => {
    if (!pendentesDaRevisao()) return;
    e.preventDefault();
    e.returnValue = '';
  });

  function acaoNoItem(li, acao) {
    if (!nav || emAndamento) return;
    const chave = chaveDe(li);
    if (acao === 'revisado') {
      const marcou = !nav.revisados.has(chave);
      if (marcou) nav.revisados.add(chave); else nav.revisados.delete(chave);
      atualizarRevisao();
      if (marcou) avancarDepoisDe(chave); else clearTimeout(proximoAuto);
      return;
    }
    const res = nav.res, d = res && res.itens.get(chave);
    if (!d || (acao === 'cartao' && res.bloqueado)) return;
    const it = presencaInfo().find(x => x.num === d.num);
    if (!it || it.name !== d.name || location.href !== res.tela) { alert('Esta não é a mesma lista que foi conferida. Faça a conferência novamente.'); return; }
    const quer = acao === 'cartao' ? d.cartao : d.original;
    it.cb.disabled = false;
    setChecked(it.cb, quer);
    // o que foi aplicado pelo painel também pode ser desfeito pelo botão "Desfazer última correção"
    const lote = res.lote, i = lote.itens.findIndex(x => x.num === d.num);
    if (i >= 0) lote.itens.splice(i, 1);
    if (acao === 'cartao') { lote.itens.push({ num: d.num, name: d.name, antes: d.original, depois: d.cartao }); desfazer = lote; }
    atualizarDesfazer();
    alvos.set(chave.slice(2), it.row);
    mark(it.row, acao === 'cartao' ? '#198754' : null);
    nav.decisao.set(chave, acao);
    nav.revisados.add(chave);
    atualizarRevisao();
    avancarDepoisDe(chave);
  }

  function montarNavegacao() {
    nav = null; alvoAtual = null; moldura.style.display = 'none';
    clearTimeout(proximoAuto);
    preferirJanela = false;
    limparDocumento();
    const res = resolviveis;
    resolviveis = null; // vale só para o resultado que está sendo montado agora
    const chaves = Array.from(new Set(Array.from(msg.querySelectorAll('li[data-q],li[data-t]')).map(chaveDe)));
    if (!chaves.length) return;
    // na ordem da lista (por número), mesmo quando o item aparece em grupos diferentes
    chaves.sort((a, b) => parseInt(a.replace(/\D/g, ''), 10) - parseInt(b.replace(/\D/g, ''), 10));
    const barra = document.createElement('div');
    barra.id = 'omr-nav';
    barra.style.cssText = 'position:sticky;top:-10px;margin:0 0 8px;padding:6px 0 5px;background:#fff;z-index:1';
    const botaoBarra = (attr, texto, dica, cor) => '<button type="button" ' + attr + ' title="' + dica + '" aria-label="' + dica + '" style="flex:none;width:34px;height:34px;padding:0;border-radius:8px;cursor:pointer;font-weight:700;font-size:14px;' + cor + '">' + texto + '</button>';
    const roxo = 'border:1px solid #c026d3;background:#fdf4ff;color:#86198f', cinza = 'border:1px solid #c9cce0;background:#fff;color:#27225f';
    const temPagina = chaves.some(c => c[0] === 't');
    barra.innerHTML = '<div style="display:flex;align-items:center;gap:5px">' +
      botaoBarra('data-p="-1"', '◀', 'Item anterior', roxo) +
      '<div style="flex:1;min-width:0;text-align:center;line-height:1.25"><span style="display:block;font-size:12.5px;font-weight:700">' + chaves.length + (chaves.length > 1 ? ' itens para ver' : ' item para ver') + '</span><div id="omr-prog" style="font-size:11px;color:#555b7a"></div></div>' +
      botaoBarra('data-p="1"', '▶', 'Próximo item', roxo) +
      (temPagina ? botaoBarra('id="omr-ampliar"', '🔍', 'Ampliar página', cinza) : '') +
      botaoBarra('id="omr-auto"', '', 'Avanço automático', cinza) +
      '</div><div style="height:4px;margin-top:5px;border-radius:99px;background:#ececf5;overflow:hidden"><i id="omr-prog-barra" style="display:block;height:100%;background:#16a34a;width:0"></i></div>';
    msg.insertBefore(barra, msg.firstChild);
    nav = { chaves, pos: -1, barra, res, revisados: new Set(), decisao: new Map() };
    msg.querySelectorAll('li[data-q],li[data-t]').forEach(li => {
      const chave = chaveDe(li), caixa = document.createElement('div');
      caixa.className = 'omr-acoes';
      caixa.style.cssText = 'display:flex;flex-wrap:wrap;gap:5px;margin:4px 0 8px';
      const botao = (acao, texto) => '<button type="button" data-acao="' + acao + '" style="font-size:11.5px;font-weight:600;padding:4px 8px;border-radius:7px;cursor:pointer">' + texto + '</button>';
      let h = '';
      // "usar o cartão" só aparece na divergência, e nunca quando a leitura está sob suspeita
      if (res && res.itens.has(chave) && li.textContent.includes('| tela:')) h += (res.bloqueado ? '' : botao('cartao', 'Usar o cartão')) + botao('tela', 'Manter a tela');
      caixa.innerHTML = h + botao('revisado', 'Marcar revisado');
      li.appendChild(caixa);
    });
    rotularAvanco();
    atualizarRevisao();
    barra.addEventListener('click', e => {
      const b = e.target.closest('button');
      if (!b) return;
      clearTimeout(proximoAuto);
      if (b.id === 'omr-auto') { avancarSozinho = !avancarSozinho; guardarAvanco(); rotularAvanco(); return; }
      if (b.id === 'omr-ampliar') {
        preferirJanela = true;
        // sem item escolhido ainda: vai para o primeiro candidato da lista de presença
        irPara(nav.pos >= 0 && nav.chaves[nav.pos][0] === 't' ? nav.pos : nav.chaves.findIndex(c => c[0] === 't'));
        return;
      }
      const d = +b.getAttribute('data-p');
      irPara(nav.pos < 0 ? (d > 0 ? 0 : nav.chaves.length - 1) : nav.pos + d);
    });
  }

  // ---- minimizar / fechar ----
  const bodyEl = panel.querySelector('#omr-body');
  const minBtn = panel.querySelector('#omr-min');
  function setMin(v) {
    bodyEl.style.display = v ? 'none' : 'block';
    panel.classList.toggle('omr-mini', v); // minimizado = só o avatar
    panel.setAttribute('aria-label', v ? 'Abrir Assistente de Auditoria' : 'Assistente de Auditoria');
    minBtn.textContent = '–';
    minBtn.title = 'Minimizar';
  }
  // Balão de pensamento que aparece ao passar o mouse sobre o avatar minimizado
  const balao = document.createElement('div');
  balao.className = 'omr-balao';
  balao.innerHTML = '<style>#omr-panel .omr-balao{display:none;position:absolute;right:62px;bottom:calc(100% + 34px);width:290px;max-width:calc(100vw - 100px);padding:16px 18px;background:#fff;border:3px solid #27225f;border-radius:32px;text-align:center;font-size:13.5px;color:#27225f;pointer-events:none}' +
    '#omr-panel .omr-balao b{display:block;font-size:14.5px;margin-bottom:4px}' +
    '#omr-panel .omr-balao i{position:absolute;display:block;background:#fff;border:3px solid #27225f;border-radius:50%}' +
    '#omr-panel .omr-balao .p1{width:18px;height:18px;right:34px;bottom:-21px}' +
    '#omr-panel .omr-balao .p2{width:11px;height:11px;right:20px;bottom:-33px}' +
    '@keyframes omr-surge{from{opacity:0;transform:translateY(8px) scale(.9)}to{opacity:1;transform:none}}' +
    '#omr-panel.omr-mini:hover .omr-balao{display:block;animation:omr-surge .25s ease-out}</style>' +
    '<b>Olá! 👋</b>Eu sou sua assistente de auditoria.<br>Clique para abrir as opções.<br><small>Segure e arraste para me mover.</small><i class="p1"></i><i class="p2"></i>';
  panel.appendChild(balao);

  // ---------- ARRASTAR o assistente para qualquer lugar da tela ----------
  // Aberto: arraste pela faixa azul do topo. Minimizado: arraste o próprio avatar.
  const CHAVE_POS = 'omr-posicao', PADRAO = { r: 16, b: 16 };
  let posicao = { ...PADRAO }; // distância até a direita e até a base da janela
  try {
    const g = JSON.parse(localStorage.getItem(CHAVE_POS));
    if (g && Number.isFinite(g.r) && Number.isFinite(g.b)) posicao = { r: g.r, b: g.b };
  } catch (e) { /* sem armazenamento: começa no canto de sempre */ }

  const estiloArrasto = document.createElement('style');
  estiloArrasto.textContent = '#omr-panel .omr-head{cursor:move;touch-action:none;user-select:none}' +
    '#omr-panel.omr-mini{touch-action:none;user-select:none}' +
    '#omr-panel.omr-arrastando,#omr-panel.omr-arrastando .omr-head{cursor:grabbing!important}' +
    '#omr-panel.omr-arrastando .omr-balao{display:none!important}' +
    // balão de pensamento: abre para o lado que tiver espaço
    '#omr-panel.omr-lado-esq .omr-balao{right:auto;left:62px}' +
    '#omr-panel.omr-lado-esq .omr-balao .p1{right:auto;left:34px}' +
    '#omr-panel.omr-lado-esq .omr-balao .p2{right:auto;left:20px}' +
    '#omr-panel.omr-lado-topo .omr-balao{bottom:auto;top:calc(100% + 34px)}' +
    '#omr-panel.omr-lado-topo .omr-balao .p1{bottom:auto;top:-21px}' +
    '#omr-panel.omr-lado-topo .omr-balao .p2{bottom:auto;top:-33px}';
  panel.appendChild(estiloArrasto);

  // aplica a posição escolhida sem deixar o assistente sair da tela
  function posicionar() {
    const L = document.documentElement.clientWidth || window.innerWidth, A = window.innerHeight;
    const w = panel.offsetWidth, h = panel.offsetHeight;
    if (!w || !h) return null;
    const r = Math.min(Math.max(posicao.r, 4), Math.max(4, L - w - 4));
    const b = Math.min(Math.max(posicao.b, 4), A - h - 4); // se for mais alto que a tela, o topo continua visível
    panel.style.right = r + 'px';
    panel.style.bottom = b + 'px';
    panel.classList.toggle('omr-lado-esq', L - r - w < 260);
    panel.classList.toggle('omr-lado-topo', A - b - h < 190);
    return { r, b };
  }

  function guardarPosicao() {
    try { localStorage.setItem(CHAVE_POS, JSON.stringify(posicao)); } catch (e) { /* ignora */ }
  }

  let arrasto = null, acabouDeArrastar = false;
  panel.addEventListener('pointerdown', e => {
    acabouDeArrastar = false;
    if (e.button !== 0) return;
    if (!panel.classList.contains('omr-mini') && (!e.target.closest('.omr-head') || e.target.closest('button'))) return;
    arrasto = { id: e.pointerId, x: e.clientX, y: e.clientY, r: parseFloat(panel.style.right) || 0, b: parseFloat(panel.style.bottom) || 0, moveu: false };
  });
  window.addEventListener('pointermove', e => {
    if (!arrasto || e.pointerId !== arrasto.id) return;
    const dx = e.clientX - arrasto.x, dy = e.clientY - arrasto.y;
    if (!arrasto.moveu) {
      if (Math.hypot(dx, dy) < 6) return; // tremida de um clique comum
      arrasto.moveu = true;
      panel.classList.add('omr-arrastando');
      try { panel.setPointerCapture(e.pointerId); } catch (err) { /* ignora */ }
    }
    e.preventDefault();
    posicao = { r: arrasto.r - dx, b: arrasto.b - dy };
    const real = posicionar();
    if (real) posicao = real;
  });
  function soltar(e) {
    if (!arrasto || e.pointerId !== arrasto.id) return;
    if (arrasto.moveu) { acabouDeArrastar = true; guardarPosicao(); }
    arrasto = null;
    panel.classList.remove('omr-arrastando');
  }
  window.addEventListener('pointerup', soltar);
  window.addEventListener('pointercancel', soltar);
  // soltar o avatar depois de arrastar não pode contar como clique (senão abriria o painel)
  window.addEventListener('click', e => {
    if (acabouDeArrastar && panel.contains(e.target)) { e.stopPropagation(); e.preventDefault(); }
    acabouDeArrastar = false;
  }, true);
  panel.addEventListener('dragstart', e => e.preventDefault());
  // dois cliques na faixa azul: volta para o canto inferior direito
  panel.querySelector('.omr-head').addEventListener('dblclick', e => {
    if (e.target.closest('button')) return;
    posicao = { ...PADRAO };
    posicionar();
    guardarPosicao();
  });
  window.addEventListener('resize', posicionar);
  // o painel muda de tamanho (abrir, minimizar, resultado): reposiciona para continuar na tela
  if (typeof ResizeObserver === 'function') new ResizeObserver(() => posicionar()).observe(panel);

  setMin(true); // sempre abre minimizado (só o avatar)
  posicionar();
  minBtn.addEventListener('click', e => { e.stopPropagation(); setMin(true); });
  panel.addEventListener('click', () => { if (panel.classList.contains('omr-mini')) setMin(false); });
  panel.querySelector('#omr-close').addEventListener('click', () => { panel.style.display = 'none'; });
  // Para reabrir depois de fechar: ícone do Tampermonkey > "Mostrar Assistente de Auditoria" (ou recarregue a página)
  if (typeof GM_registerMenuCommand === 'function') {
    GM_registerMenuCommand('Mostrar Assistente de Auditoria', () => { panel.style.display = ''; setMin(false); });
  }

  // ---------- DESTAQUE DE "LEITURA EM ANDAMENTO" ----------
  const aviso = document.createElement('div');
  aviso.id = 'omr-busy';
  aviso.setAttribute('role', 'status');
  aviso.setAttribute('aria-live', 'assertive');
  aviso.style.cssText = 'position:fixed;inset:0;z-index:2147483647;display:none;align-items:center;justify-content:center;background:rgba(20,16,56,.6);cursor:wait';
  aviso.innerHTML = '<style>@keyframes omr-gira{to{transform:rotate(360deg)}}@keyframes omr-corre{from{transform:translateX(-100%)}to{transform:translateX(250%)}}' +
    '#omr-busy .cx{width:420px;max-width:calc(100vw - 32px);background:#fff;border-radius:18px;border-top:8px solid #fd7e14;padding:28px 24px 24px;text-align:center;box-shadow:0 20px 60px rgba(0,0,0,.4);font-family:Segoe UI,system-ui,Arial,sans-serif}' +
    '#omr-busy .giro{width:64px;height:64px;margin:0 auto 18px;border-radius:50%;border:7px solid #e8e6f6;border-top-color:#27225f;animation:omr-gira .9s linear infinite}' +
    '#omr-busy .tit{font-size:22px;font-weight:700;color:#27225f;line-height:1.3}' +
    '#omr-busy .sub{font-size:15px;color:#555b7a;margin-top:8px;line-height:1.4}' +
    '#omr-busy .barra{height:8px;margin-top:18px;border-radius:99px;background:#e8e6f6;overflow:hidden}' +
    '#omr-busy .barra i{display:block;width:40%;height:100%;border-radius:99px;background:#fd7e14;animation:omr-corre 1.2s ease-in-out infinite}</style>' +
    '<div class="cx"><div class="giro"></div><div class="tit"></div><div class="sub">Aguarde terminar. Não feche nem troque de tela.</div><div class="barra"><i></i></div></div>';
  let desde = 0, sumir = null, emAndamento = false;

  function ocupado(texto) {
    clearTimeout(sumir);
    if (!texto) { aviso.style.display = 'none'; desde = 0; return; }
    if (!aviso.isConnected) document.body.appendChild(aviso);
    aviso.querySelector('.tit').textContent = texto;
    aviso.style.display = 'flex';
    if (!desde) desde = Date.now();
  }

  // Dá tempo de o navegador desenhar o aviso antes de começar o processamento pesado
  const pintar = () => new Promise(r => setTimeout(r, 60));

  function say(html) {
    msg.innerHTML = html;
    montarNavegacao();
    const resultado = /^(✅|🔎|🛠|<)/u.test(html); // resultado de uma leitura (não é erro nem aviso simples)
    if (resultado) abrirEspaco();
    espelharDesfazer();
    if (html.startsWith('⏳')) { ocupado(html.slice(1).trim()); return; }
    if (!desde) return;
    // leitura muito rápida: mantém o aviso por um instante para o usuário perceber
    clearTimeout(sumir);
    sumir = setTimeout(() => {
      ocupado(null);
      if (msg.animate) msg.animate([{ boxShadow: '0 0 0 4px #fd7e14' }, { boxShadow: '0 0 0 4px rgba(253,126,20,0)' }], { duration: 1800 });
      msg.scrollIntoView({ block: resultado ? 'start' : 'nearest' });
    }, Math.max(0, 900 - (Date.now() - desde)));
  }

  // Depois da leitura, recolhe as seções de botões para o resultado ganhar espaço
  function abrirEspaco() {
    panel.classList.add('omr-compacto');
    panel.querySelectorAll('.omr-card').forEach(c => c.classList.remove('open'));
  }

  // Com a seção recolhida, o "Desfazer" da presença continua à mão dentro do resultado
  function espelharDesfazer() {
    const antigo = msg.querySelector('#omr-undo-res');
    if (antigo) antigo.remove();
    const resumo = msg.querySelector('#omr-resumo');
    if (!resumo || !desfazer || !desfazer.itens.length) return;
    const b = document.createElement('button');
    b.type = 'button';
    b.id = 'omr-undo-res';
    b.textContent = '↩ Desfazer última correção (' + desfazer.itens.length + ')';
    b.style.cssText = 'width:100%;margin:0 0 8px;padding:8px;border-radius:9px;border:1px solid #fd7e14;background:#fff7ed;color:#c2410c;font-weight:700;font-size:12px;cursor:pointer';
    b.addEventListener('click', e => { e.stopPropagation(); desfazerPresenca(); });
    resumo.insertAdjacentElement('afterend', b);
  }

  // Fecha o aviso antes de abrir uma pergunta ao usuário
  function perguntar(texto) { ocupado(null); return confirm(texto); }

  function opcoesPorQuestao() {
    const dom = domInfo();
    const cont = {};
    Object.values(dom).forEach(o => { const n = Object.keys(o).length; cont[n] = (cont[n] || 0) + 1; });
    let best = 0, bc = 0;
    Object.keys(cont).forEach(n => { if (cont[n] > bc) { bc = cont[n]; best = +n; } });
    return best || 0;
  }

  async function processBlob(blob, nn) {
    say('⏳ Lendo o cartão…');
    await pintar();
    const data = await blobToImageData(blob);
    return analyze(data, { K: opcoesPorQuestao(), nn: !!nn, total: Math.max(0, ...Object.keys(domInfo()).map(Number)) });
  }

  async function run(fileBlob, modo, nn) {
    if (emAndamento || !podeDescartarRevisao()) return;
    emAndamento = true;
    try {
      say('⏳ ' + (modo === 'conferir' ? 'Conferindo o cartão…' : modo === 'corrigir' ? 'Lendo o cartão para corrigir…' : 'Lendo o cartão…'));
      await pintar();
      let result = null;
      if (fileBlob) {
        result = await processBlob(fileBlob, nn);
      } else {
        const urls = pageImageUrls();
        if (!urls.length) { say('❌ Não encontrei a imagem do cartão nesta tela.'); return; }
        let lastReason = '';
        for (const url of urls) {
          say('⏳ Baixando a imagem…');
          const blob = await fetchBlob(url);
          const r = await processBlob(blob, nn);
          if (r.ok) { result = r; break; }
          lastReason = r.reason;
        }
        if (!result) { say('❌ ' + lastReason); return; }
      }
      if (!result.ok) { say('❌ ' + result.reason); return; }
      if (modo === 'conferir') conferir(result); else if (modo === 'corrigir') corrigir(result); else applyResult(result);
    } catch (e) {
      say('❌ ' + (e && e.message ? e.message : e));
    } finally {
      emAndamento = false;
    }
  }

  function applyResult(res) {
    const dom = domInfo();
    const nDom = Math.max(0, ...Object.keys(dom).map(Number));
    const nImg = res.questions.length;
    if (!nDom) { say('❌ Não encontrei os campos do gabarito nesta tela.'); return; }
    if (nImg !== nDom) {
      const ok = perguntar(avisoTotal(res, nDom, 'Se uma linha não foi detectada, as respostas podem ficar deslocadas.', 'Continuar? (confira tudo depois)'));
      if (!ok) { say('⚠️ Cancelado: ' + nImg + ' questões lidas x ' + nDom + ' no sistema.'); return; }
    }
    const problemas = [];
    let marcadas = 0;
    for (const x of res.questions) {
      const campos = dom[x.q];
      if (!campos) continue;
      const nOps = Object.keys(campos).length;
      const row = rowOf(Object.values(campos)[0]);
      mark(row, null);
      // limpa a questão e marca todas as alternativas identificadas no cartão
      const falhas = aplicar(campos, x.marked);

      if (x.status === 'blank') {
        problemas.push({ q: x.q, txt: 'em branco', cor: '#0d6efd' });
        mark(row, '#0d6efd');
        continue;
      }
      if (falhas.length < x.marked.length) marcadas++;
      if (precisaValidar(x) || falhas.length) {
        const feitas = letrasCartao(x).filter(l => !falhas.includes(l));
        let txt = feitas.length ? 'marquei ' + juntar(feitas) : 'não marquei';
        if (precisaValidar(x)) txt += ' (' + motivo(x) + '). Valide';
        if (falhas.length) txt += '. Não consegui marcar ' + juntar(falhas) + ' (alternativa inexistente ou recusada pelo sistema)';
        problemas.push({ q: x.q, txt, cor: '#fd7e14' });
        mark(row, '#fd7e14');
      }
    }
    let html = '✅ <b>' + marcadas + '</b> de ' + nImg + ' questões marcadas.';
    if (problemas.length) {
      html += '<div style="margin-top:6px"><b>Confira estas (destacadas na lista):</b></div><ul style="margin:4px 0 0 16px;padding:0">' +
        problemas.map(p => '<li data-q="' + p.q + '" title="Clique para ir até a questão" style="cursor:pointer;font-weight:bold;color:' + p.cor + '">Questão ' + p.q + ': ' + p.txt + '</li>').join('') + '</ul>';
    } else {
      html += '<div style="margin-top:6px">Nenhuma dúvida encontrada. Mesmo assim, dê uma olhada antes de salvar.</div>';
    }
    say(html);
  }

  // Compara o que está marcado na tela com o que o cartão mostra (não altera nada)
  function conferir(res) {
    const dom = domInfo();
    const nDom = Math.max(0, ...Object.keys(dom).map(Number));
    const nImg = res.questions.length;
    if (!nDom) { say('❌ Não encontrei os campos do gabarito nesta tela.'); return; }
    if (nImg !== nDom) {
      const ok = perguntar(avisoTotal(res, nDom, 'Se uma linha não foi detectada, a conferência pode apontar erros que não existem.', 'Continuar?'));
      if (!ok) { say('⚠️ Cancelado: ' + nImg + ' questões lidas x ' + nDom + ' no sistema.'); return; }
    }
    const letrasTela = campos => Object.keys(campos).map(Number).sort((a, b) => a - b)
      .filter(k => campos[k].checked).map(k => LETRAS[k - 1]);
    const dif = [];
    let iguais = 0;
    for (const x of res.questions) {
      const campos = dom[x.q];
      if (!campos) continue;
      const row = rowOf(Object.values(campos)[0]);
      const tela = letrasTela(campos);
      const telaTxt = tela.length ? tela.join(' e ') : 'nada marcado';
      const cartao = letrasCartao(x);
      const cartaoTxt = !cartao.length ? 'em branco' : juntar(cartao) + (precisaValidar(x) ? ' (' + motivo(x) + ')' : '');
      if (tela.join() === cartao.join()) {
        iguais++;
        mark(row, precisaValidar(x) ? '#fd7e14' : null);
        if (precisaValidar(x)) dif.push({ q: x.q, txt: 'confere: ' + cartaoTxt + '. Valide', cor: '#fd7e14' });
      } else {
        const cor = precisaValidar(x) ? '#fd7e14' : '#0d6efd';
        dif.push({ q: x.q, txt: 'cartão: ' + cartaoTxt + ' | tela: ' + telaTxt, cor });
        mark(row, cor);
      }
    }
    let html = (dif.length ? '🔎' : '✅') + ' Conferência: <b>' + iguais + '</b> de ' + nImg + ' questões conferem com o cartão.';
    if (dif.length) {
      html += '<div style="margin-top:6px"><b>Para revisar (destacadas na lista):</b></div><ul style="margin:4px 0 0 16px;padding:0">' +
        dif.map(p => '<li data-q="' + p.q + '" title="Clique para ir até a questão" style="cursor:pointer;font-weight:bold;color:' + p.cor + '">Questão ' + p.q + ': ' + p.txt + '</li>').join('') + '</ul>';
    } else {
      html += '<div style="margin-top:6px">Tudo certo: a tela bate com o cartão.</div>';
    }
    say(html);
  }

  // Corrige só o que está diferente do cartão (o resto fica como está)
  function corrigir(res) {
    const dom = domInfo();
    const nDom = Math.max(0, ...Object.keys(dom).map(Number));
    const nImg = res.questions.length;
    if (!nDom) { say('❌ Não encontrei os campos do gabarito nesta tela.'); return; }
    if (nImg !== nDom) {
      const ok = perguntar(avisoTotal(res, nDom, 'Se uma linha não foi detectada, a correção pode mexer em questões que estavam certas.', 'Continuar?'));
      if (!ok) { say('⚠️ Cancelado: ' + nImg + ' questões lidas x ' + nDom + ' no sistema.'); return; }
    }
    const AZUL = '#0d6efd', VERDE = '#198754', LARANJA = '#fd7e14';
    const feitas = [], revisar = [];
    let certas = 0;
    for (const x of res.questions) {
      const campos = dom[x.q];
      if (!campos) continue;
      const row = rowOf(Object.values(campos)[0]);
      const tela = Object.keys(campos).map(Number).sort((a, b) => a - b).filter(k => campos[k].checked).map(k => LETRAS[k - 1]);
      const telaTxt = tela.length ? tela.join(' e ') : 'nada marcado';

      const alvo = letrasCartao(x);
      if (tela.join() === alvo.join()) {
        certas++;
        mark(row, precisaValidar(x) ? LARANJA : null);
        if (precisaValidar(x)) revisar.push({ q: x.q, txt: 'confere: ' + juntar(alvo) + ' (' + motivo(x) + '). Valide', cor: LARANJA });
        continue;
      }
      if (x.marked.some(i => !campos[i + 1])) {
        revisar.push({ q: x.q, txt: 'cartão: ' + juntar(alvo) + ', mas o sistema só tem ' + Object.keys(campos).length + ' alternativas. Não alterei', cor: AZUL });
        mark(row, AZUL);
        continue;
      }
      const falhas = aplicar(campos, x.marked);
      const novo = alvo.filter(l => !falhas.includes(l));
      const mudanca = telaTxt + ' → ' + (alvo.length ? (novo.length ? juntar(novo) : 'nada marcado') : 'em branco (cartão sem marcação)');
      if (precisaValidar(x) || falhas.length) {
        revisar.push({ q: x.q, txt: mudanca + (precisaValidar(x) ? ' (' + motivo(x) + '). Valide' : '') + (falhas.length ? '. O sistema não aceitou ' + juntar(falhas) : ''), cor: LARANJA });
        mark(row, LARANJA);
      } else {
        feitas.push({ q: x.q, txt: mudanca, cor: VERDE });
        mark(row, VERDE);
      }
    }
    const li = p => '<li data-q="' + p.q + '" title="Clique para ir até a questão" style="cursor:pointer;font-weight:bold;color:' + p.cor + '">Questão ' + p.q + ': ' + p.txt + '</li>';
    let html = '🛠 <b>' + feitas.length + '</b> questão(ões) corrigida(s); ' + certas + ' já estavam certas.';
    if (feitas.length) html += '<div style="margin-top:6px"><b>Corrigidas (em verde na lista):</b></div><ul style="margin:4px 0 0 16px;padding:0">' + feitas.map(li).join('') + '</ul>';
    if (revisar.length) html += '<div style="margin-top:6px"><b>Para você validar:</b></div><ul style="margin:4px 0 0 16px;padding:0">' + revisar.map(li).join('') + '</ul>';
    if (!feitas.length && !revisar.length) html += '<div style="margin-top:6px">A tela já bate com o cartão.</div>';
    say(html);
  }

  // ---------- LISTA DE PRESENÇA (tela) ----------
  const alvos = new Map(); // para "clicar na lista e ir até a linha"

  // Acha, na tela, as linhas "número + caixinha + nome" da lista de presença
  function presencaInfo() {
    const cbs = Array.from(document.querySelectorAll('input[type="checkbox"]')).filter(cb => !/^\d+:\d+$/.test(cb.id || ''));
    const set = new Set(cbs);
    const out = [];
    for (const cb of cbs) {
      let el = cb.parentElement, achado = null;
      for (let i = 0; i < 7 && el && el !== document.body; i++, el = el.parentElement) {
        let n = 0;
        el.querySelectorAll('input[type="checkbox"]').forEach(x => { if (set.has(x)) n++; });
        if (n > 1) break;
        const t = (el.innerText || el.textContent || '').trim();
        const m = /^(\d{1,4})\b/.exec(t);
        if (m) {
          const name = t.slice(m[0].length).replace(/^[\s.\-]+/, '').split('\n')[0].trim();
          if (!achado || name) achado = { num: +m[1], cb, row: el, name };
          if (name) break; // senão sobe mais um nível para pegar o nome
        }
      }
      if (achado) out.push(achado);
    }
    return out;
  }

  async function lerPresenca() {
    const imgs = Array.from(document.querySelectorAll('img.zoomable-image'));
    const pages = [], seen = new Set();
    for (const im of imgs) {
      const url = (im.currentSrc || im.src || '').replace(/^http:/, 'https:');
      const pg = parseInt(im.getAttribute('data-page') || '1', 10) || 1;
      if (!url || seen.has(pg)) continue;
      seen.add(pg);
      pages.push({ pg, url });
    }
    pages.sort((a, b) => a.pg - b.pg);
    if (!pages.length) throw new Error('Não encontrei a imagem da lista de presença nesta tela.');
    // Página faltando no meio desalinharia a numeração de todas as seguintes
    for (let i = 1; i < pages.length; i++) {
      if (pages[i].pg !== pages[i - 1].pg + 1) throw new Error('A página ' + (pages[i - 1].pg + 1) + ' da lista não está carregada na tela. Abra todas as páginas e tente de novo.');
    }

    let num = 1;
    if (pages[0].pg > 1) {
      ocupado(null);
      // Layout das listas: a página 1 tem 9 candidatos (por causa do quadro de aviso) e as demais, 10
      let sugestao = (pages[0].pg - 1) * 10;
      // se esta mesma lista já foi lida inteira nesta tela, usa o número que foi lido de verdade
      if (locais && locais.tela === location.href) {
        for (const [n, l] of locais.porNum) {
          if (l.pg === pages[0].pg && semAssinaturaUrl(l.url) === semAssinaturaUrl(pages[0].url)) { sugestao = n; break; }
        }
      }
      const v = prompt('A imagem carregada é a página ' + pages[0].pg + '.\nQual é o número do primeiro candidato desta página?\n(é o número que aparece antes do nome, na lista)\n\nConfira o número sugerido antes de confirmar.', String(sugestao));
      if (v === null) return null;
      num = parseInt(v, 10);
      if (!(num >= 1)) throw new Error('Número inválido.');
    }
    const rows = [], usadas = [], porPagina = [];
    for (let i = 0; i < pages.length; i++) {
      say('⏳ Lendo a página ' + pages[i].pg + ' da lista…');
      const blob = await fetchBlob(pages[i].url);
      say('⏳ Lendo a página ' + pages[i].pg + ' da lista (' + (i + 1) + ' de ' + pages.length + ')…');
      const dados = await blobToImageData(blob);
      await pintar();
      const r = analyzePresence(dados);
      if (!r.ok) {
        if (i === pages.length - 1 && rows.length) { porPagina.push('pág. ' + pages[i].pg + ': não lida'); break; }
        throw new Error('Página ' + pages[i].pg + ': ' + r.reason);
      }
      usadas.push(pages[i].pg);
      porPagina.push('pág. ' + pages[i].pg + ': ' + num + ' a ' + (num + r.rows.length - 1));
      for (const row of r.rows) rows.push({ num: num++, present: row.present, weak: row.weak, estimada: row.estimada, assin: row.assin,
        // posição em fração da imagem, para localizar o candidato no documento
        local: { pg: pages[i].pg, url: pages[i].url, x: row.cx / dados.width, y: row.cy / dados.height, alt: r.pitch / dados.height } });
    }
    return { rows, usadas, porPagina, completa: pages[0].pg === 1 };
  }

  async function runPresenca(modo) {
    if (emAndamento || !podeDescartarRevisao()) return;
    emAndamento = true;
    try {
      say('⏳ ' + (modo === 'corrigir' ? 'Lendo a lista para corrigir…' : 'Conferindo a lista de presença…'));
      await pintar();
      const info = presencaInfo();
      if (!info.length) { say('❌ Não encontrei a lista de candidatos com as caixinhas de presença nesta tela.'); return; }
      const lido = await lerPresenca();
      if (!lido) { say('Cancelado.'); return; }
      locais = { tela: location.href, total: Math.max(...lido.rows.map(r => r.local.pg), 0), porNum: new Map(lido.rows.map(r => [r.num, r.local])) };
      const byNum = new Map(info.map(x => [x.num, x]));
      const AZUL = '#0d6efd', VERDE = '#198754', LARANJA = '#fd7e14';
      const nome = it => it.num + ' - ' + (it.name || '').slice(0, 30);
      const dif = [], semLinha = [];
      let certas = 0;
      alvos.clear();
      for (const r of lido.rows) {
        const it = byNum.get(r.num);
        if (!it) { semLinha.push(r.num); continue; }
        if (it.cb.checked === r.present) {
          certas++;
          mark(it.row, r.weak || r.estimada ? LARANJA : null);
          if (r.weak) dif.push({ it, txt: 'confere (ausente), mas há uma marca fraca no cartão', cor: LARANJA, aviso: true });
          else if (r.estimada) dif.push({ it, txt: 'confere, mas a bolinha não foi reconhecida com clareza', cor: LARANJA, aviso: true });
        } else {
          dif.push({ it, r, txt: 'cartão: ' + (r.present ? 'presente' : 'ausente') + ' | tela: ' + (it.cb.checked ? 'presente' : 'ausente'), cor: AZUL });
        }
      }
      const mudar = dif.filter(d => !d.aviso);
      // Bolinha e assinatura que não combinam: só avisa, nunca altera nada
      const revisar = [];
      for (const r of lido.rows) {
        const it = byNum.get(r.num);
        if (!it || r.assin == null || r.present === r.assin) continue;
        revisar.push({ it, cor: LARANJA, txt: r.present ? 'bolinha marcada, mas SEM assinatura' : 'bolinha vazia, mas há algo escrito na assinatura (pode ser "AUSENTE")' });
      }
      // Se a quantidade lida não bate com a tela, alguma linha pode ter sido perdida
      const ultimo = lido.rows.length ? lido.rows[lido.rows.length - 1].num : 0;
      const maiorTela = Math.max(...info.map(x => x.num));
      const alerta = (lido.completa && ultimo !== maiorTela) ? 'Li ' + ultimo + ' bolinhas, mas a lista da tela vai até o nº ' + maiorTela + '. Pode haver linha ou página não lida.' : '';
      const faixa = lido.rows.length ? 'candidatos ' + lido.rows[0].num + ' a ' + lido.rows[lido.rows.length - 1].num + ' (página' + (lido.usadas.length > 1 ? 's ' : ' ') + lido.usadas.join(', ') + ')' : '';
      // Trava: se a leitura não bate com a tela, a numeração pode estar deslocada e nada é alterado
      let bloqueio = alerta;
      if (!bloqueio && semLinha.length) bloqueio = 'Li ' + semLinha.length + ' bolinha(s) sem candidato correspondente na tela.';
      const travado = modo === 'corrigir' && !!bloqueio;
      if (travado) modo = 'conferir'; // mostra só as divergências
      let corrigidas = [];
      if (modo === 'corrigir' && mudar.length) {
        const linhas = mudar.slice(0, 12).map(d => '• ' + nome(d.it) + ': ' + (d.it.cb.checked ? 'presente' : 'ausente') + ' → ' + (d.r.present ? 'presente' : 'ausente'));
        if (mudar.length > 12) linhas.push('… e mais ' + (mudar.length - 12));
        if (!perguntar('Vou alterar ' + mudar.length + ' presença(s) (' + faixa + '):\n\n' + linhas.join('\n') + '\n\nConfirma?')) { say('Cancelado. Nada foi alterado.'); return; }
        desfazer = { tela: location.href, itens: [] };
        for (const d of mudar) {
          desfazer.itens.push({ num: d.it.num, name: d.it.name, antes: d.it.cb.checked, depois: d.r.present });
          atualizarDesfazer();
          d.it.cb.disabled = false;
          setChecked(d.it.cb, d.r.present);
          corrigidas.push({ it: d.it, txt: (d.r.present ? 'ausente → presente' : 'presente → ausente'), cor: VERDE });
          mark(d.it.row, VERDE);
        }
      } else {
        for (const d of mudar) mark(d.it.row, AZUL);
      }
      const item = (p, k) => { const id = 'p' + p.it.num; alvos.set(id, p.it.row); return '<li data-t="' + id + '" title="Clique para ir até o candidato" style="cursor:pointer;font-weight:bold;color:' + p.cor + '">' + nome(p.it) + ': ' + p.txt + '</li>'; };
      let html;
      if (modo === 'corrigir') {
        html = '🛠 Presença: <b>' + corrigidas.length + '</b> alterada(s); ' + certas + ' já estavam certas.<div style="font-size:12px;color:#555">Considerei ' + faixa + '.</div>';
        if (corrigidas.length) html += '<div style="margin-top:6px"><b>Alteradas (em verde):</b></div><ul style="margin:4px 0 0 16px;padding:0">' + corrigidas.map(item).join('') + '</ul>';
      } else {
        html = (mudar.length ? '🔎' : '✅') + ' Presença: <b id="omr-certas" data-base="' + certas + '">' + certas + '</b> de ' + (certas + mudar.length) + ' conferem com o cartão.<div id="omr-andamento" style="display:none;font-size:12px;font-weight:600;color:#27225f"></div><div style="font-size:12px;color:#555">Considerei ' + faixa + '.</div>';
        if (mudar.length) html += '<div style="margin-top:6px"><b>Divergências (em azul na lista):</b></div><ul style="margin:4px 0 0 16px;padding:0">' + mudar.map(item).join('') + '</ul>';
        else html += '<div style="margin-top:6px">Tudo certo: a lista bate com o cartão.</div>';
      }
      const avisos = dif.filter(d => d.aviso);
      if (avisos.length) html += '<div style="margin-top:6px"><b>Confira no cartão (em laranja):</b></div><ul style="margin:4px 0 0 16px;padding:0">' + avisos.map(item).join('') + '</ul>';
      if (revisar.length) html += '<button type="button" id="omr-sig-btn" aria-expanded="false" data-n="' + revisar.length + '" style="width:100%;margin-top:8px;padding:8px 10px;text-align:left;border-radius:9px;border:1px solid #fdba74;background:#fff7ed;color:#9a3412;font-weight:700;font-size:12px;cursor:pointer">' + rotuloAssinatura(revisar.length, false) + '</button><ul id="omr-sig" style="display:none;margin:6px 0 0 16px;padding:0">' + revisar.map(item).join('') + '</ul>';
      if (semLinha.length) html += '<div style="margin-top:6px;color:#fd7e14"><b>Atenção:</b> o cartão tem ' + semLinha.length + ' candidato(s) (nº ' + semLinha.slice(0, 8).join(', ') + (semLinha.length > 8 ? '…' : '') + ') que não existem na lista do sistema. Confira se a página certa está aberta.</div>';
      // Resumo no topo: presentes e ausentes conforme o que foi lido no cartão
      const presentes = lido.rows.filter(r => r.present).length;
      const quadro = (rotulo, n, cor, fundo) => '<div style="flex:1;min-width:0;padding:8px 2px;border-radius:10px;text-align:center;background:' + fundo + ';color:' + cor + '"><b style="display:block;font-size:20px;line-height:1.2">' + n + '</b><span style="font-size:11px">' + rotulo + '</span></div>';
      html = '<div id="omr-resumo" style="display:flex;gap:6px;margin-bottom:8px">' +
        quadro('Total lido', lido.rows.length, '#27225f', '#eef0ff') +
        quadro('Presentes', presentes, '#15803d', '#ecfdf3') +
        quadro('Ausentes', lido.rows.length - presentes, '#b91c1c', '#fef2f2') +
        (corrigidas.length ? quadro('Corrigidas', corrigidas.length, '#15803d', '#ecfdf3') : quadro('Divergências', mudar.length, mudar.length ? '#1d4ed8' : '#555b7a', mudar.length ? '#e8f0fe' : '#f3f4fa')) +
        '</div>' + html;
      if (travado) html = '<div style="margin-bottom:8px;padding:10px;border:2px solid #dc2626;border-radius:10px;background:#fff5f5;color:#b91c1c"><b>⛔ Correção bloqueada. Nada foi alterado.</b><br>' + bloqueio + ' Confira se todas as páginas estão abertas e se a lista é a desta tela.</div>' + html;
      else if (bloqueio) html = '<div style="color:#fd7e14;margin-bottom:6px"><b>Atenção:</b> ' + bloqueio + ' Por isso, o botão "Usar o cartão" fica indisponível.</div>' + html;
      html += '<div style="margin-top:6px;font-size:12px;color:#555">Leitura por página: ' + lido.porPagina.join('; ') + '.</div>';
      // divergências que o usuário pode resolver direto no painel
      if (modo === 'conferir') {
        resolviveis = { tela: location.href, bloqueado: !!bloqueio, lote: { tela: location.href, itens: [] }, itens: new Map() };
        for (const d of mudar) resolviveis.itens.set('t:p' + d.it.num, { num: d.it.num, name: d.it.name, cartao: d.r.present, original: d.it.cb.checked });
      }
      say(html);
    } catch (e) {
      say('❌ ' + (e && e.message ? e.message : e));
    } finally {
      emAndamento = false;
    }
  }

  // ---------- DESFAZER a última correção da lista de presença ----------
  let desfazer = null; // fica só na memória: recarregar a página apaga

  const btnDesfazer = document.createElement('button');
  btnDesfazer.id = 'omr-pundo';
  btnDesfazer.type = 'button';
  panel.querySelector('#omr-pfix').closest('.omr-secbody').appendChild(btnDesfazer);

  function atualizarDesfazer() {
    const n = desfazer ? desfazer.itens.length : 0;
    btnDesfazer.disabled = !n;
    btnDesfazer.textContent = '↩ Desfazer última correção' + (n ? ' (' + n + ')' : '');
    btnDesfazer.style.cssText = 'width:100%;margin-top:8px;padding:9px;border-radius:10px;font-weight:600;font-size:12.5px;border:1px solid ' +
      (n ? '#fd7e14;background:#fff7ed;color:#c2410c;cursor:pointer' : '#e4e6f2;background:#f7f8fc;color:#a3a8c3;cursor:default');
    espelharDesfazer();
  }
  atualizarDesfazer();

  function desfazerPresenca() {
    if (!desfazer || emAndamento) return;
    const byNum = new Map(presencaInfo().map(x => [x.num, x]));
    // Só desfaz na mesma lista: mesmo endereço e mesmos nomes nos mesmos números
    const outraTela = location.href !== desfazer.tela || desfazer.itens.some(d => !byNum.has(d.num) || byNum.get(d.num).name !== d.name);
    if (outraTela) { say('❌ Esta não é a mesma lista da última correção. Volte para ela para desfazer.'); return; }
    // quem foi mudado à mão depois da correção fica como está
    const voltar = desfazer.itens.filter(d => byNum.get(d.num).cb.checked === d.depois);
    if (!voltar.length) { desfazer = null; atualizarDesfazer(); say('Não há o que desfazer: as marcações já foram alteradas depois da correção.'); return; }
    const faltam = pendentesDaRevisao();
    if (!confirm('Desfazer a última correção e voltar ' + voltar.length + ' presença(s) ao que eram antes?' + (faltam ? '\n\nA revisão em andamento (' + faltam + ' sem revisar) será encerrada.' : ''))) return;
    alvos.clear();
    const linhas = voltar.map(d => {
      const it = byNum.get(d.num);
      it.cb.disabled = false;
      setChecked(it.cb, d.antes);
      mark(it.row, null);
      alvos.set('p' + d.num, it.row);
      return '<li data-t="p' + d.num + '" style="cursor:pointer">' + d.num + ' - ' + (d.name || '').slice(0, 30).replace(/</g, '&lt;') + ': voltou para ' + (d.antes ? 'presente' : 'ausente') + '</li>';
    });
    desfazer = null;
    atualizarDesfazer();
    say('↩ Correção desfeita: <b>' + linhas.length + '</b> presença(s) restaurada(s).<ul style="margin:6px 0 0 16px;padding:0">' + linhas.join('') + '</ul>');
  }
  btnDesfazer.addEventListener('click', desfazerPresenca);

  function clearAll() {
    if (!podeDescartarRevisao()) return;
    const dom = domInfo();
    let n = 0;
    Object.values(dom).forEach(campos => {
      Object.values(campos).forEach(cb => { if (cb.checked) n++; });
    });
    if (!Object.keys(dom).length) { say('❌ Não encontrei os campos do gabarito nesta tela.'); return; }
    if (!n) { say('Não há nada marcado.'); return; }
    if (!confirm('Desmarcar as ' + n + ' marcações do gabarito desta tela?')) return;
    const marcadas = [];
    Object.values(dom).forEach(campos => Object.values(campos).forEach(cb => { if (cb.checked) marcadas.push(cb.id); }));
    limpeza = { tela: telaDoGabarito(), ids: marcadas };
    atualizarRestaurar();
    Object.values(dom).forEach(campos => {
      const row = rowOf(Object.values(campos)[0]);
      mark(row, null);
      Object.values(campos).forEach(cb => { cb.disabled = false; setChecked(cb, false); });
    });
    say('🧹 Gabarito desmarcado (' + n + ' marcações removidas).');
  }

  // ---------- MODO COMPACTO (usado quando há um resultado na tela) ----------
  const compacto = document.createElement('style');
  compacto.textContent = '#omr-panel.omr-compacto .omr-body{max-height:calc(88vh - 120px)}' +
    '#omr-panel.omr-compacto .omr-card:not(.open){margin-bottom:5px}' +
    '#omr-panel.omr-compacto .omr-card:not(.open) .omr-sec{padding:6px 12px}' +
    '#omr-panel.omr-compacto .omr-card:not(.open) .omr-sec small,#omr-panel.omr-compacto .omr-card:not(.open) .omr-badge{display:none}' +
    '#omr-panel.omr-compacto .omr-card:not(.open) .omr-ico{width:24px;height:24px}' +
    '#omr-panel.omr-compacto .omr-card:not(.open) .omr-ico svg{width:15px;height:15px}' +
    '#omr-panel.omr-compacto .omr-card:not(.open) .omr-st b{font-size:12.5px}' +
    // cabeçalho menor enquanto há resultado
    '#omr-panel.omr-compacto:not(.omr-mini) .omr-head{padding:7px 12px}' +
    '#omr-panel.omr-compacto .omr-logo{width:36px;height:36px}' +
    '#omr-panel.omr-compacto .omr-ht small:last-of-type{display:none}' +
    // item já revisado: uma linha discreta com ✔
    '#omr-panel li.omr-visto{list-style:none;margin-left:-14px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;color:#6b7280!important;font-weight:400!important;font-size:11.5px;margin-bottom:3px}' +
    '#omr-panel li.omr-visto::before{content:"✔ ";color:#15803d;font-weight:700}' +
    '#omr-panel li.omr-visto > div{display:none!important}';
  panel.appendChild(compacto);

  // ---------- GUIA RÁPIDO ----------
  const cor = (c, texto, extra) => '<div style="display:flex;gap:8px;align-items:flex-start;margin-top:5px"><i style="flex:none;width:16px;height:16px;border-radius:4px;margin-top:1px;' + (extra || 'background:' + c) + '"></i><span>' + texto + '</span></div>';
  const bloco = (titulo, linhas) => '<div style="margin-top:10px"><b style="color:#27225f">' + titulo + '</b>' + linhas.map(l => '<div style="margin-top:4px"><b>' + l[0] + ':</b> ' + l[1] + '</div>').join('') + '</div>';
  const guia = document.createElement('div');
  guia.id = 'omr-guia';
  guia.style.cssText = 'margin-bottom:10px';
  guia.innerHTML = '<button type="button" id="omr-guia-btn" aria-expanded="false" style="width:100%;padding:9px;border-radius:10px;border:1px solid #c9c4ee;background:#fff;color:#4f46e5;font-weight:700;font-size:12.5px;cursor:pointer">❓ Guia rápido</button>' +
    '<div id="omr-guia-texto" style="display:none;margin-top:6px;padding:4px 12px 12px;background:#fff;border:1px solid #e4e6f2;border-radius:12px;font-size:12px;line-height:1.45">' +
    bloco('Cartão-resposta (nominal e não nominal)', [
      ['Ler cartão e marcar gabarito', 'lê a imagem e marca as respostas na tela.'],
      ['Conferir', 'compara o cartão com a tela, sem alterar nada.'],
      ['Corrigir', 'altera só o que estiver diferente do cartão.'],
      ['Desmarcar tudo', 'limpa o gabarito. Dá para desfazer logo em seguida.'],
      ['Ler marcações de um arquivo externo', 'usa uma imagem de cartão salva no computador.']]) +
    bloco('Lista de presença', [
      ['Conferir', 'mostra as diferenças, sem alterar nada.'],
      ['Corrigir', 'ajusta a tela conforme o cartão, após confirmação. Fica bloqueado se a quantidade lida não bater.'],
      ['Desfazer última correção', 'volta as presenças alteradas.']]) +
    bloco('No resultado', [
      ['Mover o assistente', 'arraste pela faixa azul (ou pelo avatar, quando minimizado). Dois cliques na faixa voltam ao canto.'],
      ['Seções de botões', 'recolhem depois da leitura. Clique no título para abrir de novo.'],
      ['◀ ▶ Anterior / Próxima', 'percorre os itens para revisar.'],
      ['Clicar em um candidato', 'vai até ele na lista e até a página dele no documento. Se o documento não mostrar a página, ela abre em uma janela.'],
      ['Resumo', 'atualiza as divergências e o total que confere conforme você revisa.'],
      ['⏭ Avanço automático', 'depois de uma decisão, vai para o próximo item pendente. Botão escuro = ligado.'],
      ['Itens revisados', 'viram uma linha com ✔. Clique para abrir de novo.'],
      ['🔍 Ampliar página', 'abre a página em uma janela com zoom e giro. Arraste para percorrer.'],
      ['Revisão pendente', 'o assistente pergunta antes de você perder uma revisão começada.'],
      ['Usar o cartão', 'aplica na tela o que foi lido no cartão.'],
      ['Manter a tela', 'deixa a marcação como estava.'],
      ['Marcar revisado', 'conta o item no progresso.']]) +
    '<div style="margin-top:10px"><b style="color:#27225f">Cores</b>' +
    cor('#0d6efd', '<b>Azul:</b> divergência entre cartão e tela (no cartão-resposta, também questão em branco).') +
    cor('#fd7e14', '<b>Laranja:</b> precisa validar (marca fraca, dupla ou pouco clara).') +
    cor('#198754', '<b>Verde:</b> alterado pelo assistente.') +
    cor('', '<b>Moldura roxa:</b> item que você está vendo agora.', 'border:2px dashed #c026d3') +
    '<div style="margin-top:6px">Os avisos de <b>bolinha x assinatura</b> começam recolhidos (clique para mostrar), são só para revisão e não alteram nada. Confira sempre antes de salvar.</div></div></div>';
  panel.querySelector('.omr-card').insertAdjacentElement('beforebegin', guia);
  guia.querySelector('#omr-guia-btn').addEventListener('click', e => {
    const t = guia.querySelector('#omr-guia-texto'), abrir = t.style.display === 'none';
    t.style.display = abrir ? 'block' : 'none';
    e.currentTarget.textContent = abrir ? '✕ Fechar o guia' : '❓ Guia rápido';
    e.currentTarget.setAttribute('aria-expanded', String(abrir));
  });

  // ---------- DESFAZER o "Desmarcar tudo" ----------
  let limpeza = null; // fica só na memória: recarregar a página apaga

  // identifica o cartão aberto: endereço da tela + arquivo(s) da imagem (sem a assinatura temporária do link)
  function telaDoGabarito() { return location.href + '|' + pageImageUrls().map(u => u.split('?')[0]).join('|'); }

  const btnRestaurar = document.createElement('button');
  btnRestaurar.id = 'omr-cundo';
  btnRestaurar.type = 'button';
  panel.querySelector('#omr-clear').insertAdjacentElement('afterend', btnRestaurar);

  function atualizarRestaurar() {
    btnRestaurar.textContent = limpeza ? '↩ Desfazer "Desmarcar tudo" (' + limpeza.ids.length + ')' : '';
    btnRestaurar.style.cssText = 'display:' + (limpeza ? 'block' : 'none') + ';width:100%;margin-top:8px;padding:9px;border-radius:10px;font-weight:600;font-size:12.5px;border:1px solid #fd7e14;background:#fff7ed;color:#c2410c;cursor:pointer';
  }
  atualizarRestaurar();

  function restaurarGabarito() {
    if (!limpeza || emAndamento) return;
    const porId = new Map();
    Object.values(domInfo()).forEach(campos => Object.values(campos).forEach(cb => porId.set(cb.id, cb)));
    if (telaDoGabarito() !== limpeza.tela || limpeza.ids.some(id => !porId.has(id))) { say('❌ Este não é o mesmo gabarito que foi desmarcado. Volte para ele para desfazer.'); return; }
    // se o usuário marcou algo depois, avisa antes (essas marcações são mantidas)
    const novas = Array.from(porId.values()).filter(cb => cb.checked && !limpeza.ids.includes(cb.id)).length;
    if (!confirm('Restaurar as ' + limpeza.ids.length + ' marcações removidas?' + (novas ? '\n\nAtenção: há ' + novas + ' marcação(ões) feita(s) depois, que serão mantidas. Confira se alguma questão ficou com duas.' : ''))) return;
    limpeza.ids.forEach(id => { const cb = porId.get(id); cb.disabled = false; setChecked(cb, true); });
    const total = limpeza.ids.length;
    limpeza = null;
    atualizarRestaurar();
    say('↩ Gabarito restaurado (' + total + ' marcações de volta).');
  }
  btnRestaurar.addEventListener('click', restaurarGabarito);

  // Seções: clique no título para abrir/fechar
  panel.querySelectorAll('.omr-sec').forEach(h => h.addEventListener('click', () => {
    h.parentElement.classList.toggle('open');
  }));
  panel.querySelector('#omr-run').addEventListener('click', () => run(null, 'marcar'));
  panel.querySelector('#omr-check').addEventListener('click', () => run(null, 'conferir'));
  panel.querySelector('#omr-fix').addEventListener('click', () => run(null, 'corrigir'));
  panel.querySelector('#omr-pcheck').addEventListener('click', () => runPresenca('conferir'));
  panel.querySelector('#omr-pfix').addEventListener('click', () => runPresenca('corrigir'));
  panel.querySelector('#omr-nrun').addEventListener('click', () => run(null, 'marcar', true));
  panel.querySelector('#omr-ncheck').addEventListener('click', () => run(null, 'conferir', true));
  panel.querySelector('#omr-nfix').addEventListener('click', () => run(null, 'corrigir', true));
  panel.querySelector('#omr-clear').addEventListener('click', clearAll);
  const fileInput = panel.querySelector('#omr-fileinput');
  panel.querySelector('#omr-file').addEventListener('click', e => { e.preventDefault(); fileInput.click(); });
  fileInput.addEventListener('change', () => { if (fileInput.files[0]) run(fileInput.files[0], 'marcar', false); fileInput.value = ''; });
})();
