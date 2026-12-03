// ==UserScript==
// @name         Leitor de Cartão-Resposta (Prova Fácil)
// @homepage     https://github.com/wrobh1/leitor-cartao-script
// @namespace    local.leitor.cartao
// @version      3.3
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
        let reg = 0;
        for (const gp of gaps) { const k = gp / pitch; if (Math.round(k) >= 1 && Math.abs(k - Math.round(k)) < 0.18) reg++; }
        if (reg / gaps.length < 0.8) continue;
        const regular = mem.filter((m, i) => i === 0 || (() => { const k = (m.cy - mem[0].cy) / pitch; return Math.abs(k - Math.round(k)) < 0.18; })());
        const score = regular.length;
        if (!best || score > best.score) best = { score, D, pitch, x: col.mean, members: regular };
      }
    }
    if (!best) return null;
    // completa linhas que faltaram no meio (bolinha toda rabiscada que não foi reconhecida)
    const y0 = best.members[0].cy;
    const last = best.members[best.members.length - 1].cy;
    const n = Math.round((last - y0) / best.pitch) + 1;
    const rows = [];
    for (let k = 0; k < n; k++) {
      const yk = y0 + k * best.pitch;
      let near = null, nd = 1e9;
      for (const m of best.members) { const d = Math.abs(m.cy - yk); if (d < nd) { nd = d; near = m; } }
      if (near && nd <= 0.5 * best.D) rows.push({ cx: near.cx, cy: near.cy, found: true });
      else rows.push({ cx: best.x, cy: yk, found: false });
    }
    return { D: best.D, pitch: best.pitch, rows };
  }

  function analyzePresence(imgData) {
    const W = imgData.width, H = imgData.height, px = imgData.data;
    const g = new Uint8Array(W * H);
    for (let i = 0, j = 0; i < g.length; i++, j += 4) g[i] = (px[j] * 0.299 + px[j + 1] * 0.587 + px[j + 2] * 0.114) | 0;
    let col = null;
    for (const ratio of [0.85, 0.92, 0.96]) {
      const cands = getCandidates(g, W, H, ratio);
      const c = findPresenceColumn(cands, W);
      if (c && (!col || c.rows.length > col.rows.length)) col = c;
      if (col && col.rows.length >= 3) break;
    }
    if (!col) return { ok: false, reason: 'Não encontrei as bolinhas da lista de presença nessa imagem.' };
    const R = col.D / 2;
    const rows = col.rows.map(r => ({ ...r, score: cellScore(g, W, H, r.cx, r.cy, R) }));
    const mx = Math.max(...rows.map(r => r.score));
    const T = Math.min(0.3, Math.max(0.12, 0.5 * mx));
    rows.forEach(r => { r.present = r.score >= T; r.weak = !r.present && r.score >= 0.07; });
    return { ok: true, rows, T, D: col.D };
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
  const panel = document.createElement('div');
  panel.id = 'omr-panel';
  panel.style.cssText = 'position:fixed;right:16px;bottom:16px;z-index:2147483647;width:370px;max-width:calc(100vw - 32px);background:#fff;border:1px solid #d9dcec;border-radius:16px;box-shadow:0 12px 36px rgba(40,20,90,.28);overflow:hidden';
  panel.innerHTML = "<style>#omr-panel,#omr-panel *{box-sizing:border-box}#omr-panel{font:13px/1.35 'Segoe UI',system-ui,-apple-system,Arial,sans-serif;color:#1f2540}#omr-panel button{font-family:inherit;margin:0;text-transform:none;letter-spacing:0;box-shadow:none;text-shadow:none}#omr-panel .omr-head{display:flex;align-items:center;gap:10px;padding:12px 14px;color:#fff;background-color:rgb(39,34,98)}#omr-panel .omr-logo{width:38px;height:38px;border-radius:10px;background:rgba(255,255,255,.18);display:grid;place-items:center;flex:none}#omr-panel .omr-ht{flex:1;min-width:0}#omr-panel .omr-ht b{display:block;font-size:14px;white-space:nowrap;font-weight:700;color:#fff}#omr-panel .omr-ht small{display:block;font-size:11px;opacity:.85;color:#fff;margin-top:1px}#omr-panel .omr-on{display:inline-flex;align-items:center;gap:4px;font-size:11px;font-weight:600;background:#16a34a;color:#fff;padding:2px 8px;border-radius:99px;margin-left:6px;vertical-align:2px}#omr-panel .omr-on i{width:6px;height:6px;border-radius:50%;background:#fff;display:inline-block}#omr-panel .omr-hb{border:0;background:transparent;color:#fff;font-size:18px;line-height:1;cursor:pointer;padding:4px 7px;border-radius:6px}#omr-panel .omr-hb:hover{background:rgba(255,255,255,.18)}#omr-panel .omr-body{background:#f3f4fa;padding:10px;max-height:calc(70vh - 64px);overflow:auto}#omr-panel .omr-card{background:#fff;border:1px solid #e4e6f2;border-radius:14px;margin-bottom:10px;overflow:hidden}#omr-panel .omr-sec{display:flex;align-items:center;gap:10px;padding:11px 12px;cursor:pointer;user-select:none}#omr-panel .omr-ico{width:36px;height:36px;border-radius:50%;background:#ede7fb;color:#6d3fd1;display:grid;place-items:center;flex:none}#omr-panel .omr-st{flex:1;min-width:0}#omr-panel .omr-st b{display:block;font-size:14.5px;font-weight:700;color:#1f2540}#omr-panel .omr-st small{display:block;font-size:11.5px;color:#6b7194;margin-top:1px}#omr-panel .omr-badge{font-size:11px;font-weight:600;color:#4f46e5;background:#eef0ff;padding:3px 8px;border-radius:99px;white-space:nowrap}#omr-panel .omr-chev{color:#6b7194;display:grid;transition:transform .2s}#omr-panel .omr-card:not(.open) .omr-chev{transform:rotate(-90deg)}#omr-panel .omr-secbody{padding:0 12px 12px}#omr-panel .omr-card:not(.open) .omr-secbody{display:none}#omr-panel .omr-three{display:grid;grid-template-columns:repeat(3,1fr);gap:8px}#omr-panel .omr-two{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:8px}#omr-panel .omr-secbody>.omr-b{margin:0}#omr-panel .omr-b{display:flex;align-items:center;gap:8px;border-radius:10px;cursor:pointer;font-weight:600;font-size:12px;line-height:1.2;transition:filter .15s,transform .05s;border:1px solid transparent;padding:9px 10px}#omr-panel .omr-b:hover{filter:brightness(.96)}#omr-panel .omr-b:active{transform:scale(.98)}#omr-panel .omr-b span{flex:1;text-align:left}#omr-panel .omr-b.tile{flex-direction:column;justify-content:center;text-align:center;min-height:82px;gap:6px;position:relative;padding:10px 6px}#omr-panel .omr-b.tile span{flex:none;text-align:center}#omr-panel .omr-b.tile svg:last-child{position:absolute;right:6px;bottom:6px;opacity:.7}#omr-panel .omr-b.main{background:linear-gradient(135deg,rgb(39,34,98),rgb(78,66,170));color:#fff}#omr-panel .omr-b.row.main{width:100%;font-size:13px;padding:12px}#omr-panel .omr-b.blue{background:#eef4ff;border-color:#bcd2ff;color:#1d4ed8}#omr-panel .omr-b.green{background:#effaf2;border-color:#b7e4c4;color:#15803d}#omr-panel .omr-b svg{flex:none}#omr-panel .omr-clear{width:100%;display:flex;align-items:center;justify-content:center;gap:6px;padding:8px;border-radius:10px;border:1px solid #f3b9b9;background:#fff;color:#dc2626;font-weight:600;font-size:12.5px;cursor:pointer}#omr-panel .omr-clear:hover{background:#fff5f5}#omr-panel .omr-fl{text-align:center;margin-top:8px}#omr-panel .omr-fl a{color:#6d3fd1;font-size:12px;text-decoration:none}#omr-panel .omr-fl a:hover{text-decoration:underline}#omr-panel #omr-msg{margin-top:10px;background:#fff;border:1px solid #e4e6f2;border-radius:12px;padding:10px 12px;font-size:12.5px}#omr-panel #omr-msg:empty{display:none}#omr-panel .omr-foot{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:10px 14px;background:#fff;border-top:1px solid #e4e6f2;font-size:11.5px;color:#4b5173}#omr-panel .omr-foot span{display:flex;align-items:center;gap:6px}#omr-panel .omr-foot svg{color:#6d3fd1}#omr-panel .omr-brand{white-space:nowrap;font-weight:700;color:#3b1d8f;font-size:13px}</style><div class=\"omr-head\"><div class=\"omr-logo\"><svg viewBox=\"0 0 24 24\" width=\"22\" height=\"22\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"5\" y=\"4\" width=\"14\" height=\"17\" rx=\"2\"/><path d=\"M9 4V3h6v1M9 13l2 2 4-4\"/></svg></div><div class=\"omr-ht\"><b>Assistente de Auditoria<span class=\"omr-on\"><i></i>Ativo</span></b><small>PROVA FÁCIL &nbsp;•&nbsp; v__VER__</small><small>Ferramentas de leitura, conferência e correção automatizada.</small></div><button id=\"omr-min\" class=\"omr-hb\" title=\"Minimizar\">–</button><button id=\"omr-close\" class=\"omr-hb\" title=\"Fechar\">✕</button></div><div id=\"omr-body\"><div class=\"omr-body\"><div class=\"omr-card\"><div class=\"omr-sec\"><span class=\"omr-ico\"><svg viewBox=\"0 0 24 24\" width=\"22\" height=\"22\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><circle cx=\"12\" cy=\"12\" r=\"9\"/><circle cx=\"12\" cy=\"10\" r=\"3\"/><path d=\"M6.5 18c1.2-2 3.2-3 5.5-3s4.3 1 5.5 3\"/></svg></span><span class=\"omr-st\"><b>Cartão não nominal</b><small>Operações para cartões sem identificação nominal.</small></span><span class=\"omr-badge\">3 ações</span><span class=\"omr-chev\"><svg viewBox=\"0 0 24 24\" width=\"16\" height=\"16\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m6 9 6 6 6-6\"/></svg></span></div><div class=\"omr-secbody \"><button id=\"omr-nrun\" class=\"omr-b main row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M4 8V5a1 1 0 0 1 1-1h3M16 4h3a1 1 0 0 1 1 1v3M20 16v3a1 1 0 0 1-1 1h-3M8 20H5a1 1 0 0 1-1-1v-3\"/><circle cx=\"12\" cy=\"12\" r=\"3\"/></svg><span>Marcar gabarito não nominal</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><div class=\"omr-two\"><button id=\"omr-ncheck\" class=\"omr-b blue row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"5\" y=\"4\" width=\"14\" height=\"17\" rx=\"2\"/><path d=\"M9 4V3h6v1M9 13l2 2 4-4\"/></svg><span>Conferir respostas não nominal</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><button id=\"omr-nfix\" class=\"omr-b green row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M14.7 6.3a1 1 0 0 0 0 1.4l1.6 1.6a1 1 0 0 0 1.4 0l3.77-3.77a6 6 0 0 1-7.94 7.94l-6.91 6.91a2.12 2.12 0 0 1-3-3l6.91-6.91a6 6 0 0 1 7.94-7.94l-3.76 3.76z\"/></svg><span>Corrigir marcações não nominal</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button></div></div></div><div class=\"omr-card\"><div class=\"omr-sec\"><span class=\"omr-ico\"><svg viewBox=\"0 0 24 24\" width=\"22\" height=\"22\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"3\" y=\"5\" width=\"18\" height=\"14\" rx=\"2\"/><circle cx=\"9\" cy=\"11\" r=\"2\"/><path d=\"M6 16c.6-1.5 2-2 3-2s2.4.5 3 2M14 10h4M14 14h4\"/></svg></span><span class=\"omr-st\"><b>Cartão nominal</b><small>Leia e processe as respostas dos alunos.</small></span><span class=\"omr-badge\">3 ações</span><span class=\"omr-chev\"><svg viewBox=\"0 0 24 24\" width=\"16\" height=\"16\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m6 9 6 6 6-6\"/></svg></span></div><div class=\"omr-secbody \"><div class=\"omr-three\"><button id=\"omr-run\" class=\"omr-b main tile\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M4 8V5a1 1 0 0 1 1-1h3M16 4h3a1 1 0 0 1 1 1v3M20 16v3a1 1 0 0 1-1 1h-3M8 20H5a1 1 0 0 1-1-1v-3\"/><circle cx=\"12\" cy=\"12\" r=\"3\"/></svg><span>Ler cartão e marcar gabarito</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><button id=\"omr-check\" class=\"omr-b blue tile\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"5\" y=\"4\" width=\"14\" height=\"17\" rx=\"2\"/><path d=\"M9 4V3h6v1M9 13l2 2 4-4\"/></svg><span>Conferir respostas</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><button id=\"omr-fix\" class=\"omr-b green tile\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M14.7 6.3a1 1 0 0 0 0 1.4l1.6 1.6a1 1 0 0 0 1.4 0l3.77-3.77a6 6 0 0 1-7.94 7.94l-6.91 6.91a2.12 2.12 0 0 1-3-3l6.91-6.91a6 6 0 0 1 7.94-7.94l-3.76 3.76z\"/></svg><span>Corrigir marcações</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button></div></div></div><div class=\"omr-card\"><div class=\"omr-sec\"><span class=\"omr-ico\"><svg viewBox=\"0 0 24 24\" width=\"22\" height=\"22\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><circle cx=\"9\" cy=\"8\" r=\"3\"/><path d=\"M3 20c0-3.3 2.7-6 6-6s6 2.7 6 6\"/><circle cx=\"17\" cy=\"9\" r=\"2.5\"/><path d=\"M17 14c2.5 0 4 2 4 5\"/></svg></span><span class=\"omr-st\"><b>Lista de presença</b><small>Valide e corrija as marcações de presença.</small></span><span class=\"omr-badge\">2 ações</span><span class=\"omr-chev\"><svg viewBox=\"0 0 24 24\" width=\"16\" height=\"16\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m6 9 6 6 6-6\"/></svg></span></div><div class=\"omr-secbody \"><div class=\"omr-two\"><button id=\"omr-pcheck\" class=\"omr-b blue row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><rect x=\"5\" y=\"4\" width=\"14\" height=\"17\" rx=\"2\"/><path d=\"M9 4V3h6v1M9 13l2 2 4-4\"/></svg><span>Conferir lista de presença</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button><button id=\"omr-pfix\" class=\"omr-b green row\"><svg viewBox=\"0 0 24 24\" width=\"20\" height=\"20\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"M14.7 6.3a1 1 0 0 0 0 1.4l1.6 1.6a1 1 0 0 0 1.4 0l3.77-3.77a6 6 0 0 1-7.94 7.94l-6.91 6.91a2.12 2.12 0 0 1-3-3l6.91-6.91a6 6 0 0 1 7.94-7.94l-3.76 3.76z\"/></svg><span>Corrigir lista de presença</span><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m9 6 6 6-6 6\"/></svg></button></div></div></div><button id=\"omr-clear\" class=\"omr-clear\"><svg viewBox=\"0 0 24 24\" width=\"15\" height=\"15\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m7 21-4.3-4.3a2 2 0 0 1 0-2.8l9.9-9.9a2 2 0 0 1 2.8 0l5.7 5.7a2 2 0 0 1 0 2.8L13 21M22 21H7M5 11l9 9\"/></svg>Desmarcar tudo</button><div class=\"omr-fl\"><a id=\"omr-file\" href=\"#\">Ler marcações de um arquivo externo…</a><input id=\"omr-fileinput\" type=\"file\" accept=\"image/*\" style=\"display:none\"></div><div id=\"omr-msg\"></div></div><div class=\"omr-foot\"><span><svg viewBox=\"0 0 24 24\" width=\"15\" height=\"15\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><circle cx=\"12\" cy=\"12\" r=\"9\"/><path d=\"M12 16v-4M12 8h.01\"/></svg>Pronto para uso. Selecione uma opção acima.</span><span class=\"omr-brand\"><svg viewBox=\"0 0 24 24\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"round\" stroke-linejoin=\"round\"><path d=\"m5 12 5 5 9-10\"/></svg> Prova Fácil</span></div></div>".replace('__VER__', (typeof GM_info !== 'undefined' && GM_info.script && GM_info.script.version) || '');
  // Garante que o painel continue na tela mesmo que o sistema redesenhe a página
  function attach() { if (document.body && !document.body.contains(panel)) document.body.appendChild(panel); }
  attach();
  setInterval(attach, 1500);
  const msg = panel.querySelector('#omr-msg');
  // Clicar numa questão da lista leva até ela
  msg.addEventListener('click', e => {
    const li = e.target.closest ? e.target.closest('li[data-q],li[data-t]') : null;
    if (!li) return;
    if (li.hasAttribute('data-t')) {
      const el = alvos.get(li.getAttribute('data-t'));
      if (el) el.scrollIntoView({ behavior: 'smooth', block: 'center' });
      return;
    }
    const campos = domInfo()[+li.getAttribute('data-q')];
    if (campos) rowOf(Object.values(campos)[0]).scrollIntoView({ behavior: 'smooth', block: 'center' });
  });

  // ---- minimizar / fechar ----
  const bodyEl = panel.querySelector('#omr-body');
  const minBtn = panel.querySelector('#omr-min');
  function setMin(v) {
    bodyEl.style.display = v ? 'none' : 'block';
    panel.style.width = v ? '370px' : '370px';
    minBtn.textContent = v ? '▢' : '–';
    minBtn.title = v ? 'Restaurar' : 'Minimizar';
  }
  setMin(true); // sempre abre minimizado
  minBtn.addEventListener('click', () => setMin(bodyEl.style.display !== 'none'));
  panel.querySelector('#omr-close').addEventListener('click', () => { panel.style.display = 'none'; });
  // Para reabrir depois de fechar: ícone do Tampermonkey > "Mostrar Assistente de Auditoria" (ou recarregue a página)
  if (typeof GM_registerMenuCommand === 'function') {
    GM_registerMenuCommand('Mostrar Assistente de Auditoria', () => { panel.style.display = ''; setMin(false); });
  }

  function say(html) { msg.innerHTML = html; }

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
    await new Promise(r => setTimeout(r, 30));
    const data = await blobToImageData(blob);
    return analyze(data, { K: opcoesPorQuestao(), nn: !!nn, total: Math.max(0, ...Object.keys(domInfo()).map(Number)) });
  }

  async function run(fileBlob, modo, nn) {
    try {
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
    }
  }

  function applyResult(res) {
    const dom = domInfo();
    const nDom = Math.max(0, ...Object.keys(dom).map(Number));
    const nImg = res.questions.length;
    if (!nDom) { say('❌ Não encontrei os campos do gabarito nesta tela.'); return; }
    if (nImg !== nDom) {
      const ok = confirm(avisoTotal(res, nDom, 'Se uma linha não foi detectada, as respostas podem ficar deslocadas.', 'Continuar? (confira tudo depois)'));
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
      const ok = confirm(avisoTotal(res, nDom, 'Se uma linha não foi detectada, a conferência pode apontar erros que não existem.', 'Continuar?'));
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
      const ok = confirm(avisoTotal(res, nDom, 'Se uma linha não foi detectada, a correção pode mexer em questões que estavam certas.', 'Continuar?'));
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
      let el = cb.parentElement;
      for (let i = 0; i < 7 && el && el !== document.body; i++, el = el.parentElement) {
        let n = 0;
        el.querySelectorAll('input[type="checkbox"]').forEach(x => { if (set.has(x)) n++; });
        if (n > 1) break;
        const t = (el.innerText || el.textContent || '').trim();
        const m = /^(\d{1,4})\b/.exec(t);
        if (m) {
          const name = t.slice(m[0].length).trim().split('\n')[0].trim();
          out.push({ num: +m[1], cb, row: el, name });
          break;
        }
      }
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

    let num = 1;
    if (pages[0].pg > 1) {
      const v = prompt('A imagem carregada é a página ' + pages[0].pg + '.\nQual é o número do primeiro candidato desta página?\n(é o número que aparece antes do nome, na lista)', String((pages[0].pg - 1) * 9 + 1));
      if (v === null) return null;
      num = parseInt(v, 10);
      if (!(num >= 1)) throw new Error('Número inválido.');
    }
    const rows = [], usadas = [];
    for (let i = 0; i < pages.length; i++) {
      say('⏳ Lendo a página ' + pages[i].pg + ' da lista…');
      const blob = await fetchBlob(pages[i].url);
      const r = analyzePresence(await blobToImageData(blob));
      if (!r.ok) {
        if (i === pages.length - 1 && rows.length) break;
        throw new Error('Página ' + pages[i].pg + ': ' + r.reason);
      }
      usadas.push(pages[i].pg);
      for (const row of r.rows) rows.push({ num: num++, present: row.present, weak: row.weak });
    }
    return { rows, usadas };
  }

  async function runPresenca(modo) {
    try {
      const info = presencaInfo();
      if (!info.length) { say('❌ Não encontrei a lista de candidatos com as caixinhas de presença nesta tela.'); return; }
      const lido = await lerPresenca();
      if (!lido) { say('Cancelado.'); return; }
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
          mark(it.row, r.weak ? LARANJA : null);
          if (r.weak) dif.push({ it, txt: 'confere (ausente), mas há uma marca fraca no cartão', cor: LARANJA, aviso: true });
        } else {
          dif.push({ it, r, txt: 'cartão: ' + (r.present ? 'presente' : 'ausente') + ' | tela: ' + (it.cb.checked ? 'presente' : 'ausente'), cor: AZUL });
        }
      }
      const mudar = dif.filter(d => !d.aviso);
      const faixa = lido.rows.length ? 'candidatos ' + lido.rows[0].num + ' a ' + lido.rows[lido.rows.length - 1].num + ' (página' + (lido.usadas.length > 1 ? 's ' : ' ') + lido.usadas.join(', ') + ')' : '';
      let corrigidas = [];
      if (modo === 'corrigir' && mudar.length) {
        const linhas = mudar.slice(0, 12).map(d => '• ' + nome(d.it) + ': ' + (d.it.cb.checked ? 'presente' : 'ausente') + ' → ' + (d.r.present ? 'presente' : 'ausente'));
        if (mudar.length > 12) linhas.push('… e mais ' + (mudar.length - 12));
        if (!confirm('Vou alterar ' + mudar.length + ' presença(s) (' + faixa + '):\n\n' + linhas.join('\n') + '\n\nConfirma?')) { say('Cancelado. Nada foi alterado.'); return; }
        for (const d of mudar) {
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
        html = (mudar.length ? '🔎' : '✅') + ' Presença: <b>' + certas + '</b> de ' + (certas + mudar.length) + ' conferem com o cartão.<div style="font-size:12px;color:#555">Considerei ' + faixa + '.</div>';
        if (mudar.length) html += '<div style="margin-top:6px"><b>Divergências (em azul na lista):</b></div><ul style="margin:4px 0 0 16px;padding:0">' + mudar.map(item).join('') + '</ul>';
        else html += '<div style="margin-top:6px">Tudo certo: a lista bate com o cartão.</div>';
      }
      const avisos = dif.filter(d => d.aviso);
      if (avisos.length) html += '<div style="margin-top:6px"><b>Marca fraca no cartão (confira):</b></div><ul style="margin:4px 0 0 16px;padding:0">' + avisos.map(item).join('') + '</ul>';
      if (semLinha.length) html += '<div style="margin-top:6px;color:#fd7e14"><b>Atenção:</b> o cartão tem ' + semLinha.length + ' candidato(s) (nº ' + semLinha.slice(0, 8).join(', ') + (semLinha.length > 8 ? '…' : '') + ') que não existem na lista do sistema. Confira se a página certa está aberta.</div>';
      say(html);
    } catch (e) {
      say('❌ ' + (e && e.message ? e.message : e));
    }
  }

  function clearAll() {
    const dom = domInfo();
    let n = 0;
    Object.values(dom).forEach(campos => {
      Object.values(campos).forEach(cb => { if (cb.checked) n++; });
    });
    if (!Object.keys(dom).length) { say('❌ Não encontrei os campos do gabarito nesta tela.'); return; }
    if (!n) { say('Não há nada marcado.'); return; }
    if (!confirm('Desmarcar as ' + n + ' marcações do gabarito desta tela?')) return;
    Object.values(dom).forEach(campos => {
      const row = rowOf(Object.values(campos)[0]);
      mark(row, null);
      Object.values(campos).forEach(cb => { cb.disabled = false; setChecked(cb, false); });
    });
    say('🧹 Gabarito desmarcado (' + n + ' marcações removidas).');
  }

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
