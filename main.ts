// THE FRIDAY LEDGER — a one-page newspaper summing up Friday 27 November 2026.
// Node 22, standard library only. Renders a 1024x1024 PNG entirely in code
// (pixel buffer + bitmap font + drawn scenes) and writes it to the output
// directory as entry.png. Fully deterministic: no clock, no randomness,
// no network, no external files.

import { deflateSync } from "node:zlib";
import {
  mkdirSync,
  readdirSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { join } from "node:path";

// ---------------------------------------------------------------------------
// Pixel canvas (RGB, 1024x1024)
// ---------------------------------------------------------------------------

const W = 1024;
const H = 1024;
const px = new Uint8Array(W * H * 3);

type RGB = [number, number, number];

function setPx(x: number, y: number, c: RGB): void {
  if (x < 0 || y < 0 || x >= W || y >= H) return;
  const i = (y * W + x) * 3;
  px[i] = c[0];
  px[i + 1] = c[1];
  px[i + 2] = c[2];
}

function fillRect(x: number, y: number, w: number, h: number, c: RGB): void {
  const x0 = Math.max(0, Math.floor(x));
  const y0 = Math.max(0, Math.floor(y));
  const x1 = Math.min(W, Math.ceil(x + w));
  const y1 = Math.min(H, Math.ceil(y + h));
  for (let yy = y0; yy < y1; yy++) {
    let i = (yy * W + x0) * 3;
    for (let xx = x0; xx < x1; xx++) {
      px[i] = c[0];
      px[i + 1] = c[1];
      px[i + 2] = c[2];
      i += 3;
    }
  }
}

function hLine(x: number, y: number, len: number, c: RGB, th = 1): void {
  fillRect(x, y, len, th, c);
}

function vLine(x: number, y: number, len: number, c: RGB, th = 1): void {
  fillRect(x, y, th, len, c);
}

function rect(x: number, y: number, w: number, h: number, c: RGB, th = 1): void {
  hLine(x, y, w, c, th);
  hLine(x, y + h - th, w, c, th);
  vLine(x, y, h, c, th);
  vLine(x + w - th, y, h, c, th);
}

function line(x0: number, y0: number, x1: number, y1: number, c: RGB, th = 1): void {
  let ax = Math.round(x0);
  let ay = Math.round(y0);
  const bx = Math.round(x1);
  const by = Math.round(y1);
  const dx = Math.abs(bx - ax);
  const sx = ax < bx ? 1 : -1;
  const dy = -Math.abs(by - ay);
  const sy = ay < by ? 1 : -1;
  let err = dx + dy;
  for (;;) {
    fillRect(ax - Math.floor(th / 2), ay - Math.floor(th / 2), th, th, c);
    if (ax === bx && ay === by) break;
    const e2 = 2 * err;
    if (e2 >= dy) {
      err += dy;
      ax += sx;
    }
    if (e2 <= dx) {
      err += dx;
      ay += sy;
    }
  }
}

function fillCircle(cx: number, cy: number, r: number, c: RGB): void {
  const r2 = r * r;
  for (let yy = Math.floor(cy - r); yy <= cy + r; yy++) {
    for (let xx = Math.floor(cx - r); xx <= cx + r; xx++) {
      const ddx = xx - cx;
      const ddy = yy - cy;
      if (ddx * ddx + ddy * ddy <= r2) setPx(xx, yy, c);
    }
  }
}

function ringCircle(cx: number, cy: number, r: number, c: RGB, th = 1): void {
  for (let t = 0; t < th; t++) {
    const rr = r - t;
    for (let a = 0; a < 360; a += 1) {
      const rad = (a * Math.PI) / 180;
      setPx(Math.round(cx + rr * Math.cos(rad)), Math.round(cy + rr * Math.sin(rad)), c);
    }
  }
}

// Filled polygon via scanline over integer vertices.
function fillPoly(pts: Array<[number, number]>, c: RGB): void {
  let minY = Infinity;
  let maxY = -Infinity;
  for (const [, y] of pts) {
    if (y < minY) minY = y;
    if (y > maxY) maxY = y;
  }
  const y0 = Math.max(0, Math.floor(minY));
  const y1 = Math.min(H - 1, Math.ceil(maxY));
  for (let yy = y0; yy <= y1; yy++) {
    const xs: number[] = [];
    for (let i = 0; i < pts.length; i++) {
      const [xa, ya] = pts[i];
      const [xb, yb] = pts[(i + 1) % pts.length];
      if ((ya <= yy && yb > yy) || (yb <= yy && ya > yy)) {
        xs.push(xa + ((yy - ya) / (yb - ya)) * (xb - xa));
      }
    }
    xs.sort((a, b) => a - b);
    for (let i = 0; i + 1 < xs.length; i += 2) {
      hLine(Math.round(xs[i]), yy, Math.round(xs[i + 1] - xs[i]), c, 1);
    }
  }
}

function tri(x1: number, y1: number, x2: number, y2: number, x3: number, y3: number, c: RGB): void {
  fillPoly(
    [
      [x1, y1],
      [x2, y2],
      [x3, y3],
    ],
    c,
  );
}

// ---------------------------------------------------------------------------
// PNG encoding (CRC32 + adaptive per-row filters + zlib deflate)
// ---------------------------------------------------------------------------

const CRC_TABLE = (() => {
  const table = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    table[n] = c;
  }
  return table;
})();

function crc32(buf: Uint8Array): number {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function pngChunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  const crcData = new Uint8Array(4 + data.length);
  crcData.set(out.subarray(4, 8), 0);
  crcData.set(data, 4);
  dv.setUint32(8 + data.length, crc32(crcData));
  return out;
}

function encodePNG(): Uint8Array {
  const stride = W * 3;
  const raw = new Uint8Array((stride + 1) * H);
  // For each row, try filters 0..4 and keep the one with the lowest sum of
  // absolute signed filtered bytes (standard heuristic; fully deterministic).
  for (let y = 0; y < H; y++) {
    const rowOff = y * stride;
    const upOff = (y - 1) * stride;
    let bestFilter = 0;
    let bestScore = Infinity;
    let bestRow: Uint8Array | null = null;
    for (let f = 0; f <= 4; f++) {
      const cand = new Uint8Array(stride);
      let score = 0;
      for (let i = 0; i < stride; i++) {
        const a = i >= 3 ? px[rowOff + i - 3] : 0;
        const b = y > 0 ? px[upOff + i] : 0;
        const cc = y > 0 && i >= 3 ? px[upOff + i - 3] : 0;
        let pred = 0;
        if (f === 1) pred = a;
        else if (f === 2) pred = b;
        else if (f === 3) pred = (a + b) >> 1;
        else if (f === 4) {
          const p = a + b - cc;
          const pa = Math.abs(p - a);
          const pb = Math.abs(p - b);
          const pc = Math.abs(p - cc);
          pred = pa <= pb && pa <= pc ? a : pb <= pc ? b : cc;
        }
        const v = (px[rowOff + i] - pred) & 0xff;
        cand[i] = v;
        score += v < 128 ? v : 256 - v;
      }
      if (score < bestScore) {
        bestScore = score;
        bestFilter = f;
        bestRow = cand;
      }
    }
    const outOff = y * (stride + 1);
    raw[outOff] = bestFilter;
    raw.set(bestRow as Uint8Array, outOff + 1);
  }
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, W);
  dv.setUint32(4, H);
  ihdr[8] = 8; // bit depth
  ihdr[9] = 2; // colour type RGB
  const idat = deflateSync(raw, { level: 9 });
  const sig = new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]);
  const parts = [sig, pngChunk("IHDR", ihdr), pngChunk("IDAT", new Uint8Array(idat)), pngChunk("IEND", new Uint8Array(0))];
  const total = parts.reduce((n, p) => n + p.length, 0);
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

// ---------------------------------------------------------------------------
// 5x7 bitmap font. Each glyph: 7 rows of 5 pixels, '#' = ink.
// ---------------------------------------------------------------------------

const FONT: Record<string, string[]> = {
  A: [".###.", "#...#", "#...#", "#####", "#...#", "#...#", "#...#"],
  B: ["####.", "#...#", "#...#", "####.", "#...#", "#...#", "####."],
  C: [".####", "#....", "#....", "#....", "#....", "#....", ".####"],
  D: ["####.", "#...#", "#...#", "#...#", "#...#", "#...#", "####."],
  E: ["#####", "#....", "#....", "####.", "#....", "#....", "#####"],
  F: ["#####", "#....", "#....", "####.", "#....", "#....", "#...."],
  G: [".####", "#....", "#....", "#.###", "#...#", "#...#", ".###."],
  H: ["#...#", "#...#", "#...#", "#####", "#...#", "#...#", "#...#"],
  I: [".###.", "..#..", "..#..", "..#..", "..#..", "..#..", ".###."],
  J: ["..###", "...#.", "...#.", "...#.", "...#.", "#..#.", ".##.."],
  K: ["#...#", "#..#.", "#.#..", "##...", "#.#..", "#..#.", "#...#"],
  L: ["#....", "#....", "#....", "#....", "#....", "#....", "#####"],
  M: ["#...#", "##.##", "#.#.#", "#.#.#", "#...#", "#...#", "#...#"],
  N: ["#...#", "#...#", "##..#", "#.#.#", "#..##", "#...#", "#...#"],
  O: [".###.", "#...#", "#...#", "#...#", "#...#", "#...#", ".###."],
  P: ["####.", "#...#", "#...#", "####.", "#....", "#....", "#...."],
  Q: [".###.", "#...#", "#...#", "#...#", "#.#.#", "#..#.", ".##.#"],
  R: ["####.", "#...#", "#...#", "####.", "#.#..", "#..#.", "#...#"],
  S: [".####", "#....", "#....", ".###.", "....#", "....#", "####."],
  T: ["#####", "..#..", "..#..", "..#..", "..#..", "..#..", "..#.."],
  U: ["#...#", "#...#", "#...#", "#...#", "#...#", "#...#", ".###."],
  V: ["#...#", "#...#", "#...#", "#...#", "#...#", ".#.#.", "..#.."],
  W: ["#...#", "#...#", "#...#", "#.#.#", "#.#.#", "##.##", "#...#"],
  X: ["#...#", ".#.#.", "..#..", "..#..", "..#..", ".#.#.", "#...#"],
  Y: ["#...#", "#...#", ".#.#.", "..#..", "..#..", "..#..", "..#.."],
  Z: ["#####", "....#", "...#.", "..#..", ".#...", "#....", "#####"],
  a: [".....", ".....", ".####", "....#", ".####", "#...#", ".####"],
  b: ["#....", "#....", "####.", "#...#", "#...#", "#...#", "####."],
  c: [".....", ".....", ".####", "#....", "#....", "#....", ".####"],
  d: ["....#", "....#", ".####", "#...#", "#...#", "#...#", ".####"],
  e: [".....", ".....", ".###.", "#...#", "#####", "#....", ".###."],
  f: ["..##.", ".#...", "####.", ".#...", ".#...", ".#...", ".#..."],
  g: [".....", ".####", "#...#", "#...#", ".####", "....#", ".###."],
  h: ["#....", "#....", "####.", "#...#", "#...#", "#...#", "#...#"],
  i: ["..#..", ".....", ".##..", "..#..", "..#..", "..#..", ".###."],
  j: ["...#.", ".....", "..##.", "...#.", "...#.", "#..#.", ".##.."],
  k: ["#....", "#....", "#..#.", "#.#..", "##...", "#.#..", "#..#."],
  l: [".##..", "..#..", "..#..", "..#..", "..#..", "..#..", ".###."],
  m: [".....", ".....", "##.#.", "#.#.#", "#.#.#", "#.#.#", "#.#.#"],
  n: [".....", ".....", "####.", "#...#", "#...#", "#...#", "#...#"],
  o: [".....", ".....", ".###.", "#...#", "#...#", "#...#", ".###."],
  p: [".....", ".....", "####.", "#...#", "####.", "#....", "#...."],
  q: [".....", ".....", ".####", "#...#", ".####", "....#", "....#"],
  r: [".....", ".....", "#.##.", "##..#", "#....", "#....", "#...."],
  s: [".....", ".....", ".####", "#....", ".###.", "....#", "####."],
  t: [".#...", ".#...", "####.", ".#...", ".#...", ".#..#", "..##."],
  u: [".....", ".....", "#...#", "#...#", "#...#", "#..##", ".##.#"],
  v: [".....", ".....", "#...#", "#...#", "#...#", ".#.#.", "..#.."],
  w: [".....", ".....", "#...#", "#.#.#", "#.#.#", "#.#.#", ".#.#."],
  x: [".....", ".....", "#...#", ".#.#.", "..#..", ".#.#.", "#...#"],
  y: [".....", ".....", "#...#", "#...#", ".####", "....#", ".###."],
  z: [".....", ".....", "#####", "...#.", "..#..", ".#...", "#####"],
  "0": [".###.", "#...#", "#..##", "#.#.#", "##..#", "#...#", ".###."],
  "1": ["..#..", ".##..", "..#..", "..#..", "..#..", "..#..", ".###."],
  "2": [".###.", "#...#", "....#", "..##.", ".#...", "#....", "#####"],
  "3": ["####.", "....#", "....#", ".###.", "....#", "....#", "####."],
  "4": ["...#.", "..##.", ".#.#.", "#..#.", "#####", "...#.", "...#."],
  "5": ["#####", "#....", "####.", "....#", "....#", "#...#", ".###."],
  "6": [".###.", "#....", "#....", "####.", "#...#", "#...#", ".###."],
  "7": ["#####", "....#", "...#.", "..#..", ".#...", ".#...", ".#..."],
  "8": [".###.", "#...#", "#...#", ".###.", "#...#", "#...#", ".###."],
  "9": [".###.", "#...#", "#...#", ".####", "....#", "....#", ".###."],
  " ": [".....", ".....", ".....", ".....", ".....", ".....", "....."],
  ".": [".....", ".....", ".....", ".....", ".....", ".##..", ".##.."],
  ",": [".....", ".....", ".....", ".....", ".##..", ".##..", ".#..."],
  "'": [".##..", ".##..", ".#...", ".....", ".....", ".....", "....."],
  '"': [".#.#.", ".#.#.", ".....", ".....", ".....", ".....", "....."],
  "-": [".....", ".....", ".....", "#####", ".....", ".....", "....."],
  ":": [".....", ".##..", ".##..", ".....", ".##..", ".##..", "....."],
  ";": [".....", ".##..", ".##..", ".....", ".##..", ".##..", ".#..."],
  "!": ["..#..", "..#..", "..#..", "..#..", "..#..", ".....", "..#.."],
  "?": [".###.", "#...#", "....#", "..##.", "..#..", ".....", "..#.."],
  "(": ["...##", "..#..", ".#...", ".#...", ".#...", "..#..", "...##"],
  ")": [".##..", "..#..", "...#.", "...#.", "...#.", "..#..", ".##.."],
  "€": ["..###", ".#...", "####.", ".#...", "####.", ".#...", "..###"],
  "$": ["..#..", ".####", "#.#..", ".###.", "..#.#", "####.", "..#.."],
  "£": ["..##.", ".#.#.", ".#...", "####.", ".#...", "#....", "#####"],
  "%": ["##..#", "##.#.", "....#", "...#.", "..#..", ".#...", "#.###"],
  "+": [".....", "..#..", "..#..", ".###.", "..#..", "..#..", "....."],
  "/": ["....#", "....#", "...#.", "..#..", ".#...", "#....", "#...."],
  "&": [".##..", "#..#.", "#.#..", ".#...", "#.#.#", "#..#.", ".##.#"],
  "·": [".....", ".....", ".....", ".##..", ".##..", ".....", "....."],
  "*": [".....", ".#.#.", "..#..", "#####", "..#..", ".#.#.", "....."],
  "=": [".....", ".....", "#####", ".....", "#####", ".....", "....."],
  "<": ["....#", "...#.", "..#..", ".#...", "..#..", "...#.", "....#"],
  ">": ["#....", ".#...", "..#..", "...#.", "..#..", ".#...", "#...."],
  "@": [".###.", "#...#", "#.###", "#.#.#", "#....", "#...#", ".###."],
  "#": [".#.#.", ".#.#.", "#####", ".#.#.", "#####", ".#.#.", ".#.#."],
};

function glyph(ch: string): string[] {
  return FONT[ch] ?? FONT["?"];
}

// Width of a string at a given integer scale (5px glyph + 1px gap per char).
function textW(s: string, scale: number): number {
  if (s.length === 0) return 0;
  return s.length * 6 * scale - scale;
}

function drawText(s: string, x: number, y: number, scale: number, c: RGB, bold = false): void {
  let cx = x;
  for (const ch of s) {
    const g = glyph(ch);
    for (let row = 0; row < 7; row++) {
      for (let col = 0; col < 5; col++) {
        if (g[row][col] === "#") {
          fillRect(cx + col * scale, y + row * scale, scale, scale, c);
          if (bold && scale >= 2) fillRect(cx + col * scale + 1, y + row * scale, scale, scale, c);
        }
      }
    }
    cx += 6 * scale;
  }
}

function drawTextC(s: string, cx: number, y: number, scale: number, c: RGB, bold = false): void {
  drawText(s, Math.round(cx - textW(s, scale) / 2), y, scale, c, bold);
}

function drawTextR(s: string, rx: number, y: number, scale: number, c: RGB, bold = false): void {
  drawText(s, rx - textW(s, scale), y, scale, c, bold);
}

// Greedy word wrap to a pixel width; returns lines (never splits mid-word
// unless a single word exceeds the width, then it is hard-cut).
function wrap(s: string, maxW: number, scale: number): string[] {
  const words = s.split(" ");
  const lines: string[] = [];
  let cur = "";
  for (const w of words) {
    const trial = cur === "" ? w : cur + " " + w;
    if (textW(trial, scale) <= maxW) {
      cur = trial;
    } else {
      if (cur !== "") lines.push(cur);
      if (textW(w, scale) > maxW) {
        // hard-cut an over-long word
        let rest = w;
        while (textW(rest, scale) > maxW) {
          let cut = rest.length;
          while (cut > 1 && textW(rest.slice(0, cut), scale) > maxW) cut--;
          lines.push(rest.slice(0, cut));
          rest = rest.slice(cut);
        }
        cur = rest;
      } else {
        cur = w;
      }
    }
  }
  if (cur !== "") lines.push(cur);
  return lines;
}

// Draw wrapped text; returns the y just below the last line.
function drawWrapped(
  s: string,
  x: number,
  y: number,
  maxW: number,
  scale: number,
  c: RGB,
  lineH: number,
  bold = false,
  maxLines = 99,
): number {
  const lines = wrap(s, maxW, scale).slice(0, maxLines);
  for (let i = 0; i < lines.length; i++) drawText(lines[i], x, y + i * lineH, scale, c, bold);
  return y + lines.length * lineH;
}

// ---------------------------------------------------------------------------
// Palette
// ---------------------------------------------------------------------------

const PAPER: RGB = [246, 239, 221];
const INK: RGB = [20, 18, 14];
const RED: RGB = [179, 32, 42];
const BLUE: RGB = [29, 78, 137];
const GOLD: RGB = [185, 138, 28];
const GREY: RGB = [107, 103, 92];
const LGREY: RGB = [214, 206, 184];
const WHITE: RGB = [252, 250, 244];
const GREEN: RGB = [38, 120, 62];
const ORANGE: RGB = [224, 110, 30];
const YELLOW: RGB = [240, 190, 40];
const SKY: RGB = [168, 196, 224];
const DUSK: RGB = [232, 176, 120];
const SAND: RGB = [216, 188, 138];
const SEA: RGB = [70, 130, 170];
const DARK: RGB = [36, 40, 52];

// Vertical gradient bands between two colours.
function skyGrad(x: number, y: number, w: number, h: number, top: RGB, bot: RGB): void {
  const steps = 24;
  for (let i = 0; i < steps; i++) {
    const t = i / (steps - 1);
    const c: RGB = [
      Math.round(top[0] + (bot[0] - top[0]) * t),
      Math.round(top[1] + (bot[1] - top[1]) * t),
      Math.round(top[2] + (bot[2] - top[2]) * t),
    ];
    fillRect(x, y + Math.floor((i * h) / steps), w, Math.ceil(h / steps) + 1, c);
  }
}

function star(cx: number, cy: number, r: number, c: RGB): void {
  // small 4-point burst
  fillRect(cx - r, cy - 1, r * 2 + 1, 3, c);
  fillRect(cx - 1, cy - r, 3, r * 2 + 1, c);
  fillRect(cx - Math.floor(r / 2), cy - Math.floor(r / 2), r, r, c);
}

function drone(x: number, y: number, s: number, c: RGB): void {
  // quadcopter silhouette: body + 4 rotor arms
  fillRect(x - s, y - 1, s * 2, 2, c);
  line(x - s, y, x - s * 2, y - s, c, 2);
  line(x + s, y, x + s * 2, y - s, c, 2);
  line(x - s, y, x - s * 2, y + s, c, 2);
  line(x + s, y, x + s * 2, y + s, c, 2);
  fillCircle(x - s * 2, y - s, 2, c);
  fillCircle(x + s * 2, y - s, 2, c);
  fillCircle(x - s * 2, y + s, 2, c);
  fillCircle(x + s * 2, y + s, 2, c);
}

function burst(x: number, y: number, r: number): void {
  fillCircle(x, y, r, ORANGE);
  fillCircle(x, y, Math.floor(r * 0.65), YELLOW);
  fillCircle(x, y, Math.floor(r * 0.35), WHITE);
  for (let a = 0; a < 8; a++) {
    const rad = (a * Math.PI) / 4;
    line(x, y, x + Math.cos(rad) * r * 1.5, y + Math.sin(rad) * r * 1.5, ORANGE, 2);
  }
}

function smoke(x: number, y: number, n: number, c: RGB): void {
  for (let i = 0; i < n; i++) {
    fillCircle(x + i * 7 - (i % 3) * 4, y - i * 9, 6 + i * 2, c);
  }
}

// --- Scene 1: Kuwait air-defence site, drones overhead (HERO) ----------------
function sceneKuwait(x: number, y: number, w: number, h: number): void {
  skyGrad(x, y, w, h, [214, 150, 96], [240, 205, 150]);
  fillRect(x, y + h - 26, w, 26, SAND); // desert
  fillCircle(x + w - 40, y + 26, 13, YELLOW); // low sun
  // radar dish on a mast
  const mx = x + 58;
  vLine(mx, y + h - 78, 52, INK, 4);
  fillRect(mx - 16, y + h - 30, 34, 5, INK);
  for (let a = -50; a <= 40; a += 6) {
    const rad = (a * Math.PI) / 180;
    setPx(Math.round(mx + 26 * Math.cos(rad)), Math.round(y + h - 84 + 26 * Math.sin(rad)), INK);
    setPx(Math.round(mx + 27 * Math.cos(rad)), Math.round(y + h - 84 + 27 * Math.sin(rad)), INK);
  }
  line(mx, y + h - 78, mx + 20, y + h - 92, INK, 3);
  // Skyguard antenna array
  const ax = x + w - 92;
  vLine(ax, y + h - 58, 32, INK, 3);
  rect(ax - 14, y + h - 84, 30, 26, INK, 2);
  for (let i = 0; i < 3; i++) hLine(ax - 14, y + h - 76 + i * 8, 30, INK, 1);
  // tents / vehicles
  tri(x + 120, y + h - 26, x + 140, y + h - 44, x + 160, y + h - 26, [120, 110, 84]);
  fillRect(x + 196, y + h - 36, 30, 10, [96, 96, 88]);
  fillCircle(x + 204, y + h - 26, 4, INK);
  fillCircle(x + 220, y + h - 26, 4, INK);
  // drones + intercept burst
  drone(x + 96, y + 30, 7, INK);
  drone(x + 176, y + 20, 6, INK);
  drone(x + 250, y + 40, 7, INK);
  burst(x + 216, y + 58, 11);
  burst(x + 66, y + 66, 7);
  smoke(x + w - 60, y + h - 30, 4, [150, 140, 128]);
}

// --- Scene 2: EU summit collapses in Brussels (HERO) -------------------------
function sceneEU(x: number, y: number, w: number, h: number): void {
  skyGrad(x, y, w, h, [176, 198, 226], [226, 232, 240]);
  fillRect(x, y + h - 22, w, 22, [168, 164, 150]);
  // council building: pediment + columns
  const bx = x + 36;
  const bw = w - 130;
  tri(bx - 8, y + 34, bx + bw + 8, y + 34, bx + bw / 2, y + 10, [240, 236, 224]);
  fillRect(bx - 8, y + 34, bw + 16, 6, [240, 236, 224]);
  for (let i = 0; i < 6; i++) fillRect(bx + 8 + i * ((bw - 16) / 5), y + 40, 8, h - 70, [232, 228, 214]);
  fillRect(bx - 8, y + h - 30, bw + 16, 8, [240, 236, 224]);
  // crack through the pediment
  line(bx + bw / 2, y + 12, bx + bw / 2 - 8, y + 24, INK, 2);
  line(bx + bw / 2 - 8, y + 24, bx + bw / 2 + 4, y + 34, INK, 2);
  // EU flag panel with ring of stars
  const fx = x + w - 78;
  const fy = y + 16;
  fillRect(fx, fy, 58, 40, BLUE);
  for (let i = 0; i < 12; i++) {
    const rad = (i * Math.PI) / 6;
    star(fx + 29 + Math.round(13 * Math.cos(rad)), fy + 20 + Math.round(13 * Math.sin(rad)), 2, YELLOW);
  }
  vLine(fx, fy, 78, INK, 2);
  // falling document with a red X
  const dx = x + w - 66;
  const dy = y + 92;
  fillRect(dx, dy, 30, 38, WHITE);
  rect(dx, dy, 30, 38, INK, 1);
  line(dx + 6, dy + 8, dx + 24, dy + 30, RED, 3);
  line(dx + 24, dy + 8, dx + 6, dy + 30, RED, 3);
  line(x + w - 80, y + 70, dx + 4, dy, GREY, 1);
}

// --- Scene 3: US tariff revolt — container ship (HERO) -----------------------
function sceneTariff(x: number, y: number, w: number, h: number): void {
  skyGrad(x, y, w, h, [170, 200, 228], [220, 234, 244]);
  fillRect(x, y + h - 34, w, 34, SEA);
  for (let i = 0; i < 9; i++) hLine(x + 14 + i * 36, y + h - 24 + (i % 3) * 7, 20, [120, 175, 205], 2);
  // hull
  const hx = x + 26;
  const hy = y + h - 62;
  fillPoly(
    [
      [hx, hy],
      [hx + w - 70, hy],
      [hx + w - 96, hy + 26],
      [hx + 14, hy + 26],
    ],
    [52, 58, 70],
  );
  hLine(hx, hy, w - 70, RED, 4);
  // stacked containers
  const cols: RGB[] = [
    [196, 84, 60],
    [64, 120, 180],
    [80, 160, 110],
    [220, 160, 60],
    [150, 90, 170],
    [196, 84, 60],
    [64, 120, 180],
    [80, 160, 110],
  ];
  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 5 - (r === 2 ? 1 : 0); c++) {
      const ccx = hx + 12 + c * 44;
      const ccy = hy - 20 - r * 21;
      fillRect(ccx, ccy, 40, 19, cols[(r * 5 + c) % cols.length]);
      rect(ccx, ccy, 40, 19, [40, 44, 52], 1);
    }
  }
  // bridge tower
  fillRect(hx + w - 128, hy - 62, 26, 62, [228, 230, 234]);
  fillRect(hx + w - 124, hy - 56, 18, 8, BLUE);
  // crane
  vLine(x + w - 30, y + 14, h - 48, [90, 94, 104], 4);
  hLine(x + w - 120, y + 14, 92, [90, 94, 104], 4);
  line(x + w - 110, y + 18, x + w - 110, y + 44, [90, 94, 104], 2);
  // tariff percent sign, stamped
  drawText("%", x + 30, y + 10, 6, RED, true);
  drawText("TARIFF", x + 86, y + 22, 2, RED, true);
}

// --- Scene 4: 155 drones over Ukraine ---------------------------------------
function sceneDrones(x: number, y: number, w: number, h: number): void {
  fillRect(x, y, w, h, DARK);
  for (let i = 0; i < 26; i++) setPx(x + ((i * 67) % w), y + ((i * 41) % Math.max(10, h - 30)), WHITE);
  // skyline (heights scaled to the box)
  const base = y + h - 12;
  const hs = [26, 40, 32, 48, 30, 42, 26, 38, 30, 44];
  const f = (h - 22) / 48;
  for (let i = 0; i < hs.length; i++) {
    const bwid = Math.floor(w / hs.length);
    const bh = Math.max(8, Math.round(hs[i] * f));
    fillRect(x + i * bwid, base - bh, bwid - 3, bh, [16, 18, 26]);
    for (let wy = 0; wy < 3; wy++)
      for (let wx = 0; wx < 2; wx++)
        if ((i * 7 + wy * 3 + wx) % 3 !== 0 && base - bh + 6 + wy * 10 < base - 4)
          fillRect(x + i * bwid + 4 + wx * 7, base - bh + 6 + wy * 10, 3, 4, YELLOW);
  }
  fillRect(x, base, w, 12, [12, 14, 20]);
  // searchlight beams
  tri(x + 30, base, x + 84, y + 6, x + 108, y + 6, [120, 132, 158]);
  tri(x + w - 40, base, x + w - 110, y + 10, x + w - 88, y + 10, [120, 132, 158]);
  // drone swarm
  for (let i = 0; i < 7; i++) drone(x + 26 + i * 26, y + 12 + (i % 3) * 10, 5, [10, 10, 14]);
  burst(x + w - 70, y + h - 20, 7);
  burst(x + 120, y + 22, 5);
}

// --- Scene 5: Gaza strikes ----------------------------------------------------
function sceneGaza(x: number, y: number, w: number, h: number): void {
  skyGrad(x, y, w, h, [206, 190, 168], [232, 216, 190]);
  fillCircle(x + 34, y + 16, 10, YELLOW);
  const base = y + h - 10;
  const hs = [34, 48, 28, 52, 38, 30, 44];
  const f = (h - 18) / 52;
  let maxBh = 0;
  for (let i = 0; i < hs.length; i++) {
    const bwid = Math.floor(w / hs.length);
    const bh = Math.max(8, Math.round(hs[i] * f));
    if (bh > maxBh) maxBh = bh;
    fillRect(x + i * bwid, base - bh, bwid - 4, bh, [148, 138, 122]);
    rect(x + i * bwid, base - bh, bwid - 4, bh, [110, 102, 90], 1);
  }
  fillRect(x, base, w, 10, [120, 110, 96]);
  // smoke plumes kept inside the box
  const plume = (sx: number, top: number) => {
    for (let i = 0; i < 3; i++) fillCircle(sx + i * 5, top - i * 5, 4 + i, [118, 114, 108]);
  };
  plume(x + 52, base - Math.round(34 * f) - 2);
  plume(x + w - 62, base - Math.round(44 * f) - 2);
  plume(x + Math.floor(w / 2), base - Math.round(38 * f) - 2);
}

// --- Scene 6: Hormuz tanker ---------------------------------------------------
function sceneHormuz(x: number, y: number, w: number, h: number): void {
  skyGrad(x, y, w, h, [176, 204, 230], [226, 238, 246]);
  fillRect(x, y + h - 30, w, 30, SEA);
  // cliffs of the strait
  fillPoly(
    [
      [x, y + 20],
      [x + 34, y + h - 30],
      [x, y + h - 30],
    ],
    [150, 128, 100],
  );
  fillPoly(
    [
      [x + w, y + 14],
      [x + w, y + h - 30],
      [x + w - 40, y + h - 30],
    ],
    [150, 128, 100],
  );
  // tanker
  const tx = x + 52;
  const ty = y + h - 48;
  fillRect(tx, ty, w - 110, 12, [60, 64, 74]);
  hLine(tx, ty, w - 110, RED, 3);
  fillRect(tx + 12, ty - 10, w - 150, 10, [196, 170, 120]); // deck cargo
  fillRect(tx + w - 150, ty - 24, 20, 24, [228, 230, 234]); // superstructure
  fillRect(tx + w - 144, ty - 20, 8, 6, BLUE);
  fillRect(tx + 26, ty - 22, 6, 12, [90, 94, 104]); // funnel
  smoke(tx + 24, ty - 26, 3, [170, 170, 170]);
  drone(x + w - 66, y + 22, 6, INK);
  burst(x + w - 96, y + 44, 6);
}

// --- Scene 7: Wall Street's best week ----------------------------------------
function sceneWallSt(x: number, y: number, w: number, h: number): void {
  fillRect(x, y, w, h, [24, 34, 30]);
  for (let i = 1; i < 5; i++) hLine(x + 6, y + i * (h / 5), w - 12, [52, 70, 62], 1);
  // bars
  const bars = [16, 22, 14, 26, 20, 32];
  for (let i = 0; i < bars.length; i++) {
    fillRect(x + 12 + i * 30, y + h - 12 - bars[i], 16, bars[i], i % 2 ? [70, 150, 100] : [50, 120, 84]);
  }
  // rising line + arrow
  const pts: Array<[number, number]> = [
    [x + 10, y + h - 30],
    [x + 52, y + h - 44],
    [x + 92, y + h - 38],
    [x + 130, y + h - 58],
    [x + 168, y + 18],
  ];
  for (let i = 0; i + 1 < pts.length; i++) line(pts[i][0], pts[i][1], pts[i + 1][0], pts[i + 1][1], [120, 230, 150], 3);
  tri(x + 168, y + 8, x + 158, y + 24, x + 178, y + 22, [120, 230, 150]);
  drawText("+5.5%", x + w - 66, y + 8, 2, [120, 230, 150], true);
}

// --- Scene 8: Ebola in Congo ---------------------------------------------------
function sceneEbola(x: number, y: number, w: number, h: number): void {
  fillRect(x, y, w, h, [58, 30, 30]);
  const virus = (cx: number, cy: number, r: number) => {
    for (let a = 0; a < 12; a++) {
      const rad = (a * Math.PI) / 6;
      line(cx, cy, cx + Math.cos(rad) * (r + 6), cy + Math.sin(rad) * (r + 6), [200, 90, 80], 2);
      fillCircle(Math.round(cx + Math.cos(rad) * (r + 7)), Math.round(cy + Math.sin(rad) * (r + 7)), 3, [200, 90, 80]);
    }
    fillCircle(cx, cy, r, [168, 62, 54]);
    fillCircle(cx - 4, cy - 3, 4, [220, 120, 110]);
    fillCircle(cx + 6, cy + 5, 3, [220, 120, 110]);
  };
  virus(x + 52, y + Math.floor(h / 2), 20);
  virus(x + 118, y + 30, 13);
  virus(x + 128, y + h - 30, 15);
  // medical cross badge
  fillCircle(x + w - 34, y + 28, 15, WHITE);
  fillRect(x + w - 38, y + 19, 8, 18, RED);
  fillRect(x + w - 43, y + 24, 18, 8, RED);
}

// --- Scene 9: Cairo tanker fire -------------------------------------------------
function sceneCairo(x: number, y: number, w: number, h: number): void {
  skyGrad(x, y, w, h, [120, 116, 120], [196, 170, 150]);
  const groundY = y + h - 14; // wheel line
  fillRect(x, groundY + 4, w, h - (groundY + 4 - y), [70, 68, 66]); // ring road
  hLine(x, groundY + 9, w, YELLOW, 2);
  // tanker truck (sized to the box)
  const tankH = Math.max(10, Math.round(h * 0.24));
  const ty = groundY - 5 - tankH; // tank top
  const tx = x + 34;
  fillRect(tx, ty, 74, tankH, [206, 200, 190]); // tank body
  fillRect(tx + 74, ty + Math.round(tankH * 0.3), 22, tankH - Math.round(tankH * 0.3), [178, 60, 50]); // cab
  fillRect(tx + 80, ty + Math.round(tankH * 0.4), 10, 5, SKY);
  fillCircle(tx + 14, groundY, 5, INK);
  fillCircle(tx + 56, groundY, 5, INK);
  fillCircle(tx + 86, groundY, 5, INK);
  // flames over the tank, tips kept inside the box
  const fh = Math.max(8, Math.min(20, ty - y - 2));
  for (let i = 0; i < 6; i++) {
    const fx = tx + 8 + i * 12;
    tri(fx, ty, fx + 6, ty - fh, fx + 12, ty, ORANGE);
    tri(fx + 3, ty, fx + 6, ty - Math.round(fh * 0.6), fx + 9, ty, YELLOW);
  }
  for (let i = 0; i < 3; i++) fillCircle(tx + 56 + i * 6, ty - fh - 2 - i * 3, 4 + i, [80, 78, 76]);
  // burnt car silhouette
  fillRect(x + w - 62, groundY - 6, 40, 8, [40, 38, 36]);
  fillRect(x + w - 52, groundY - 13, 20, 7, [40, 38, 36]);
}

// --- Scene 10: Karachi collapse rescue ------------------------------------------
function sceneKarachi(x: number, y: number, w: number, h: number): void {
  skyGrad(x, y, w, h, [172, 200, 228], [228, 236, 242]);
  const base = y + h - 12;
  fillRect(x, base, w, 12, [150, 140, 124]);
  // standing floors on the left (scaled to the box)
  const floorH = Math.max(5, Math.floor((h - 20) / 4));
  for (let i = 0; i < 4; i++) fillRect(x + 14, base - (i + 1) * floorH, 44, floorH - 2, [196, 188, 170]);
  // collapsed slabs
  fillPoly(
    [
      [x + 62, base],
      [x + 96, base - Math.round(h * 0.62)],
      [x + 118, base],
    ],
    [178, 168, 152],
  );
  fillPoly(
    [
      [x + 104, base],
      [x + 138, base - Math.round(h * 0.44)],
      [x + 168, base],
    ],
    [164, 154, 138],
  );
  for (let i = 0; i < 8; i++) fillRect(x + 66 + i * 13, base - 4 - (i % 3) * 3, 9, 4, [140, 130, 114]);
  // crane
  vLine(x + w - 26, y + 6, h - 18, [90, 94, 104], 4);
  line(x + w - 26, y + 6, x + 96, y + 14, [90, 94, 104], 3);
  line(x + 128, y + 12, x + 128, y + h - 20, [90, 94, 104], 2);
  fillRect(x + 120, y + h - 20, 16, 7, GOLD);
  // rescue flag
  vLine(x + 30, y + 6, 20, INK, 2);
  fillRect(x + 32, y + 6, 20, 13, WHITE);
  fillRect(x + 39, y + 8, 5, 9, RED);
  fillRect(x + 36, y + 11, 11, 4, RED);
}

// --- Scene 11: flooded Java gold mine --------------------------------------------
function sceneMine(x: number, y: number, w: number, h: number): void {
  fillRect(x, y, w, h, [104, 84, 62]); // earth cross-section
  skyGrad(x, y, w, 20, [150, 178, 210], [176, 200, 224]);
  fillRect(x, y + 18, w, 4, [84, 120, 66]); // surface grass
  // rain
  for (let i = 0; i < 14; i++) line(x + 8 + i * 13, y + 2, x + 5 + i * 13, y + 12, [90, 130, 180], 1);
  // shaft
  const sx = x + Math.floor(w / 2) - 17;
  const shaftTop = y + Math.round(h * 0.34);
  const shaftBot = y + h - Math.round(h * 0.16);
  fillRect(sx, shaftTop, 34, shaftBot - shaftTop, [60, 48, 36]);
  rect(sx, shaftTop, 34, shaftBot - shaftTop, [40, 32, 24], 2);
  // flood water in the shaft (level relative to the box)
  const waterY = shaftTop + Math.round((shaftBot - shaftTop) * 0.38);
  fillRect(sx + 2, waterY, 30, shaftBot - waterY, [52, 104, 158]);
  for (let i = 0; i < 3; i++) hLine(sx + 5, waterY + 4 + i * 7, 24, [110, 170, 220], 2);
  // headframe
  line(sx - 6, shaftTop + 8, sx + 17, shaftTop - 12, INK, 3);
  line(sx + 40, shaftTop + 8, sx + 17, shaftTop - 12, INK, 3);
  line(sx + 17, shaftTop - 8, sx + 17, waterY - 4, INK, 2);
  // second shaft
  fillRect(x + 20, shaftTop, 16, shaftBot - shaftTop, [60, 48, 36]);
  fillRect(x + 22, waterY + 6, 12, shaftBot - waterY - 6, [52, 104, 158]);
  drawText("100m", x + w - 44, y + h - 22, 1, WHITE, true);
}

// --- Scene 12: New Zealand deadlock ----------------------------------------------
function sceneNZ(x: number, y: number, w: number, h: number): void {
  skyGrad(x, y, w, h, [168, 198, 226], [226, 234, 240]);
  const base = y + h - 10;
  fillRect(x, base, w, 10, [140, 156, 120]);
  // the Beehive: stacked shrinking tiers (scaled to the box)
  const tierH = Math.max(4, Math.floor((h - 16) / 6));
  for (let i = 0; i < 6; i++) {
    const tw = 74 - i * 10;
    fillRect(x + 24 + i * 5, base - (i + 1) * tierH, tw, tierH - 1, [214, 208, 196]);
  }
  // balanced scales
  const cx = x + w - 62;
  const cy = y + 6;
  const pole = Math.max(16, h - 30);
  vLine(cx, cy, pole, INK, 3);
  hLine(cx - 34, cy, 68, INK, 3);
  fillCircle(cx, cy + pole, 3, INK);
  const pan = (side: number) => {
    const pxc = cx + side * 34;
    line(pxc, cy, pxc - 8, cy + 12, INK, 1);
    line(pxc, cy, pxc + 8, cy + 12, INK, 1);
    fillRect(pxc - 13, cy + 12, 26, 4, GOLD);
  };
  pan(-1);
  pan(1);
  drawText("65-58", cx - 15, cy + pole + 3, 1, INK, true);
}

// --- Scene 13: Europa League football ----------------------------------------------
function sceneFootball(x: number, y: number, w: number, h: number): void {
  fillRect(x, y, w, h, [46, 128, 62]);
  for (let i = 0; i < 4; i++) fillRect(x + i * Math.floor(w / 4), y, Math.floor(w / 8), h, [56, 140, 70]);
  // pitch lines
  rect(x + 8, y + 8, w - 16, h - 16, WHITE, 2);
  vLine(x + Math.floor(w / 2), y + 8, h - 16, WHITE, 2);
  ringCircle(x + Math.floor(w / 2), y + Math.floor(h / 2), 13, WHITE, 2);
  // goal at right
  rect(x + w - 34, y + Math.floor(h / 2) - 16, 24, 32, WHITE, 2);
  // ball
  fillCircle(x + 58, y + Math.floor(h / 2) + 8, 12, WHITE);
  fillCircle(x + 58, y + Math.floor(h / 2) + 8, 4, INK);
  fillCircle(x + 50, y + Math.floor(h / 2) + 1, 3, INK);
  fillCircle(x + 66, y + Math.floor(h / 2) + 2, 3, INK);
  fillCircle(x + 57, y + Math.floor(h / 2) + 16, 3, INK);
  drawText("2-1", x + 12, y + 10, 2, WHITE, true);
}

// ---------------------------------------------------------------------------
// Dotted world map. 64x30 grid, '#' = land. Hotspots drawn as red dots.
// ---------------------------------------------------------------------------

const MAP_ROWS: string[] = [
  "........#..#....#......##...........#...#..##...#..#..##..#.....",
  "....##..######...#....#####....#######################..#####...",
  "....################..#####...###############################...",
  "...#################..####....##############################....",
  "....################...##.....#######################.#####.....",
  ".....##############...........########..################........",
  "......############............############################......",
  "......###########.............#########.##################......",
  ".......##########.............###########################.......",
  ".......#########...............########.################........",
  "........########...............#######################..........",
  "........#######......###############################............",
  ".........#####.......##############################.............",
  ".........####........################.############..............",
  "..........###.........##############...##########...............",
  "..........##....#......############.....########................",
  "................##......##########......#######..#..............",
  "................###......########.......#####....##..#..........",
  "................####......######........####......###...........",
  "................####.......####.........###........#............",
  ".................###.......###..........##......######..........",
  ".................###.......##...........#......########.........",
  "..................##.......##..................##########........",
  "..................##.......#...................########.........",
  "..................##.......#....................######..........",
  "...................#.......#.....................####...........",
  "...................#..............................##............",
  "...................#..............................#.............",
  "...................#............................................",
  "....................#...........................................",
];

// [col, row] hotspots for today's stories
const HOTSPOTS: Array<[number, number]> = [
  [16, 8], // United States
  [10, 12], // Mexico
  [19, 21], // Brazil
  [29, 8], // Spain / Canaries
  [31, 5], // Brussels / London
  [36, 5], // Ukraine
  [38, 10], // Kuwait / Gaza / Cairo cluster
  [40, 10], // Hormuz
  [43, 11], // Karachi
  [34, 17], // DR Congo
  [50, 17], // Indonesia
  [55, 22], // Solomon Islands
  [61, 27], // New Zealand
];

function drawMap(x: number, y: number, w: number, h: number): void {
  fillRect(x, y, w, h, [226, 233, 240]);
  rect(x, y, w, h, GREY, 1);
  const cols = 64;
  const rows = MAP_ROWS.length;
  const dx = w / cols;
  const dy = h / rows;
  for (let r = 0; r < rows; r++) {
    const rowStr = MAP_ROWS[r];
    for (let c = 0; c < rowStr.length; c++) {
      if (rowStr[c] === "#") {
        fillCircle(Math.round(x + (c + 0.5) * dx), Math.round(y + (r + 0.5) * dy), 2, [120, 140, 160]);
      }
    }
  }
  for (const [c, r] of HOTSPOTS) {
    const hx = Math.round(x + (c + 0.5) * dx);
    const hy = Math.round(y + (r + 0.5) * dy);
    fillCircle(hx, hy, 5, RED);
    fillCircle(hx, hy, 2, WHITE);
  }
}

// ---------------------------------------------------------------------------
// Text sanitising: the bitmap font covers ASCII + a few symbols; fold the
// rest (dashes, curly quotes, accents) onto covered characters.
// ---------------------------------------------------------------------------

function S(s: string): string {
  return s
    .replace(/[—–]/g, "-")
    .replace(/[‘’]/g, "'")
    .replace(/[“”]/g, '"')
    .replace(/á/g, "a")
    .replace(/é/g, "e")
    .replace(/í/g, "i")
    .replace(/ó/g, "o")
    .replace(/ú/g, "u")
    .replace(/ñ/g, "n")
    .replace(/ü/g, "u")
    .replace(/ç/g, "c")
    .replace(/ô/g, "o")
    .replace(/â/g, "a")
    .replace(/ê/g, "e")
    .replace(/î/g, "i")
    .replace(/û/g, "u")
    .replace(/à/g, "a")
    .replace(/è/g, "e")
    .replace(/ë/g, "e")
    .replace(/ï/g, "i")
    .replace(/ö/g, "o")
    .replace(/ä/g, "a")
    .replace(/ß/g, "ss");
}

// ---------------------------------------------------------------------------
// Story data — only the 40 verified items from the day's brief.
// ---------------------------------------------------------------------------

interface Hero {
  kicker: string;
  scene: (x: number, y: number, w: number, h: number) => void;
  headline: string;
  body: string;
}

const HEROES: Hero[] = [
  {
    kicker: "MIDDLE EAST · KUWAIT",
    scene: sceneKuwait,
    headline: "TWO ITALIANS KILLED IN KUWAIT DRONE ATTACK - IRAN DENIES IT",
    body: "Drones hit a Kuwaiti air-defence site where two Rheinmetall Italia technicians, Antonio Saccoccio, 65, and Emanuele Lo Russo, 36, were tending Skyguard antennae. Kuwait and Italy blame Iran; Tehran calls it a false flag and offers a joint inquiry. The first European civilians killed in the war.",
  },
  {
    kicker: "EUROPE · BRUSSELS",
    scene: sceneEU,
    headline: "EU SUMMIT COLLAPSES: NO BUDGET DEAL, UKRAINE LOAN IN LIMBO",
    body: "Leaders ended the special Brussels summit early with no agreement on the 2028-34 budget. Twenty-four of 27 states back a €45bn loan for Ukraine, but it is still not approved, and Germany insists all 27 share the cost. Everything is pushed to 17-18 December.",
  },
  {
    kicker: "TRADE WAR · WASHINGTON",
    scene: sceneTariff,
    headline: "US TARIFF REVOLT: 14 PARTNERS REJECT WASHINGTON'S CASE",
    body: "China, Japan, the EU and others rejected Washington's Section 301 findings behind new tariffs on 14 economies - roughly half of world output. The duties would restore levies struck down by the Supreme Court in February. Beijing reserves the right to retaliate.",
  },
];

interface GridItem {
  scene: (x: number, y: number, w: number, h: number) => void;
  headline: string;
  body: string;
}

const GRID: GridItem[] = [
  {
    scene: sceneDrones,
    headline: "RUSSIA FIRES 155 DRONES AT UKRAINE",
    body: "110 downed; strikes at 27 sites; Baltic NATO jets scrambled.",
  },
  {
    scene: sceneGaza,
    headline: "ISRAELI STRIKES KILL 10 IN GAZA",
    body: "Hamas official Khaled Abu Nada among the dead in Deir al-Balah.",
  },
  {
    scene: sceneHormuz,
    headline: "HORMUZ TANKER ATTACKS NEAR RECORD",
    body: "24 attacks in November; oil flows at 55% of pre-war level.",
  },
  {
    scene: sceneWallSt,
    headline: "WALL STREET'S BEST WEEK IN A YEAR",
    body: "Dow +5.5% this week; S&P +5.6%, Nasdaq +6.7% after the AI rout.",
  },
  {
    scene: sceneEbola,
    headline: "EBOLA PASSES 12,000 CASES IN CONGO",
    body: "5,904 dead; fastest-growing outbreak on record, no vaccine.",
  },
  {
    scene: sceneCairo,
    headline: "CAIRO TANKER FIRE: FINAL TOLL 31",
    body: "Tanker ignited on Ring Road at rush hour; 27 vehicles burnt.",
  },
  {
    scene: sceneKarachi,
    headline: "KARACHI SURVIVOR OUT AFTER 54 HOURS",
    body: "Muhammad Adil, 28, alive after 54h in rubble; toll reaches 8.",
  },
  {
    scene: sceneMine,
    headline: "13 DEAD, 13 TRAPPED IN FLOODED MINE",
    body: "Floodwater drowned two 100m shafts at illegal Java gold mine.",
  },
  {
    scene: sceneNZ,
    headline: "NEW ZEALAND ELECTION ENDS IN DEADLOCK",
    body: "Luxon coalition one seat short; newcomer holds the balance.",
  },
  {
    scene: sceneFootball,
    headline: "BOURNEMOUTH STAY PERFECT IN EUROPE",
    body: "Ten-man Cherries win 2-1 at Celta; Milan and Juve come back.",
  },
];

// Short briefs: bold headline, then a one-clause summary.
const BRIEFS: Array<[string, string]> = [
  ["HOUTHIS HIT JAZAN REFINERY", "Projectile kills a Nepali worker at Aramco plant; coalition strikes 50 targets."],
  ["US DISABLES BLOCKADE-RUNNER", "Pacific Archer's stern hit in the Gulf of Oman; 158 ships redirected since July."],
  ["MECCA DEFENCE PACT SEALED", "Turkey ratifies the pact with Pakistan and Saudi Arabia in Islamabad talks."],
  ["LEBANON SEEKS UNIFIL EXTENSION", "France drafting a UN resolution to keep some peacekeeper roles in the south."],
  ["ZELENSKYY ON THE 'FRIEND'", "Calling Putin a friend is like calling Hitler one, he tells the BBC."],
  ["TRUMP: I URGED PUTIN TO STOP", "President says he pressed Putin to end aggression across Europe."],
  ["DE COS TO LEAD THE ECB", "Spaniard Pablo Hernandez de Cos chosen to succeed Lagarde in February."],
  ["CLAIM: PYONGYANG HALTS ARMS", "Ukraine's spies say North Korea paused arms deliveries to Russia; unverified."],
  ["RUSSIAN FLOTILLA TURNS BACK", "Libya convoy reverses after Ukraine sinks the corvette Mercury."],
  ["BRITAIN CONTACTS 100,000 VETERANS", "First recall-readiness check since the Cold War; regular army near 73,000."],
  ["EIGHT MIGRANTS DEAD OFF CANARIES", "Boat carrying about 100 people rescued near the islands."],
  ["SPAIN VOTES ON SUNDAY", "Housing and immigration dominate the close of the campaign."],
  ["DEPARDIEU TO STAND TRIAL", "Paris court orders trial over rape allegations; the actor denies them."],
  ["TRUMP CALLS GDP FIGURES 'FAKE'", "Demands a probe into his own Commerce Department's pre-election data."],
  ["THANKSGIVING STORM SOAKS US EAST", "Heavy rain and flooding snarl holiday travel; outages being restored."],
  ["BLACK FRIDAY: GIFTS AND BASICS", "Cost worries steer carts as AI shopping tools guide spending."],
  ["JUDGE BLOCKS FCC REVIEW OF ABC", "Court agrees an early licence review chills the network's free speech."],
  ["US EQUITY FUNDS LOSE $30.6BN", "Biggest outflow in 11 weeks as technology stocks sell off."],
  ["OIL SET FOR FIRST WEEKLY GAIN", "Brent up about 3.5% this week after the tanker attacks."],
  ["FASHION ORDERS SHIFT TO INDIA", "$254m of orders diverted from unrest-hit Bangladesh factories."],
  ["CANADA COURT UPHOLDS QUEBEC LAW", "Bill 21 ban on religious symbols for officials largely stands."],
  ["MEXICO PROTESTS DEA TIP LINE", "Formal complaint over a line seeking tips on Sinaloa traffickers."],
  ["LULA TO TAP VP ALCKMIN", "Vice president set to become Brazil's public security minister."],
  ["SOLOMONS-AUSTRALIA TREATY SIGNED", "Canberra becomes Honiara's defence partner of choice."],
  ["UN: HUNGER TO WORSEN, 16 HOTSPOTS", "Famine risk in parts of Sudan and South Sudan, FAO and WFP warn."],
  ["MASHABA IS JOHANNESBURG MAYOR", "Elected in an ANC-backed power-sharing deal in the city council."],
  ["MARITIME TRADE: ZERO GROWTH", "UNCTAD blames Hormuz, Red Sea and canal disruption for the stall."],
  ["RUGBY FINAL SET", "France face South Africa in the Nations Championship final Sunday."],
];

const STATS: Array<[string, string]> = [
  ["155", "RUSSIAN DRONES FIRED AT UKRAINE · 110 DOWNED"],
  ["12,021", "EBOLA CASES IN DR CONGO · 5,904 DEAD"],
  ["50,774.94", "DOW CLOSE · BEST WEEK SINCE 2022, +5.5%"],
  ["$97.30", "BRENT CRUDE · FIRST WEEKLY GAIN IN NOVEMBER"],
  ["€45BN", "EU LOAN FOR UKRAINE · BACKED BY 24 OF 27"],
  ["31", "DEAD IN CAIRO TANKER FIRE · FINAL TOLL"],
];

// A brief drawn as one wrapped paragraph: headline words bold, rest plain.
// Returns the y below the paragraph.
const BRIEF_LH = 8;
function drawBrief(x: number, y: number, w: number, head: string, body: string): number {
  interface Tok {
    t: string;
    b: boolean;
  }
  const toks: Tok[] = [];
  for (const t of S(head).split(" ")) toks.push({ t, b: true });
  toks.push({ t: "-", b: false });
  for (const t of S(body).split(" ")) toks.push({ t, b: false });
  const lines: Tok[][] = [];
  let cur: Tok[] = [];
  let curW = 0;
  for (const tok of toks) {
    const tw = textW(tok.t, 1);
    const add = cur.length === 0 ? tw : tw + 6;
    if (curW + add <= w || cur.length === 0) {
      cur.push(tok);
      curW += add;
    } else {
      lines.push(cur);
      cur = [tok];
      curW = tw;
    }
  }
  if (cur.length > 0) lines.push(cur);
  for (let i = 0; i < lines.length; i++) {
    let cx = x;
    for (const tok of lines[i]) {
      drawText(tok.t, cx, y + i * BRIEF_LH, 1, INK, tok.b);
      cx += textW(tok.t, 1) + 6;
    }
  }
  return y + lines.length * BRIEF_LH;
}

function briefHeight(w: number, head: string, body: string): number {
  const words = (S(head) + " - " + S(body)).split(" ");
  let lines = 1;
  let curW = 0;
  for (const t of words) {
    const tw = textW(t, 1);
    const add = curW === 0 ? tw : tw + 6;
    if (curW + add <= w || curW === 0) curW += add;
    else {
      lines++;
      curW = tw;
    }
  }
  return lines * BRIEF_LH;
}

// ---------------------------------------------------------------------------
// Page layout
// ---------------------------------------------------------------------------

const MX = 14;
const CW = W - MX * 2; // 996

function rule(y: number, th = 1): void {
  hLine(MX, y, CW, INK, th);
}

function drawMasthead(): void {
  rule(10, 2);
  drawTextC("THE FRIDAY LEDGER", W / 2, 18, 7, INK, true);
  drawText("FRIDAY 27 NOVEMBER 2026", MX, 74, 2, INK, true);
  drawTextC("THE WORLD IN ONE PAGE", W / 2, 78, 1, GREY);
  drawTextR("VOL. I · No. 27", W - MX, 74, 2, INK, true);
  rule(92, 3);
  rule(97, 1);
}

function drawStatBand(): void {
  const y = 104;
  const cellW = CW / 6;
  for (let i = 0; i < STATS.length; i++) {
    const cx = MX + i * cellW;
    if (i > 0) vLine(cx, y, 42, LGREY, 1);
    drawTextC(STATS[i][0], cx + cellW / 2, y, 3, RED, true);
    const lines = wrap(S(STATS[i][1]), cellW - 10, 1).slice(0, 2);
    for (let li = 0; li < lines.length; li++) {
      drawTextC(lines[li], cx + cellW / 2, y + 25 + li * 9, 1, INK);
    }
  }
  rule(150, 1);
}

function drawHeroes(): void {
  const y0 = 158;
  const colW = 328;
  const xs = [MX, MX + 334, MX + 668];
  for (let i = 0; i < 3; i++) {
    const hero = HEROES[i];
    const x = xs[i];
    if (i > 0) vLine(x - 4, y0, 268, LGREY, 1);
    drawText(hero.kicker, x, y0, 1, RED, true);
    hero.scene(x, y0 + 12, colW, 132);
    rect(x, y0 + 12, colW, 132, INK, 1);
    const headEnd = drawWrapped(S(hero.headline), x, y0 + 152, colW, 2, INK, 17, true, 3);
    drawWrapped(S(hero.body), x, headEnd + 6, colW, 1, INK, 10, false, 7);
  }
}

function drawMapStrip(): void {
  drawText("THE DAY ON THE MAP", MX, 436, 1, RED, true);
  drawTextR("RED DOTS MARK TODAY'S STORIES", W - MX, 436, 1, GREY);
  rule(446, 1);
  drawMap(MX, 452, 636, 84);
  // DATE CHECK box
  const bx = 662;
  const bw = CW - 648;
  rect(bx, 452, bw, 60, INK, 1);
  drawText("DATE CHECK", bx + 8, 458, 1, RED, true);
  drawWrapped(
    S("This page sums up Friday 27 November 2026 only. DISPUTED CLAIM: Houthis say they hit Saudi Arabia's Ras Tanura refinery; the coalition says four drones were intercepted, debris only - unconfirmed."),
    bx + 8,
    470,
    bw - 16,
    1,
    INK,
    9,
    false,
    5,
  );
  // region chips
  const chips = ["MIDDLE EAST", "EUROPE", "UKRAINE", "AMERICAS", "ASIA-PACIFIC", "AFRICA", "TRADE", "SPORT"];
  let cx = bx;
  let cy = 520;
  for (const chip of chips) {
    const cwChip = textW(chip, 1) + 12;
    if (cx + cwChip > W - MX) {
      cx = bx;
      cy += 18;
    }
    rect(cx, cy, cwChip, 13, GREY, 1);
    drawTextC(chip, cx + cwChip / 2, cy + 3, 1, INK);
    cx += cwChip + 6;
  }
}

function drawGrid(): void {
  rule(556, 1);
  const colW = 196;
  const rowH = 100;
  for (let i = 0; i < GRID.length; i++) {
    const col = i % 5;
    const row = Math.floor(i / 5);
    const x = MX + col * 200;
    const y = 564 + row * (rowH + 4);
    const item = GRID[i];
    item.scene(x, y, colW, 50);
    rect(x, y, colW, 50, INK, 1);
    const headEnd = drawWrapped(S(item.headline), x, y + 54, colW, 1, INK, 9, true, 2);
    drawWrapped(S(item.body), x, headEnd + 2, colW, 1, INK, 9, false, 2);
  }
}

function drawBriefs(): void {
  rule(772, 2);
  const colW = 239;
  const xs = [MX, MX + 249, MX + 498, MX + 747];
  const bottom = 986;
  // Greedy balance: assign each brief to the currently shortest column.
  const heights = [0, 0, 0, 0];
  const cols: number[][] = [[], [], [], []];
  for (let i = 0; i < BRIEFS.length; i++) {
    let best = 0;
    for (let c = 1; c < 4; c++) if (heights[c] < heights[best]) best = c;
    cols[best].push(i);
    heights[best] += briefHeight(colW, BRIEFS[i][0], BRIEFS[i][1]) + 4;
  }
  for (let c = 0; c < 4; c++) {
    if (c > 0) vLine(xs[c] - 5, 778, bottom - 778, LGREY, 1);
    let y = 778;
    for (const i of cols[c]) {
      if (y > bottom - 16) break;
      y = drawBrief(xs[c], y, colW, BRIEFS[i][0], BRIEFS[i][1]) + 4;
    }
  }
}

function drawFooter(): void {
  rule(990, 1);
  drawTextC("SOURCES: AP · REUTERS · BBC · GUARDIAN · AL JAZEERA · CNN · FT · WSJ · UNCTAD - AS REPORTED ON THE DAY · CLAIMS ARE LABELLED AS CLAIMS", W / 2, 996, 1, GREY);
  drawTextC("THE FRIDAY LEDGER · FRIDAY 27 NOVEMBER 2026 · DRAWN AND SET IN CODE", W / 2, 1007, 1, GREY);
}

function main(): void {
  fillRect(0, 0, W, H, PAPER);
  drawMasthead();
  drawStatBand();
  drawHeroes();
  drawMapStrip();
  drawGrid();
  drawBriefs();
  drawFooter();

  const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";
  mkdirSync(outDir, { recursive: true });
  // Clear only the contents of the output dir; never remove the dir itself
  // (on the grading runner it is a mounted volume).
  for (const name of readdirSync(outDir)) {
    rmSync(join(outDir, name), { recursive: true, force: true });
  }
  const png = encodePNG();
  writeFileSync(join(outDir, "entry.png"), png);
  console.log(`entry.png written: ${png.length} bytes`);
}

main();
