#!/usr/bin/env node
/**
 * Standalone GitHub Actions TikZ -> SVG Compiler for Tam Tri Sang
 *
 * Uses the EXACT normalizeLatexCode + MD5("tikzpicture:" + normalized) hash
 * from TamTriSang's utils/hashUtils.ts so hashes match ShowExam/ExamPlayer/Beamer 100%.
 *
 * Compiles missing TikZ blocks via:
 *   pdflatex -interaction=nonstopmode -halt-on-error main.tex
 *   dvisvgm --pdf --no-fonts --exact-bbox -o out.svg main.pdf
 * Then uploads to Cloudflare R2 (`dethi_image_hashes/<hash>.svg`) and upserts
 * into Supabase `dethi_image_hashes` (both Primary Kho 1 and optional Secondary Kho 2).
 */

import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { S3Client, PutObjectCommand, HeadObjectCommand } from '@aws-sdk/client-s3';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const SUPABASE_URL = (process.env.SUPABASE_URL || '').trim().replace(/\/+$/, '');
const SUPABASE_KEY = (process.env.SUPABASE_KEY || '').trim();
const SUPABASE_URL_2 = (process.env.SUPABASE_URL_2 || '').trim().replace(/\/+$/, '');
const SUPABASE_KEY_2 = (process.env.SUPABASE_KEY_2 || '').trim();

const R2_ACCOUNT_ID = (process.env.R2_ACCOUNT_ID || '').trim();
const R2_ACCESS_KEY_ID = (process.env.R2_ACCESS_KEY_ID || '').trim();
const R2_SECRET_ACCESS_KEY = (process.env.R2_SECRET_ACCESS_KEY || '').trim();
const R2_BUCKET_NAME = (process.env.R2_BUCKET_NAME || 'tamtrisang-db').trim();
const R2_PUBLIC_URL = (process.env.R2_PUBLIC_URL || '').trim().replace(/\/+$/, '');

const TARGET_EXAM_ID = (process.env.EXAM_ID || '').trim();
const TARGET_ID_DE = (process.env.ID_DE || '').trim().toUpperCase();
const RECENT_DAYS = Math.max(1, Number(process.env.RECENT_DAYS || 7));
const FORCE_RECOMPILE = String(process.env.FORCE || '').toLowerCase() === 'true';

if (!SUPABASE_URL || !SUPABASE_KEY) {
  console.error('❌ Missing SUPABASE_URL or SUPABASE_KEY secret.');
  process.exit(1);
}
if (!R2_ACCOUNT_ID || !R2_ACCESS_KEY_ID || !R2_SECRET_ACCESS_KEY || !R2_PUBLIC_URL) {
  console.error('❌ Missing R2_* secrets.');
  process.exit(1);
}

const r2 = new S3Client({
  region: 'auto',
  endpoint: `https://${R2_ACCOUNT_ID}.r2.cloudflarestorage.com`,
  credentials: {
    accessKeyId: R2_ACCESS_KEY_ID,
    secretAccessKey: R2_SECRET_ACCESS_KEY
  }
});

const PREAMBLE_TEMPLATE = fs.readFileSync(path.join(__dirname, 'tikz-preamble.tex'), 'utf8');

/**
 * EXACT normalizeLatexCode from TamTriSang AGENTS.md Section 6 / utils/hashUtils.ts
 * DO NOT MODIFY THIS LOGIC!
 */
function normalizeLatexCode(code) {
  if (!code) return '';
  return String(code)
    .split(/\r?\n/)
    .map((line) => {
      let cleanLine = '';
      let isEscaped = false;
      for (let i = 0; i < line.length; i++) {
        const ch = line[i];
        if (ch === '\\') {
          isEscaped = !isEscaped;
          cleanLine += ch;
        } else if (ch === '%' && !isEscaped) {
          break;
        } else {
          isEscaped = false;
          cleanLine += ch;
        }
      }
      return cleanLine.trim();
    })
    .filter((line) => line.length > 0)
    .join('\n')
    .replace(/[ \t]+/g, ' ');
}

/**
 * EXACT md5() implementation from TamTriSang utils/hashUtils.ts.
 * Must NOT be replaced with Node crypto.createHash('md5') because utils/hashUtils.ts
 * has a historical quirk (x[k + 16]) that all 5,000+ R2 SVG hashes rely on.
 */
function legacyHashUtilsMd5(str) {
  function rotateLeft(lValue, iShiftBits) { return (lValue << iShiftBits) | (lValue >>> (32 - iShiftBits)); }
  function addUnsigned(lX, lY) {
    const lX4 = lX & 0x40000000, lY4 = lY & 0x40000000;
    const lX8 = lX & 0x80000000, lY8 = lY & 0x80000000;
    const lResult = (lX & 0x3fffffff) + (lY & 0x3fffffff);
    if (lX4 & lY4) return lResult ^ 0x80000000 ^ lX8 ^ lY8;
    if (lX4 | lY4) {
      if (lResult & 0x40000000) return lResult ^ 0xc0000000 ^ lX8 ^ lY8;
      return lResult ^ 0x40000000 ^ lX8 ^ lY8;
    }
    return lResult ^ lX8 ^ lY8;
  }
  function F(x, y, z) { return (x & y) | ((~x) & z); }
  function G(x, y, z) { return (x & z) | (y & (~z)); }
  function H(x, y, z) { return (x ^ y ^ z); }
  function I(x, y, z) { return (y ^ (x | (~z))); }
  function FF(a, b, c, d, x, s, ac) { a = addUnsigned(a, addUnsigned(addUnsigned(F(b, c, d), x), ac)); return addUnsigned(rotateLeft(a, s), b); }
  function GG(a, b, c, d, x, s, ac) { a = addUnsigned(a, addUnsigned(addUnsigned(G(b, c, d), x), ac)); return addUnsigned(rotateLeft(a, s), b); }
  function HH(a, b, c, d, x, s, ac) { a = addUnsigned(a, addUnsigned(addUnsigned(H(b, c, d), x), ac)); return addUnsigned(rotateLeft(a, s), b); }
  function II(a, b, c, d, x, s, ac) { a = addUnsigned(a, addUnsigned(addUnsigned(I(b, c, d), x), ac)); return addUnsigned(rotateLeft(a, s), b); }
  function convertToWordArray(string) {
    const lMessageLength = string.length;
    const lNumberOfWordsTemp1 = lMessageLength + 8;
    const lNumberOfWordsTemp2 = (lNumberOfWordsTemp1 - (lNumberOfWordsTemp1 % 64)) / 64;
    const lNumberOfWords = (lNumberOfWordsTemp2 + 1) * 16;
    const lWordArray = Array(lNumberOfWords - 1);
    let lBytePosition = 0, lByteCount = 0, lWordCount = 0;
    while (lByteCount < lMessageLength) {
      lWordCount = (lByteCount - (lByteCount % 4)) / 4;
      lBytePosition = (lByteCount % 4) * 8;
      lWordArray[lWordCount] = (lWordArray[lWordCount] | (string.charCodeAt(lByteCount) << lBytePosition));
      lByteCount++;
    }
    lWordCount = (lByteCount - (lByteCount % 4)) / 4;
    lBytePosition = (lByteCount % 4) * 8;
    lWordArray[lWordCount] = lWordArray[lWordCount] | (0x80 << lBytePosition);
    lWordArray[lNumberOfWords - 2] = lMessageLength << 3;
    lWordArray[lNumberOfWords - 1] = lMessageLength >>> 29;
    return lWordArray;
  }
  function wordToHex(lValue) {
    let out = '';
    for (let lCount = 0; lCount <= 3; lCount++) {
      const lByte = (lValue >>> (lCount * 8)) & 255;
      const tmp = '0' + lByte.toString(16);
      out += tmp.substr(tmp.length - 2, 2);
    }
    return out;
  }
  const utf8Str = unescape(encodeURIComponent(str));
  const x = convertToWordArray(utf8Str);
  let a = 0x67452301, b = 0xEFCDAB89, c = 0x98BADCFE, d = 0x10325476;
  const S11 = 7, S12 = 12, S13 = 17, S14 = 22;
  const S21 = 5, S22 = 9, S23 = 14, S24 = 20;
  const S31 = 4, S32 = 11, S33 = 16, S34 = 23;
  const S41 = 6, S42 = 10, S43 = 15, S44 = 21;
  for (let k = 0; k < x.length; k += 16) {
    const AA = a, BB = b, CC = c, DD = d;
    a = FF(a, b, c, d, x[k + 0], S11, 0xD76AA478); d = FF(d, a, b, c, x[k + 1], S12, 0xE8C7B756);
    c = FF(c, d, a, b, x[k + 2], S13, 0x242070DB); b = FF(b, c, d, a, x[k + 3], S14, 0xC1BDCEEE);
    a = FF(a, b, c, d, x[k + 4], S11, 0xF57C0FAF); d = FF(d, a, b, c, x[k + 5], S12, 0x4787C62A);
    c = FF(c, d, a, b, x[k + 6], S13, 0xA8304613); b = FF(b, c, d, a, x[k + 7], S14, 0xFD469501);
    a = FF(a, b, c, d, x[k + 8], S11, 0x698098D8); d = FF(d, a, b, c, x[k + 9], S12, 0x8B44F7AF);
    c = FF(c, d, a, b, x[k + 10], S13, 0xFFFF5BB1); b = FF(b, c, d, a, x[k + 11], S14, 0x895CD7BE);
    a = FF(a, b, c, d, x[k + 12], S11, 0x6B901122); d = FF(d, a, b, c, x[k + 13], S12, 0xFD987193);
    c = FF(c, d, a, b, x[k + 14], S13, 0xA679438E); b = FF(b, c, d, a, x[k + 15], S14, 0x49B40821);
    a = GG(a, b, c, d, x[k + 1], S21, 0xF61E2562); d = GG(d, a, b, c, x[k + 6], S22, 0xC040B340);
    c = GG(c, d, a, b, x[k + 11], S23, 0x265E5A51); b = GG(b, c, d, a, x[k + 0], S24, 0xE9B6C7AA);
    a = GG(a, b, c, d, x[k + 5], S21, 0xD62F105D); d = GG(d, a, b, c, x[k + 10], S22, 0x02441453);
    c = GG(c, d, a, b, x[k + 15], S23, 0xD8A1E681); b = GG(b, c, d, a, x[k + 4], S24, 0xE7D3FBC8);
    a = GG(a, b, c, d, x[k + 9], S21, 0x21E1CDE6); d = GG(d, a, b, c, x[k + 14], S22, 0xC33707D6);
    c = GG(c, d, a, b, x[k + 3], S23, 0xF4D50D87); b = GG(b, c, d, a, x[k + 8], S24, 0x455A14ED);
    a = GG(a, b, c, d, x[k + 13], S21, 0xA9E3E905); d = GG(d, a, b, c, x[k + 2], S22, 0xFCEFA3F8);
    c = GG(c, d, a, b, x[k + 7], S23, 0x676F02D9); b = GG(b, c, d, a, x[k + 12], S24, 0x8D2A4C8A);
    a = HH(a, b, c, d, x[k + 5], S31, 0xFFFA3942); d = HH(d, a, b, c, x[k + 8], S32, 0x8771F681);
    c = HH(c, d, a, b, x[k + 11], S33, 0x6D9D6122); b = HH(b, c, d, a, x[k + 14], S34, 0xFDE5380C);
    a = HH(a, b, c, d, x[k + 1], S31, 0xA4BEEA44); d = HH(d, a, b, c, x[k + 4], S32, 0x4BDECFA9);
    c = HH(c, d, a, b, x[k + 7], S33, 0xF6BB4B60); b = HH(b, c, d, a, x[k + 10], S34, 0xBEBFBC70);
    a = HH(a, b, c, d, x[k + 13], S31, 0x289B7EC6); d = HH(d, a, b, c, x[k + 0], S32, 0xEAA127FA);
    c = HH(c, d, a, b, x[k + 3], S33, 0xD4EF3085); b = HH(b, c, d, a, x[k + 6], S34, 0x04881D05);
    a = HH(a, b, c, d, x[k + 9], S31, 0xD9D4D039); d = HH(d, a, b, c, x[k + 14], S32, 0xE6DB99E5);
    c = HH(c, d, a, b, x[k + 1], S33, 0x1FA27CF8); b = HH(b, c, d, a, x[k + 4], S34, 0xC4AC5665);
    a = II(a, b, c, d, x[k + 0], S41, 0xF4292244); d = II(d, a, b, c, x[k + 7], S42, 0x432AFF97);
    c = II(c, d, a, b, x[k + 14], S43, 0xAB9423A7); b = II(b, c, d, a, x[k + 5], S44, 0xFC93A039);
    a = II(a, b, c, d, x[k + 12], S41, 0x655B59C3); d = II(d, a, b, c, x[k + 3], S42, 0x8F0CCC92);
    c = II(c, d, a, b, x[k + 10], S43, 0xFFEFF47D); b = II(b, c, d, a, x[k + 1], S44, 0x85845DD1);
    a = II(a, b, c, d, x[k + 6], S41, 0x6FA87E4F); d = II(d, a, b, c, x[k + 13], S42, 0xFE2CE6E0);
    c = II(c, d, a, b, x[k + 4], S43, 0xA3014314); b = II(b, c, d, a, x[k + 11], S44, 0x4E0811A1);
    a = II(a, b, c, d, x[k + 2], S41, 0xF7537E82); d = II(d, a, b, c, x[k + 9], S42, 0xBD3AF235);
    c = II(c, d, a, b, x[k + 16], S43, 0x2AD7D2BB); b = II(b, c, d, a, x[k + 7], S44, 0xEB86D391);
    a = addUnsigned(a, AA); b = addUnsigned(b, BB); c = addUnsigned(c, CC); d = addUnsigned(d, DD);
  }
  return (wordToHex(a) + wordToHex(b) + wordToHex(c) + wordToHex(d)).toLowerCase();
}

function computeTikzHash(rawCode, codeType = 'tikzpicture') {
  const normalizedCode = normalizeLatexCode(rawCode);
  const hash = legacyHashUtilsMd5(`${codeType}:${normalizedCode}`);
  return { normalizedCode, hash };
}

function extractTikzBlocksFromText(text) {
  if (!text || typeof text !== 'string') return [];
  const matches = text.match(/\\begin\{tikzpicture\}[\s\S]*?\\end\{tikzpicture\}/g);
  return matches ? matches : [];
}

async function hydrateNormalizedQuestionsForExam(exam) {
  const js = exam.de_jsondata && typeof exam.de_jsondata === 'object' ? exam.de_jsondata : {};
  const list = Array.isArray(js.cau_hois) ? js.cau_hois : (Array.isArray(js.questions) ? js.questions : []);
  const pointerIds = Array.from(
    new Set(
      list
        .filter((q) => q && typeof q === 'object' && !q.noi_dung && Number(q.cauhoi_id) > 0)
        .map((q) => Number(q.cauhoi_id))
    )
  );
  if (pointerIds.length === 0) return [];

  const hydrated = [];
  for (let i = 0; i < pointerIds.length; i += 60) {
    const chunk = pointerIds.slice(i, i + 60);
    const res = await sbFetch(
      SUPABASE_URL,
      SUPABASE_KEY,
      `dethi_cauhoi?id=in.(${chunk.join(',')})&select=id,noi_dung,loigiai,latex,lua_chon_A,lua_chon_B,lua_chon_C,lua_chon_D,parsed_content`
    );
    if (!res.ok) continue;
    const rows = await res.json();
    if (Array.isArray(rows)) hydrated.push(...rows);
  }
  return hydrated;
}

async function extractTikzBlocksFromExam(exam) {
  const found = new Map(); // hash -> { hash, rawCode, codeType }
  const js = exam.de_jsondata && typeof exam.de_jsondata === 'object' ? exam.de_jsondata : {};
  const hydrated = await hydrateNormalizedQuestionsForExam(exam);
  const lists = [js.cau_hois, js.questions, hydrated].filter(Array.isArray);

  for (const arr of lists) {
    for (const q of arr) {
      if (!q || typeof q !== 'object') continue;
      const fields = [
        q.noi_dung,
        q.loigiai,
        q.loi_giai,
        q.latex,
        q.lua_chon_A,
        q.lua_chon_B,
        q.lua_chon_C,
        q.lua_chon_D,
        q.parsed_content?.question,
        q.parsed_content?.explanation
      ];
      if (Array.isArray(q.cac_lua_chon)) {
        for (const o of q.cac_lua_chon) fields.push(typeof o === 'string' ? o : o?.noi_dung || o?.text);
      }
      if (Array.isArray(q.options)) {
        for (const o of q.options) fields.push(typeof o === 'string' ? o : o?.noi_dung || o?.text);
      }
      for (const f of fields) {
        for (const block of extractTikzBlocksFromText(f)) {
          const { hash } = computeTikzHash(block, 'tikzpicture');
          if (!found.has(hash)) {
            found.set(hash, { hash, rawCode: block, codeType: 'tikzpicture' });
          }
        }
      }
    }
  }
  return Array.from(found.values());
}

async function sbFetch(url, key, pathAndQuery, init = {}) {
  const res = await fetch(`${url}/rest/v1/${pathAndQuery}`, {
    ...init,
    headers: {
      apikey: key,
      Authorization: `Bearer ${key}`,
      'Content-Type': 'application/json',
      ...(init.headers || {})
    }
  });
  return res;
}

async function fetchTargetExams() {
  let query = 'dethi_dethi?select=id,id_de,tieu_de,de_jsondata,updated_at';
  if (TARGET_EXAM_ID && /^\d+$/.test(TARGET_EXAM_ID)) {
    query += `&id=eq.${TARGET_EXAM_ID}`;
  } else if (TARGET_ID_DE) {
    query += `&id_de=eq.${encodeURIComponent(TARGET_ID_DE)}`;
  } else {
    const since = new Date(Date.now() - RECENT_DAYS * 24 * 60 * 60 * 1000).toISOString();
    query += `&or=(updated_at.gt.${encodeURIComponent(since)},created_at.gt.${encodeURIComponent(since)})&order=id.desc&limit=30`;
  }

  const res = await sbFetch(SUPABASE_URL, SUPABASE_KEY, query);
  if (!res.ok) {
    throw new Error(`Fetch exams failed HTTP ${res.status}: ${await res.text()}`);
  }
  return res.json();
}

async function findExistingHashesInDb(hashes) {
  const existing = new Set();
  for (let i = 0; i < hashes.length; i += 60) {
    const chunk = hashes.slice(i, i + 60);
    const res = await sbFetch(
      SUPABASE_URL,
      SUPABASE_KEY,
      `dethi_image_hashes?hash_code=in.(${chunk.join(',')})&select=hash_code,r2_size`
    );
    if (!res.ok) continue;
    const rows = await res.json();
    for (const r of rows) {
      if (r.hash_code && r.r2_size && Number(r.r2_size) > 0) {
        existing.add(r.hash_code);
      }
    }
  }
  return existing;
}

async function existsOnR2(key) {
  try {
    await r2.send(new HeadObjectCommand({ Bucket: R2_BUCKET_NAME, Key: key }));
    return true;
  } catch {
    return false;
  }
}

function compileTikzToSvg(rawCode) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'tts-tikz-'));
  try {
    const texSrc = PREAMBLE_TEMPLATE.replace('%%TIKZ_BODY%%', () => rawCode);
    const texFile = path.join(tmpDir, 'main.tex');
    const pdfFile = path.join(tmpDir, 'main.pdf');
    const svgFile = path.join(tmpDir, 'out.svg');
    fs.writeFileSync(texFile, texSrc, 'utf8');

    execFileSync(
      'pdflatex',
      ['-interaction=nonstopmode', '-halt-on-error', '-output-directory', tmpDir, texFile],
      { timeout: 30000, stdio: 'pipe' }
    );

    if (!fs.existsSync(pdfFile)) {
      throw new Error('pdflatex did not produce main.pdf');
    }

    try {
      execFileSync(
        'dvisvgm',
        ['--pdf', '--no-fonts', '--exact-bbox', '-o', svgFile, pdfFile],
        { timeout: 25000, stdio: 'pipe' }
      );
    } catch (dviErr) {
      console.warn('⚠️ dvisvgm --pdf failed, falling back to pdftocairo -svg:', String(dviErr?.stderr || dviErr?.message || '').slice(0, 160));
      execFileSync(
        'pdftocairo',
        ['-svg', pdfFile, svgFile],
        { timeout: 25000, stdio: 'pipe' }
      );
    }

    if (!fs.existsSync(svgFile)) {
      throw new Error('dvisvgm/pdftocairo did not produce out.svg');
    }

    return fs.readFileSync(svgFile, 'utf8');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function upsertImageHash(targetUrl, targetKey, record) {
  const res = await sbFetch(targetUrl, targetKey, 'dethi_image_hashes?on_conflict=hash_code', {
    method: 'POST',
    headers: { Prefer: 'resolution=merge-duplicates,return=minimal' },
    body: JSON.stringify(record)
  });
  if (!res.ok) {
    console.warn(`⚠️ Upsert dethi_image_hashes (${targetUrl}) HTTP ${res.status}:`, (await res.text()).slice(0, 150));
  }
}

async function main() {
  console.log('=====================================================');
  console.log('🎨 TAM TRI SANG — GITHUB ACTIONS TIKZ SVG COMPILER');
  console.log(`Target: ${TARGET_EXAM_ID ? `exam_id=${TARGET_EXAM_ID}` : TARGET_ID_DE ? `id_de=${TARGET_ID_DE}` : `recent ${RECENT_DAYS} days`}`);
  console.log('=====================================================');

  const exams = await fetchTargetExams();
  console.log(`📄 Loaded ${exams.length} exam(s).`);

  const allBlocksMap = new Map();
  for (const exam of exams) {
    const blocks = await extractTikzBlocksFromExam(exam);
    console.log(`  - ${exam.id_de || exam.id}: ${blocks.length} tikzpicture block(s)`);
    for (const b of blocks) {
      if (!allBlocksMap.has(b.hash)) allBlocksMap.set(b.hash, b);
    }
  }

  const allBlocks = Array.from(allBlocksMap.values());
  if (allBlocks.length === 0) {
    console.log('✅ No TikZ blocks found. Done!');
    return;
  }

  const existingInDb = FORCE_RECOMPILE
    ? new Set()
    : await findExistingHashesInDb(allBlocks.map((b) => b.hash));

  const missing = allBlocks.filter((b) => !existingInDb.has(b.hash));
  console.log(`🔍 Total unique TikZ: ${allBlocks.length} | Already in DB: ${existingInDb.size} | To compile: ${missing.length}`);

  let compiledOk = 0;
  let failed = 0;

  for (const block of missing) {
    const r2Key = `dethi_image_hashes/${block.hash}.svg`;
    const r2Url = `${R2_PUBLIC_URL}/${r2Key}`;

    try {
      if (!FORCE_RECOMPILE && (await existsOnR2(r2Key))) {
        console.log(`⚡ Already on R2 (syncing DB record): ${block.hash}`);
        const now = new Date().toISOString();
        const rec = {
          hash_code: block.hash,
          block_type: block.codeType,
          raw_code: block.rawCode,
          r2_url: r2Url,
          r2_key: r2Key,
          r2_mime: 'image/svg+xml',
          r2_extension: 'svg',
          r2_size: 1024,
          updated_at: now
        };
        await upsertImageHash(SUPABASE_URL, SUPABASE_KEY, rec);
        if (SUPABASE_URL_2 && SUPABASE_KEY_2) {
          await upsertImageHash(SUPABASE_URL_2, SUPABASE_KEY_2, rec);
        }
        compiledOk++;
        continue;
      }

      const svgContent = compileTikzToSvg(block.rawCode);
      const svgBuffer = Buffer.from(svgContent, 'utf8');

      await r2.send(
        new PutObjectCommand({
          Bucket: R2_BUCKET_NAME,
          Key: r2Key,
          Body: svgBuffer,
          ContentType: 'image/svg+xml',
          CacheControl: 'public, max-age=31536000, immutable'
        })
      );

      const now = new Date().toISOString();
      const rec = {
        hash_code: block.hash,
        block_type: block.codeType,
        raw_code: block.rawCode,
        r2_url: r2Url,
        r2_key: r2Key,
        r2_mime: 'image/svg+xml',
        r2_extension: 'svg',
        r2_size: svgBuffer.length,
        updated_at: now
      };

      await upsertImageHash(SUPABASE_URL, SUPABASE_KEY, rec);
      if (SUPABASE_URL_2 && SUPABASE_KEY_2) {
        await upsertImageHash(SUPABASE_URL_2, SUPABASE_KEY_2, rec);
      }

      compiledOk++;
      console.log(`✅ Compiled & uploaded ${block.hash}.svg (${(svgBuffer.length / 1024).toFixed(1)} KB)`);
    } catch (err) {
      failed++;
      console.error(`❌ Failed ${block.hash}:`, err?.message || err);
    }
  }

  console.log('=====================================================');
  console.log(`🎉 DONE! Compiled/Synced: ${compiledOk} | Failed: ${failed}`);
  if (failed > 0 && compiledOk === 0) {
    process.exit(1);
  }
}

main().catch((err) => {
  console.error('❌ Fatal error:', err);
  process.exit(1);
});
