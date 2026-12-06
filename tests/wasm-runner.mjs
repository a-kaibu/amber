import { readFileSync } from "node:fs";

const [file, corpus] = process.argv.slice(2);
const { cases } = JSON.parse(readFileSync(corpus, "utf8"));
const instance = await WebAssembly.instantiate(readFileSync(file), {});
const { add, copy, memory, sub_span, sub4_span, avg_span, paeth_span, avg4_span, paeth4_span, png2_span, crc32_span, crc32_chunk_span, zlib_stored_span, zlib2_span, png_idat_span, png_zlib_span, png_zlib2_span, png_zlib_split_span, png_zlib3_span, png_zlib4_span, png_image_zlib_span, png_image_filter1_zlib_span, png_image_filter3_zlib_span, png_image_filter2_rows2_zlib_span, png_image_sub_up_rows2_zlib_span, png_image_sub_avg_rows2_zlib_span, png_image_up_paeth_rows2_zlib_span, png_image_sub_paeth_rows2_zlib_span, png_image_up_avg_rows2_zlib_span, png_image_avg_paeth_rows2_zlib_span, png_image_sub_sub_rows2_zlib_span, png_image_avg_avg_rows2_zlib_span, png_image_paeth_paeth_rows2_zlib_span, png_image_up_sub_rows2_zlib_span, png_image_avg_sub_rows2_zlib_span, png_image_avg_up_rows2_zlib_span, png_image_paeth_sub_rows2_zlib_span, png_image_paeth_up_rows2_zlib_span, png_image_paeth_avg_rows2_zlib_span, up_span, up_commit } = instance.instance.exports;
const result = [];
for (const c of cases) {
  if (c.input === "add") {
    result.push({ value: BigInt.asUintN(64, add(BigInt(c.a), BigInt(c.b))).toString() });
    continue;
  }
  const mem = new Uint8Array(memory.buffer);
  mem.fill(0x93);
  const isUp = c.input === "up";
  const isSub4 = c.input === "sub4";
  const isCrc32 = c.input === "crc32";
  const isCrc32Chunk = c.input === "crc32_chunk";
  const isZlibStored = c.input === "zlib_stored";
  const isZlib2 = c.input === "zlib2";
  const isPngIdat = c.input === "png_idat";
  const isPngZlib = c.input === "png_zlib";
  const isPngZlib2 = c.input === "png_zlib2";
  const isPngZlibSplit = c.input === "png_zlib_split";
  const isPngZlib3 = c.input === "png_zlib3";
  const isPngZlib4 = c.input === "png_zlib4";
  const isPngImageZlib = c.input === "png_image_zlib";
  const isPngImageFilter1Zlib = c.input === "png_image_filter1_zlib";
  const isPngImageFilter3Zlib = c.input === "png_image_filter3_zlib";
  const isPngImageFilter2Rows2Zlib = c.input === "png_image_filter2_rows2_zlib";
  const isPngImageSubUpRows2Zlib = c.input === "png_image_sub_up_rows2_zlib";
  const isPngImageSubAvgRows2Zlib = c.input === "png_image_sub_avg_rows2_zlib";
  const isPngImageUpPaethRows2Zlib = c.input === "png_image_up_paeth_rows2_zlib";
  const isPngImageSubPaethRows2Zlib = c.input === "png_image_sub_paeth_rows2_zlib";
  const isPngImageUpAvgRows2Zlib = c.input === "png_image_up_avg_rows2_zlib";
  const isPngImageAvgPaethRows2Zlib = c.input === "png_image_avg_paeth_rows2_zlib";
  const isPngImageSubSubRows2Zlib = c.input === "png_image_sub_sub_rows2_zlib";
  const isPngImageAvgAvgRows2Zlib = c.input === "png_image_avg_avg_rows2_zlib";
  const isPngImagePaethPaethRows2Zlib = c.input === "png_image_paeth_paeth_rows2_zlib";
  const reverseRows2Types = { png_image_up_sub_rows2_zlib: [2, 1], png_image_avg_sub_rows2_zlib: [3, 1], png_image_avg_up_rows2_zlib: [3, 2], png_image_paeth_sub_rows2_zlib: [4, 1], png_image_paeth_up_rows2_zlib: [4, 2], png_image_paeth_avg_rows2_zlib: [4, 3] };
  const isReverseRows2 = c.input in reverseRows2Types;
  const isAvg = c.input === "avg";
  const isPaeth = c.input === "paeth";
  const isAvg4 = c.input === "avg4";
  const isPaeth4 = c.input === "paeth4";
  const isPng2 = c.input === "png2";
  const isSub = c.input === "sub" || isSub4;
  const isCustom = c.input === "custom";
  const source = isUp ? c.filtered : c.source;
  function initialize(address, values) {
    mem.set(values.slice(0, mem.length - address), address);
  }
  function restored(address, values) {
    const prefix = Array.from(mem.slice(address, address + values.length));
    return prefix.concat(values.slice(prefix.length));
  }
  initialize(c.src, source);
  initialize(c.dst, c.prior_output);
  if (isUp || isAvg || isPaeth || isAvg4 || isPaeth4 || c.previous !== undefined) initialize(c.prev, c.previous);
  const expectedMemory = mem.slice();
  let prefix;
  if (isPng2) {
    const row0 = [];
    let total = 0;
    for (const byte of source.slice(0, 16)) {
      total = (total + byte) & 255;
      row0.push(total);
    }
    const row1 = [];
    let left = 0;
    for (let index = 0; index < 16; index += 1) {
      const byte = source[16 + index];
      const a = index === 0 ? 0 : left;
      const b = row0[index];
      const cc = index === 0 ? 0 : row0[index - 1];
      const pa = Math.abs(b - cc);
      const pb = Math.abs(a - cc);
      const pc = Math.abs(a + b - 2 * cc);
      const predictor = pa <= pb && pa <= pc ? a : (pb <= pc ? b : cc);
      left = (byte + predictor) & 255;
      row1.push(left);
    }
    prefix = row0.concat(row1);
  } else if (isUp) {
    prefix = source.slice(0, c.len).map((byte, i) => (byte + c.previous[i]) & 255);
  } else if (isSub4) {
    const lanes = [0, 0, 0, 0];
    prefix = source.slice(0, c.len).map((byte, index) => {
      const lane = index % 4;
      lanes[lane] = (lanes[lane] + byte) & 255;
      return lanes[lane];
    });
  } else if (isSub) {
    let total = 0;
    prefix = source.slice(0, c.len).map((byte) => {
      total = (total + byte) & 255;
      return total;
    });
  } else if (isAvg) {
    let left = 0;
    prefix = source.slice(0, c.len).map((byte, index) => {
      left = (byte + Math.floor((left + c.previous[index]) / 2)) & 255;
      return left;
    });
  } else if (isPaeth) {
    let left = 0;
    prefix = source.slice(0, c.len).map((byte, index) => {
      const b = c.previous[index];
      const cc = index === 0 ? 0 : c.previous[index - 1];
      const a = index === 0 ? 0 : left;
      const pa = Math.abs(b - cc);
      const pb = Math.abs(a - cc);
      const pc = Math.abs(a + b - 2 * cc);
      const predictor = pa <= pb && pa <= pc ? a : (pb <= pc ? b : cc);
      left = (byte + predictor) & 255;
      return left;
    });
  } else if (isAvg4) {
    const lanes = [0, 0, 0, 0];
    prefix = source.slice(0, c.len).map((byte, index) => {
      const lane = index % 4;
      const left = index < 4 ? 0 : lanes[lane];
      lanes[lane] = (byte + Math.floor((left + c.previous[index]) / 2)) & 255;
      return lanes[lane];
    });
  } else if (isPaeth4) {
    const lanes = [0, 0, 0, 0];
    prefix = source.slice(0, c.len).map((byte, index) => {
      const lane = index % 4;
      const a = index < 4 ? 0 : lanes[lane];
      const b = c.previous[index];
      const cc = index < 4 ? 0 : c.previous[index - 4];
      const pa = Math.abs(b - cc);
      const pb = Math.abs(a - cc);
      const pc = Math.abs(a + b - 2 * cc);
      const predictor = pa <= pb && pa <= pc ? a : (pb <= pc ? b : cc);
      lanes[lane] = (byte + predictor) & 255;
      return lanes[lane];
    });
  } else if (isPngIdat) {
    const n = c.len - 12;
    let crc = 0xffffffff;
    for (const byte of source.slice(4, 8 + n)) {
      crc ^= byte;
      for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
    }
    crc = (crc ^ 0xffffffff) >>> 0;
    const checksum = [(crc >>> 24) & 255, (crc >>> 16) & 255, (crc >>> 8) & 255, crc & 255];
    let valid = source[0] === 0 && source[1] === 0 && source[2] === 0 && source[3] === n &&
      source[4] === 0x49 && source[5] === 0x44 && source[6] === 0x41 && source[7] === 0x54;
    for (let index = 0; index < 4; index += 1) valid &&= source[8 + n + index] === checksum[index];
    prefix = Array(16).fill(0);
    if (valid) {
      for (let index = 0; index < n; index += 1) prefix[index] = source[8 + index];
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageZlib) {
    const n = c.len - 56;
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, n - 1, 0, 0, 0, 1, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      for (let index = 0; index < n; index += 1) prefix[index] = payload[index];
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageFilter1Zlib) {
    const n = c.len - 56;
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, n - 1, 0, 0, 0, 1, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 1;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      let left = 0;
      for (let index = 0; index < n - 1; index += 1) {
        left = (left + source[49 + index]) & 255;
        prefix[index] = left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageFilter2Rows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 2 && source[49 + width] === 2 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      for (let index = 0; index < width; index += 1) prefix[index] = source[49 + index];
      for (let index = 0; index < width; index += 1) {
        prefix[width + index] = (source[49 + index] + source[50 + width + index]) & 255;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageSubUpRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 1 && source[49 + width] === 2 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      let left = 0;
      const row0 = [];
      for (let index = 0; index < width; index += 1) {
        left = (source[49 + index] + left) & 255;
        row0.push(left);
        prefix[index] = left;
      }
      for (let index = 0; index < width; index += 1) {
        prefix[width + index] = (row0[index] + source[50 + width + index]) & 255;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageSubAvgRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 1 && source[49 + width] === 3 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      let left = 0;
      const row0 = [];
      for (let index = 0; index < width; index += 1) {
        left = (source[49 + index] + left) & 255;
        row0.push(left);
        prefix[index] = left;
      }
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        const predictor = Math.floor((row1Left + row0[index]) / 2);
        row1Left = (source[50 + width + index] + predictor) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageUpPaethRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 2 && source[49 + width] === 4 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      const row0 = source.slice(49, 49 + width);
      for (let index = 0; index < width; index += 1) prefix[index] = row0[index];
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        const a = row1Left;
        const b = row0[index];
        const cc = index === 0 ? 0 : row0[index - 1];
        const p = a + b - cc;
        const pa = Math.abs(p - a);
        const pb = Math.abs(p - b);
        const pc = Math.abs(p - cc);
        const predictor = pa <= pb && pa <= pc ? a : (pb <= pc ? b : cc);
        row1Left = (source[50 + width + index] + predictor) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageSubPaethRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 1 && source[49 + width] === 4 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      const row0 = [];
      let row0Left = 0;
      for (let index = 0; index < width; index += 1) {
        row0Left = (source[49 + index] + row0Left) & 255;
        row0.push(row0Left);
        prefix[index] = row0Left;
      }
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        const a = row1Left;
        const b = row0[index];
        const cc = index === 0 ? 0 : row0[index - 1];
        const p = a + b - cc;
        const pa = Math.abs(p - a);
        const pb = Math.abs(p - b);
        const pc = Math.abs(p - cc);
        const predictor = pa <= pb && pa <= pc ? a : (pb <= pc ? b : cc);
        row1Left = (source[50 + width + index] + predictor) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageUpAvgRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 2 && source[49 + width] === 3 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      const row0 = [];
      for (let index = 0; index < width; index += 1) {
        row0.push(source[49 + index]);
        prefix[index] = source[49 + index];
      }
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        const predictor = Math.floor((row1Left + row0[index]) / 2);
        row1Left = (source[50 + width + index] + predictor) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageAvgPaethRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 3 && source[49 + width] === 4 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      const row0 = [];
      let row0Left = 0;
      for (let index = 0; index < width; index += 1) {
        row0Left = (source[49 + index] + Math.floor(row0Left / 2)) & 255;
        row0.push(row0Left);
        prefix[index] = row0Left;
      }
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        const a = row1Left;
        const b = row0[index];
        const cc = index === 0 ? 0 : row0[index - 1];
        const p = a + b - cc;
        const pa = Math.abs(p - a);
        const pb = Math.abs(p - b);
        const pc = Math.abs(p - cc);
        const predictor = pa <= pb && pa <= pc ? a : (pb <= pc ? b : cc);
        row1Left = (source[50 + width + index] + predictor) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageSubSubRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 1 && source[49 + width] === 1 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      let left = 0;
      const row0 = [];
      for (let index = 0; index < width; index += 1) {
        left = (source[49 + index] + left) & 255;
        row0.push(left);
        prefix[index] = left;
      }
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        row1Left = (source[50 + width + index] + row1Left) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageAvgAvgRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 3 && source[49 + width] === 3 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      let left = 0;
      const row0 = [];
      for (let index = 0; index < width; index += 1) {
        left = (source[49 + index] + Math.floor(left / 2)) & 255;
        row0.push(left);
        prefix[index] = left;
      }
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        row1Left = (source[50 + width + index] + Math.floor((row1Left + row0[index]) / 2)) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isReverseRows2) {
    const [row0type, row1type] = reverseRows2Types[c.input];
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === row0type && source[49 + width] === row1type && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    function reconstructRow(filterType, residuals, above) {
      const out = [];
      for (let index = 0; index < residuals.length; index += 1) {
        const left = index === 0 ? 0 : out[index - 1];
        const up = above[index];
        const upleft = index === 0 ? 0 : above[index - 1];
        let predictor;
        if (filterType === 1) predictor = left;
        else if (filterType === 2) predictor = up;
        else if (filterType === 3) predictor = Math.floor((left + up) / 2);
        else {
          const pa = Math.abs(up - upleft);
          const pb = Math.abs(left - upleft);
          const pc = Math.abs(left + up - 2 * upleft);
          predictor = pa <= pb && pa <= pc ? left : pb <= pc ? up : upleft;
        }
        out.push((residuals[index] + predictor) & 255);
      }
      return out;
    }
    prefix = Array(16).fill(0);
    if (valid) {
      const row0 = reconstructRow(row0type, Array.from(source.slice(49, 49 + width)), Array(width).fill(0));
      const row1 = reconstructRow(row1type, Array.from(source.slice(50 + width, 50 + 2 * width)), row0);
      for (let index = 0; index < 2 * width; index += 1) prefix[index] = index < width ? row0[index] : row1[index - width];
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImagePaethPaethRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 4 && source[49 + width] === 4 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      let left = 0;
      const row0 = [];
      for (let index = 0; index < width; index += 1) {
        left = (source[49 + index] + left) & 255;
        row0.push(left);
        prefix[index] = left;
      }
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        const a = row1Left;
        const b = row0[index];
        const cc = index === 0 ? 0 : row0[index - 1];
        const p = a + b - cc;
        const pa = Math.abs(p - a);
        const pb = Math.abs(p - b);
        const pc = Math.abs(p - cc);
        const predictor = index === 0 ? b : (pa <= pb && pa <= pc ? a : (pb <= pc ? b : cc));
        row1Left = (source[50 + width + index] + predictor) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageAvgAvgRows2Zlib) {
    const n = c.len - 56;
    const width = Math.floor((n - 2) / 2);
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, width, 0, 0, 0, 2, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 3 && source[49 + width] === 3 && n % 2 === 0;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      let left = 0;
      const row0 = [];
      for (let index = 0; index < width; index += 1) {
        left = (source[49 + index] + Math.floor(left / 2)) & 255;
        row0.push(left);
        prefix[index] = left;
      }
      let row1Left = 0;
      for (let index = 0; index < width; index += 1) {
        row1Left = (source[50 + width + index] + Math.floor((row1Left + row0[index]) / 2)) & 255;
        prefix[width + index] = row1Left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngImageFilter3Zlib) {
    const n = c.len - 56;
    function crc32(bytes) {
      let crc = 0xffffffff;
      for (const byte of bytes) {
        crc ^= byte;
        for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
      return (crc ^ 0xffffffff) >>> 0;
    }
    const ihdrCrc = crc32(source.slice(12, 29));
    const idatCrc = crc32(source.slice(37, 52 + n));
    const ihdrChecksum = [(ihdrCrc >>> 24) & 255, (ihdrCrc >>> 16) & 255, (ihdrCrc >>> 8) & 255, ihdrCrc & 255];
    const idatChecksum = [(idatCrc >>> 24) & 255, (idatCrc >>> 16) & 255, (idatCrc >>> 8) & 255, idatCrc & 255];
    const payload = source.slice(48, 48 + n);
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    const signature = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a];
    const ihdrData = [0, 0, 0, n - 1, 0, 0, 0, 1, 8, 0, 0, 0, 0];
    let valid = true;
    for (let index = 0; index < 8; index += 1) valid &&= source[index] === signature[index];
    valid &&= source[8] === 0 && source[9] === 0 && source[10] === 0 && source[11] === 13 &&
      source[12] === 0x49 && source[13] === 0x48 && source[14] === 0x44 && source[15] === 0x52;
    for (let index = 0; index < 13; index += 1) valid &&= source[16 + index] === ihdrData[index];
    for (let index = 0; index < 4; index += 1) valid &&= source[29 + index] === ihdrChecksum[index];
    valid &&= source[33] === 0 && source[34] === 0 && source[35] === 0 && source[36] === 11 + n &&
      source[37] === 0x49 && source[38] === 0x44 && source[39] === 0x41 && source[40] === 0x54 &&
      source[41] === 0x78 && source[42] === 1 && source[43] === 1 && source[44] === n &&
      source[45] === 0 && source[46] === 0xff - n && source[47] === 0xff && source[48] === 3;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[48 + n + index] === adler[index];
      valid &&= source[52 + n + index] === idatChecksum[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      let left = 0;
      for (let index = 0; index < n - 1; index += 1) {
        left = (Math.floor(left / 2) + source[49 + index]) & 255;
        prefix[index] = left;
      }
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngZlib) {
    const n = c.len - 23;
    const streamLength = 11 + n;
    let crc = 0xffffffff;
    for (const byte of source.slice(4, 8 + streamLength)) {
      crc ^= byte;
      for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
    }
    crc = (crc ^ 0xffffffff) >>> 0;
    const pngChecksum = [(crc >>> 24) & 255, (crc >>> 16) & 255, (crc >>> 8) & 255, crc & 255];
    let a = 1;
    let b = 0;
    for (const byte of source.slice(15, 15 + n)) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    let valid = source[0] === 0 && source[1] === 0 && source[2] === 0 && source[3] === streamLength &&
      source[4] === 0x49 && source[5] === 0x44 && source[6] === 0x41 && source[7] === 0x54 &&
      source[8] === 0x78 && source[9] === 1 && source[10] === 1 &&
      source[11] === n && source[12] === 0 && source[13] === 0xff - n && source[14] === 0xff;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[8 + streamLength + index] === pngChecksum[index];
      valid &&= source[15 + n + index] === adler[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      for (let index = 0; index < n; index += 1) prefix[index] = source[15 + index];
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngZlib2) {
    const n = c.len - 36;
    const streamLength = 24 + n;
    let crc = 0xffffffff;
    for (const byte of source.slice(4, 8 + streamLength)) {
      crc ^= byte;
      for (let bit = 0; bit < 8; bit += 1) crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
    }
    crc = (crc ^ 0xffffffff) >>> 0;
    const pngChecksum = [(crc >>> 24) & 255, (crc >>> 16) & 255, (crc >>> 8) & 255, crc & 255];
    const payload = source.slice(15, 23).concat(source.slice(28, 28 + n));
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    let valid = source[0] === 0 && source[1] === 0 && source[2] === 0 && source[3] === streamLength &&
      source[4] === 0x49 && source[5] === 0x44 && source[6] === 0x41 && source[7] === 0x54 &&
      source[8] === 0x78 && source[9] === 1 && source[10] === 0 &&
      source[11] === 8 && source[12] === 0 && source[13] === 0xf7 && source[14] === 0xff &&
      source[23] === 1 && source[24] === n && source[25] === 0 &&
      source[26] === 0xff - n && source[27] === 0xff;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[8 + streamLength + index] === pngChecksum[index];
      valid &&= source[28 + n + index] === adler[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      for (let index = 0; index < payload.length; index += 1) prefix[index] = payload[index];
    }
    prefix.push(valid ? 1 : 0);
  } else if (isPngZlib3) {
    const n = c.len - 47;
    function crc(bytes) {
      let value = 0xffffffff;
      for (const byte of bytes) {
        value ^= byte;
        for (let bit = 0; bit < 8; bit += 1) value = (value >>> 1) ^ (0xedb88320 & -(value & 1));
      }
      return (value ^ 0xffffffff) >>> 0;
    }
    const be = (value) => [(value >>> 24) & 255, (value >>> 16) & 255, (value >>> 8) & 255, value & 255];
    const crc1 = be(crc(source.slice(4, 15))), crc2 = be(crc(source.slice(23, 27 + n))), crc3 = be(crc(source.slice(35 + n, 43 + n)));
    const payload = source.slice(27, 27 + n);
    let a = 1, b = 0;
    for (const byte of payload) { a += byte; b += a; }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    let valid = source[0] === 0 && source[1] === 0 && source[2] === 0 && source[3] === 7 &&
      source[4] === 0x49 && source[5] === 0x44 && source[6] === 0x41 && source[7] === 0x54 &&
      source[19] === 0 && source[20] === 0 && source[21] === 0 && source[22] === n &&
      source[23] === 0x49 && source[24] === 0x44 && source[25] === 0x41 && source[26] === 0x54 &&
      source[31+n] === 0 && source[32+n] === 0 && source[33+n] === 0 && source[34+n] === 4 &&
      source[35+n] === 0x49 && source[36+n] === 0x44 && source[37+n] === 0x41 && source[38+n] === 0x54 &&
      source[8] === 0x78 && source[9] === 1 && source[10] === 1 && source[11] === n &&
      source[12] === 0 && source[13] === 0xff - n && source[14] === 0xff;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[15+index] === crc1[index];
      valid &&= source[27+n+index] === crc2[index];
      valid &&= source[39+n+index] === adler[index];
      valid &&= source[43+n+index] === crc3[index];
    }
    prefix = Array(16).fill(0);
    if (valid) for (let index = 0; index < n; index += 1) prefix[index] = payload[index];
    prefix.push(valid ? 1 : 0);
  } else if (isPngZlib4) {
    const n = c.len - 59;
    function crc(bytes) {
      let value = 0xffffffff;
      for (const byte of bytes) {
        value ^= byte;
        for (let bit = 0; bit < 8; bit += 1) value = (value >>> 1) ^ (0xedb88320 & -(value & 1));
      }
      return (value ^ 0xffffffff) >>> 0;
    }
    const be = (value) => [(value >>> 24) & 255, (value >>> 16) & 255, (value >>> 8) & 255, value & 255];
    const crc1 = be(crc(source.slice(4, 15))), crc2 = be(crc(source.slice(23, 28))), crc3 = be(crc(source.slice(36, 39 + n))), crc4 = be(crc(source.slice(47 + n, 55 + n)));
    const payload = [source[27]].concat(source.slice(40, 39 + n));
    let a = 1, b = 0;
    for (const byte of payload) { a += byte; b += a; }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    let valid = source[0] === 0 && source[1] === 0 && source[2] === 0 && source[3] === 7 &&
      source[4] === 0x49 && source[5] === 0x44 && source[6] === 0x41 && source[7] === 0x54 &&
      source[19] === 0 && source[20] === 0 && source[21] === 0 && source[22] === 1 &&
      source[23] === 0x49 && source[24] === 0x44 && source[25] === 0x41 && source[26] === 0x54 &&
      source[32] === 0 && source[33] === 0 && source[34] === 0 && source[35] === n - 1 &&
      source[36] === 0x49 && source[37] === 0x44 && source[38] === 0x41 && source[39] === 0x54 &&
      source[43+n] === 0 && source[44+n] === 0 && source[45+n] === 0 && source[46+n] === 4 &&
      source[47+n] === 0x49 && source[48+n] === 0x44 && source[49+n] === 0x41 && source[50+n] === 0x54 &&
      source[8] === 0x78 && source[9] === 1 && source[10] === 1 && source[11] === n &&
      source[12] === 0 && source[13] === 0xff - n && source[14] === 0xff;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[15+index] === crc1[index];
      valid &&= source[28+index] === crc2[index];
      valid &&= source[39+n+index] === crc3[index];
      valid &&= source[51+n+index] === adler[index];
      valid &&= source[55+n+index] === crc4[index];
    }
    prefix = Array(16).fill(0);
    if (valid) for (let index = 0; index < n; index += 1) prefix[index] = payload[index];
    prefix.push(valid ? 1 : 0);
  } else if (isPngZlibSplit) {
    const n = c.len - 35;
    const secondLength = 3 + n;
    function crc(bytes) {
      let value = 0xffffffff;
      for (const byte of bytes) {
        value ^= byte;
        for (let bit = 0; bit < 8; bit += 1) value = (value >>> 1) ^ (0xedb88320 & -(value & 1));
      }
      return (value ^ 0xffffffff) >>> 0;
    }
    const crc1 = crc(source.slice(4, 16));
    const crc2 = crc(source.slice(24, 31 + n));
    const checksum1 = [(crc1 >>> 24) & 255, (crc1 >>> 16) & 255, (crc1 >>> 8) & 255, crc1 & 255];
    const checksum2 = [(crc2 >>> 24) & 255, (crc2 >>> 16) & 255, (crc2 >>> 8) & 255, crc2 & 255];
    const payload = [source[15]].concat(source.slice(28, 28 + n - 1));
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const adler = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    let valid = source[0] === 0 && source[1] === 0 && source[2] === 0 && source[3] === 8 &&
      source[4] === 0x49 && source[5] === 0x44 && source[6] === 0x41 && source[7] === 0x54 &&
      source[20] === 0 && source[21] === 0 && source[22] === 0 && source[23] === secondLength &&
      source[24] === 0x49 && source[25] === 0x44 && source[26] === 0x41 && source[27] === 0x54 &&
      source[8] === 0x78 && source[9] === 1 && source[10] === 1 &&
      source[11] === n && source[12] === 0 && source[13] === 0xff - n && source[14] === 0xff;
    for (let index = 0; index < 4; index += 1) {
      valid &&= source[16 + index] === checksum1[index];
      valid &&= source[31 + n + index] === checksum2[index];
      valid &&= source[27 + n + index] === adler[index];
    }
    prefix = Array(16).fill(0);
    if (valid) {
      for (let index = 0; index < payload.length; index += 1) prefix[index] = payload[index];
    }
    prefix.push(valid ? 1 : 0);
  } else if (isZlibStored) {
    const n = c.len - 11;
    let a = 1;
    let b = 0;
    for (const byte of source.slice(7, 7 + n)) {
      a += byte;
      b += a;
    }
    const checksum = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    let valid = source[0] === 0x78 && source[1] === 1 && source[2] === 1 &&
      source[3] === n && source[4] === 0 && source[5] === 0xff - n && source[6] === 0xff;
    for (let index = 0; index < 4; index += 1) valid &&= source[7 + n + index] === checksum[index];
    prefix = Array(16).fill(0);
    if (valid) {
      for (let index = 0; index < n; index += 1) prefix[index] = source[7 + index];
    }
    prefix.push(valid ? 1 : 0);
  } else if (isZlib2) {
    const n = c.len - 24;
    const payload = source.slice(7, 15).concat(source.slice(20, 20 + n));
    let a = 1;
    let b = 0;
    for (const byte of payload) {
      a += byte;
      b += a;
    }
    const checksum = [(b >>> 8) & 255, b & 255, (a >>> 8) & 255, a & 255];
    let valid = source[0] === 0x78 && source[1] === 1 && source[2] === 0 &&
      source[3] === 8 && source[4] === 0 && source[5] === 0xf7 && source[6] === 0xff &&
      source[15] === 1 && source[16] === n && source[17] === 0 &&
      source[18] === 0xff - n && source[19] === 0xff;
    for (let index = 0; index < 4; index += 1) valid &&= source[20 + n + index] === checksum[index];
    prefix = Array(16).fill(0);
    if (valid) {
      for (let index = 0; index < payload.length; index += 1) prefix[index] = payload[index];
    }
    prefix.push(valid ? 1 : 0);
  } else if (isCrc32 || isCrc32Chunk) {
    let crc = 0xffffffff;
    for (const byte of source.slice(0, c.len)) {
      crc ^= byte;
      for (let bit = 0; bit < 8; bit += 1) {
        crc = (crc >>> 1) ^ (0xedb88320 & -(crc & 1));
      }
    }
    crc = (crc ^ 0xffffffff) >>> 0;
    prefix = [crc & 255, (crc >>> 8) & 255, (crc >>> 16) & 255, (crc >>> 24) & 255];
  } else if (isCustom) {
    prefix = c.expected_output.slice(0, c.prior_output.length);
  } else {
    prefix = source.slice(0, c.len);
  }
  expectedMemory.set(prefix, c.dst);
  if (isUp && c.commit) expectedMemory.set(prefix, c.prev);
  if (isUp) {
    const fn = c.commit ? up_commit : up_span;
    fn(c.dst, c.src, c.prev, c.len);
    if (c.len === 0) fn(-1, -1, -1, 0);
  } else if (isSub || isAvg || isPaeth || isAvg4 || isPaeth4) {
    const fn = isSub4 ? sub4_span : (isAvg ? avg_span : (isPaeth ? paeth_span : (isAvg4 ? avg4_span : (isPaeth4 ? paeth4_span : sub_span))));
    if (isAvg || isPaeth || isAvg4 || isPaeth4) {
      fn(c.dst, c.src, c.prev, c.len);
      if (c.len === 0) fn(-1, -1, -1, 0);
    } else {
      fn(c.dst, c.src, c.len);
      if (c.len === 0) fn(-1, -1, 0);
    }
  } else if (isPng2) {
    png2_span(c.dst, c.src, c.len);
  } else if (isCrc32) {
    crc32_span(c.dst, c.src, c.len);
  } else if (isCrc32Chunk) {
    crc32_chunk_span(c.dst, c.src, c.len);
  } else if (isZlibStored) {
    zlib_stored_span(c.dst, c.src, c.len);
  } else if (isZlib2) {
    zlib2_span(c.dst, c.src, c.len);
  } else if (isPngIdat) {
    png_idat_span(c.dst, c.src, c.len);
  } else if (isPngZlib) {
    png_zlib_span(c.dst, c.src, c.len);
  } else if (isPngZlib2) {
    png_zlib2_span(c.dst, c.src, c.len);
  } else if (isPngZlibSplit) {
    png_zlib_split_span(c.dst, c.src, c.len);
  } else if (isPngZlib3) {
    png_zlib3_span(c.dst, c.src, c.len);
  } else if (isPngZlib4) {
    png_zlib4_span(c.dst, c.src, c.len);
  } else if (isPngImageZlib) {
    png_image_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageFilter1Zlib) {
    png_image_filter1_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageFilter3Zlib) {
    png_image_filter3_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageFilter2Rows2Zlib) {
    png_image_filter2_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageSubUpRows2Zlib) {
    png_image_sub_up_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageSubAvgRows2Zlib) {
    png_image_sub_avg_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageUpPaethRows2Zlib) {
    png_image_up_paeth_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageSubPaethRows2Zlib) {
    png_image_sub_paeth_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageUpAvgRows2Zlib) {
    png_image_up_avg_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageAvgPaethRows2Zlib) {
    png_image_avg_paeth_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageSubSubRows2Zlib) {
    png_image_sub_sub_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isPngImageAvgAvgRows2Zlib) {
    png_image_avg_avg_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isReverseRows2) {
    const reverseDispatch = { png_image_up_sub_rows2_zlib: png_image_up_sub_rows2_zlib_span, png_image_avg_sub_rows2_zlib: png_image_avg_sub_rows2_zlib_span, png_image_avg_up_rows2_zlib: png_image_avg_up_rows2_zlib_span, png_image_paeth_sub_rows2_zlib: png_image_paeth_sub_rows2_zlib_span, png_image_paeth_up_rows2_zlib: png_image_paeth_up_rows2_zlib_span, png_image_paeth_avg_rows2_zlib: png_image_paeth_avg_rows2_zlib_span };
    reverseDispatch[c.input](c.dst, c.src, c.len);
  } else if (isPngImagePaethPaethRows2Zlib) {
    png_image_paeth_paeth_rows2_zlib_span(c.dst, c.src, c.len);
  } else if (isCustom) {
    const entry = instance.instance.exports[c.entry];
    if (c.previous !== undefined) {
      entry(c.dst, c.src, c.prev, c.len);
    } else {
      entry(c.dst, c.src, c.len);
    }
  } else {
    copy(c.dst, c.src, c.len);
  }
  if (mem.some((value, index) => value !== expectedMemory[index])) {
    throw new Error(`unexpected linear-memory effect in ${JSON.stringify(c)}`);
  }
  const output = restored(c.dst, c.prior_output);
  result.push(isUp ? { output, previous: restored(c.prev, c.previous) } : { output });
}
console.log(JSON.stringify(result));
