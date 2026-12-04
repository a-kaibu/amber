#!/usr/bin/env node
import { readFileSync } from "node:fs";

const SCHEMA = "amber-wasi-stdout-engine-v2";
const MODULE = "wasi_snapshot_preview1";

function hex(bytes) {
  return Buffer.from(bytes).toString("hex");
}

function fail(message) {
  throw new Error(message);
}

function u32(value, name) {
  if (!Number.isInteger(value)) fail(`${name} is not an i32`);
  return value >>> 0;
}

function within(size, offset, length, what) {
  if (!Number.isInteger(length) || length < 0 || offset > size || length > size - offset) {
    fail(`${what} is outside linear memory`);
  }
}

function overlaps(a, alen, b, blen) {
  return alen !== 0 && blen !== 0 && a < b + blen && b < a + alen;
}

function memoryMutations(before, after) {
  const changes = [];
  let at = 0;
  while (at < before.length) {
    if (before[at] === after[at]) {
      at += 1;
      continue;
    }
    const start = at;
    while (at + 1 < before.length && before[at + 1] !== after[at + 1]) at += 1;
    const end = at + 1;
    changes.push({
      offset: start,
      length: end - start,
      before_hex: hex(before.slice(start, end)),
      after_hex: hex(after.slice(start, end)),
    });
    at = end;
  }
  return changes;
}

async function run() {
  const [artifact, errnoText = "0"] = process.argv.slice(2);
  if (!artifact) fail("usage: node tests/wasi-runner.mjs ARTIFACT [ERRNO]");
  if (!/^\d+$/.test(errnoText)) fail("controlled errno must be a valid WASI Preview1 errno tag in 0..=76");
  const errno = Number(errnoText);
  if (errno > 76) fail("controlled errno must be a valid WASI Preview1 errno tag in 0..=76");

  const bytes = readFileSync(artifact);
  const module = new WebAssembly.Module(bytes);
  const imports = WebAssembly.Module.imports(module);
  if (
    imports.length !== 1 ||
    imports[0].module !== MODULE ||
    imports[0].name !== "fd_write" ||
    imports[0].kind !== "function"
  ) {
    fail("module imports differ from the singleton WASI fd_write profile");
  }
  const exportNames = WebAssembly.Module.exports(module).map((entry) => entry.name).sort();
  if (exportNames.join(",") !== "_start,memory") {
    fail("module exports differ from _start and memory");
  }

  let memory = null;
  const events = [];
  const fdWrite = (fdIn, iovsIn, iovsLenIn, nwrittenIn) => {
    if (!memory) fail("fd_write called before memory export was available");
    const fd = u32(fdIn, "fd");
    const iovs = u32(iovsIn, "iovs");
    const iovsLen = u32(iovsLenIn, "iovs_len");
    const nwritten = u32(nwrittenIn, "nwritten");
    const size = memory.buffer.byteLength;
    const view = new DataView(memory.buffer);

    const tableLength = iovsLen * 8;
    if (tableLength > size) fail("iovec table length overflows the memory");
    within(size, iovs, tableLength, "iovec table");
    within(size, nwritten, 4, "nwritten cell");
    if (overlaps(iovs, tableLength, nwritten, 4)) {
      fail("nwritten cell overlaps the iovec table");
    }

    const iovecs = [];
    const ranges = [];
    for (let index = 0; index < iovsLen; index += 1) {
      const at = iovs + index * 8;
      const buf = view.getUint32(at, true);
      const bufLen = view.getUint32(at + 4, true);
      within(size, buf, bufLen, `iovec ${index} payload`);
      if (overlaps(buf, bufLen, nwritten, 4)) {
        fail(`iovec ${index} payload overlaps the nwritten cell`);
      }
      if (overlaps(buf, bufLen, iovs, tableLength)) {
        fail(`iovec ${index} payload overlaps the iovec table`);
      }
      for (const [other, otherLen, otherIndex] of ranges) {
        if (overlaps(buf, bufLen, other, otherLen)) {
          fail(`iovec ${index} payload overlaps iovec ${otherIndex}`);
        }
      }
      ranges.push([buf, bufLen, index]);
      iovecs.push({ buf, buf_len: bufLen });
    }

    const parts = iovecs.map(({ buf, buf_len }) =>
      new Uint8Array(memory.buffer.slice(buf, buf + buf_len))
    );
    const payloadLength = parts.reduce((total, part) => total + part.length, 0);
    const payload = Buffer.concat(parts.map((part) => Buffer.from(part)));
    const beforeNwritten = new Uint8Array(memory.buffer.slice(nwritten, nwritten + 4));
    // A failing host call is modelled conservatively as not writing the count.
    // Delivery or completion is not claimed even for errno zero.
    if (errno === 0) view.setUint32(nwritten, payloadLength, true);
    const afterNwritten = new Uint8Array(memory.buffer.slice(nwritten, nwritten + 4));
    events.push({
      module: MODULE,
      field: "fd_write",
      fd,
      iovs,
      iovs_len: iovsLen,
      nwritten,
      iovecs,
      payload_hex: hex(payload),
      nwritten_before_hex: hex(beforeNwritten),
      nwritten_after_hex: hex(afterNwritten),
    });
    return errno;
  };

  // The import environment is deliberately singleton-shaped: no proc_exit,
  // args, environ, clocks, randomness, poll, or other file descriptors exist.
  const importObject = Object.freeze({
    [MODULE]: Object.freeze({ fd_write: fdWrite }),
  });
  const instance = await WebAssembly.instantiate(module, importObject);
  memory = instance.exports.memory;
  if (!(memory instanceof WebAssembly.Memory) || typeof instance.exports._start !== "function") {
    fail("instantiated exports have the wrong types");
  }

  const before = new Uint8Array(memory.buffer.slice(0));
  let termination = "return";
  let trapMessage = null;
  try {
    instance.exports._start();
  } catch (error) {
    if (!(error instanceof WebAssembly.RuntimeError)) throw error;
    termination = "trap";
    trapMessage = error.message;
  }
  const after = new Uint8Array(memory.buffer);
  if (before.byteLength !== after.byteLength) {
    fail("linear memory size changed during the fixed WASI stdout profile");
  }
  if (events.length !== 1) fail(`expected exactly one fd_write event, saw ${events.length}`);

  const expectedTermination = errno === 0 ? "return" : "trap";
  if (termination !== expectedTermination) {
    fail(`expected termination ${expectedTermination} for errno ${errno}, observed ${termination}`);
  }

  const mutations = memoryMutations(before, after);
  const cell = events[0].nwritten;
  const footprint = errno === 0 ? [{ offset: cell, length: 4 }] : [];
  const outside = mutations.filter(({ offset, length }) =>
    footprint.length === 0 || offset < cell || offset + length > cell + 4
  );
  if (outside.length !== 0) {
    fail("memory mutation footprint exceeds the nwritten cell");
  }

  return {
    schema: SCHEMA,
    test: "passed",
    supplied_imports: [{ module: MODULE, field: "fd_write" }],
    events,
    errno,
    termination,
    trap_message: trapMessage,
    output_delivery: "not_claimed",
    memory_mutations: mutations,
    memory_mutation_footprint: footprint,
  };
}

try {
  const result = await run();
  process.stdout.write(`${JSON.stringify(result)}\n`);
} catch (error) {
  process.stdout.write(JSON.stringify({
    schema: SCHEMA,
    test: "failed",
    error: error instanceof Error ? error.message : String(error),
  }) + "\n");
  process.exitCode = 1;
}
