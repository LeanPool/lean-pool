#!/usr/bin/env node
// Build minimal Lean files from a generated exposition site, exactly as the
// browser does (same builder module). Used by the verification harness
// (python -m lean_pool.exposition.verify).
//
// Usage: node build-minimal.mjs <site-dir> <repo-root> <project>
//          <decl-name> <out-file> [<decl-name> <out-file>]...
// Exit codes: 0 built, 2 declaration not found, 3 build error.
//
// Several targets share one parse of the project's data, which can take longer
// than building a file. A target that fails then leaves no file and does not
// stop the others; run it alone for its own exit code and message.
import fs from "node:fs";
import path from "node:path";
import zlib from "node:zlib";
import { createRequire } from "node:module";

const argv = process.argv.slice(2);
if (argv.length < 5 || argv.length % 2 === 0 || !argv[4]) {
  console.error(
    "usage: build-minimal.mjs <site-dir> <repo-root> <project>"
    + " <decl-name> <out-file> [<decl-name> <out-file>]...");
  process.exit(3);
}
const [siteDir, repoRoot] = [path.resolve(argv[0]), path.resolve(argv[1])];
const project = argv[2];

const require = createRequire(import.meta.url);
const builder = require(
  path.join(repoRoot, "python/lean_pool/exposition/static/assets/minimal.js"));

const shard = JSON.parse(zlib.gunzipSync(
  fs.readFileSync(path.join(siteDir, "data/projects", `${project}.json.gz`))));

function findTarget(declName) {
  const target = shard.decls.findIndex(
    (d) => d.name === declName || d.full === declName);
  if (target >= 0) return target;
  // Card names sometimes carry an extra namespace prefix; suffix-match.
  return shard.decls.findIndex((d) => declName.endsWith(`.${d.name}`)
    || d.name.endsWith(`.${declName}`));
}

const moduleBytes = {};
function readModule(index) {
  if (moduleBytes[index] === undefined) {
    const file = path.join(repoRoot, ...shard.modules[index].split("."));
    moduleBytes[index] = fs.readFileSync(`${file}.lean`);
  }
  return moduleBytes[index];
}

// Returns undefined once the file is written, else why it was not.
function buildTarget(declName, outFile) {
  const target = findTarget(declName);
  if (target < 0) {
    return { code: 2, message: `declaration not found in ${project}: ${declName}` };
  }
  // Each target gets its own `sources`, as in a run of its own: what is absent
  // from it decides how many rounds the build needs, and the rounds are limited.
  const sources = {};
  const loadModule = (index) => { sources[index] = readModule(index); };
  builder.coneIds(shard, target).modules.forEach(loadModule);

  let result = builder.build(shard, sources, target);
  for (let round = 0; result.pending && round < 4; round++) {
    result.pending.forEach(loadModule);
    result = builder.build(shard, sources, target);
  }
  if (result.pending) {
    return { code: 3, message: `unresolved module sources for ${declName}` };
  }

  fs.mkdirSync(path.dirname(outFile), { recursive: true });
  // Renamed into place, so a killed process never leaves half a file.
  fs.writeFileSync(`${outFile}.partial`, result.text);
  fs.renameSync(`${outFile}.partial`, outFile);
  console.log(
    `${project}/${declName}: ${result.declarationCount} decls, `
    + `${result.moduleCount} modules, ${(result.text.length / 1024).toFixed(1)} KB`);
  return undefined;
}

// Without the handler an exception ends the process with Node's own report,
// which names the line that threw.
function buildTargetOrContinue(declName, outFile) {
  try {
    return buildTarget(declName, outFile);
  } catch (error) {
    return { code: 3, message: `${declName}: ${error.stack}` };
  }
}

const build = argv.length === 5 ? buildTarget : buildTargetOrContinue;
for (let i = 3; i < argv.length; i += 2) {
  const failure = build(argv[i], argv[i + 1]);
  if (failure) {
    console.error(failure.message);
    process.exitCode = failure.code;
  }
}
