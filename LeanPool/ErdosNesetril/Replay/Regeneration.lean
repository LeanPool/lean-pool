/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

/-!
# Regenerating the Erdős–Nešetřil certificate literals

The formal proof uses the exact expanded certificate in the pinned Lean release.
The paper's separately published certificate merges redundant flag positions, so
its vectors have a different shape. The upstream `paper-checks` documentation
explains the map between the two representations.

The release is pinned at `2928ef5789f42bd9859f6dc562f6d54288f79431`.
Its `lake-manifest.json` supplies the URLs and hashes for six `enRelease` source
shards. The inputs are that root Git checkout and the six shard trees at the
pinned commits, unpacked under their manifest package names in one directory.
The third input is the port's `LeanPool/ErdosNesetril` directory. The fourth is
an output directory separate from the checkout.

The recipe follows imports from upstream `EN`, maps the mechanical name changes,
and keys each literal by its qualified declaration, reader and occurrence.
It skips quoted keyword spellings in the literal reader declarations.
The ported modules supply the declaration order, imports, proof templates and
formatting widths. Every encoded byte comes from the pinned source data. The
script rejects a missing, duplicate or changed value and compares every output
module byte-for-byte. This checks the literal port. The block 327 sorting checks materialize
closed input rows from verified Lean definitions during elaboration.
The ascending coefficient replays can combine equal keys during merging.
Their coefficient and support laws and the checked descending key order recover
the original collection equality. The kernel checks each derived row equality,
the positioned witnesses, ordered slices, exact coefficients and final residual
when it builds the replay. A new certificate with a different layout needs
corresponding edits to these Lean declarations and proofs.

The Python 3 recipe below takes `UPSTREAM SHARDS PORT OUTPUT` as arguments.

```python
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

OPERATORS = (rb'integerRow|sparseVector|replayRowKeys|replayRowMoves|replayRowPerms|'
             rb'patternRows|indexRows|packedPatterns|packedIndices|keyRows|singleRoutes|'
             rb'doubleRoutes|degreeTerms|degreeWitnesses')
LITERAL = re.compile(rb'(?<!")\b(?P<operator>' + OPERATORS +
                     rb')%\s+"(?P<payload>(?:[^"\\]|\\[\s\S])*)"')
EVENT = re.compile(rb'(?m)^(?:namespace (?P<namespace>[\w.]+)|end(?: (?P<end>[\w.]+))?\s*$|'
                   rb'(?:noncomputable )?section(?: [\w.]+)?\s*$|'
                   rb'(?:(?:noncomputable|private|protected|public|unsafe) )*'
                   rb'(?:def|theorem|lemma|abbrev) (?P<declaration>[^\s:(]+))')
NAMES = re.compile(rb'\b(?:PrefixCheck|ReplayPlan|Scan|WitnessPack)'
                   rb'(?:000_325|326_337|338_345|346_350)\b')
RENAMED = (
    (rb'vector(\d+)_(\d+)', rb'vector\1Entry\2'),
    (rb'vectorPart(\d+)_(\d+)', rb'vectorPart\1Batch\2'),
    (rb'codePart(\d+)_(\d+)', rb'codePart\1Batch\2'),
    (rb'group(\d+)_(\d+)', rb'group\1Mask\2'),
    (rb'x(\d+)_(\d+)_(\d+)', rb'x\1Mask\2At\3'),
    (rb'(canonicalTargetsOK|sharedTargetsOK|indexedTargetsOK)_seven', rb'\1Seven'),
)
GAP = re.compile(rb'\\\r?\n[ \t]*')

def decode(escaped):
    return GAP.sub(b'',escaped).replace(rb'\x3b', b';')

def records(source):
    events = iter(EVENT.finditer(source))
    event = next(events, None)
    scopes = []
    declaration = b''
    occurrences = Counter()
    for literal in LITERAL.finditer(source):
        while event and event.start() < literal.start():
            ns, decl = event['namespace'], event['declaration']
            if ns:
                scopes.append(ns)
            elif decl:
                names = [name for name in scopes if name] + [decl]
                declaration = NAMES.sub(lambda match: match[0].replace(b'_',b''), b'.'.join(names))
                for former, current in RENAMED:
                    declaration = re.sub(rb"\b" + former + rb"\b", current, declaration)
                occurrences.clear()
            elif event[0].startswith(b'end'):
                if scopes:
                    scopes.pop()
            else:
                scopes.append(None)
            event = next(events, None)
        operator = literal['operator']
        index = occurrences[operator]
        occurrences[operator] += 1
        yield (declaration,operator,index),literal

EXPECTED_REVISION = "2928ef5789f42bd9859f6dc562f6d54288f79431"
IMPORT = re.compile(rb"(?m)^(?:(?:meta|public|private) )*import (?:all )?([\w. ]+)")
FORMAT = re.compile(rb"\\\r?\n[ \t]*|\\x3b|[^\\]+")


def upstream_closure(upstream, sources):
    revision = subprocess.check_output(["git", "-C", upstream, "rev-parse", "HEAD"]).strip()
    assert revision.decode() == EXPECTED_REVISION
    packages = json.loads((upstream / "lake-manifest.json").read_bytes())["packages"]
    shards = [pin for pin in packages if pin["name"].startswith("enRelease")]
    assert len(shards) == 6
    for pin in shards:
        path = sources / pin["name"]
        if (path / ".git").exists():
            actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"])
            assert actual.decode().strip() == pin["rev"], path
    module_paths = {b"EN": upstream / "EN.lean"}
    for package in [upstream, *(sources / pin["name"] for pin in shards)]:
        assert (package / "LICENSE").is_file(), package
        for directory in ("EN", "ENReplay", "ENPalomar"):
            for path in sorted((package / directory).rglob("*.lean")):
                name = ".".join(path.relative_to(package).with_suffix("").parts).encode()
                if name in module_paths:
                    assert module_paths[name].read_bytes() == path.read_bytes(), name
                module_paths[name] = path
    seen = set()
    pending = [b"EN"]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        if name.split(b".")[0] not in (b"EN", b"ENReplay", b"ENPalomar"):
            continue
        path = module_paths[name]
        content = path.read_bytes()
        for line in IMPORT.findall(content):
            pending.extend(line.split())
        if name != b"ENPalomar.Solution":
            yield content


def format_payload(template, value):
    cursor = 0
    result = bytearray()
    for part in FORMAT.findall(template):
        if part == rb"\x3b":
            assert value[cursor:cursor + 1] == b";"
            result.extend(part)
            cursor += 1
        elif part.startswith(b"\\"):
            result.extend(part)
        else:
            result.extend(value[cursor:cursor + len(part)])
            cursor += len(part)
    assert cursor == len(value)
    return bytes(result)


def regenerate(source, dictionary, used):
    pieces = []
    start = 0
    for key, literal in records(source):
        left, right = literal.span("payload")
        pieces.extend((source[start:left], format_payload(literal["payload"], dictionary[key])))
        used[key] += 1
        start = right
    pieces.append(source[start:])
    return b"".join(pieces)


def main(upstream, shards, project, output):
    payloads = {}
    for content in upstream_closure(upstream, shards):
        for key, match in records(content):
            value = decode(match["payload"])
            assert key not in payloads, key
            payloads[key] = value
    used = Counter()
    fingerprint = hashlib.sha256()
    for path in sorted(project.rglob("*.lean")):
        source = path.read_bytes()
        regenerated = regenerate(source, payloads, used)
        assert regenerated == source, path
        relative = path.relative_to(project)
        destination = output / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(regenerated)
        fingerprint.update(relative.as_posix().encode() + b"\x00")
        fingerprint.update(hashlib.sha256(regenerated).digest())
    expected = Counter(payloads.keys())
    assert used == expected, (used - expected, expected - used)
    print(f"{used.total()} regenerated literals, module tree SHA-256 {fingerprint.hexdigest()}")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
```
-/
