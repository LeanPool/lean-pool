/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.ConfigEnergyTriangularLattice
public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.DivTwoPiTriangularEnergyLeNeutralEnergy
public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.ExistsJelliumEnergyEqNeutralEnergy
public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.TriangularFieldSpec
public import LeanPool.SandierSerfaty.Statements.Sphere.Theorems.SphereLogEnergyAsymptotics
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.ExistsUniqueIsTorusPotential
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.MulTriangularEnergyLeTorusEnergy
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.TendstoTorusEnergy
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.TorusDomainSpec
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.TorusPotentialSpec
public import LeanPool.SandierSerfaty.Statements.Whole.Theorems.PaperTriangularFieldSpec
public import LeanPool.SandierSerfaty.Statements.Whole.Theorems.TendstoPunctureFunctional
public import LeanPool.SandierSerfaty.Statements.Whole.Theorems.TriangularEnergyLeWholeEnergy

/-!
# Triangular minimality for planar Coulomb renormalized energy

Source: url:https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Triangular-minimality-for-planar-Coulomb-renormalized-energy-September-23-2026/paper.pdf
Authors: Scott Armstrong, Sylvia Serfaty
Status: verified
Main declarations: `SandierSerfaty.triangularEnergy_le_wholeEnergy`,
  `SandierSerfaty.paperTriangularField_spec`, `SandierSerfaty.mul_triangularEnergy_le_torusEnergy`,
  `SandierSerfaty.div_two_pi_triangularEnergy_le_neutralEnergy`,
  `SandierSerfaty.sphereLogEnergy_asymptotics`
Tags: Coulomb-energy, jellium, crystallization, logarithmic-potential, certified-numerics
MSC: 82B05, 52C15, 31A05, 35Q56
-/

/-!
This development formalizes the planar Coulomb energy lower bound and the associated jellium and
spherical logarithmic energy results. It retains the periodic potential, screening argument, and
kernel-checked interval certificate used in the square-torus estimate. The field and
configuration energy normalizations come from Definitions 11.4 and 11.6 of Serfaty's
[Lectures on Coulomb and Riesz Gases](https://arxiv.org/html/2407.21194v1#Ch11.S2.SS2).
The global jellium results follow from the preprint's Theorem 1.2 by screening.

The source includes contributions by Scott Armstrong and Sylvia Serfaty. The two
arithmetic modules credit Zohar Komargodski. The Lean proofs were written by AI agents
under the upstream authors' supervision.

## Rebuilding the certificate source

The pinned upstream tree contains the output of its untrusted `CertGen` program and the
hand-written checks that tie the numerical shards together. Lean Pool keeps only the certificate
modules in the theorem import closure. The conversion delta records the import prefix, literal
packing, generated declaration names, smaller proof shards and the proof repairs.

The following script takes the pinned upstream output from Git and applies that delta. Save it
as a shell script and run it from a Lean Pool checkout containing this project, with a local clone
of `scottnarmstrong/TriangularMinimality` as its first argument. Pass `--regenerate` as the second
argument to run both generator modes at the pinned revision. The script verifies each emitted
file against the pinned source before applying the delta. A previous generator run's output
directories can also be passed after the clone argument.

The script compares the rebuilt tree byte for byte and checks the packed integers and the
regrouped grid and coefficient proofs against upstream. It leaves the patch and all trees in
the scratch directory. The delta comes from the two Git trees, which avoids storing another
copy of the literal tables.

```bash
set -euo pipefail

upstream=$(realpath "$1") # A clone of scottnarmstrong/TriangularMinimality.
upstream_commit=cfb166a41ae363e0f6126ba360b6c499d4db78fa
pool_commit=$(git rev-parse HEAD)
source_path=SandierSerfaty/CertData
scratch=$(mktemp -d)
generated=()
if [[ ${2:-} == --regenerate ]]; then
  git clone -q --shared --no-checkout "$upstream" "$scratch/generator"
  git -C "$scratch/generator" switch -q --detach "$upstream_commit"
  mkdir "$scratch/basic" "$scratch/box"
  (
    cd "$scratch/generator"
    export LEAN_NUM_THREADS=2
    env -u CERTGEN_BOX lake exe certgen "$scratch/basic" 180 8 --quick
    CERTGEN_BOX='--emit threads=2' lake exe certgen "$scratch/box" --quick
  )
  generated=("$scratch/basic/$source_path" "$scratch/box/$source_path")
else
  for output in "${@:2}"; do
    generated+=("$(realpath "$output")/$source_path")
  done
fi
mkdir "$scratch/pinned" "$scratch/ported"

git -C "$upstream" archive "$upstream_commit" "$source_path" |
  tar -xf - -C "$scratch/pinned" --strip-components=2
git archive "$pool_commit" "LeanPool/$source_path" |
  tar -xf - -C "$scratch/ported" --strip-components=3

cd "$scratch"
git diff --no-index --no-renames --binary -- pinned ported > certificate.patch ||
  test "$?" -eq 1
cp -R pinned rebuilt
for output in "${generated[@]}"; do
  test -d "$output"
  copied=0
  while IFS= read -r -d '' source; do
    relative=${source#"$output"/}
    cmp "$source" "pinned/$relative"
    cp "$source" "rebuilt/$relative"
    ((++copied))
  done < <(find "$output" -name '*.lean' -print0)
  test "$copied" -gt 0
done
git -C rebuilt apply --check -p2 ../certificate.patch
git -C rebuilt apply -p2 ../certificate.patch
diff -qr rebuilt ported
python3 - "$scratch/pinned" "$scratch/rebuilt" <<'PY'
from pathlib import Path
import re
import sys

original, rebuilt = map(Path, sys.argv[1:])
hex_literal = re.compile(r"\b0x([0-9a-fA-F]+)\b")
packed_literal = re.compile(r"hexadecimalNat\s*\[([\s0-9a-fA-F\",]+)\]")
fragment = re.compile(r'"([0-9a-fA-F]+)"')
count = 0
for source in original.rglob("*.lean"):
    same_path = rebuilt / source.relative_to(original)
    if not same_path.is_file():
        continue
    before = hex_literal.findall(source.read_text())
    if not before:
        continue
    expanded = packed_literal.sub(
        lambda match: "0x" + "".join(fragment.findall(match[1])), same_path.read_text()
    )
    after = hex_literal.findall(expanded)
    assert [int(value, 16) for value in before] == [int(value, 16) for value in after], (
        source
    )
    count += len(before)
print(f"Compared {count} original hexadecimal values.")

def checks(paths: list[Path], name: str) -> dict[str, str]:
    declarations = {}
    pattern = re.compile(rf"^theorem ({name})\b(.*?)(?=^theorem |^end |\Z)", re.M | re.S)
    for path in paths:
        for declaration, proof in pattern.findall(path.read_text()):
            assert declaration not in declarations, declaration
            declarations[declaration] = "".join(proof.split())
    return declarations

box = Path("Box/Both")
rows = r"(?:b_\d+_\d+|[on]_(?:row|blk)_\d+)"
before = checks(list((original / box).glob("*.lean")), rows)
after = checks(list((rebuilt / box).rglob("*.lean")), rows)
assert before == after, sorted(before.keys() ^ after.keys())[:10]
coefficients = Path("Coeff/B1")
parent = coefficients.with_suffix(".lean")
bounds = r"(?:rows_b1_\d+|fin_b1)"
before_coeff = checks([original / parent], bounds)
after_coeff = checks([rebuilt / parent, *(rebuilt / coefficients).glob("*.lean")], bounds)
assert before_coeff == after_coeff
print(f"Compared {len(before)} grid proofs and {len(before_coeff)} coefficient proofs.")
PY
printf 'Rebuilt CertData and its conversion patch in %s\n' "$scratch"
```

Replaying `lake build +LeanPool.SandierSerfaty.Imports` type-checks the result, including the
`decide +kernel` shards and the interval soundness proofs.
-/
