/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateReplay
import Lean.Elab.Tactic.Omega -- shake: keep

/-!
# Regenerating the Gerver area grid

The generator evaluates `ttZ` and `AreaReplay.trigMagnitudes` directly. It splits each
index range at its midpoint to emit balanced lookup trees. The equality proofs in
`AreaCertificateGrid.lean` check the generated values in the kernel.

From the repository root, build
`LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateGridGenerator`.
Put this driver in a scratch directory on the work disk.

```lean
import LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateGridGenerator

def main : IO Unit :=
  IO.print MovingSofa.GerverAreaCert.AreaGrid.Generator.render
```

With `scratch` set to the driver's directory, regenerate and compare the source.

```sh
lake env lean --root="$scratch" --run "$scratch/Generate.lean" \
  > "$scratch/AreaCertificateGridValues.lean"
grid=LeanPool/MovingSofa/Development/Geometry/Foundations/AreaCertificateGridValues.lean
diff -u "$grid" "$scratch/AreaCertificateGridValues.lean"
```

After changing the recurrence, replace the values module with the generated copy and build
`LeanPool.MovingSofa.Imports`. If the grid size changes, update the checked index ranges in
`AreaCertificateGrid.lean` as well.
-/

public section

namespace MovingSofa.GerverAreaCert.AreaGrid.Generator

private def renderTree (angle : Nat → SI) (first stop : Nat) (indent : String) : String :=
  if stop ≤ first + 1 then
    let (sine, cosine) := AreaReplay.trigMagnitudes (angle first)
    s!"{indent}(⟨{sine.lo}, {sine.hi}⟩,\n{indent}  ⟨{cosine.lo}, {cosine.hi}⟩)\n"
  else
    let middle := first + (stop - first) / 2
    let childIndent := indent ++ "  "
    s!"{indent}bif Nat.blt index {middle} then\n" ++
      renderTree angle first middle childIndent ++
      s!"{indent}else\n" ++ renderTree angle middle stop childIndent
termination_by stop - first
decreasing_by all_goals omega

private def renderTable (name : String) (count : Nat) (angle : Nat → SI) : String :=
  s!"def {name} (sample : Fin {count}) : SI × SI :=\n" ++
    "  let index := sample.val\n" ++ renderTree angle 0 count "  "

/-- Render the complete Lean source of the generated trigonometric tables. -/
def render : String :=
  "/-\nCopyright (c) 2026 OpenAI. All rights reserved.\n" ++
  "Released under Apache 2.0 license as described in the file LICENSE.\n" ++
  "Authors: OpenAI\n-/\nmodule\n\n" ++
  "public import LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateInputs\n\n" ++
  "/-!\n# Generated values for the Gerver area grid\n\n" ++
  "Regenerate this module with the driver in `AreaCertificateGridGenerator.lean`.\n-/\n\n" ++
  "@[expose] public section\n\nnamespace MovingSofa.GerverAreaCert.AreaGrid\n\n" ++
  "/-- Exact sine and cosine intervals at the grid points. -/\n" ++
  renderTable "pointValues" (5 * NN + 1) ttZ ++ "\n" ++
  "/-- Exact sine and cosine intervals across adjacent grid spans. -/\n" ++
  renderTable "spanValues" (5 * NN) (fun index => ⟨(ttZ index).lo, (ttZ (index + 1)).hi⟩) ++
  "\nend MovingSofa.GerverAreaCert.AreaGrid\n"

end MovingSofa.GerverAreaCert.AreaGrid.Generator
