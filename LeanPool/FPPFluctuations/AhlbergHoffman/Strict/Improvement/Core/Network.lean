/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge

/-!
# Canonical intersections of transverse road copies, lattice rounding and the grid of roads

Source: `found:lem-network` (Part V, Lemma 4.1 and Section 4.1): two prepared roads of the two types
whose nominal lines cross at
`o`; with `δ = 2r`, the canonical common vertex is the first vertex occurrence on the `A`-road whose
nominal
parameter is within `3δ = 6r` of its crossing parameter and which is also a vertex occurrence of the
`B`-road with
nominal parameter within `6r` of its crossing parameter, then the first such matching occurrence on
the `B`-road.

Grid (Part V, Sections 5 and 7.1): `A`-roads on `ξ₂ = j` (origin `jB`) and `B`-roads on `ξ₁ = i`
(origin `iA + φB` at the
prescribed phase `φ`), each with its own label. Microscopic origins are the coordinatewise floors of
`n` times the
scaled origins; on the divisible scales used by the paper ("choose `n` divisible enough for every
displacement used",
Part V, Section 5) the rounding is exact.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The nominal parameter of a copy at the point `o` of its nominal line (scaled space): the
`ξ₁`-coordinate of
`o - shift/n` for an `A`-copy and its `ξ₂`-coordinate for a `B`-copy. -/
noncomputable def copyParameterAt (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (o : Plane) : ℝ :=
  abCoord g (o - (1 / (n : ℝ)) • toPlane c.shift) (cond c.isB 1 0)

open Classical in
/-- The canonical common vertex of an `A`-copy `cA` and a `B`-copy `cB` near the scaled point `o`
(Part V, Section 4.1), as the
pair of occurrence indices `(kA, kB)`: `kA` is the least occurrence index of `cA` whose nominal
  parameter is within
`6r` (`r = s/1000`) of the crossing parameter and whose vertex is a vertex occurrence of `cB` with
  nominal parameter
within `6r` of its crossing parameter; `kB` is the least such occurrence index of `cB`. `none` if
  there is no such
pair. -/
noncomputable def crossingVertex (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane)
    (x : World π.U Λ) : Option (ℤ × ℤ) :=
  let pA := copyWalk π cA x
  let pB := copyWalk π cB x
  let tA := copyParameterAt g n cA o
  let tB := copyParameterAt g n cB o
  let r : ℝ := (g.s : ℝ) / 1000
  let okB : ℤ → ℤ → Prop := fun kA kB => pB.val.1 kB = pA.val.1 kA ∧ |pB.val.2 kB - tB| ≤ 6 * r
  let okA : ℤ → Prop := fun kA => |pA.val.2 kA - tA| ≤ 6 * r ∧ ∃ kB, okB kA kB
  if ∃ kA, okA kA then
    let kA := sInf {k | okA k}
    some (kA, sInf {k | okB kA k})
  else none

/-- The lattice point whose coordinates are the floors of those of `x` (microscopic rounding of an
origin).
-/
noncomputable def latticeFloor (x : Plane) : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)

/-- The row spacing `σ = s/8000` (`phase:cycle`, Part V, (5.1)). -/
noncomputable def rowSpacing (g : RoadGeometry f) : ℝ := (g.s : ℝ) / 8000

/-- The grid road with label `ℓ` at phase `φ` (Part V, Sections 5 and 7): label `(false, j)` is the
`A`-road with origin `jB`,
label `(true, i)` the `B`-road with origin `iA + φB`. -/
noncomputable def gridRoad (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (ℓ : Bool × ℤ) : RoadCopy (Bool ×
ℤ) :=
  if ℓ.1 then ⟨true, latticeFloor ((n : ℝ) • ((ℓ.2 : ℝ) • directionA g + φ • directionB g)), ℓ⟩
  else ⟨false, latticeFloor ((n : ℝ) • ((ℓ.2 : ℝ) • directionB g)), ℓ⟩

end AhlbergHoffman.Strict.Improvement
