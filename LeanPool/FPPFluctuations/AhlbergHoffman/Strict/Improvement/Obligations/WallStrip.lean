/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux

/-!
# The tracking strip of a `B`-wall in `(A,B)` coordinates

Source: Part V, Section 8 ("Thus a `B`-wall stays within `2r` of its nominal line in the present
coordinates. Lattice-edge rounding errors are at most `2K_lat/n` in this norm
and are absorbed by taking `n` large.") with the tracking clause of Part V, Definition 3.2 (Part V,
Definition 3.2) and the preparation of copies (Part V, Section 3.2). Almost surely in the world,
every vertex occurrence `u` of the grid
road `W_j = gridRoad g n 0 (true, j)` (nominal line through `j A`, nominal parameter `t`) lies
within `2r + ε` of the nominal point in `(A,B)` coordinates: `|ξ₁ - j| ≤ 2r + ε` and
`|ξ₂ - t| ≤ 2r + ε` (`r = s/1000`; `|ξ|_∞ ≤ ‖frame ·‖/(1 - s) ≤ 2 ‖frame ·‖` for `s < 1/4`, Part V,
(3.4); the rounding of the origin by `latticeFloor`, error `O(K_lat/n)`, is the `ε`). For every
`ε > 0`, for `n` at least a threshold `N` (after `g`) and divisible by `q`. Used by `wallStep`,
`wallFinalSlice` and `wallSplitIndices` (`wallStep`, b, `wallSplitIndices`). Uses `prepare_law` and
`prepare_tracking` to transfer the almost sure tracking of the road rule to the prepared copies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Every vertex occurrence of a `B`-wall lies in its tracking strip (Part V, Section 8). -/
theorem wallStrip
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∀ ε : ℝ, 0 < ε → ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ (j : ℤ) (u : ℤ),
        |abPos g n ((copyWalk π (gridRoad g n 0 (true, j)) x).val.1 u) 0 - (j : ℝ)| ≤
            2 * ((g.s : ℝ) / 1000) + ε ∧
        |abPos g n ((copyWalk π (gridRoad g n 0 (true, j)) x).val.1 u) 1 -
            (copyWalk π (gridRoad g n 0 (true, j)) x).val.2 (u : ℝ)| ≤ 2 * ((g.s : ℝ) / 1000) + ε :=
              by
  intro ε hε
  refine ⟨1, ⟨⌈4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ε⌉₊ + 1, Nat.succ_pos _⟩, ?_⟩
  intro n _ hNn π
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hn : 4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ε ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ε)
    have h2 : ⌈4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ε⌉₊ + 1 ≤ (n : ℕ) := hNn
    have h3 : ((⌈4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  have hall := fun j : ℤ =>
    WallStripAux.ae_strip P F hPF p hp hMoment hAtom μ hμ f g ε hε n hn π j
  filter_upwards [ae_all_iff.2 hall] with x hx j u using hx j u

end AhlbergHoffman.Strict.Improvement
