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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access

/-!
# The joint cut bound (`links:joint-cut-bound`, `proof:links:extraction#p8`)

Source: Part V, Section 8.3, with `(access:cut-control)` (Part V, (7.5)) and the last paragraph of
Section 7 (Part V, Section 7.3): "With `a_n = β + n^ξ`, let
`b` be the lower corner of the mark cell and `W` the selected wall there. The bound
`|ψTilde_W(x; xBar)| ≤ a_n E_b`, `max_{|z - b|_∞ ≤ 4K} U_{z,W} ≤ E_b`
holds for every permitted datum, by `(access:cut-control)`." Here
`ψTilde_W(x; xBar) = ψ_W(xBar) + R_W(xBar, x)` (`(links:effective-gauge)`): the gauge
at the datum `xBar` plus the signed raw excess from `xBar` to the cut `x`; both occurrences lie in
the
longitudinal window `I` of the cut control
at `b` (`occurrenceWindow`, levels within `H + 6` of `b_∥`; a cut within `H_m + 1` of `b` and a
datum within nominal distance `3` of it
qualify). Deterministic, for every world, once `a_n > 0`: the cut control of the selected wall is at
least `a_n⁻¹ (sup_I |ψ| + sup_{I,I} |R|)`
and at least `max_{|z - b|_∞ ≤ 4K} U_{z,W}` by its definition (`cutControl`), and `cutExcess` is the
supremum over faces of the cut
control of the selected walls (`cutExcess_eq_iSup_selected`). The conclusion is in `ℝ≥0∞`
(`cutExcess` is `ℝ≥0∞`-valued).
The wall `W` is the selected wall of ANY face (the lemma `access:selected-cuts` says which face
occurs for the path at hand: `+ξ₁`, a `B`-wall).
Uses nothing but the definitions (`Core/Access.lean`). No dependencies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The effective gauge at a cut on the selected wall and the wall bounds are controlled by the cut
excess (Part V, Section 8.3).
-/
theorem jointCutBound
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (ap : AccessParams)
    (hap : 0 < ap.aₙ) (b : ℤ × ℤ) (face : Face) (x : World π.U (Bool × ℤ)) :
    (∀ u u' : ℝ,
      u ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x →
      u' ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x →
        ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u +
            signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u
              u'| ≤
          ENNReal.ofReal ap.aₙ * cutExcess π ap b x) ∧
    (∀ z ∈ chebyshevBall b (4 * ap.K),
      ENNReal.ofReal (wallBound π ap.S ap.rObs z (selectedWall π ap b face x) x) ≤ cutExcess π ap b
        x) := by
  have hcut : cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b (selectedWall π ap b face x) x ≤
      cutExcess π ap b x := by
    rw [cutExcess_eq_iSup_selected]
    exact le_iSup (fun face' => cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b
      (selectedWall π ap b face' x) x) face
  refine ⟨fun u u' hu hu' => ?_, fun z hz => ?_⟩
  · have hg : ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u| ≤
        ⨆ u ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x,
          ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u| :=
      le_iSup₂ (f := fun u (_ : u ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x) =>
        ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u|) u hu
    have hs : ENNReal.ofReal
          |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u
            u'| ≤
        ⨆ u ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x,
          ⨆ u' ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x,
            ENNReal.ofReal |signedExcess f.h n x.1
              (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u u'| :=
      le_iSup₂_of_le u hu (le_iSup₂ (f := fun u' (_ : u' ∈
        occurrenceWindow π ap.H b (selectedWall π ap b face x) x) => ENNReal.ofReal
          |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u
            u'|)
        u' hu')
    have hsum : ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u +
          signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u u'|
            ≤
        ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u| +
          ENNReal.ofReal
            |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u
              u'| :=
      (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le
    have hinv : ENNReal.ofReal ap.aₙ * ENNReal.ofReal ap.aₙ⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hap.le, mul_inv_cancel₀ hap.ne', ENNReal.ofReal_one]
    calc _ ≤ _ := hsum.trans (add_le_add hg hs)
      _ = ENNReal.ofReal ap.aₙ * (ENNReal.ofReal ap.aₙ⁻¹ * _) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal ap.aₙ * cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b
          (selectedWall π ap b face x) x := by
          gcongr
          exact le_add_self
      _ ≤ _ := by gcongr
  · refine le_trans ?_ hcut
    exact le_trans (le_iSup₂ (f := fun z (_ : z ∈ chebyshevBall b (4 * ap.K)) =>
      ENNReal.ofReal (wallBound π ap.S ap.rObs z (selectedWall π ap b face x) x)) z hz) le_self_add

end AhlbergHoffman.Strict.Improvement
