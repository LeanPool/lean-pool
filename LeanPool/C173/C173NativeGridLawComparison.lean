/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeGridSecondMoment

/-! # C173 Native Grid Law Comparison -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace C173

noncomputable section

variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {K : ι → ι → ℝ} {T : ℝ}

omit [MeasurableSpace Ω] in
private theorem gridWeight_zero (v : ℕ → ℝ≥0) (Y : ℕ → Ω → (ι → ℝ)) (n : ℕ) :
    Call01.gridWeight 1 v (fun _ _ ↦ 0) Y n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => funext w; simp [Call01.gridWeight, Call01.weight, ih]

/-- The exact stopped tilted grid and the actual nonlinear realization have
the same start-and-increment rectangle probabilities. This compares their
native drivers directly, before identifying a continuous Wiener law. -/
theorem stopped_grid_rectangles_eq_native_target [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (path : GibbsQuarticPath P K 0 0 T) {a u R H : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hu : 0 ≤ u) (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x)
    (target : GibbsQuarticPath P' K (fun _ ↦ u) 0 T)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (h0 : t 0 = 0) (n : ℕ)
    (A : Set (ι → ℝ)) (B : ℕ → Set (ι → ℝ))
    (hA : MeasurableSet A) (hB : ∀ j, MeasurableSet (B j)) :
    let r := Call11.initialWeight path u
    let θ := fun j ↦ Call11.stoppedHeight path u R H (t j : ℝ) (t j).coe_nonneg
    let v := fun j ↦ t (j + 1) - t j
    let Y := fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))
    let Y' := fun j ↦ Call01.rawIncrement target (t j) (t (j + 1))
    (P.withDensity (Call01.gridWeight r v θ Y n))
      (Call01.gridEvent ((path.state 0) ⁻¹' A) v θ Y B n) =
      P' (Call01.gridEvent ((target.state 0) ⁻¹' A) v (fun _ _ ↦ 0) Y' B n) := by
  dsimp only
  have hstart : (P.withDensity (Call11.initialWeight path u)) ((path.state 0) ⁻¹' A) =
      P' ((target.state 0) ⁻¹' A) := by
    rw [← Measure.map_apply (path.state_measurable 0 le_rfl) hA,
      ← Measure.map_apply (target.state_measurable 0 le_rfl) hA,
      Call11.initialWeight_map path ha hT hu hco, target.state_initial.map_eq]
  have hA' : MeasurableSet[path.past (t 0)] ((path.state 0) ⁻¹' A) := by
    rw [h0, NNReal.coe_zero]
    exact path.adapted 0 le_rfl hA
  have hA'' : MeasurableSet[target.past (t 0)] ((target.state 0) ⁻¹' A) := by
    rw [h0, NNReal.coe_zero]
    exact target.adapted 0 le_rfl hA
  have href := (Call11.stopped_grid_with_doubled path (R := R) (τ := H)
    ha hT hu hco ht h0 n).1.2 ((path.state 0) ⁻¹' A) B hA' hB
  have hrt : Measurable[target.past (t 0)] (1 : Ω' → ℝ≥0∞) := measurable_const
  have hrt1 : P'.withDensity (1 : Ω' → ℝ≥0∞) univ = 1 := by simp
  have hθt (j : ℕ) : Measurable[target.past (t j)] (fun _ : Ω' ↦ (0 : ι → ℝ)) := measurable_const
  have htarget := (Call01.native_grid_rectangles target hT ht hrt hrt1 hθt n).2
    ((target.state 0) ⁻¹' A) B hA'' hB
  simp only [gridWeight_zero, withDensity_one] at htarget
  rw [href, hstart, htarget]

end
end C173
