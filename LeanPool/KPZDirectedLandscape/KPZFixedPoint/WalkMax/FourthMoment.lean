/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.Independent
import Mathlib.MeasureTheory.Integral.Pi

/-! Polynomial moments of the geometric walk and the fourth-moment expansion. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem centeredStep_memLp_four : MemLp centeredStep 4 geometricStep := by
  apply (integrable_norm_rpow_iff measurable_centeredStep.aestronglyMeasurable
    (by norm_num) (by simp)).mp
  have hab (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  have h4 : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4]
  simp_rw [Real.rpow_natCast, Real.norm_eq_abs, hab]
  exact geometricStep_moments.2.2.2.2.2.2

theorem geometricWalk_memLp_four (n k : ℕ) :
    MemLp (fun w : Fin n → ℕ => geometricWalk w k) 4 (geometricSteps n) := by
  classical
  unfold geometricWalk
  apply memLp_finsetSum
  intro i _
  split_ifs
  · exact centeredStep_memLp_four.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => geometricStep) i)
  · exact memLp_const _

private theorem integrable_pow_le_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 4 μ) {p : ℕ} (hp : p ≤ 4) :
    Integrable (fun x => f x ^ p) μ := by
  apply Integrable.mono' (integrable_norm_pow_of_le hf.aestronglyMeasurable hp
    (hf.integrable_norm_pow' (p := 4))) (hf.aestronglyMeasurable.pow _)
  exact Eventually.of_forall fun x => (norm_pow (f x) p).le

theorem geometricWalk_pow_integrable (n k : ℕ) {p : ℕ} (hp : p ≤ 4) :
    Integrable (fun w => geometricWalk w k ^ p) (geometricSteps n) :=
  integrable_pow_le_four (geometricWalk_memLp_four n k) hp

private theorem walk_terminal_mean (n : ℕ) :
    (∫ w, geometricWalk w n ∂geometricSteps n) = 0 := by
  simp_rw [geometricWalk_full]
  have hi (i : Fin n) : Integrable (fun w : Fin n → ℕ => centeredStep (w i)) (geometricSteps n) :=
    (measurePreserving_eval (fun _ : Fin n => geometricStep) i).integrable_comp_of_integrable
      geometricStep_moments.2.2.1
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  have hp : MeasurePreserving (Function.eval i) (geometricSteps n) geometricStep :=
    measurePreserving_eval (fun _ : Fin n => geometricStep) i
  change (∫ w, centeredStep (Function.eval i w) ∂geometricSteps n) = 0
  rw [← integral_map hp.measurable.aemeasurable measurable_centeredStep.aestronglyMeasurable,
    hp.map_eq, geometricStep_moments.2.2.2.1]

private theorem walk_fourth_succ (n : ℕ) :
    (∫ w, geometricWalk w (n + 1) ^ 4 ∂geometricSteps (n + 1)) =
      (∫ j, centeredStep j ^ 4 ∂geometricStep) + 24 * (n : ℝ) +
        ∫ w, geometricWalk w n ^ 4 ∂geometricSteps n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0
  have he : MeasurePreserving e (geometricSteps (n + 1)) (geometricStep.prod (geometricSteps n)) :=
    measurePreserving_piFinSuccAbove _ _
  let μ := geometricStep.prod (geometricSteps n)
  let A (p : ℕ) (v : ℕ × (Fin n → ℕ)) := centeredStep v.1 ^ p * geometricWalk v.2 n ^ (4 - p)
  have hA (p : ℕ) (hp : p ≤ 4) : Integrable (A p) μ :=
    (integrable_pow_le_four centeredStep_memLp_four hp).mul_prod
      (geometricWalk_pow_integrable n n (Nat.sub_le ..))
  have hM (p : ℕ) : (∫ v, A p v ∂μ) =
      (∫ j, centeredStep j ^ p ∂geometricStep) *
        ∫ w, geometricWalk w n ^ (4 - p) ∂geometricSteps n :=
    integral_prod_mul (fun j => centeredStep j ^ p) (fun w => geometricWalk w n ^ (4 - p))
  have hsplit (w : Fin (n + 1) → ℕ) :
      geometricWalk w (n + 1) = centeredStep (e w).1 + geometricWalk (e w).2 n := by
    simp only [geometricWalk_full, Fin.sum_univ_succ]
    rfl
  calc
    _ = ∫ v, (centeredStep v.1 + geometricWalk v.2 n) ^ 4 ∂μ := by
      rw [← he.integral_comp']
      simp only [hsplit]
    _ = ∫ v, A 4 v + 4 * A 3 v + 6 * A 2 v + 4 * A 1 v + A 0 v ∂μ := by
      apply integral_congr_ae
      filter_upwards with v
      dsimp [A]
      ring
    _ = _ := by
      have h0 := hA 0 (by decide)
      have h1 := (hA 1 (by decide)).const_mul 4
      have h2 := (hA 2 (by decide)).const_mul 6
      have h3 := (hA 3 (by decide)).const_mul 4
      have h4 := hA 4 (by decide)
      change (∫ v, ((((A 4 + (fun x => 4 * A 3 x)) + (fun x => 6 * A 2 x)) +
        (fun x => 4 * A 1 x)) + A 0) v ∂μ) = _
      rw [integral_add' (((h4.add h3).add h2).add h1) h0,
        integral_add' ((h4.add h3).add h2) h1, integral_add' (h4.add h3) h2, integral_add' h4 h3]
      simp only [integral_const_mul, hM, Nat.reduceSub, pow_zero, pow_one, integral_const,
        probReal_univ, smul_eq_mul, one_mul, mul_one, walk_terminal_mean,
          geometricWalk_secondMoment,
        geometricStep_moments.2.2.2.1, geometricStep_moments.2.2.2.2.2.1]
      ring

theorem geometricWalk_fourth_moment (n : ℕ) :
    (∫ w, geometricWalk w n ^ 4 ∂geometricSteps n) =
      (n : ℝ) * (∫ j, centeredStep j ^ 4 ∂geometricStep) + 12 * (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp [geometricWalk_full]
  | succ n ih =>
      rw [walk_fourth_succ, ih, Nat.cast_succ]
      ring

end KPZDirectedLandscape.KPZFixedPoint
