/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.FreeEnergyLimits
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.FirstMeeting

/-! # Coincidences -/

@[expose] public section

/-!
# Positive-level coincidences

Z, `eq:spatial-TV-continuity`, and the coincidence extension in
`thm:multilevel-identity`. Compact density profiles supply the common
integrable majorant. Positive jump coordinates have no atoms.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOCY.BF.Identity

private theorem indicator_continuous (a t x : ℝ) (hne : t ≠ a - x) :
    ContinuousAt (fun u : ℝ => if a - u < t then (1 : ℝ) else 0) x := by
  by_cases h : a - x < t
  · have he : ∀ᶠ u : ℝ in 𝓝 x, a - u < t :=
      (continuous_const.sub continuous_id).continuousAt.eventually_lt_const h
    exact continuousAt_const.congr_of_eventuallyEq (he.mono fun u hu => ite_eq_left hu)
  · have ht : t < a - x := lt_of_le_of_ne (le_of_not_gt h) hne
    have he : ∀ᶠ u : ℝ in 𝓝 x, t < a - u :=
      (continuous_const.sub continuous_id).continuousAt.eventually_const_lt ht
    exact continuousAt_const.congr_of_eventuallyEq (he.mono fun u hu => ite_eq_right hu.not_gt)

/-- Moving entrance probabilities are continuous for each positive jump;
Z, `eq:spatial-TV-continuity`, and its atomless-coordinate consequence. -/
theorem entrance_continuous {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (j : Fin (n.val + 1)) (hj : j ≠ 0) (a : ℝ) :
    Continuous (fun x => ((Q M.val x 0) {γ | a - x < jump γ j}).toReal) := by
  let E := (polynomialBrownianEnvelope
    ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  let d (u : ℝ) (γ : JumpTimes n.val) :=
    normalization β n.val * weight β M.val.val u 0 γ / Z M.val u 0
  let b (u : ℝ) (γ : JumpTimes n.val) : ℝ := if a - u < jump γ j then 1 else 0
  have hb (u : ℝ) (γ : JumpTimes n.val) : |b u γ| ≤ 1 := by
    dsimp only [b]; split <;> norm_num
  have hbm (u : ℝ) : Measurable (b u) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_jump j)) measurable_const
      measurable_const
  have hformula (u : ℝ) : ((Q M.val u 0) {γ | a - u < jump γ j}).toReal =
      ∫ γ, b u γ * d u γ ∂reference β n.val := by
    have hset : MeasurableSet {γ : JumpTimes n.val | a - u < jump γ j} :=
      measurableSet_lt measurable_const (measurable_jump j)
    have he : b u = {γ : JumpTimes n.val | a - u < jump γ j}.indicator (fun _ => (1 : ℝ)) := by
      funext γ; rfl
    calc
      _ = ∫ γ, b u γ ∂Q M.val u 0 := by
        rw [he]
        exact (integral_indicator_one hset).symm
      _ = _ := (bounded_test_integral_Q M.val u 0 (b u) (hbm u) 1 (hb u)).2.2
  simp_rw [hformula]
  apply continuous_iff_continuousAt.mpr
  intro x
  let K : Compacts ℝ := ⟨Icc (x - 1) (x + 1), isCompact_Icc⟩
  let D := densityOn M.val E hE (polynomial_bound M) K 0
  have hD : Integrable (fun γ => ‖D γ‖) (reference β n.val) :=
    (integrable_densityOn M.val E hE (polynomial_bound M) K 0).norm
  have hnear : ∀ᶠ u : ℝ in 𝓝 x, u ∈ K :=
    Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)
  have hd (γ : JumpTimes n.val) : Continuous (fun u => d u γ) :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_H_start M.val.val 0 γ).const_mul β.val))).div
        (continuous_Z_of_polynomial M.val E hE (polynomial_bound M) 0)
        (fun u => (M.val.property u 0).2.ne')
  have hm (u : ℝ) : AEStronglyMeasurable (fun γ => b u γ * d u γ) (reference β n.val) :=
    ((hbm u).mul (by
      dsimp only [d, weight]
      exact (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_H M.val.val u 0).const_mul β.val))).div_const _
          |>.measurable)).aestronglyMeasurable
  have hdom : ∀ᶠ u : ℝ in 𝓝 x, ∀ᵐ γ ∂reference β n.val,
      ‖b u γ * d u γ‖ ≤ ‖D γ‖ := hnear.mono fun u hu => Eventually.of_forall fun γ => by
    have he : D γ ⟨u, hu⟩ = d u γ := by
      change normalization β n.val *
        (Real.exp (β.val * H M.val.val u 0 γ) * (Z M.val u 0)⁻¹) =
          normalization β n.val * Real.exp (β.val * H M.val.val u 0 γ) / Z M.val u 0
      ring
    calc
      ‖b u γ * d u γ‖ ≤ 1 * ‖d u γ‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb u γ) (norm_nonneg _)
      _ ≤ ‖D γ‖ := by rw [one_mul, ← he]; exact ContinuousMap.norm_coe_le_norm _ _
  have hne : ∀ᵐ γ ∂reference β n.val, jump γ j ≠ a - x := by
    have hac : reference β n.val ≪ (volume : Measure (JumpTimes n.val)) := by
      rw [reference_density_all]
      exact (withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous
    apply hac.ae_le
    have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simpa only [jump, hjv, ↓reduceDIte] using!
      Measure.ae_eval_ne (fun _ : Fin n.val => (volume : Measure ℝ))
        (⟨j.val - 1, by omega⟩ : Fin n.val) (a - x)
  exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hdom hD
    (hne.mono fun γ hγ => (indicator_continuous a _ x hγ).mul (hd γ).continuousAt)

/-- The entrance coefficient is continuous at all points except its
level-zero mark; Z, extension in `thm:multilevel-identity`. -/
theorem coefficient_continuousAt {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (k : Fin (n.val + 1)) (y x : ℝ)
    (hx : k = 0 → x ≠ y) : ContinuousAt (fun u => κ M.val k u y) x := by
  have hn : (Fin.last n.val : Fin (n.val + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at this
    exact n.ne_zero this
  have hanchor : Continuous (fun u => ((Q M.val u 0) {γ | -u < jump γ (Fin.last n.val)}).toReal)
    := by
    simpa only [zero_sub] using entrance_continuous M (Fin.last n.val) hn 0
  by_cases hk : k = 0
  · subst k
    have hxy := hx rfl
    have hhalf : ∀ᶠ u : ℝ in 𝓝 x, y ≠ u :=
      (eventually_ne_nhds hxy).mono fun u hu => Ne.symm hu
    have hcomp (u : ℝ) : ((Q M.val u 0) {γ | y - u < jump γ 0}).toReal =
        if y < u then 1 else 0 := by
      have : IsProbabilityMeasure (Q M.val u 0) := (Q_probability M.val u 0).2
      simp only [jump_zero]
      by_cases h : y < u
      · simp only [sub_neg, h, ofPred_true, measure_univ, ENNReal.toReal_one, ite_true]
      · simp only [sub_neg, h, ofPred_false, measure_empty, ENNReal.toReal_zero, ite_false]
    have hstep : ContinuousAt (fun u : ℝ => if y < u then (1 : ℝ) else 0) x := by
      have he : (0 : ℝ) ≠ y - x := by intro h; apply hxy; linarith only [h]
      simpa only [sub_neg] using indicator_continuous y 0 x he
    have heq : (fun u => κ M.val 0 u y) =ᶠ[𝓝 x]
        (fun u => ((Q M.val u 0) {γ | -u < jump γ (Fin.last n.val)}).toReal -
          if y < u then 1 else 0) := hhalf.mono fun u hu => by
      simp only [κ, hu, false_and, ite_false, sub_zero]
      exact congrArg (fun r => ((Q M.val u 0) {γ | -u < jump γ (Fin.last n.val)}).toReal - r)
        (hcomp u)
    exact (hanchor.continuousAt.sub hstep).congr_of_eventuallyEq heq
  · have heq (u : ℝ) : κ M.val k u y =
        ((Q M.val u 0) {γ | -u < jump γ (Fin.last n.val)}).toReal -
          ((Q M.val u 0) {γ | y - u < jump γ k}).toReal := by
      simp only [κ, hk, and_false, ite_false, sub_zero]
    simp_rw [heq]
    exact (hanchor.sub (entrance_continuous M k hk y)).continuousAt

end PathLaws.StationaryOCY.BF.Identity
