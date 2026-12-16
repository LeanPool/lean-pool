/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Fast.Defs
public import Mathlib.Probability.Moments.Covariance
import LeanPool.FPPFluctuations.PolyLower.BadCenters
import LeanPool.FPPFluctuations.PolyLower.Covariance
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.RegionalDensity
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean

/-! # Coupling the fast events in a finite window -/

public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Infra
open IsotropicVariance.Paper.Proofs.Classical
open FPPFluctuations.Fast
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal

namespace FPPFluctuations.PolyLower

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem fastPairLaw_agree_and_fast (X : Setting.{u} 1) {κ δ r : ℝ} {z : Pt 1}
    {G : Set X.Ω} (hG : IsFastEvent X κ δ r z G) :
    ∀ᵐ q ∂fastPairLaw X.toNoiseModel (closedBall z r) G,
      (∀ x ∉ closedBall z (r + 2), X.ρ q.2 x = X.ρ q.1 x) ∧
        ∀ x ∈ closedBall z (r + 2), ∀ y ∈ closedBall z (r + 2),
          X.passTime q.2 x y ≤ (1 - κ) * dist x y + δ * r := by
  let S := closedBall z r
  let P := Noise.resampleLaw X.toNoiseModel S
  have hL : ∀ᵐ q ∂P, ∀ x ∉ closedBall z (r + 2), X.ρ q.2 x = X.ρ q.1 x := by
    have h := resampleLaw_ae_density_eq_on_open X (K := S) isClosed_closedBall.isOpen_compl
      (Subset.rfl : Sᶜ ⊆ Sᶜ)
    filter_upwards [h] with q hq x hx
    refine (hq x ?_).symm
    intro y hy hz
    exact hx <| mem_closedBall.mpr <| by
      linarith only [dist_triangle x y z, mem_closedBall.mp hz,
        show dist x y ≤ 1 by simpa only [dist_comm] using mem_closedBall.mp hy]
  have hNew := Noise.resampleLaw_new X.toNoiseModel S
  have hF := hNew.quasiMeasurePreserving.ae hG.2
  have hGm := (X.info_le S) G hG.1
  apply Measure.ae_smul_measure
  rw [ae_restrict_iff' (measurable_snd hGm)]
  filter_upwards [hL, hF] with q hL' hF' hq
  exact ⟨hL', hF' hq⟩

/-- A common-old-field coupling in which every new sample obeys its fast
event and agrees with the old field outside its enlarged replacement ball. -/
theorem exists_fastWindow_coupling {ι : Type} [Fintype ι] (X : Setting.{u} 1)
    {κ δ r : ℝ} (z : ι → Pt 1) (G : ι → Set X.Ω) (hG : ∀ i, IsFastEvent X κ δ r (z i) (G i))
    {p : ℝ≥0∞} (hp : 0 < p) (hProb : ∀ i, X.P (G i) = p) (n : ℝ) :
    ∃ Q : Measure (X.Ω × (ι → X.Ω)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = X.P ∧
      (∀ᵐ q ∂Q, ∀ i,
        (∀ x ∉ closedBall (z i) (r + 2), X.ρ (q.2 i) x = X.ρ q.1 x) ∧
          ∀ x ∈ closedBall (z i) (r + 2), ∀ y ∈ closedBall (z i) (r + 2),
            X.passTime (q.2 i) x y ≤ (1 - κ) * dist x y + δ * r) ∧
      Integrable (fun q => ∑ i, (X.TRV n (q.2 i) - X.TRV n q.1)) Q ∧
      (∑ i, cov[X.TRV n, (G i).indicator (fun _ => 1); X.P]) =
        p.toReal * ∫ q, ∑ i, (X.TRV n (q.2 i) - X.TRV n q.1) ∂Q := by
  classical
  let e := Fintype.equivFin ι
  let S := fun i => closedBall (z (e.symm i)) r
  let H := fun i => G (e.symm i)
  obtain ⟨Q, hQ, hOld, hPairs, hInt, hCov⟩ := exists_fast_coupling_sum_covariance X.toNoiseModel S
    (fun _ => measurableSet_closedBall) (fun i => poly_volume_frontier_closedBall_eq_zero _ _)
    H (fun i => (hG (e.symm i)).1) hp (fun i => hProb (e.symm i))
    (TimeConstant.memLp_TRV X n)
  let f (q : X.Ω × (Fin (Fintype.card ι) → X.Ω)) : X.Ω × (ι → X.Ω) :=
    (q.1, q.2 ∘ e)
  have hf : Measurable f := measurable_fst.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply (e i)).comp measurable_snd)
  let ef : (X.Ω × (Fin (Fintype.card ι) → X.Ω)) ≃ᵐ (X.Ω × (ι → X.Ω)) :=
    { toFun := f
      invFun := fun q => (q.1, q.2 ∘ e.symm)
      left_inv := fun q => Prod.ext rfl (funext fun i => by simp [f])
      right_inv := fun q => Prod.ext rfl (funext fun i => by simp [f])
      measurable_toFun := hf
      measurable_invFun := measurable_fst.prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply (e.symm i)).comp measurable_snd) }
  have hEmb : MeasurableEmbedding f := ef.measurableEmbedding
  have hComp : (fun q => ∑ i, (X.TRV n ((f q).2 i) - X.TRV n (f q).1)) =
      fun q => ∑ i, (X.TRV n (q.2 i) - X.TRV n q.1) := by
    funext q
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  refine ⟨Q.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hQ, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hf]
    exact hOld
  · have hEach (i : Fin (Fintype.card ι)) : ∀ᵐ q ∂Q,
        (∀ x ∉ closedBall (z (e.symm i)) (r + 2), X.ρ (q.2 i) x = X.ρ q.1 x) ∧
          ∀ x ∈ closedBall (z (e.symm i)) (r + 2), ∀ y ∈ closedBall (z (e.symm i)) (r + 2),
            X.passTime (q.2 i) x y ≤ (1 - κ) * dist x y + δ * r := by
      have h := fastPairLaw_agree_and_fast X (hG (e.symm i))
      rw [← hPairs i] at h
      exact ae_of_ae_map (measurable_fst.prodMk ((measurable_pi_apply i).comp
      measurable_snd)).aemeasurable h
    rw [hEmb.ae_map_iff]
    filter_upwards [ae_all_iff.mpr hEach] with q hq i
    simpa only [f, Function.comp_apply, Equiv.symm_apply_apply] using hq (e i)
  · rw [hEmb.integrable_map_iff]
    change Integrable (fun q => ∑ i, (X.TRV n ((f q).2 i) - X.TRV n (f q).1)) Q
    rwa [hComp]
  · rw [hEmb.integral_map, hComp, ← hCov]
    exact Fintype.sum_equiv e _ _ fun i => by simp only [H, Equiv.symm_apply_apply]

/-- A pointwise upper bound with a smaller bound outside an exceptional set
gives an expectation bound. The exceptional set is measured by outer measure. -/
theorem integral_le_of_exception {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {Q : Measure α} {P : Measure Ω} [IsProbabilityMeasure Q]
    {f : α → Ω} (hf : MeasurePreserving f Q P) {Y : α → ℝ} (hY : Integrable Y Q)
    (E : Set Ω) {l u p : ℝ} (hlu : l ≤ u) (hp : 0 ≤ p) (hP : P E ≤ ENNReal.ofReal p)
    (hBound : ∀ᵐ q ∂Q, Y q ≤ u ∧ (f q ∉ E → Y q ≤ l)) :
    ∫ q, Y q ∂Q ≤ l + (u - l) * p := by
  classical
  let A := f ⁻¹' toMeasurable P E
  have hA : MeasurableSet A := hf.measurable (measurableSet_toMeasurable _ _)
  have hQA : Q A = P E := by
    calc
      _ = Q.map f (toMeasurable P E) :=
        (Measure.map_apply hf.measurable (measurableSet_toMeasurable _ _)).symm
      _ = _ := by rw [hf.map_eq, measure_toMeasurable]
  let R : α → ℝ := A.indicator (fun _ => u - l)
  have hR : Integrable R Q := (integrable_const _).indicator hA
  have hpoint : Y ≤ᵐ[Q] fun q => l + R q := by
    filter_upwards [hBound] with q hq
    by_cases h : q ∈ A
    · rw [show R q = u - l from indicator_of_mem h _, add_sub_cancel]
      exact hq.1
    · rw [show R q = 0 from indicator_of_notMem h _, add_zero]
      exact hq.2 (fun he => h (subset_toMeasurable _ _ he))
  calc
    _ ≤ ∫ q, l + R q ∂Q := integral_mono_ae hY ((integrable_const _).add hR) hpoint
    _ = l + (u - l) * (P E).toReal := by
      rw [integral_add (integrable_const _) hR, integral_const, probReal_univ, one_smul]
      rw [show R = A.indicator (fun _ => u - l) from rfl, integral_indicator hA,
        setIntegral_const, smul_eq_mul, measureReal_def, hQA, mul_comm (P E).toReal]
    _ ≤ _ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
      rw [ENNReal.toReal_ofReal hp] at h
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hlu))

end FPPFluctuations.PolyLower
