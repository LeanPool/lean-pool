/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import LeanPool.BehrensFisher.PlugIn
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/- Mathematics: G. Taraldsen, "Validity of the Behrens–Fisher solution",
   arXiv:2611.06987 v2 (2026). -/

/-!
# Proposition 1: independent centred normals satisfy the concentration condition
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BehrensFisher

variable {ι : Type*} [Fintype ι]

/-- `∑ c_i X_i` for independent `X_i ~ N(0, v_i)` is `N(0, ∑ c_i² v_i)`. -/
lemma map_sum_pi_gaussian (v : ι → ℝ≥0) (c : ι → ℝ) :
    (Measure.pi fun i => gaussianReal 0 (v i)).map (fun x => ∑ i, c i * x i)
      = gaussianReal 0 (∑ i, c i ^ 2 * (v i : ℝ)).toNNReal := by
  set μ := Measure.pi fun i => gaussianReal 0 (v i) with hμ
  have hlaw : ∀ i, HasLaw (fun x : ι → ℝ => c i * x i)
      (gaussianReal 0 ((c i ^ 2).toNNReal * v i)) μ := by
    intro i
    refine ⟨(measurable_const.mul (measurable_pi_apply i)).aemeasurable, ?_⟩
    have : (fun x : ι → ℝ => c i * x i) = (fun y => c i * y) ∘ (fun x => x i) := rfl
    rw [this, ← Measure.map_map (g := fun y : ℝ => c i * y) (f := fun x : ι → ℝ => x i)
        (by fun_prop) (by fun_prop),
      (measurePreserving_eval (fun i => gaussianReal 0 (v i)) i).map_eq,
      gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [sq_nonneg]
  have hind : iIndepFun (fun i (x : ι → ℝ) => c i * x i) μ :=
    iIndepFun_pi (X := fun i (y : ℝ) => c i * y) (fun i => by fun_prop)
  have hG : HasGaussianLaw (fun x : ι → ℝ => ∑ i, c i * x i) μ :=
    hind.hasGaussianLaw_fun_sum (fun i => (hlaw i).hasGaussianLaw)
  have hint : ∀ i, Integrable (fun x : ι → ℝ => c i * x i) μ := by
    intro i
    exact (hlaw i).integrable
      (memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 ENNReal.one_ne_top))
  rw [hG.map_eq_gaussianReal]
  congr 1
  · rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hlaw i).integral_eq]
    simp [integral_id_gaussianReal]
  · congr 1
    have hfun : (fun x : ι → ℝ => ∑ i, c i * x i) = ∑ i, fun x : ι → ℝ => c i * x i := by
      ext x; simp [Finset.sum_apply]
    rw [hfun, variance_sum_pi (X := fun i (y : ℝ) => c i * y)
      (fun i => (memLp_id_gaussianReal 2).const_mul (c i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_const_mul, variance_fun_id_gaussianReal]

/-- A centred normal law with smaller variance is more concentrated. -/
lemma gaussianReal_le_of_var_le {N : ℝ → ℝ} (hN : PosHom N) {V₁ V₂ : ℝ≥0} (h : V₂ ≤ V₁)
    {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 V₁ {y | N y ≤ t} ≤ gaussianReal 0 V₂ {y | N y ≤ t} := by
  have hrep : ∀ V : ℝ≥0, gaussianReal 0 V =
      (gaussianReal 0 1).map (fun z => Real.sqrt V * z) := by
    intro V
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  have hmeas : MeasurableSet {y | N y ≤ t} := measurableSet_le hN.measurable measurable_const
  rw [hrep V₁, hrep V₂, Measure.map_apply (by fun_prop) hmeas,
    Measure.map_apply (by fun_prop) hmeas]
  refine measure_mono fun z hz => ?_
  simp only [mem_preimage, mem_ofPred_eq] at hz ⊢
  have hsq : Real.sqrt V₂ ≤ Real.sqrt V₁ := Real.sqrt_le_sqrt (by exact_mod_cast h)
  rcases (Real.sqrt_nonneg (V₂ : ℝ)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, hN.map_zero]; exact ht
  · rw [hN.hom _ _ hpos]
    have hpos1 : 0 < Real.sqrt V₁ := lt_of_lt_of_le hpos hsq
    rw [hN.hom _ _ hpos1] at hz
    exact le_trans (mul_le_mul_of_nonneg_right hsq (hN.nonneg z)) hz

/-- **Proposition 1.** -/
theorem gaussian_concentration' {N : ℝ → ℝ} (hN : PosHom N) (hk : Nonempty ι)
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Concentration N (Measure.pi fun i => gaussianReal 0 (v i))
      (fun i => (v i : ℝ) / ∑ j, (v j : ℝ)) := by
  have hvpos : ∀ i, 0 < (v i : ℝ) := fun i => by
    have := hv i; positivity
  have hsum_pos : 0 < ∑ j, (v j : ℝ) :=
    Finset.sum_pos (fun i _ => hvpos i) ⟨hk.some, Finset.mem_univ _⟩
  set sv := ∑ j, (v j : ℝ) with hsv
  set w : ι → ℝ := fun i => (v i : ℝ) / sv with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => div_nonneg (v i).val_nonneg hsum_pos.le
  have hw1 : ∑ i, w i = 1 := by
    simp only [hw]
    rw [← Finset.sum_div, div_self hsum_pos.ne']
  refine ⟨hw0, hw1, ?_⟩
  intro c hc t ht
  set G := geomMean w c with hGdef
  have hG0 : 0 < G := geomMean_pos hc
  have hmeas : MeasurableSet {y : ℝ | N y ≤ t} := measurableSet_le hN.measurable measurable_const
  have e1 : (Measure.pi fun i => gaussianReal 0 (v i)) {x | N (∑ i, c i * x i) ≤ t} =
      gaussianReal 0 (∑ i, c i ^ 2 * (v i : ℝ)).toNNReal {y | N y ≤ t} := by
    rw [← map_sum_pi_gaussian, Measure.map_apply (by fun_prop) hmeas]
    rfl
  have e2 : (Measure.pi fun i => gaussianReal 0 (v i)) {x | N (G * ∑ i, x i) ≤ t} =
      gaussianReal 0 (∑ i, G ^ 2 * (v i : ℝ)).toNNReal {y | N y ≤ t} := by
    rw [← map_sum_pi_gaussian v (fun _ => G), Measure.map_apply (by fun_prop) hmeas]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Finset.mul_sum]
  rw [e1, e2]
  refine gaussianReal_le_of_var_le hN (Real.toNNReal_le_toNNReal ?_) ht
  -- the variance inequality: AM–GM and Cauchy–Schwarz (Sedrakyan)
  have hAMGM : G ≤ ∑ i, w i * c i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ w c (fun i _ => hw0 i) hw1
      (fun i _ => (hc i).le)
  have hwc : ∑ i, w i * c i = (∑ i, c i * (v i : ℝ)) / sv := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw]
    ring
  have hsed := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => c i * (v i : ℝ))
    (g := fun i => (v i : ℝ)) (fun i _ => hvpos i)
  calc ∑ i, G ^ 2 * (v i : ℝ) = G ^ 2 * sv := by rw [Finset.mul_sum]
    _ ≤ ((∑ i, c i * (v i : ℝ)) / sv) ^ 2 * sv := by
        gcongr
        rw [← hwc]; exact hAMGM
    _ = (∑ i, c i * (v i : ℝ)) ^ 2 / sv := by
        field_simp
    _ ≤ ∑ i, (c i * (v i : ℝ)) ^ 2 / (v i : ℝ) := hsed
    _ = ∑ i, c i ^ 2 * (v i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (hvpos i).ne'
        field_simp

end BehrensFisher
