/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Strong convergence of the continuous functional calculus on a common interval. -/

@[expose] public section

open Filter
open scoped Polynomial Topology

namespace C187.PassB

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem tendsto_bounded_operator_apply {l : Filter ι}
    {T : ι → H →L[ℂ] H} {A : H →L[ℂ] H} {B : ℝ}
    {v : ι → H} {x : H} (hT : ∀ i, ‖T i‖ ≤ B)
    (hTx : Tendsto (fun i ↦ T i x) l (𝓝 (A x))) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i ↦ T i (v i)) l (𝓝 (A x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hconst : Tendsto (fun _ : ι => x) l (𝓝 x) := tendsto_const_nhds
  have hconstA : Tendsto (fun _ : ι => A x) l (𝓝 (A x)) := tendsto_const_nhds
  have hsmall : Tendsto (fun i ↦ B * ‖v i - x‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (hv.sub hconst).norm.const_mul B
  have hfixed : Tendsto (fun i ↦ ‖T i x - A x‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hTx.sub hconstA).norm
  have hupper : Tendsto (fun i ↦ B * ‖v i - x‖ + ‖T i x - A x‖) l (𝓝 0) := by
    simpa only [add_zero] using hsmall.add hfixed
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ dist_nonneg) ?_
  intro i
  change dist (T i (v i)) (A x) ≤ B * ‖v i - x‖ + ‖T i x - A x‖
  rw [dist_eq_norm]
  calc
    ‖T i (v i) - A x‖ = ‖T i (v i - x) + (T i x - A x)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖T i (v i - x)‖ + ‖T i x - A x‖ := norm_add_le _ _
    _ ≤ B * ‖v i - x‖ + ‖T i x - A x‖ := by
      exact add_le_add ((T i).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))) le_rfl

private theorem tendsto_operator_pow_apply {l : Filter ι}
    {T : ι → H →L[ℂ] H} {A : H →L[ℂ] H} {B : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ B)
    (hstrong : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (A x))) (x : H) (k : ℕ) :
    Tendsto (fun i ↦ (T i ^ k) x) l (𝓝 ((A ^ k) x)) := by
  induction k with
  | zero =>
    simpa only [pow_zero, one_apply_eq_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ι ↦ x) l (𝓝 x))
  | succ k ih =>
    simpa only [pow_succ', mul_apply_eq_comp] using
      tendsto_bounded_operator_apply hT (hstrong ((A ^ k) x)) ih

private theorem tendsto_operator_aeval_apply {l : Filter ι}
    {T : ι → H →L[ℂ] H} {A : H →L[ℂ] H} {B : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ B)
    (hstrong : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (A x))) (x : H) (p : ℝ[X]) :
    Tendsto (fun i ↦ Polynomial.aeval (T i) p x) l (𝓝 (Polynomial.aeval A p x)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simpa only [Polynomial.aeval_C, ContinuousLinearMap.algebraMap_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : ι ↦ a • x) l (𝓝 (a • x)))
  | add p q hp hq => simpa only [map_add, add_apply] using hp.add hq
  | monomial k a _ =>
    simpa only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply] using
      (tendsto_operator_pow_apply hT hstrong x (k + 1)).const_smul a

variable [CompleteSpace H]

private theorem real_spectrum_in_norm_interval {A : H →L[ℂ] H} {B : ℝ}
    (hA : IsSelfAdjoint A) (hAB : ‖A‖ ≤ B) :
    spectrum ℝ A ⊆ Set.Icc (-B) B := by
  intro z hz
  have hnorm : ‖z‖ ≤ ‖A‖ :=
    IsometricContinuousFunctionalCalculus.norm_spectrum_le A hz hA
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hnorm.trans hAB)

private theorem norm_cfc_sub_aeval_le {A : H →L[ℂ] H} {B δ : ℝ}
    (hA : IsSelfAdjoint A) (hAB : ‖A‖ ≤ B) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-B) B)) (p : ℝ[X]) (hδ : 0 ≤ δ)
    (hp : ∀ z ∈ Set.Icc (-B) B, |p.eval z - f z| ≤ δ) :
    ‖cfc f A - Polynomial.aeval A p‖ ≤ δ := by
  have hs := real_spectrum_in_norm_interval hA hAB
  rw [← cfc_polynomial p A hA, ← cfc_sub f p.eval A (hf.mono hs)
    p.continuous.continuousOn]
  refine norm_cfc_le hδ ?_
  intro z hz
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hp z (hs hz)

/-- Strong convergence of uniformly bounded self-adjoint operators passes through any real
function continuous on a common interval containing their spectra. -/
theorem tendsto_cfc_apply_of_strong {l : Filter ι}
    {T : ι → H →L[ℂ] H} {A : H →L[ℂ] H} {B : ℝ}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hA : IsSelfAdjoint A)
    (hTB : ∀ i, ‖T i‖ ≤ B) (hAB : ‖A‖ ≤ B)
    (hstrong : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (A x)))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-B) B)) (x : H) :
    Tendsto (fun i ↦ cfc f (T i) x) l (𝓝 (cfc f A x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (3 * (‖x‖ + 1))
  have hdenom : 0 < (3 : ℝ) * (‖x‖ + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hdenom
  have hδeq : δ * (3 * (‖x‖ + 1)) = ε := div_mul_cancel₀ ε hdenom.ne'
  have hδx : δ * ‖x‖ < ε / 3 := by nlinarith only [hδeq, hδ]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-B) B f hf δ hδ
  have hnear (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hSB : ‖S‖ ≤ B) :
      dist (cfc f S x) (Polynomial.aeval S p x) ≤ δ * ‖x‖ := by
    have hnorm := norm_cfc_sub_aeval_le hS hSB hf p hδ.le (fun z hz ↦ (hp z hz).le)
    calc
      dist (cfc f S x) (Polynomial.aeval S p x) =
          ‖(cfc f S - Polynomial.aeval S p) x‖ := by rw [dist_eq_norm, sub_apply]
      _ ≤ ‖cfc f S - Polynomial.aeval S p‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
  have hpdist := Metric.tendsto_nhds.mp (tendsto_operator_aeval_apply hTB hstrong x p)
    (ε / 3) (by positivity)
  filter_upwards [hpdist] with i hi
  have hleft := hnear (T i) (hT i) (hTB i)
  have hright := hnear A hA hAB
  have htri := dist_triangle4 (cfc f (T i) x) (Polynomial.aeval (T i) p x)
    (Polynomial.aeval A p x) (cfc f A x)
  rw [dist_comm (Polynomial.aeval A p x) (cfc f A x)] at htri
  linarith only [htri, hleft, hright, hi, hδx]

end C187.PassB
