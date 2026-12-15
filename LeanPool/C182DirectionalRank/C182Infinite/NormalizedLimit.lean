/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Infinite.HSTop
public import LeanPool.C182DirectionalRank.C182Infinite.Spectral
import Mathlib.Tactic.NoncommRing

/-! # Normalized Limit -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Function Set ContinuousLinearMap
open scoped Topology ENNReal NNReal InnerProductSpace InnerProduct CStarAlgebra

namespace C182Infinite

open U22V C182TriadOp C182Aperture C182Ratio

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι I : Type*} [Fintype ι] [DecidableEq ι]

omit [CompleteSpace H] in
theorem hsEnergy_mul_left_finite (e : HilbertBasis I ℂ H) (L T : End H)
    (hT : hsEnergy e T ≠ ⊤) : hsEnergy e (L * T) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) (hsEnergy_comp_left e L T)

theorem hsEnergy_mul_right_finite (e : HilbertBasis I ℂ H) (T L : End H)
    (hT : hsEnergy e T ≠ ⊤) : hsEnergy e (T * L) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) (hsEnergy_comp_right e e T L e)

omit [CompleteSpace H] in
theorem hsEnergy_sub_finite (e : HilbertBasis I ℂ H) (T U : End H)
    (hT : hsEnergy e T ≠ ⊤) (hU : hsEnergy e U ≠ ⊤) : hsEnergy e (T-U) ≠ ⊤ := by
  rw [sub_eq_add_neg]
  apply ne_top_of_le_ne_top _ (hsEnergy_add_le e T (-U))
  rw [hsEnergy_neg]
  exact ENNReal.add_ne_top.mpr ⟨(ENNReal.mul_ne_top (by norm_num) hT),
    (ENNReal.mul_ne_top (by norm_num) hU)⟩

theorem hsEnergy_tagDiagonal_finite (e : HilbertBasis I ℂ H)
    (p : MarkedBlocks (H := H) (ι := ι)) (K : End H) (h : hsEnergy e K ≠ ⊤) :
    hsEnergy e (p.tagDiagonal K) ≠ ⊤ := by
  unfold MarkedBlocks.tagDiagonal
  apply hsEnergy_finite_sum
  intro i _
  exact hsEnergy_mul_right_finite e _ _ (hsEnergy_mul_left_finite e _ _ h)

theorem tagDiagonal_hs_tendsto (e : HilbertBasis I ℂ H)
    (p : MarkedBlocks (H := H) (ι := ι)) {K : ℕ → End H} {A : End H}
    (h : HSConverges e K A) (hA : hsEnergy e A ≠ ⊤) :
    HSConverges e (fun n => p.tagDiagonal (K n)) (p.tagDiagonal A) := by
  unfold MarkedBlocks.tagDiagonal
  apply HSConverges.sum
  intro i _
  exact (h.mul_left e tendsto_const_nhds hA).mul_right e tendsto_const_nhds
    (hsEnergy_mul_left_finite e _ _ hA)

/-- Reuse the actual CFC whitening. No trace-class convergence or Fredholm
continuity is assumed in this infinite-dimensional Hilbert–Schmidt step. -/
theorem normalized_minus_one_hs_tendsto (e : HilbertBasis I ℂ H)
    (p : MarkedBlocks (H := H) (ι := ι)) {K : ℕ → End H} {A : End H}
    (h : HSConverges e K A) (hA : hsEnergy e A ≠ ⊤) {q : ℝ} (hq : q < 1)
    (hk : ∀ n, 0 ≤ K n) (ha : 0 ≤ A)
    (hKq : ∀ n, ‖K n‖ ≤ q) (hAq : ‖A‖ ≤ q) :
    HSConverges e (fun n => p.normalizedGram (K n)-1) (p.normalizedGram A-1) := by
  have hd := tagDiagonal_hs_tendsto e p h hA
  have hdef : Tendsto (fun n => p.blockDeficiency (K n)) atTop
      (𝓝 (p.blockDeficiency A)) := by
    simpa only [p.blockDeficiency_eq] using tendsto_const_nhds.sub (hd.opNorm e)
  have hl := blockRoot_tendsto p hq hk ha hKq hAq hdef
  have hf : hsEnergy e (p.tagDiagonal A-A) ≠ ⊤ :=
    hsEnergy_sub_finite e _ _ (hsEnergy_tagDiagonal_finite e p A hA) hA
  have hm := ((hd.sub e h).mul_left e hl hf).mul_right e hl
    (hsEnergy_mul_left_finite e _ _ hf)
  have id_n (n : ℕ) := p.normalizedGram_minus_one (K n)
    (p.blockDeficiency_strict _ (hk n) ((hKq n).trans_lt hq))
  have id_A := p.normalizedGram_minus_one A
    (p.blockDeficiency_strict _ ha (hAq.trans_lt hq))
  simpa only [← id_n,← id_A] using hm

theorem normalized_minus_one_hs_finite (e : HilbertBasis I ℂ H)
    (p : MarkedBlocks (H := H) (ι := ι)) (A : End H) (ha : 0 ≤ A)
    (hn : ‖A‖ < 1) (hA : hsEnergy e A ≠ ⊤) :
    hsEnergy e (p.normalizedGram A-1) ≠ ⊤ := by
  rw [p.normalizedGram_minus_one A (p.blockDeficiency_strict _ ha hn)]
  have h := hsEnergy_sub_finite e _ _ (hsEnergy_tagDiagonal_finite e p A hA) hA
  exact hsEnergy_mul_right_finite e _ _ (hsEnergy_mul_left_finite e _ _ h)

end Generic

section Native

variable {d : ℕ} (a : TriadExteriorData d) (θ : ℝ)

/-- Covariance from the finite adjoint approximation composed with its adjoint. -/
def finiteCov (m : ℕ) : End a.Mode :=
  (actualFiniteAdjoint a θ m).comp (actualFiniteAdjoint a θ m).adjoint

/-- The marked-block normalization of the finite covariance. -/
def finiteNormalized (m : ℕ) : End a.Mode := a.marks.normalizedGram (finiteCov a θ m)

theorem native_q_lt_one : ‖a.aperture θ‖^2 < 1 := by
  have h := a.covariance_norm_lt_one θ
  unfold TriadExteriorData.covariance at h
  rw [norm_adjoint_comp_self] at h
  simpa only [pow_two] using h

theorem native_cov_norm_bound : ‖a.covariance θ‖ ≤ ‖a.aperture θ‖^2 := by
  unfold TriadExteriorData.covariance
  rw [norm_adjoint_comp_self,pow_two]

theorem native_finiteCov_norm_bound (m : ℕ) : ‖finiteCov a θ m‖ ≤ ‖a.aperture θ‖^2 := by
  let X := a.aperture θ
  let Q := (ApertureSpace a θ m).starProjection
  unfold finiteCov
  rw [actualFiniteCovariance_eq_aperture]
  change ‖X.adjoint.comp (Q.comp X)‖ ≤ ‖X‖^2
  have hQ : ‖Q‖ ≤ 1 := (ApertureSpace a θ m).starProjection_norm_le
  calc
    _ ≤ ‖X.adjoint‖ * ‖Q.comp X‖ := opNorm_comp_le _ _
    _ ≤ ‖X.adjoint‖ * (‖Q‖ * ‖X‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ _ := by
      rw [LinearIsometryEquiv.norm_map,pow_two]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)).trans_eq (one_mul _)

theorem finiteCov_nonneg (m : ℕ) : 0 ≤ finiteCov a θ m :=
  nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint _)

variable {I : Type*} (e : HilbertBasis I ℂ a.Mode)

theorem covEnergy_finite : hsEnergy e (a.covariance θ) ≠ ⊤ := by
  let X := a.aperture θ
  have he := (original_HS_summable a.pockets a.Ω a.A a.boundedPockets a.finiteAperture
    a.R θ e e.orthonormal).tsum_ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he)
    (hsEnergy_comp_left e X.adjoint X)

theorem covariance_difference_summable (m : ℕ) :
    Summable (fun i => ‖(finiteCov a θ m - a.covariance θ) (e i)‖^2) := by
  let X := a.aperture θ
  let Q := (ApertureSpace a θ m).starProjection
  have he := original_HS_summable a.pockets a.Ω a.A a.boundedPockets a.finiteAperture
    a.R θ e e.orthonormal
  have he' := he.mul_left (‖X.adjoint.comp (Q - 1)‖^2)
  apply he'.of_nonneg_of_le (fun _ => sq_nonneg _)
  intro i
  unfold finiteCov
  rw [actualFiniteCovariance_eq_aperture,TriadExteriorData.covariance]
  have eqn : (X.adjoint.comp (Q.comp X) - X.adjoint.comp X) (e i) =
      (X.adjoint.comp (Q-1)) (X (e i)) := by
    change X.adjoint (Q (X (e i))) - X.adjoint (X (e i)) = X.adjoint (Q (X (e i)) - X (e i))
    rw [map_sub]
  change ‖(X.adjoint.comp (Q.comp X) - X.adjoint.comp X) (e i)‖^2 ≤ _
  rw [eqn,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((X.adjoint.comp (Q-1)).le_opNorm _) 2

theorem native_cov_hs_tendsto :
    HSConverges e (finiteCov a θ) (a.covariance θ) := by
  have h := covariance_hs_tail_tendsto a θ e e.orthonormal
  have eqn₀ (m : ℕ) (i : I) :
      (finiteCov a θ m - a.covariance θ) (e i) = -(a.covariance θ - finiteCov a θ m) (e i) := by
    rw [← neg_apply,neg_sub]
  have hv : Tendsto (fun m => ∑' i, ‖(finiteCov a θ m - a.covariance θ) (e i)‖^2)
      atTop (𝓝 0) := by
    simp_rw [eqn₀,norm_neg]
    exact h
  have ho := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hv
  have eqn (m : ℕ) := hsEnergy_summable_toReal e _ (covariance_difference_summable a θ e m)
  unfold HSConverges
  simpa only [Function.comp_def,ENNReal.ofReal_zero,← eqn] using ho

theorem native_normalized_hs_tendsto :
    HSConverges e (fun m => finiteNormalized a θ m-1) (a.actualNormalized θ-1) :=
  normalized_minus_one_hs_tendsto e a.marks (native_cov_hs_tendsto a θ e) (covEnergy_finite a θ e)
    (native_q_lt_one a θ) (finiteCov_nonneg a θ) (a.covariance_nonneg θ)
    (native_finiteCov_norm_bound a θ) (native_cov_norm_bound a θ)

theorem native_normalized_spectrum (m : ℕ) :
    spectrum ℝ (finiteNormalized a θ m) ⊆
      Set.Icc (1-‖a.aperture θ‖^2) (1-‖a.aperture θ‖^2)⁻¹ :=
  normalized_spectrum_interval a.marks _ (finiteCov_nonneg a θ m)
    (native_finiteCov_norm_bound a θ m) (native_q_lt_one a θ)

theorem native_actualNormalized_spectrum :
    spectrum ℝ (a.actualNormalized θ) ⊆
      Set.Icc (1-‖a.aperture θ‖^2) (1-‖a.aperture θ‖^2)⁻¹ :=
  normalized_spectrum_interval a.marks _ (a.covariance_nonneg θ)
    (native_cov_norm_bound a θ) (native_q_lt_one a θ)

end Native

end C182Infinite
