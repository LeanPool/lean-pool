/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteSampleResidual

public import LeanPool.FixedTargetFourierLimits.Uniformization

public import LeanPool.FixedTargetFourierLimits.NearbyEigenvalue

public import LeanPool.FixedTargetFourierLimits.ExpSpectralMapping

public import LeanPool.FixedTargetFourierLimits.QuotientSector

public import LeanPool.FixedTargetFourierLimits.PhysicalTimeK

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exact physical three-state parity localization (C.1) -/

@[expose] public section

noncomputable section
open Matrix Polynomial Finset Filter MeasureTheory
open scoped BigOperators Norms.Operator

namespace C153.ThreeStateC1

open C153.FiniteSampleCH C153.FiniteSampleResidual C153.Uniformization
  C153.ExpSpectralMapping C153.QuotientSector C153.PhysicalTimeK C153.PMFFourierRecursion

/-- The literal range-one three-hidden-state physical rate model. -/
abbrev PhysicalThree := Model 3 1
/-- Complex three-by-three matrices for the unpartitioned generator. -/
abbrev MatThree := Matrix (Fin 3) (Fin 3) ℂ

/-- Literal marked generator evaluated at parity, not an effective
lower-dimensional or Schur-complement model. -/
def parityGenerator (m : PhysicalThree) : MatThree := m.tilted (-1)

/-- The time-one signed semigroup at that same Fourier point. -/
def paritySemigroup (m : PhysicalThree) : MatThree := NormedSpace.exp (parityGenerator m)

/-- Actual parity characteristic value at integer time n. -/
def paritySample (m : PhysicalThree) (n : ℕ) : ℂ := m.endpoint (-1) n

/-- The physical defect observed at parity. The manuscript's supremum
over the full circle dominates this smaller actual witness. -/
def parityDefect (m : PhysicalThree) : ℝ :=
  max ‖paritySample m 2 - paritySample m 1 ^ 2‖
      ‖paritySample m 3 - paritySample m 1 ^ 3‖

private theorem parity_norm : ‖(-1 : ℂ)‖ = 1 := by simp

private theorem parity_zpow_real (k : ℤ) :
    (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  rw [Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]

theorem paritySample_is_actual_fourier (m : PhysicalThree) (n : ℕ) :
    paritySample m n = pmfFourier (physicalTimeLaw m n) (-1) :=
  (physicalTimeLaw_fourier m n (-1) parity_norm).symm

/-- At parity, the actual integer-displacement Fourier expectation is real. -/
theorem paritySample_im_zero (m : PhysicalThree) (n : ℕ) : (paritySample m n).im = 0 := by
  rw [paritySample_is_actual_fourier, pmfFourier]
  simp_rw [parity_zpow_real]
  rw [integral_complex_ofReal, Complex.ofReal_im]

/-- The signed generator used in C.1 is likewise genuinely real entrywise. -/
theorem parityGenerator_im_zero (m : PhysicalThree) (i j : Fin 3) :
    (parityGenerator m i j).im = 0 := by
  unfold parityGenerator Model.tilted
  simp only [parity_zpow_real, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.sub_im, Complex.ofReal_im]
  split_ifs <;> simp

theorem parityDefect_le_of_full_circle (m : PhysicalThree) (d : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 →
      max ‖pmfFourier (physicalTimeLaw m 2) z - (pmfFourier (physicalTimeLaw m 1) z) ^ 2‖
        ‖pmfFourier (physicalTimeLaw m 3) z - (pmfFourier (physicalTimeLaw m 1) z) ^ 3‖ ≤ d) :
    parityDefect m ≤ d := by
  simpa only [parityDefect, paritySample_is_actual_fourier] using h (-1) parity_norm

private theorem trace_coeff (m : PhysicalThree) :
    (paritySemigroup m).trace = -((paritySemigroup m).charpoly.coeff 2) := by
  simpa using Matrix.trace_eq_neg_charpoly_coeff (paritySemigroup m)

/-- Exact cubic C.1 determinant identity, with the original preparation
and actual two physical sample errors. -/
theorem physical_cubic_parity_residual (m : PhysicalThree) :
    (Matrix.scalar (Fin 3) (paritySample m 1) - paritySemigroup m).det =
      (paritySemigroup m).trace * (paritySample m 2 - paritySample m 1 ^ 2) -
        (paritySample m 3 - paritySample m 1 ^ 3) := by
  let M := paritySemigroup m
  let p := paritySample m 1
  have h := physical_sample_residual_identity m (-1) p
  change (Matrix.scalar (Fin 3) p - M).det =
    ∑ n ∈ Finset.range 4, M.charpoly.coeff n * (p ^ n - paritySample m n) at h
  have hmdeg : M.charpoly.natDegree = 3 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hthree : M.charpoly.coeff 3 = 1 := by
    simpa only [hmdeg] using (Matrix.charpoly_monic M).coeff_natDegree
  have htwo : M.charpoly.coeff 2 = -M.trace := by
    rw [show M.trace = -M.charpoly.coeff 2 from trace_coeff m, neg_neg]
  have hzero : paritySample m 0 = 1 := m.endpoint_zero (-1)
  change (Matrix.scalar (Fin 3) p - M).det = M.trace * (paritySample m 2 - p ^ 2) -
    (paritySample m 3 - p ^ 3)
  rw [h]
  norm_num [Finset.sum_range_succ, hthree, htwo, hzero, p]
  ring

theorem physical_parity_trace_bound (m : PhysicalThree) : ‖(paritySemigroup m).trace‖ ≤ 3 := by
  rw [trace_coeff, norm_neg]
  have h := physical_binomial_coeff_bound m (-1) parity_norm 2
  norm_num at h
  exact h

/-- Exact factor 4 in Appendix C.1, with no bounded-rate or sector premise. -/
theorem physical_parity_residual_le_four_defect (m : PhysicalThree) :
    ‖(Matrix.scalar (Fin 3) (paritySample m 1) - paritySemigroup m).det‖ ≤
      4 * parityDefect m := by
  rw [physical_cubic_parity_residual]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h₂ : ‖paritySample m 2 - paritySample m 1 ^ 2‖ ≤ parityDefect m := le_max_left _ _
  have h₃ : ‖paritySample m 3 - paritySample m 1 ^ 3‖ ≤ parityDefect m := le_max_right _ _
  have hm := mul_le_mul (physical_parity_trace_bound m) h₂ (norm_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 3)
  linarith

/-
The next elementary distance lemma is replayed here from the strategy in
C153.NearbyEigenvalue, so the sharper exact cubic residual above can be
used directly without its older q-generic 2^q−1 coefficient estimate.
-/
/-- A monic complex polynomial of positive degree has an actual root no farther
from a test point, in the degree-power sense, than its value at that point. -/
private theorem exists_root_power_distance_le_eval
    (p : ℂ[X]) (hp : p.Monic) (q : ℕ) (hq : 0 < q)
    (hdeg : p.natDegree = q) (T : ℂ) :
    ∃ μ : ℂ, p.IsRoot μ ∧ ‖μ - T‖ ^ q ≤ ‖p.eval T‖ := by
  have hcard : p.roots.card = q := (IsAlgClosed.card_roots_eq_natDegree (p := p)).trans hdeg
  have hne : p.roots ≠ 0 := by
    intro h
    simp [h] at hcard
    omega
  obtain ⟨μ₀, hμ₀⟩ := Multiset.exists_mem_of_ne_zero hne
  have hnonempty : p.roots.toFinset.Nonempty :=
    ⟨μ₀, Multiset.mem_toFinset.mpr hμ₀⟩
  obtain ⟨μ, hμ, hmin⟩ :=
    Finset.exists_min_image p.roots.toFinset (fun ξ : ℂ => ‖T - ξ‖₊) hnonempty
  have hminpow : ‖T - μ‖₊ ^ q ≤
      (p.roots.map fun ξ : ℂ => ‖T - ξ‖₊).prod := by
    rw [← hcard, ← Multiset.card_map (fun ξ : ℂ => ‖T - ξ‖₊) p.roots]
    apply Multiset.pow_card_le_prod
    intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.mp hx
    exact hmin ξ (Multiset.mem_toFinset.mpr hξ)
  have heval : ‖p.eval T‖₊ =
      (p.roots.map fun ξ : ℂ => ‖T - ξ‖₊).prod := by
    conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
      (IsAlgClosed.card_roots_eq_natDegree (p := p))]
    rw [Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Multiset.nnNorm_prod_map]
  have hreal : (‖T - μ‖₊ ^ q : NNReal) ≤ ‖p.eval T‖₊ := hminpow.trans heval.symm.le
  have hreal' : ‖T - μ‖ ^ q ≤ ‖p.eval T‖ := by
    exact_mod_cast hreal
  refine ⟨μ, (p.mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp hμ), ?_⟩
  simpa only [norm_sub_rev] using hreal'


/-- An actual signed-generator root is nearby after exponentiation;
the exponential root comes first from the characteristic polynomial,
then is lifted by finite-matrix spectral mapping. -/
theorem physical_nearby_parity_generator_root (m : PhysicalThree) :
    ∃ lam : ℂ, (parityGenerator m).charpoly.IsRoot lam ∧
      ‖Complex.exp lam - paritySample m 1‖ ^ 3 ≤ 4 * parityDefect m := by
  let M := paritySemigroup m
  let p := paritySample m 1
  obtain ⟨μ, hμ, hdist⟩ :=
    exists_root_power_distance_le_eval M.charpoly (Matrix.charpoly_monic M)
      3 (by decide) (by simp [Matrix.charpoly_natDegree_eq_dim]) p
  have hμmem : μ ∈ M.charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hμ
  obtain ⟨lam, hlam, hexp⟩ := matrix_exp_root_lifts (parityGenerator m) μ hμmem
  have hlroot : (parityGenerator m).charpoly.IsRoot lam :=
    (Polynomial.mem_roots (Matrix.charpoly_monic (parityGenerator m)).ne_zero).mp hlam
  refine ⟨lam, hlroot, ?_⟩
  rw [hexp]
  rw [Matrix.eval_charpoly] at hdist
  exact hdist.trans (physical_parity_residual_le_four_defect m)

/-- The actual six-state parity lift yields a uniform sector. The available
formalized coefficient is 7, which suffices for rate-independent localization;
this theorem does not assert the sharper printed sector constant. -/
theorem physical_parity_sector_seven (m : PhysicalThree) {lam : ℂ}
    (hl : (parityGenerator m).charpoly.IsRoot lam) : |lam.im| ≤ 7 * (-lam.re) := by
  have h := tilted_root_of_unity_charpoly_sector (n := 2) m (-1) lam (by norm_num) hl
  norm_num [Fintype.card_prod, ZMod.card] at h
  simpa only [mul_neg] using h

private theorem real_root_distance_lower (m : PhysicalThree) {r : ℝ}
    (hp : (paritySample m 1).re ≤ -r) {lam : ℂ} (hi : lam.im = 0) :
    r ≤ ‖Complex.exp lam - paritySample m 1‖ := by
  have he : lam = (lam.re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have h := Complex.re_le_norm (Complex.exp lam - paritySample m 1)
  have hre : (Complex.exp lam).re = Real.exp lam.re := by
    conv_lhs => rw [he, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [Complex.sub_re, hre] at h
  linarith [Real.exp_pos lam.re]

/-- In the all-real spectral branch of C.1 the exact r³/4 parity floor
already holds, with no rate cap. -/
theorem all_real_generator_roots_parity_floor (m : PhysicalThree) {r : ℝ} (hr : 0 < r)
    (hp : (paritySample m 1).re ≤ -r)
    (hreal : ∀ lam, (parityGenerator m).charpoly.IsRoot lam → lam.im = 0) :
    r ^ 3 ≤ 4 * parityDefect m := by
  obtain ⟨lam, hl, hdist⟩ := physical_nearby_parity_generator_root m
  exact (pow_le_pow_left₀ hr.le (real_root_distance_lower m hp (hreal lam hl)) 3).trans hdist

/-- A small genuinely physical parity defect forces a nonreal generator
root in an explicit rate-independent compact box, close to the actual
negative parity value after exponentiation. This is the scalar/spectral
localization needed before the C.2/C.3 singular-rate partition. -/
theorem physical_parity_small_defect_localizes (m : PhysicalThree)
    {r : ℝ} (hr : 0 < r) (hp : (paritySample m 1).re ≤ -r)
    (hδ : 4 * parityDefect m < (r / 2) ^ 3) :
    ∃ lam : ℂ, (parityGenerator m).charpoly.IsRoot lam ∧ lam.im ≠ 0 ∧
      Real.log (r / 2) < lam.re ∧ lam.re ≤ 0 ∧
      |lam.im| ≤ 7 * (-lam.re) ∧ |lam.im| ≤ -7 * Real.log (r / 2) ∧
      ‖Complex.exp lam - paritySample m 1‖ < r / 2 := by
  obtain ⟨lam, hl, hdist⟩ := physical_nearby_parity_generator_root m
  have hc : ‖Complex.exp lam - paritySample m 1‖ < r / 2 := by
    by_contra! h
    exact (not_lt_of_ge ((pow_le_pow_left₀ (by positivity : 0 ≤ r / 2) h 3).trans hdist)) hδ
  have him : lam.im ≠ 0 := fun hi ↦ by linarith [real_root_distance_lower m hp hi]
  have hsector := physical_parity_sector_seven m hl
  have hre₁ : lam.re ≤ 0 := by linarith [abs_nonneg lam.im]
  have hP : r ≤ ‖paritySample m 1‖ := by
    exact (show r ≤ -(paritySample m 1).re by linarith).trans
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hn : ‖paritySample m 1‖ ≤ ‖Complex.exp lam‖ + ‖Complex.exp lam - paritySample m 1‖ := by
    have ht := norm_sub_le (Complex.exp lam) (Complex.exp lam - paritySample m 1)
    rw [sub_sub_cancel] at ht
    exact ht
  rw [Complex.norm_exp] at hn
  have hloge : Real.log (r / 2) < lam.re :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith)
  exact ⟨lam, hl, him, hloge, hre₁, hsector, by linarith, hc⟩

end C153.ThreeStateC1
