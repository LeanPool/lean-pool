/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ComplexWick
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.CauchyInterlacing
public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.SquarefreeFraction
public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.SraTheorem
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurPoly
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementAndSpike

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The permanent cap for bounded-box partitions

This file wires the complex Wick calculus of `Lieb.Permanent.ComplexWick` into the Good-Set
integration engine of `Lieb.Permanent.CauchyInterlacing`, proves the generating-function upper
bound for normalized immanants, and combines the two into the permanent cap and the
operator-norm cap for bounded-box partitions.

## Main statements

* `log_permanent_ge_lower_tail`,
  `log_permanent_ge_frob_min` and `log_permanent_ge_frobNorm`,
  `log_permanent_ge_upper_tail`,
  `log_permanent_ge_mid_range` and `log_permanent_ge_bulk`:
  unconditional lower bounds on `log per A` for a complex correlation matrix `A`.
* `log_normImmanant_le_genfun_bound`: the
  generating-function upper bound on `log I_p(A)`.
* `permanent_cap_of_boundedBox` and `opNorm_cap_of_boundedBox`: for bounded-box partitions with width at most `C_box √n`, if
  `per A < I_p(A)` then `log per A < C_P √n log n` for every `C_P > 1/2`, and every eigenvalue
  of `A` is below `C_op √n` for every `C_op > 2`, once `n` is large.
-/

public section

open Finset Matrix Set
open scoped ComplexOrder

namespace Lieb

/-! ### The interpolation path as an input to the Good-Set engine -/

section PathInterface

variable {n : ℕ}

private theorem pathLogPer_zero {A : Matrix (Fin n) (Fin n) ℂ} : pathLogPer A 0 = 0 := by
  simp [pathLogPer, pathMat]

private theorem pathLogPer_one {A : Matrix (Fin n) (Fin n) ℂ} :
    pathLogPer A 1 = Real.log A.permanent.re := by
  simp [pathLogPer, pathMat]

private theorem continuousOn_pathLogPer {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) : ContinuousOn (pathLogPer A) (Icc 0 1) := by
  have hcont : Continuous fun s : ℝ => (pathMat A s).permanent.re := by
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.permanent, pathMat]
    fun_prop
  refine hcont.continuousOn.log fun s hs => ?_
  exact (lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag hs.1 hs.2)).ne'

private theorem pathLogPer_fin_zero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    pathLogPer A = fun _ => 0 := by
  funext t
  simp [pathLogPer, Matrix.permanent_isEmpty]

private theorem hasDerivAt_pathLogPer_deriv {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (pathLogPer A) (deriv (pathLogPer A) t) t := by
  intro t ht
  rcases n with _ | n
  · rw [pathLogPer_fin_zero A]
    exact (hasDerivAt_const t (0 : ℝ)).differentiableAt.hasDerivAt
  · exact (hasDerivAt_pathLogPer hA hdiag ht.1 ht.2.le).differentiableAt.hasDerivAt

private theorem deriv_pathLogPer_nonneg' {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv (pathLogPer A) t := by
  intro t ht
  rcases n with _ | n
  · rw [pathLogPer_fin_zero A]
    simp
  · exact deriv_pathLogPer_nonneg hA hdiag ht.1 ht.2.le

private theorem goodSet_pathLogPer {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) :
    ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) →
      ∃ G : Finset (Fin n), (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 * frobOffDiagSq A G ≤
          deriv (pathLogPer A) t := by
  intro t ht ε _ hγ
  have ht1 : t < 1 := by linarith [ht.2]
  rcases n with _ | _ | m
  · refine ⟨univ, ?_⟩
    rw [pathLogPer_fin_zero A]
    simp [frobOffDiagSq]
  · refine ⟨univ, ?_⟩
    have h0 := deriv_pathLogPer_nonneg hA hdiag ht.1 ht1.le
    have hF : frobOffDiagSq A univ = 0 := by
      simp [frobOffDiagSq, Fin.eq_zero]
    rw [Finset.compl_univ, Finset.card_empty, hF]
    simpa using h0
  · exact ⟨_, goodSet_deriv_pathLogPer_ge hA hdiag ht.1 ht1 hγ.le⟩

end PathInterface

/-! ### Part 1: unconditional permanent lower bounds -/

section LowerBounds

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

/-- **Lower-tail permanent bound**:
`(47/2000) ∑_{α_j < 1} (1 - α_j)² ≤ log per A`. -/
theorem log_permanent_ge_lower_tail (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    (47 / 2000 : ℝ) * ∑ j, (if hA.isHermitian.eigenvalues j < 1 then
        (1 - hA.isHermitian.eigenvalues j) ^ 2 else 0) ≤ Real.log A.permanent.re := by
  have h := lower_tail_of_goodSet hA hdiag pathLogPer_zero (continuousOn_pathLogPer hA hdiag)
    (hasDerivAt_pathLogPer_deriv hA hdiag) (deriv_pathLogPer_nonneg' hA hdiag)
    (goodSet_pathLogPer hA hdiag)
  rwa [pathLogPer_one] at h

/-- **Row-norm/Frobenius permanent bound**:
`(47/2000) / max(1, 2 R_max) · ‖A - I‖_F² ≤ log per A`. -/
theorem log_permanent_ge_frob_min (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    ((47 / 2000 : ℝ) / max 1 (2 * rowOffDiagSqMax A)) * frobOffDiagSq A Finset.univ ≤
      Real.log A.permanent.re := by
  have h := (row_norm_frobenius_of_goodSet hA hdiag pathLogPer_zero
    (continuousOn_pathLogPer hA hdiag) (hasDerivAt_pathLogPer_deriv hA hdiag)
    (deriv_pathLogPer_nonneg' hA hdiag) (goodSet_pathLogPer hA hdiag)).1
  rwa [pathLogPer_one] at h

/-- **Frobenius-norm permanent bound**:
`(47/4000) min(2 ‖A - I‖_F², ‖A - I‖_F) ≤ log per A`. -/
theorem log_permanent_ge_frobNorm (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    (47 / 4000 : ℝ) * min (2 * frobNorm (A - 1) ^ 2) (frobNorm (A - 1)) ≤
      Real.log A.permanent.re := by
  have h := (row_norm_frobenius_of_goodSet hA hdiag pathLogPer_zero
    (continuousOn_pathLogPer hA hdiag) (hasDerivAt_pathLogPer_deriv hA hdiag)
    (deriv_pathLogPer_nonneg' hA hdiag) (goodSet_pathLogPer hA hdiag)).2
  rw [pathLogPer_one] at h
  have hF : frobNorm (A - 1) = Real.sqrt (frobOffDiagSq A Finset.univ) := by
    rw [frobNorm, sum_norm_sq_sub_one_eq_frobOffDiagSq hdiag]
  rwa [hF, Real.sq_sqrt (frobOffDiagSq_nonneg A Finset.univ)]

/-- **Discrete-threshold upper-tail permanent bound**: for every
`L_thr > 1`,
`(1/12) log (1 + (8/1029)(L_thr - 1)) ∑_{α_j > 2 L_thr} (α_j - 2 L_thr) ≤ log per A`. -/
theorem log_permanent_ge_upper_tail (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {L_thr : ℝ}
    (hL_thr : 1 < L_thr) :
    (1 / 12 : ℝ) * Real.log (1 + (8 / 1029 : ℝ) * (L_thr - 1)) *
        ∑ j, (if 2 * L_thr < hA.isHermitian.eigenvalues j then
          hA.isHermitian.eigenvalues j - 2 * L_thr else 0) ≤ Real.log A.permanent.re := by
  have h := upper_tail_discrete_of_goodSet hA hdiag pathLogPer_zero
    (continuousOn_pathLogPer hA hdiag) (hasDerivAt_pathLogPer_deriv hA hdiag)
    (deriv_pathLogPer_nonneg' hA hdiag) (goodSet_pathLogPer hA hdiag) hL_thr
  rwa [pathLogPer_one] at h

private theorem ite_sq_le_add' (a M : ℝ) :
    (if a ≤ M then (a - 1) ^ 2 else 0) ≤
      (if a < 1 then (1 - a) ^ 2 else 0) + (if 1 < a ∧ a ≤ M then (a - 1) ^ 2 else 0) := by
  by_cases h1 : a ≤ M
  · rcases lt_trichotomy a 1 with h | h | h
    · have h' : ¬ 1 < a := not_lt.2 h.le
      simp only [h1, h, h', false_and, ↓reduceIte, add_zero]
      exact le_of_eq (by ring)
    · subst h
      simp
    · have h' : ¬ a < 1 := not_lt.2 h.le
      simp only [h1, h, h', and_self, ↓reduceIte, zero_add, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

/-- **Mid-range and bulk permanent bounds**: for every `M > 1`,
with `K = max(1, (M - 1)²)`, `∑_{1 < α_j ≤ M} (α_j - 1)² ≤ (K / (47/2000)) log per A` and
`∑_{α_j ≤ M} (α_j - 1)² ≤ ((1 + K) / (47/2000)) log per A`. -/
theorem log_permanent_ge_mid_range_and_bulk (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {M : ℝ} (_hM : 1 < M) :
    ∑ j, (if 1 < hA.isHermitian.eigenvalues j ∧ hA.isHermitian.eigenvalues j ≤ M then
        (hA.isHermitian.eigenvalues j - 1) ^ 2 else 0) ≤
      (max 1 ((M - 1) ^ 2) / (47 / 2000 : ℝ)) * Real.log A.permanent.re ∧
    ∑ j, (if hA.isHermitian.eigenvalues j ≤ M then
        (hA.isHermitian.eigenvalues j - 1) ^ 2 else 0) ≤
      ((1 + max 1 ((M - 1) ^ 2)) / (47 / 2000 : ℝ)) * Real.log A.permanent.re := by
  set α := hA.isHermitian.eigenvalues with hα
  set K : ℝ := max 1 ((M - 1) ^ 2) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  set Smid := ∑ j, (if 1 < α j ∧ α j ≤ M then (α j - 1) ^ 2 else 0) with hSmid
  set Slow := ∑ j, (if α j < 1 then (1 - α j) ^ 2 else 0) with hSlow
  set Sbulk := ∑ j, (if α j ≤ M then (α j - 1) ^ 2 else 0) with hSbulk
  have hgoodX : ∀ G : Finset (Fin n), (0 : ℝ) ≤ (Gᶜ.card : ℝ) := fun _ => by positivity
  have engine := fun (T : ℝ) (hT : ∀ G : Finset (Fin n),
      T ≤ (Gᶜ.card : ℝ) + frobOffDiagSq A G) =>
    goodSet_engine (X := fun G : Finset (Fin n) => (Gᶜ.card : ℝ)) (Y := frobOffDiagSq A)
      (T := T) pathLogPer_zero (continuousOn_pathLogPer hA hdiag)
      (hasDerivAt_pathLogPer_deriv hA hdiag) (deriv_pathLogPer_nonneg' hA hdiag)
      (goodSet_pathLogPer hA hdiag) hgoodX (frobOffDiagSq_nonneg A) hT
  have hlow : ∀ G : Finset (Fin n), Slow ≤ (Gᶜ.card : ℝ) + frobOffDiagSq A G := fun G => by
    have h1 := sum_lowerTail_le_card_compl_add hA G
    rwa [sum_sq_eigenvalues_submatrix_sub_one hA.1 hdiag G] at h1
  have hmid : ∀ G : Finset (Fin n), Smid ≤ K * ((Gᶜ.card : ℝ) + frobOffDiagSq A G) := by
    intro G
    have h2 := sum_midTail_le_card_compl_add hA.1 G M
    rw [sum_sq_eigenvalues_submatrix_sub_one hA.1 hdiag G] at h2
    have hY := frobOffDiagSq_nonneg A G
    have hX : (0 : ℝ) ≤ Gᶜ.card := by positivity
    have hMK : (M - 1) ^ 2 ≤ K := le_max_right _ _
    nlinarith
  have hbulk : Sbulk ≤ Slow + Smid := by
    rw [hSbulk, hSlow, hSmid, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ite_sq_le_add' _ _
  have e1 := engine (Smid / K) fun G => by
    rw [div_le_iff₀ hK0]
    linarith [hmid G]
  have e2 := engine (Sbulk / (1 + K)) fun G => by
    rw [div_le_iff₀ (by linarith)]
    linarith [hmid G, hlow G]
  rw [pathLogPer_one] at e1 e2
  constructor
  · calc Smid = K / (47 / 2000) * (47 / 2000 * (Smid / K)) := by field_simp
      _ ≤ K / (47 / 2000) * Real.log A.permanent.re :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
  · calc Sbulk = (1 + K) / (47 / 2000) * (47 / 2000 * (Sbulk / (1 + K))) := by
          field_simp
      _ ≤ (1 + K) / (47 / 2000) * Real.log A.permanent.re :=
          mul_le_mul_of_nonneg_left e2 (by positivity)

/-- **Mid-range permanent bound**: for every `M > 1`,
`∑_{1 < α_j ≤ M} (α_j - 1)² ≤ (max(1, (M - 1)²) / (47/2000)) log per A`. -/
theorem log_permanent_ge_mid_range (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {M : ℝ}
    (hM : 1 < M) :
    ∑ j, (if 1 < hA.isHermitian.eigenvalues j ∧ hA.isHermitian.eigenvalues j ≤ M then
        (hA.isHermitian.eigenvalues j - 1) ^ 2 else 0) ≤
      (max 1 ((M - 1) ^ 2) / (47 / 2000 : ℝ)) * Real.log A.permanent.re :=
  (log_permanent_ge_mid_range_and_bulk hA hdiag hM).1

/-- **Bulk permanent bound**: for every `M > 1`,
`∑_{α_j ≤ M} (α_j - 1)² ≤ ((1 + max(1, (M - 1)²)) / (47/2000)) log per A`. -/
theorem log_permanent_ge_bulk (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {M : ℝ}
    (hM : 1 < M) :
    ∑ j, (if hA.isHermitian.eigenvalues j ≤ M then
        (hA.isHermitian.eigenvalues j - 1) ^ 2 else 0) ≤
      ((1 + max 1 ((M - 1) ^ 2)) / (47 / 2000 : ℝ)) * Real.log A.permanent.re :=
  (log_permanent_ge_mid_range_and_bulk hA hdiag hM).2

end LowerBounds


/-! ### Part 2: the generating-function bound on normalized immanants -/

section GenFun

open Filter Topology

/-- Robbins' upper bound on the Stirling sequence: `log s_k ≤ log √π + 1/(12k)`. -/
private theorem log_stirlingSeq_le {k : ℕ} (hk : k ≠ 0) :
    Real.log (Stirling.stirlingSeq k) ≤ Real.log (√Real.pi) + 1 / (12 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have tel : ∀ N, k ≤ N → Real.log (Stirling.stirlingSeq k) - Real.log (Stirling.stirlingSeq N) ≤
      1 / (12 * k) - 1 / (12 * N) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hkN ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le N
      have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hk0 (by exact_mod_cast hkN)
      have he : (1 : ℝ) / (12 * N * (N + 1)) = 1 / (12 * N) - 1 / (12 * (N + 1)) := by
        field_simp; ring
      push_cast
      linarith
  have hlim : Tendsto (fun N => Real.log (Stirling.stirlingSeq N)) atTop
      (𝓝 (Real.log (√Real.pi))) :=
    ((Real.continuousAt_log (by positivity)).tendsto).comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hge : Real.log (Stirling.stirlingSeq k) - 1 / (12 * k) ≤ Real.log (√Real.pi) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    have := tel N hN
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hk0 (by exact_mod_cast hN)
    have : (0 : ℝ) ≤ 1 / (12 * N) := by positivity
    linarith
  linarith

/-- Robbins' upper Stirling bound:
`log k! ≤ k log k - k + (1/2) log k + (1/2) log (2π) + 1/(12k)`. -/
private theorem log_factorial_le {k : ℕ} (hk : k ≠ 0) :
    Real.log (k.factorial : ℝ) ≤ k * Real.log k - k + Real.log k / 2 +
      Real.log (2 * Real.pi) / 2 + 1 / (12 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h := log_stirlingSeq_le hk
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hk0.ne' (Real.exp_pos 1).ne',
    Real.log_exp, Real.log_mul (by norm_num) hk0.ne', Real.log_sqrt Real.pi_pos.le] at h
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  linarith

/-- The quadratic bound `-log (1 - x) ≤ x + c_φ x²` on `[0, ρ]`, with
`c_φ = (-log (1 - ρ) - ρ) / ρ²`. -/
private theorem neg_log_one_sub_le {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx0 : 0 ≤ x)
    (hxρ : x ≤ ρ) :
    -Real.log (1 - x) ≤ x + (-Real.log (1 - ρ) - ρ) / ρ ^ 2 * x ^ 2 := by
  have hser : ∀ y : ℝ, |y| < 1 →
      HasSum (fun m : ℕ => y ^ (m + 2) / ((m : ℝ) + 2)) (-Real.log (1 - y) - y) := by
    intro y hy
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hy)
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
      div_one] at h
    convert h using 2 with m
    push_cast
    ring_nf
  have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hρabs : |ρ| < 1 := by rw [abs_of_pos hρ0]; linarith
  have h1 := hser x hxabs
  have h2 := (hser ρ hρabs).mul_left ((x / ρ) ^ 2)
  have hle := hasSum_le (fun m => by
    have hxm : x ^ m ≤ ρ ^ m := pow_le_pow_left₀ hx0 hxρ m
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm]
    rw [div_pow, pow_add, pow_add ρ]
    field_simp
    nlinarith [sq_nonneg x, pow_nonneg hx0 m]) h1 h2
  have : (x / ρ) ^ 2 * (-Real.log (1 - ρ) - ρ) = (-Real.log (1 - ρ) - ρ) / ρ ^ 2 * x ^ 2 := by
    field_simp
  linarith

/-- The Stirling part of the generating-function bound: for row lengths `λ_i ≥ h ≥ 1` with
`∑_{i < h} λ_i = n` and `h² ≤ n`,
`∑_{i<h} (2 log λ_i! - 2 λ_i log λ_i + λ_i log n) - log n! ≤ -n + (1/2) √n log n + log (2π) √n`. -/
private theorem stirling_rows_le {n h : ℕ} (lam : ℕ → ℕ) (hh1 : 1 ≤ h) (hhn : h * h ≤ n)
    (hsum : ∑ i ∈ range h, lam i = n) (hrow : ∀ i ∈ range h, h ≤ lam i) :
    ∑ i ∈ range h, (2 * Real.log ((lam i).factorial : ℝ) - 2 * (lam i : ℝ) * Real.log (lam i) +
        (lam i : ℝ) * Real.log n) - Real.log (n.factorial : ℝ) ≤
      -(n : ℝ) + (1 / 2) * √(n : ℝ) * Real.log n + Real.log (2 * Real.pi) * √(n : ℝ) := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_iff_ne_zero.mpr (by omega)) (le_trans
    (Nat.le_mul_self h) hhn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  set s := √(n : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hn0
  have hss : s * s = n := Real.mul_self_sqrt hn0.le
  have hhs : (h : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt hh0.le hn0.le]
    exact_mod_cast (by nlinarith : h ^ 2 ≤ n)
  have hlogs : Real.log s = Real.log n / 2 := by rw [hs, Real.log_sqrt hn0.le]
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have h2pi : 1 ≤ Real.log (2 * Real.pi) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have := Real.pi_gt_three
    linarith
  set c : ℝ := Real.log n / 2 - 1 + Real.log (2 * Real.pi) + 1 / (6 * h) with hc
  have hterm : ∀ i ∈ range h, 2 * Real.log ((lam i).factorial : ℝ) -
      2 * (lam i : ℝ) * Real.log (lam i) + (lam i : ℝ) * Real.log n ≤
        (lam i : ℝ) * (-2 + 1 / s + Real.log n) + c := by
    intro i hi
    have hli : h ≤ lam i := hrow i hi
    have hl0 : (0 : ℝ) < lam i := by exact_mod_cast (lt_of_lt_of_le hh1 hli)
    have hlh : (h : ℝ) ≤ lam i := by exact_mod_cast hli
    have hF := log_factorial_le (k := lam i) (by omega)
    have hlog : Real.log (lam i) ≤ Real.log s + lam i / s - 1 := by
      have := Real.log_le_sub_one_of_pos (div_pos hl0 hs0)
      rw [Real.log_div hl0.ne' hs0.ne'] at this
      linarith
    have hinv : 1 / (12 * (lam i : ℝ)) ≤ 1 / (12 * h) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have e1 : (lam i : ℝ) / s = (lam i : ℝ) * (1 / s) := by ring
    have e2 : 1 / (6 * (h : ℝ)) = 2 * (1 / (12 * h)) := by field_simp; ring
    rw [hc, e2]
    rw [hlogs] at hlog
    nlinarith
  have hsumle := Finset.sum_le_sum hterm
  have hsumR : (∑ i ∈ range h, (lam i : ℝ)) = n := by exact_mod_cast hsum
  have hR : ∑ i ∈ range h, ((lam i : ℝ) * (-2 + 1 / s + Real.log n) + c) =
      n * (-2 + 1 / s + Real.log n) + h * c := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hsumR]
  rw [hR] at hsumle
  have hfac := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hns : (n : ℝ) * (1 / s) = s := by rw [← hss]; field_simp
  have hhc : (h : ℝ) * c = h * (Real.log n / 2) - h + h * Real.log (2 * Real.pi) + 1 / 6 := by
    rw [hc]; field_simp
  have hk1 : (h : ℝ) * (Real.log n / 2) ≤ s * (Real.log n / 2) :=
    mul_le_mul_of_nonneg_right hhs (by positivity)
  have hk2 : (h : ℝ) * (Real.log (2 * Real.pi) - 1) ≤ s * (Real.log (2 * Real.pi) - 1) :=
    mul_le_mul_of_nonneg_right hhs (by linarith)
  nlinarith

/-- **Generating-function Schur upper bound**.
Let `A` be an `n × n` correlation matrix with eigenvalues `α`, and `p ⊢ n` a partition of height
`h` with `h² ≤ n`, all of whose rows have length at least `h`, and width `W`. For `M₁ > 1` and
`0 < ρ < 1` with `W M₁ / n ≤ ρ`, set `β₂ = ∑_{i<h} λ_i² / n²`,
`c_φ = (-log (1 - ρ) - ρ) / ρ²` and `tilde(α)_j = min(α_j, M₁)`. Then
`log I_p(A) ≤ (1/2) √n log n + log (2π) √n + n c_φ β₂ + c_φ β₂ ∑_j (tilde(α)_j - 1)²
  + ∑_{α_j > M₁} (W log (α_j / M₁) - (α_j - M₁))`. -/
theorem log_normImmanant_le_genfun_bound {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n)
    (hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i)
    {M₁ ρ : ℝ} (hM₁ : 1 < M₁) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hWρ : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) * M₁ / n ≤ ρ)
    (hI : 0 < (normImmanant p A).re) :
    Real.log (normImmanant p A).re ≤
      (1 / 2 : ℝ) * √(n : ℝ) * Real.log n + Real.log (2 * Real.pi) * √(n : ℝ) +
      n * ((-Real.log (1 - ρ) - ρ) / ρ ^ 2) *
        ((∑ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
          ((YoungDiagram.ofPartition p).rowLen i : ℝ) ^ 2) / (n : ℝ) ^ 2) +
      ((-Real.log (1 - ρ) - ρ) / ρ ^ 2) *
        ((∑ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
          ((YoungDiagram.ofPartition p).rowLen i : ℝ) ^ 2) / (n : ℝ) ^ 2) *
        ∑ j : Fin n, (min (hA.isHermitian.eigenvalues j) M₁ - 1) ^ 2 +
      ∑ j : Fin n, (if M₁ < hA.isHermitian.eigenvalues j then
        ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) *
          Real.log (hA.isHermitian.eigenvalues j / M₁) -
          (hA.isHermitian.eigenvalues j - M₁) else 0) := by
  set μ := YoungDiagram.ofPartition p with hμ
  set h := μ.colLen 0 with hhdef
  set W := μ.rowLen 0 with hWdef
  set α := hA.isHermitian.eigenvalues with hα
  set cφ := (-Real.log (1 - ρ) - ρ) / ρ ^ 2 with hcφ
  set β₂ := (∑ i ∈ range h, (μ.rowLen i : ℝ) ^ 2) / (n : ℝ) ^ 2 with hβ₂
  set αt : Fin n → ℝ := fun j => min (α j) M₁ with hαt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM0 : 0 < M₁ := by linarith
  have hαnn : ∀ j, 0 ≤ α j := hA.eigenvalues_nonneg
  have hαt0 : ∀ j, 0 ≤ αt j := fun j => le_min (hαnn j) hM0.le
  have hαtM : ∀ j, αt j ≤ M₁ := fun j => min_le_right _ _
  have hαtα : ∀ j, αt j ≤ α j := fun j => min_le_left _ _
  -- the trace and the row sums
  have htrace : ∑ j, α j = n := by
    have h1 := hA.isHermitian.trace_eq_sum_eigenvalues
    have h2 : A.trace = n := by simp [Matrix.trace, hdiag]
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simp only [Complex.natCast_re, Complex.re_sum] at h3
    exact h3.symm
  have hcard : μ.card = n := YoungDiagram.card_ofPartition p
  have hsum : ∑ i ∈ range h, μ.rowLen i = n := by
    rw [← YoungAux.card_eq_sum_rowLen μ le_rfl, hcard]
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, Finset.range_zero, Finset.sum_empty] at hsum
      omega
    · exact h0
  have hrow' : ∀ i ∈ range h, h ≤ μ.rowLen i := fun i hi => hrow i (mem_range.1 hi)
  have hlam1 : ∀ i ∈ range h, 1 ≤ μ.rowLen i := fun i hi => le_trans hh1 (hrow' i hi)
  have hlamW : ∀ i, μ.rowLen i ≤ W := fun i => μ.rowLen_anti 0 i (Nat.zero_le _)
  set t : ℕ → ℝ := fun i => (μ.rowLen i : ℝ) / n with htdef
  have ht0 : ∀ i ∈ range h, 0 < t i := fun i hi => by
    have : (1 : ℝ) ≤ μ.rowLen i := by exact_mod_cast hlam1 i hi
    exact div_pos (by linarith) hn0
  have htx : ∀ i j, t i * αt j ≤ ρ := by
    intro i j
    have h1 : t i ≤ (W : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlamW i) hn0.le
    calc t i * αt j ≤ (W : ℝ) / n * M₁ :=
          mul_le_mul h1 (hαtM j) (hαt0 j) (by positivity)
      _ = (W : ℝ) * M₁ / n := by ring
      _ ≤ ρ := hWρ
  have htx1 : ∀ i j, t i * αt j < 1 := fun i j => lt_of_le_of_lt (htx i j) hρ1
  -- the chain of upper bounds
  have hA1 := normImmanant_le_squarefreeFrac_mul_schurPoly_div p hA
  have hf : (spechtChar p 1).re = hookDim μ := by
    rw [spechtChar_one_eq_hookDim, Complex.ofReal_re]
  rw [hf] at hA1
  have hB := schurPoly_le_truncate μ hαnn hM0
  have hC := schurPoly_div_hookDim_le_prod_hsymm μ (SquarefreeFraction.colLen_zero_le p) αt hαt0
  rw [hcard] at hC
  set H : ℕ → ℝ := fun i => MvPolynomial.aeval αt (MvPolynomial.hsymm (Fin n) ℝ (μ.rowLen i))
    with hHdef
  set E : ℕ → ℝ := fun i => ∏ j, (1 - t i * αt j)⁻¹ with hEdef
  have hD : ∀ i ∈ range h, H i ≤ (t i)⁻¹ ^ (μ.rowLen i) * E i := fun i hi =>
    hsymm_le_prod_inv hαt0 (ht0 i hi) (fun j => htx1 i j) _
  have hH0 : ∀ i, 0 ≤ H i := by
    intro i
    simp only [hHdef]
    rw [aeval_hsymm_eq_sum]
    exact sum_nonneg fun s _ => Multiset.prod_nonneg fun x hx => by
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hx
      exact hαt0 j
  have hE0 : ∀ i, 0 < E i := fun i => prod_pos fun j _ => inv_pos.2 (by linarith [htx1 i j])
  set sq := squarefreeFrac p with hsq
  set Ptr := ∏ j : Fin n, (if M₁ < α j then (α j / M₁) ^ W else 1) with hPtr
  have hsq0 : 0 < sq := by
    rw [hsq, squarefreeFrac]
    exact prod_pos fun i hi => by
      have : (0 : ℝ) < μ.rowLen i := by exact_mod_cast hlam1 i hi
      positivity
  have hPtr0 : 0 < Ptr := prod_pos fun j _ => by
    split_ifs with hj
    · exact pow_pos (div_pos (by linarith) hM0) _
    · exact one_pos
  have hsα0 : 0 ≤ schurPoly μ αt := schurPoly_nonneg μ hαt0
  have hfpos : 0 < hookDim μ := hookDim_pos μ
  have hchain : (normImmanant p A).re ≤ sq * Ptr * (((n.factorial : ℝ))⁻¹ *
      ∏ i ∈ range h, ((μ.rowLen i).factorial : ℝ) * ((t i)⁻¹ ^ (μ.rowLen i) * E i)) := by
    calc (normImmanant p A).re ≤ sq * schurPoly μ α / hookDim μ := hA1
      _ ≤ sq * (schurPoly μ αt * Ptr) / hookDim μ := by
          gcongr
      _ = sq * Ptr * (schurPoly μ αt / hookDim μ) := by ring
      _ ≤ sq * Ptr * (((n.factorial : ℝ))⁻¹ *
          ∏ i ∈ range h, ((μ.rowLen i).factorial : ℝ) * H i) := by
          gcongr
      _ ≤ _ := by
          gcongr ?_ * (_ * ?_)
          refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (hH0 i))
            fun i hi => mul_le_mul_of_nonneg_left (hD i hi) (by positivity)
  have hlog := Real.log_le_log hI hchain
  -- logarithms of the factors
  have hlpos : ∀ i ∈ range h, (0 : ℝ) < μ.rowLen i := fun i hi => by
    exact_mod_cast hlam1 i hi
  have hlogsq : Real.log sq = ∑ i ∈ range h, (Real.log ((μ.rowLen i).factorial : ℝ) -
      (μ.rowLen i : ℝ) * Real.log (μ.rowLen i)) := by
    rw [hsq, squarefreeFrac, Real.log_prod fun i hi => by
      have := hlpos i hi
      positivity]
    refine sum_congr rfl fun i hi => ?_
    have := hlpos i hi
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  have hlogPtr : Real.log Ptr = ∑ j, (if M₁ < α j then (W : ℝ) * Real.log (α j / M₁) else 0) := by
    rw [hPtr, Real.log_prod fun j _ => by
      split_ifs with hj
      · exact (pow_pos (div_pos (by linarith) hM0) _).ne'
      · exact one_ne_zero]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Real.log_pow]
  have hlogE : ∀ i ∈ range h, Real.log (E i) ≤ ∑ j, (t i * αt j + cφ * (t i * αt j) ^ 2) := by
    intro i hi
    show Real.log (∏ j, (1 - t i * αt j)⁻¹) ≤ _
    rw [Real.log_prod fun j _ => (inv_pos.2 (by linarith [htx1 i j])).ne']
    refine sum_le_sum fun j _ => ?_
    rw [Real.log_inv]
    exact neg_log_one_sub_le hρ0 hρ1 (mul_nonneg (ht0 i hi).le (hαt0 j)) (htx i j)
  have hlogterm : ∀ i ∈ range h,
      Real.log (((μ.rowLen i).factorial : ℝ) * ((t i)⁻¹ ^ (μ.rowLen i) * E i)) =
        (2 * Real.log ((μ.rowLen i).factorial : ℝ) - 2 * (μ.rowLen i : ℝ) *
          Real.log (μ.rowLen i) + (μ.rowLen i : ℝ) * Real.log n) -
        (Real.log ((μ.rowLen i).factorial : ℝ) - (μ.rowLen i : ℝ) * Real.log (μ.rowLen i)) +
        Real.log (E i) := by
    intro i hi
    have hl := hlpos i hi
    have ht' : (t i)⁻¹ = n / μ.rowLen i := by simp only [htdef, inv_div]
    have hE := hE0 i
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hE.ne',
      Real.log_pow, ht', Real.log_div hn0.ne' hl.ne']
    ring
  have hprodpos : ∀ i ∈ range h,
      ((μ.rowLen i).factorial : ℝ) * ((t i)⁻¹ ^ (μ.rowLen i) * E i) ≠ 0 := fun i hi => by
    have := ht0 i hi
    have := hE0 i
    positivity
  have hlogR : Real.log (sq * Ptr * (((n.factorial : ℝ))⁻¹ *
      ∏ i ∈ range h, ((μ.rowLen i).factorial : ℝ) * ((t i)⁻¹ ^ (μ.rowLen i) * E i))) =
      Real.log sq + Real.log Ptr + (-Real.log (n.factorial : ℝ) +
        ∑ i ∈ range h, Real.log (((μ.rowLen i).factorial : ℝ) *
          ((t i)⁻¹ ^ (μ.rowLen i) * E i))) := by
    have hP : ∏ i ∈ range h, ((μ.rowLen i).factorial : ℝ) * ((t i)⁻¹ ^ (μ.rowLen i) * E i) ≠ 0 :=
      prod_ne_zero_iff.2 hprodpos
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hsq0.ne' hPtr0.ne',
      Real.log_mul (by positivity) hP, Real.log_inv, Real.log_prod hprodpos]
  rw [hlogR, sum_congr rfl hlogterm, sum_add_distrib, sum_sub_distrib, ← hlogsq] at hlog
  have hst := stirling_rows_le μ.rowLen hh1 hh hsum hrow'
  -- the double sum over rows and eigenvalues
  have hti : ∑ i ∈ range h, t i = 1 := by
    simp only [htdef]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hn0.ne']
  have hti2 : ∑ i ∈ range h, t i ^ 2 = β₂ := by
    simp only [htdef, div_pow]
    rw [← Finset.sum_div]
  have hrowsum : ∀ i, ∑ j, (t i * αt j + cφ * (t i * αt j) ^ 2) =
      t i * ∑ j, αt j + t i ^ 2 * (cφ * ∑ j, αt j ^ 2) := by
    intro i
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
  have hEsum : ∑ i ∈ range h, Real.log (E i) ≤ ∑ j, αt j + cφ * β₂ * ∑ j, αt j ^ 2 := by
    calc ∑ i ∈ range h, Real.log (E i)
        ≤ ∑ i ∈ range h, ∑ j, (t i * αt j + cφ * (t i * αt j) ^ 2) := sum_le_sum hlogE
      _ = (∑ i ∈ range h, t i) * ∑ j, αt j + (∑ i ∈ range h, t i ^ 2) *
          (cφ * ∑ j, αt j ^ 2) := by
          rw [sum_congr rfl fun i _ => hrowsum i, sum_add_distrib, ← sum_mul, ← sum_mul]
      _ = ∑ j, αt j + cφ * β₂ * ∑ j, αt j ^ 2 := by rw [hti, hti2]; ring
  -- the eigenvalue identities
  have hαtsum : ∑ j, αt j = n - ∑ j, (if M₁ < α j then α j - M₁ else 0) := by
    rw [← htrace, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [hαt]
    split_ifs with hj
    · rw [min_eq_right hj.le]; ring
    · rw [min_eq_left (not_lt.1 hj)]; ring
  have hαtle : ∑ j, αt j ≤ n := htrace ▸ sum_le_sum fun j _ => hαtα j
  have hαt2 : ∑ j, αt j ^ 2 = ∑ j, (αt j - 1) ^ 2 + 2 * ∑ j, αt j - n := by
    have e : ∀ j, αt j ^ 2 = (αt j - 1) ^ 2 + 2 * αt j - 1 := fun j => by ring
    rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp
  have hlast : ∑ j, (if M₁ < α j then (W : ℝ) * Real.log (α j / M₁) - (α j - M₁) else 0) =
      ∑ j, (if M₁ < α j then (W : ℝ) * Real.log (α j / M₁) else 0) -
        ∑ j, (if M₁ < α j then α j - M₁ else 0) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  have hcφ0 : 0 ≤ cφ := div_nonneg (by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - ρ)
    linarith) (by positivity)
  have hβ0 : 0 ≤ β₂ := by positivity
  have hkey : cφ * β₂ * ∑ j, αt j ^ 2 ≤ cφ * β₂ * (n + ∑ j, (αt j - 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hlast]
  linarith

end GenFun


/-! ### Part 3: the permanent cap and the operator-norm cap -/

section Cap

/-- The upper-tail rate `g(L) = (1/12) log (1 + (8/1029)(L - 1))` is at least `B` once
`L ≥ 1 + (1029/8) e^{12 B}`. -/
private theorem upper_tail_rate_ge {L B : ℝ} (hL : 1 + (1029 / 8) * Real.exp (12 * B) ≤ L) :
    B ≤ (1 / 12 : ℝ) * Real.log (1 + (8 / 1029 : ℝ) * (L - 1)) := by
  have h1 : Real.exp (12 * B) ≤ 1 + (8 / 1029 : ℝ) * (L - 1) := by
    have : Real.exp (12 * B) ≤ (8 / 1029 : ℝ) * (L - 1) := by linarith
    linarith
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  linarith

/-- An upper-tail sum controls the mass above `4 L`: if `g(L) ≥ B > 0`, then
`∑_{α_j > 4L} α_j ≤ 2 log per A / B`. -/
private theorem sum_gt_le_of_upper_tail {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {L B : ℝ} (hL1 : 1 < L) (hB : 0 < B)
    (hLB : 1 + (1029 / 8) * Real.exp (12 * B) ≤ L) :
    B * ∑ j, (if 4 * L < hA.isHermitian.eigenvalues j then hA.isHermitian.eigenvalues j else 0) ≤
      2 * Real.log A.permanent.re := by
  set α := hA.isHermitian.eigenvalues
  have hU := log_permanent_ge_upper_tail hA hdiag hL1
  have hg := upper_tail_rate_ge hLB
  set U := ∑ j, (if 2 * L < α j then α j - 2 * L else 0) with hUdef
  have hU0 : 0 ≤ U := sum_nonneg fun j _ => by split_ifs with h <;> linarith
  have hpt : ∑ j, (if 4 * L < α j then α j else 0) ≤ 2 * U := by
    rw [hUdef, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases h4 : 4 * L < α j
    · have h2 : 2 * L < α j := by linarith
      simp only [h4, h2, ↓reduceIte]
      linarith
    · simp only [h4, ↓reduceIte]
      split_ifs with h2 <;> linarith
  have : B * U ≤ Real.log A.permanent.re :=
    le_trans (mul_le_mul_of_nonneg_right hg hU0) hU
  nlinarith

/-- Pointwise splitting of the truncated eigenvalue sum `∑_j (min(α_j, M₁) - 1)²`. -/
private theorem sum_trunc_sq_le {n : ℕ} (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) {M₁ M : ℝ}
    (hM₁ : 1 ≤ M₁) (hM : 1 ≤ M) :
    ∑ j, (min (α j) M₁ - 1) ^ 2 ≤ ∑ j, (if α j ≤ M then (α j - 1) ^ 2 else 0) +
      M₁ * ∑ j, (if M < α j then α j else 0) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hαj := hα j
  by_cases hjM : α j ≤ M
  · have h4 : ¬ M < α j := not_lt.2 hjM
    simp only [hjM, h4, ↓reduceIte, mul_zero, add_zero]
    rcases le_total (α j) M₁ with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1]
      nlinarith
  · have h4 : M < α j := lt_of_not_ge hjM
    simp only [hjM, h4, ↓reduceIte, zero_add]
    have hm1 : 1 ≤ min (α j) M₁ := le_min (by linarith) hM₁
    have hm2 : min (α j) M₁ ≤ M₁ := min_le_right _ _
    have hm3 : min (α j) M₁ ≤ α j := min_le_left _ _
    nlinarith

/-- Pointwise bound on the truncation tail `∑_{α_j > M₁} (W log (α_j / M₁) - (α_j - M₁))`. -/
private theorem sum_log_tail_le {n : ℕ} (α : Fin n → ℝ) {W M₁ D : ℝ} (hW0 : 0 ≤ W)
    (hM₁ : 0 < M₁) (hWD : W ≤ D * M₁) :
    ∑ j, (if M₁ < α j then W * Real.log (α j / M₁) - (α j - M₁) else 0) ≤
      D * ∑ j, (if M₁ < α j then α j else 0) := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs with hj
  · have hq : 0 < α j / M₁ := div_pos (by linarith) hM₁
    have hlog : Real.log (α j / M₁) ≤ α j / M₁ := by
      have := Real.log_le_sub_one_of_pos hq
      linarith
    have h1 : W * Real.log (α j / M₁) ≤ W * (α j / M₁) := mul_le_mul_of_nonneg_left hlog hW0
    have h2 : W * (α j / M₁) ≤ D * M₁ * (α j / M₁) := mul_le_mul_of_nonneg_right hWD hq.le
    have h3 : D * M₁ * (α j / M₁) = D * α j := by field_simp
    linarith
  · simp

/-- The numerical core of the permanent cap. -/
private theorem cap_numeric {x ln P C_box δ C_P a C' l2 cφ β₂ S₂ T₁ N Bulk V V₁ K M₁ : ℝ}
    (hx0 : 0 < x) (hC0 : 0 < C_box) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hP0 : 0 ≤ P)
    (hmain : P < 1 / 2 * x * ln + l2 * x + N + cφ * β₂ * S₂ + T₁)
    (hN : N ≤ C_box * x) (hcφ1 : cφ ≤ 1) (hβ0 : 0 ≤ β₂) (hS₂0 : 0 ≤ S₂)
    (hS₂ : S₂ ≤ Bulk + M₁ * V) (hBulk : Bulk ≤ K * P) (hV : 3 / δ * V ≤ 2 * P)
    (hβx : β₂ * x ≤ C_box) (hKx : C_box * K ≤ δ / 3 * x) (hM₁ : M₁ = x / (2 * C_box))
    (hK0 : 0 ≤ K) (hV0 : 0 ≤ V) (hT₁ : T₁ ≤ 2 * C_box ^ 2 * V₁)
    (hV₁ : 12 * C_box ^ 2 / δ * V₁ ≤ 2 * P) (hC' : C' = l2 + C_box) (hln : C' ≤ a / 2 * ln)
    (hCP : (1 - δ) * C_P = 1 / 2 + a / 2) :
    P < C_P * x * ln := by
  -- `β₂ S₂ ≤ (2δ/3) P`
  have hV' : V ≤ 2 * δ / 3 * P := by
    have e : 3 / δ * V = (3 / δ) * V := rfl
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ0] at hV
    linarith
  have hb1 : β₂ * (K * P) ≤ δ / 3 * P := by
    have h1 : β₂ * K * x ≤ δ / 3 * x := by
      have : β₂ * x * K ≤ C_box * K := mul_le_mul_of_nonneg_right hβx hK0
      linarith
    have h2 : β₂ * K ≤ δ / 3 := le_of_mul_le_mul_right h1 hx0
    have := mul_le_mul_of_nonneg_right h2 hP0
    linarith
  have hβM : β₂ * M₁ ≤ 1 / 2 := by
    rw [hM₁]
    have e : β₂ * (x / (2 * C_box)) = β₂ * x / (2 * C_box) := by ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have hβM0 : 0 ≤ β₂ * M₁ := by
    rw [hM₁]; positivity
  have hb2 : β₂ * M₁ * V ≤ δ / 3 * P := by
    have h1 : β₂ * M₁ * V ≤ 1 / 2 * V := mul_le_mul_of_nonneg_right hβM hV0
    linarith
  have hS₂P : cφ * β₂ * S₂ ≤ 2 * δ / 3 * P := by
    have h1 : cφ * (β₂ * S₂) ≤ β₂ * S₂ :=
      mul_le_of_le_one_left (mul_nonneg hβ0 hS₂0) hcφ1
    have h2 : β₂ * S₂ ≤ β₂ * (K * P) + β₂ * M₁ * V := by
      have := mul_le_mul_of_nonneg_left (le_trans hS₂ (add_le_add hBulk le_rfl)) hβ0
      linarith
    linarith
  -- `T₁ ≤ (δ/3) P`
  have hT₁P : T₁ ≤ δ / 3 * P := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ0] at hV₁
    linarith
  -- combining
  have hmain' : (1 - δ) * P < 1 / 2 * x * ln + C' * x := by
    rw [hC']; linarith
  have hlnx : C' * x ≤ a / 2 * ln * x := mul_le_mul_of_nonneg_right hln hx0.le
  have h1 : (1 - δ) * P < (1 - δ) * (C_P * x * ln) := by
    have e : (1 - δ) * (C_P * x * ln) = (1 / 2 + a / 2) * x * ln := by rw [← hCP]; ring
    rw [e]
    linarith
  exact lt_of_mul_lt_mul_left h1 (by linarith)

/-- **The permanent cap**, for every box constant `C_box ≥ 1`.
For every `C_P > 1/2` there is `N₀` such that for `n ≥ N₀`, every `n × n` correlation matrix `A`
and every partition `p ⊢ n` of height `h` with `h² ≤ n`, all rows of length at least `h`, and
width at most `C_box √n`, if `per A < I_p(A)` then `log per A < C_P √n log n`. -/
theorem permanent_cap_of_boundedBox {C_box : ℝ} (hC : 1 ≤ C_box) {C_P : ℝ} (hCP : 1 / 2 < C_P) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → (∀ i, A i i = 1) →
      ∀ p : Nat.Partition n,
        (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n →
        (∀ i < (YoungDiagram.ofPartition p).colLen 0,
          (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i) →
        ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * √(n : ℝ) →
        A.permanent.re < (normImmanant p A).re →
        Real.log A.permanent.re < C_P * √(n : ℝ) * Real.log n := by
  -- constants
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = C_P - 1 / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  have hCP0 : 0 < C_P := by linarith
  have hC0 : 0 < C_box := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = a / (2 * C_P) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : (1 - δ) * C_P = 1 / 2 + a / 2 := by rw [hδ, ha]; field_simp; ring
  have hδlt : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 1 + (1029 / 8) * Real.exp (12 * (3 / δ)) := ⟨_, rfl⟩
  have hL1 : 1 < L := by rw [hLdef]; have := Real.exp_pos (12 * (3 / δ)); linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (1 + max 1 ((4 * L - 1) ^ 2)) / (47 / 2000 : ℝ) :=
    ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hKdef]
    have : (1 : ℝ) ≤ max 1 ((4 * L - 1) ^ 2) := le_max_left _ _
    positivity
  obtain ⟨B₃, hB₃⟩ : ∃ B₃ : ℝ, B₃ = 12 * C_box ^ 2 / δ := ⟨_, rfl⟩
  have hB₃0 : 0 < B₃ := by rw [hB₃]; positivity
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = 1 + (1029 / 8) * Real.exp (12 * B₃) := ⟨_, rfl⟩
  have hY1 : 1 < Y := by rw [hYdef]; have := Real.exp_pos (12 * B₃); linarith
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = Real.log (2 * Real.pi) + C_box := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max ((8 * C_box * Y) ^ 2)
      (max ((3 * C_box * K / δ) ^ 2) (max (Real.exp (2 * C' / a)) 1)) := ⟨_, rfl⟩
  refine ⟨⌈T⌉₊, fun n hn A hA hdiag p hh hrow hW hlt => ?_⟩
  have hnT : T ≤ n := le_trans (Nat.le_ceil T) (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := le_trans (by rw [hT]; simp) hnT
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hx0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hxx : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hxge : ∀ X : ℝ, X ^ 2 ≤ n → X ≤ √(n : ℝ) := fun X hX =>
    le_trans (le_abs_self X) (Real.abs_le_sqrt hX)
  have hxX1 : 8 * C_box * Y ≤ √(n : ℝ) := hxge _ (le_trans (by rw [hT]; simp) hnT)
  have hxX2 : 3 * C_box * K / δ ≤ √(n : ℝ) := hxge _ (le_trans (by rw [hT]; simp) hnT)
  have hlogn : 2 * C' / a ≤ Real.log n := by
    have h1 : Real.exp (2 * C' / a) ≤ n := le_trans (by rw [hT]; simp) hnT
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hln : C' ≤ a / 2 * Real.log n := by
    rw [div_le_iff₀ ha0] at hlogn
    linarith
  have hKx : C_box * K ≤ δ / 3 * √(n : ℝ) := by
    rw [div_le_iff₀ hδ0] at hxX2
    linarith
  -- the permanent and the immanant
  have hper1 : 1 ≤ A.permanent.re := one_le_permanent_of_corr hA hdiag
  have hP0 : 0 ≤ Real.log A.permanent.re := Real.log_nonneg hper1
  have hI0 : 0 < (normImmanant p A).re := lt_of_lt_of_le one_pos (hper1.trans hlt.le)
  have hPI : Real.log A.permanent.re < Real.log (normImmanant p A).re :=
    Real.log_lt_log (lt_of_lt_of_le one_pos hper1) hlt
  -- the truncation level `M₁ = √n / (2 C_box)`
  obtain ⟨M₁, hM₁def⟩ : ∃ M₁ : ℝ, M₁ = √(n : ℝ) / (2 * C_box) := ⟨_, rfl⟩
  have hM₁4 : 4 * Y ≤ M₁ := by
    rw [hM₁def, le_div_iff₀ (by positivity)]
    have : 4 * Y * (2 * C_box) = 8 * C_box * Y := by ring
    linarith
  have hM₁1 : 1 < M₁ := by linarith
  have hM₁0 : 0 < M₁ := by linarith
  have hWM : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ 2 * C_box ^ 2 * M₁ := by
    rw [hM₁def]
    have e : 2 * C_box ^ 2 * (√(n : ℝ) / (2 * C_box)) = C_box * √(n : ℝ) := by
      field_simp
    rw [e]
    exact hW
  have hWρ : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) * M₁ / n ≤ 1 / 2 := by
    have h1 : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) * M₁ ≤ C_box * √(n : ℝ) * M₁ :=
      mul_le_mul_of_nonneg_right hW hM₁0.le
    have e : C_box * √(n : ℝ) * M₁ = (√(n : ℝ) * √(n : ℝ)) / 2 := by
      rw [hM₁def]; field_simp
    rw [e, hxx] at h1
    rw [div_le_iff₀ hn0]
    linarith
  have hgen := log_normImmanant_le_genfun_bound hn1' hA hdiag p hh hrow hM₁1 (by norm_num)
    (by norm_num) hWρ hI0
  -- the constant `c_φ` at `ρ = 1/2`
  have hcφ' : (-Real.log (1 - 1 / 2) - 1 / 2) / (1 / 2 : ℝ) ^ 2 = 4 * (Real.log 2 - 1 / 2) := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hcφ'] at hgen
  have hcφ1 : 4 * (Real.log 2 - 1 / 2) ≤ 1 := by linarith [Real.log_two_lt_d9]
  -- the row-square sum `β₂`
  have hsum : ∑ i ∈ range ((YoungDiagram.ofPartition p).colLen 0),
      ((YoungDiagram.ofPartition p).rowLen i : ℝ) = n := by
    rw [← Nat.cast_sum, ← YoungAux.card_eq_sum_rowLen _ le_rfl, YoungDiagram.card_ofPartition]
  have hsq : ∑ i ∈ range ((YoungDiagram.ofPartition p).colLen 0),
      ((YoungDiagram.ofPartition p).rowLen i : ℝ) ^ 2 ≤
        ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) * n := by
    rw [← hsum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have : ((YoungDiagram.ofPartition p).rowLen i : ℝ) ≤ (YoungDiagram.ofPartition p).rowLen 0 :=
      by exact_mod_cast (YoungDiagram.ofPartition p).rowLen_anti 0 i (Nat.zero_le _)
    rw [sq]
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  generalize hβdef : (∑ i ∈ range ((YoungDiagram.ofPartition p).colLen 0),
      ((YoungDiagram.ofPartition p).rowLen i : ℝ) ^ 2) / (n : ℝ) ^ 2 = β₂ at hgen
  have hβ0 : 0 ≤ β₂ := by rw [← hβdef]; positivity
  have hnβ : (n : ℝ) * β₂ ≤ C_box * √(n : ℝ) := by
    rw [← hβdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsq hn0.le
    have h2 := mul_le_mul_of_nonneg_right hW (by positivity : (0 : ℝ) ≤ n * n)
    have e : (n : ℝ) ^ 2 = n * n := sq _
    rw [e]
    nlinarith only [h1, h2]
  have hβx : β₂ * √(n : ℝ) ≤ C_box := by
    have e : (n : ℝ) * β₂ = √(n : ℝ) * (β₂ * √(n : ℝ)) := by
      calc (n : ℝ) * β₂ = (√(n : ℝ) * √(n : ℝ)) * β₂ := by rw [hxx]
        _ = _ := by ring
    rw [e] at hnβ
    exact le_of_mul_le_mul_left (by linarith) hx0
  have hN : (n : ℝ) * (4 * (Real.log 2 - 1 / 2)) * β₂ ≤ C_box * √(n : ℝ) := by
    have : (n : ℝ) * β₂ * (4 * (Real.log 2 - 1 / 2)) ≤ n * β₂ :=
      mul_le_of_le_one_right (by positivity) hcφ1
    linarith
  -- eigenvalue sums
  have hαnn : ∀ j, 0 ≤ hA.isHermitian.eigenvalues j := hA.eigenvalues_nonneg
  have hS₂ := sum_trunc_sq_le hA.isHermitian.eigenvalues hαnn hM₁1.le (M := 4 * L) (by linarith)
  have hBulk := log_permanent_ge_bulk hA hdiag (M := 4 * L) (by linarith)
  rw [← hKdef] at hBulk
  have hV := sum_gt_le_of_upper_tail hA hdiag hL1 (B := 3 / δ) (by positivity) (by rw [hLdef])
  have hT₁ := sum_log_tail_le hA.isHermitian.eigenvalues (Nat.cast_nonneg _) hM₁0 hWM
  have hY' : 1 + (1029 / 8) * Real.exp (12 * B₃) ≤ M₁ / 4 := by rw [← hYdef]; linarith
  have hV₁ := sum_gt_le_of_upper_tail hA hdiag (L := M₁ / 4) (by linarith) hB₃0 hY'
  rw [show 4 * (M₁ / 4) = M₁ by ring, hB₃] at hV₁
  have hV0 : 0 ≤ ∑ j, (if 4 * L < hA.isHermitian.eigenvalues j then
      hA.isHermitian.eigenvalues j else 0) :=
    sum_nonneg fun j _ => by split_ifs <;> linarith [hαnn j]
  exact cap_numeric hx0 hC0 hδ0 hδlt hP0 (lt_of_lt_of_le hPI hgen) hN hcφ1 hβ0
    (sum_nonneg fun j _ => sq_nonneg _) hS₂ hBulk hV hβx hKx hM₁def hK0.le hV0 hT₁ hV₁ hC' hln
    hδ1

/-- **The operator-norm cap**, for every box constant `C_box ≥ 1`. For every
`C_op > 2` there is `N₀` such that for `n ≥ N₀`, every `n × n` correlation matrix `A` and every
partition `p ⊢ n` of height `h` with `h² ≤ n`, all rows of length at least `h`, and width at most
`C_box √n`, if `per A < I_p(A)` then every eigenvalue of `A` is below `C_op √n`. -/
theorem opNorm_cap_of_boundedBox {C_box : ℝ} (hC : 1 ≤ C_box) {C_op : ℝ} (hCop : 2 < C_op) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef), (∀ i, A i i = 1) →
      ∀ p : Nat.Partition n,
        (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n →
        (∀ i < (YoungDiagram.ofPartition p).colLen 0,
          (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i) →
        ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * √(n : ℝ) →
        A.permanent.re < (normImmanant p A).re →
        ∀ j : Fin n, hA.isHermitian.eigenvalues j < C_op * √(n : ℝ) := by
  obtain ⟨C_P, hCPdef⟩ : ∃ C_P : ℝ, C_P = (1 / 2 + C_op / 4) / 2 := ⟨_, rfl⟩
  have hCP : 1 / 2 < C_P := by rw [hCPdef]; linarith
  obtain ⟨N₁, hN₁⟩ := permanent_cap_of_boundedBox hC hCP
  have hb0 : 0 < C_op / 4 - C_P := by rw [hCPdef]; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max (N₁ : ℝ) (max 16 (max (Real.exp 8)
      (Real.exp ((2 * C_op + 2) / (C_op / 4 - C_P))))) := ⟨_, rfl⟩
  refine ⟨⌈T⌉₊, fun n hn A hA hdiag p hh hrow hW hlt j => ?_⟩
  have hnT : T ≤ n := le_trans (Nat.le_ceil T) (by exact_mod_cast hn)
  have hnN₁ : N₁ ≤ n := by
    have : (N₁ : ℝ) ≤ n := le_trans (by rw [hT]; simp) hnT
    exact_mod_cast this
  have hcap := hN₁ n hnN₁ A hA hdiag p hh hrow hW hlt
  have hn16 : (16 : ℝ) ≤ n := le_trans (by rw [hT]; simp) hnT
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog8 : 8 ≤ Real.log n := by
    have h1 : Real.exp 8 ≤ n := le_trans (by rw [hT]; simp) hnT
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlogb : (2 * C_op + 2) / (C_op / 4 - C_P) ≤ Real.log n := by
    have h1 : Real.exp ((2 * C_op + 2) / (C_op / 4 - C_P)) ≤ n := le_trans (by rw [hT]; simp) hnT
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hb : 2 * C_op + 2 ≤ (C_op / 4 - C_P) * Real.log n := by
    rw [div_le_iff₀ hb0] at hlogb; linarith
  by_contra hj
  rw [not_lt] at hj
  have hLG := log_permanent_ge_localizedGaussian hA hdiag (t := (√(√(n : ℝ)))⁻¹)
    (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn0))) ?_ (C_op * √(n : ℝ) / 2)
  rotate_left
  · rw [inv_lt_one₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn0)), Real.lt_sqrt (by norm_num),
      Real.lt_sqrt (by norm_num)]
    linarith
  generalize hα : hA.isHermitian.eigenvalues = α at hLG hj
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = √(n : ℝ) := ⟨_, rfl⟩
  rw [← hx] at hLG hj hcap
  have hx0 : 0 < x := by rw [hx]; exact Real.sqrt_pos.mpr hn0
  have hxx : x * x = n := by rw [hx]; exact Real.mul_self_sqrt hn0.le
  have hx4 : 4 ≤ x := by
    rw [hx, Real.le_sqrt (by norm_num) hn0.le]
    linarith
  have hlogx : Real.log x = Real.log n / 2 := by rw [hx, Real.log_sqrt hn0.le]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √x := ⟨_, rfl⟩
  rw [← hr] at hLG
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hx0
  have hrr : r * r = x := by rw [hr]; exact Real.mul_self_sqrt hx0.le
  have hr2 : 2 ≤ r := by
    rw [hr, Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have hlogr : Real.log r = Real.log x / 2 := by rw [hr, Real.log_sqrt hx0.le]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = r⁻¹ := ⟨_, rfl⟩
  rw [← ht] at hLG
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.mpr hr0
  have htr : t * r = 1 := by rw [ht]; exact inv_mul_cancel₀ hr0.ne'
  have ht12 : t ≤ 1 / 2 := by
    have : t * r ≤ t * 2 * (r / 2) := by nlinarith only [ht0, hr2]
    nlinarith only [htr, ht0, hr2]
  have hlogt : Real.log t = -(Real.log n / 4) := by
    rw [ht, Real.log_inv, hlogr, hlogx]; ring
  have hnt : (n : ℝ) * t ^ 2 = x := by
    have e : (n : ℝ) * t ^ 2 = x * ((t * r) * (t * r)) := by rw [← hxx, ← hrr]; ring
    rw [e, htr]; ring
  -- the path term
  have hpath : -(2 * x) ≤ (n : ℝ) * (t + Real.log (1 - t)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - t by linarith)
    have h2 : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have e : (1 + t + 2 * t ^ 2) * (1 - t) = 1 + t ^ 2 * (1 - 2 * t) := by ring
      rw [e]
      have : 0 ≤ t ^ 2 * (1 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
      linarith
    have h3 : -(2 * t ^ 2) ≤ t + Real.log (1 - t) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hn0.le
    linarith
  -- the localized-Gaussian bound at the large eigenvalue
  have hαj : C_op * x ≤ α j := hj
  have hαpos : 0 < α j := lt_of_lt_of_le (by positivity) hαj
  have hLj : C_op * x / 2 < α j := by
    have : 0 < C_op * x := by positivity
    linarith
  have hsingle : (1 + α j) * Real.log (1 + α j) + α j * Real.log t -
      (1 + Real.eulerMascheroniConstant) * α j ≤ ∑ k, (if C_op * x / 2 < α k then
        max 0 ((1 + α k) * Real.log (1 + α k) + α k * Real.log t -
          (1 + Real.eulerMascheroniConstant) * α k) else 0) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => if C_op * x / 2 < α k then
      max 0 ((1 + α k) * Real.log (1 + α k) + α k * Real.log t -
        (1 + Real.eulerMascheroniConstant) * α k) else 0)
      (fun k _ => by split_ifs <;> simp) (Finset.mem_univ j))
    simp only [hLj, ↓reduceIte]
    exact le_max_right _ _
  have hlogα : Real.log (C_op * x) ≤ Real.log (α j) := Real.log_le_log (by positivity) hαj
  rw [Real.log_mul (by positivity) hx0.ne', hlogx] at hlogα
  have hlogC : 0 ≤ Real.log C_op := Real.log_nonneg (by linarith)
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hlog1 : Real.log (α j) ≤ Real.log (1 + α j) := Real.log_le_log hαpos (by linarith)
  have hl0 : 0 ≤ Real.log (1 + α j) := Real.log_nonneg (by linarith)
  have hE0 : α j * Real.log (α j) ≤ (1 + α j) * Real.log (1 + α j) := by
    have h1 := mul_le_mul_of_nonneg_left hlog1 hαpos.le
    have h2 : α j * Real.log (1 + α j) ≤ (1 + α j) * Real.log (1 + α j) :=
      mul_le_mul_of_nonneg_right (by linarith) hl0
    linarith
  have hE1 : α j * (Real.log n / 4 - 2) ≤ (1 + α j) * Real.log (1 + α j) +
      α j * Real.log t - (1 + Real.eulerMascheroniConstant) * α j := by
    rw [hlogt]
    have h1 : α j * (Real.log n / 2) ≤ α j * Real.log (α j) :=
      mul_le_mul_of_nonneg_left (by linarith) hαpos.le
    have h2 : Real.eulerMascheroniConstant * α j ≤ α j := by
      have := mul_le_mul_of_nonneg_right hγ.le hαpos.le
      linarith
    linarith
  have hE2 : C_op * x * (Real.log n / 4 - 2) ≤ α j * (Real.log n / 4 - 2) :=
    mul_le_mul_of_nonneg_right hαj (by linarith)
  -- contradiction with the permanent cap
  have hP : C_op * x * (Real.log n / 4 - 2) - 2 * x ≤ Real.log A.permanent.re := by linarith
  have hbx := mul_le_mul_of_nonneg_right hb hx0.le
  linarith

end Cap

end Lieb
