/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A finite phase filter for paths

At a vertex there are at most two endpoint factors, one from each injective
endpoint list. Both denominators therefore cancel against the two factors in
the complex measure. Taking an odd number N of phases avoids the pole at -1,
even at weight one. Every remaining monomial of degree strictly between 0
and N sums to zero. There is no regularization parameter or limiting step.
-/

public section

namespace Lieb.Phase
open Finset
open scoped ComplexConjugate

variable {N : ℕ} {ζ : ℂ} {y : ℝ}

/-- The scalar Laurent weight for summing over the N-point phase grid. -/
@[expose] noncomputable def measure (N : ℕ) (y : ℝ) (z : ℂ) : ℂ :=
  (1 + y * z)^2 / (N * (2 * (y : ℂ) * z))

/-- The correction to the Laurent weight at a path endpoint. -/
@[expose] noncomputable def endpoint (y : ℝ) (z : ℂ) : ℂ := 2 * y * z / (1 + y * z)

/-- The scalar retention factor entering the norm of the phase weight. -/
@[expose] noncomputable def retention (y : ℝ) := 2 * y / (1 + y^2)

theorem phase_norm (hζ : IsPrimitiveRoot ζ N) (hN : 1 < N) (i : Fin N) :
    ‖ζ ^ i.val‖ = 1 := by
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega), one_pow]

theorem denominator_ne (hζ : IsPrimitiveRoot ζ N) (hN : Odd N) (hy : 0 < y) (i : Fin N) :
    1 + y * ζ ^ i.val ≠ 0 := by
  intro h
  have h1 : (y : ℂ) * ζ ^ i.val = -1 := by linear_combination h
  have hn := congrArg norm h1
  rw [norm_mul, norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one i.pos.ne',
    one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, norm_neg, norm_one] at hn
  rw [hn, Complex.ofReal_one, one_mul] at h1
  have he : (ζ ^ i.val) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [h1, hN.neg_one_pow] at he
  norm_num at he

theorem phase_sum (hζ : IsPrimitiveRoot ζ N) {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    ∑ i : Fin N, (ζ ^ i.val)^k = 0 := by
  have hne := hζ.pow_ne_one_of_pos_of_lt hk.ne' hkN
  have he : (ζ^k)^N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  simp_rw [← pow_mul, mul_comm _ k, pow_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ζ^k)^i), geom_sum_eq hne, he, sub_self, zero_div]

theorem scaled_sum (hζ : IsPrimitiveRoot ζ N) {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    ∑ i : Fin N, (2 * y * ζ ^ i.val)^k = 0 := by
  simp_rw [mul_pow]
  rw [← mul_sum, phase_sum hζ hk hkN, mul_zero]

theorem measure_sum (hζ : IsPrimitiveRoot ζ N) (hN : 1 < N) (hy : 0 < y) :
    ∑ i : Fin N, measure N y (ζ ^ i.val) = 1 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hs : ∑ i : Fin N, ζ ^ i.val = 0 := by simpa using phase_sum hζ one_pos hN
  have hi : ∑ i : Fin N, (ζ ^ i.val)⁻¹ = 0 := by
    have h : IsPrimitiveRoot ζ⁻¹ N := hζ.inv
    simpa [inv_pow] using phase_sum h one_pos hN
  have he (i : Fin N) : measure N y (ζ ^ i.val) =
      ((ζ ^ i.val)⁻¹ / (2*y) + 1 + y/2 * ζ ^ i.val) / N := by
    have hz := pow_ne_zero i.val (hζ.ne_zero (by omega))
    unfold measure
    field_simp
    ring
  simp_rw [he]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, ← sum_div, hi, ← mul_sum, hs]
  simp [hN']

/-- An endpoint may occur twice, an internal factor any number of times up
to the degree cutoff. Each repeated vertex kills the whole summand. -/
theorem filter_vertex (hζ : IsPrimitiveRoot ζ N) (hodd : Odd N) (hy : 0 < y)
    (a k : ℕ) (ha : a ≤ 2) (hk : k + 2 < N) :
    ∑ i : Fin N, measure N y (ζ ^ i.val) * endpoint y (ζ ^ i.val)^a *
      (2 * y * ζ ^ i.val)^k = if a + k ≤ 1 then 1 else 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  let u := fun i : Fin N => 2 * (y:ℂ) * ζ ^ i.val
  let v := fun i : Fin N => 1 + (y:ℂ) * ζ ^ i.val
  have hv (i : Fin N) : v i ≠ 0 := denominator_ne hζ hodd hy i
  have hu (i : Fin N) : u i ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hy')
    (pow_ne_zero _ (hζ.ne_zero (by omega)))
  have hpow (j : ℕ) (hj : j < N) : ∑ i, u i ^ j = if j = 0 then (N:ℂ) else 0 := by
    by_cases hz : j = 0
    · simp [hz]
    · rw [ite_eq_right hz]; exact scaled_sum hζ (Nat.pos_of_ne_zero hz) hj
  have hlin (i : Fin N) : v i = 1 + u i / 2 := by unfold u v; ring
  change (∑ i, v i ^ 2 / (N * u i) * (u i / v i)^a * u i ^ k) = _
  interval_cases a
  · cases k with
    | zero => simpa [measure, u, v] using measure_sum hζ (by omega) hy
    | succ l =>
      have he (i : Fin N) : v i ^ 2 / (N * u i) * (u i / v i)^0 * u i ^ (l+1) =
          (u i^l + u i^(l+1) + u i^(l+2)/4) / N := by
        rw [hlin, pow_zero, pow_succ (u i) (l+1), pow_succ]
        have := hu i
        field_simp
        ring
      simp_rw [he]
      rw [← sum_div, sum_add_distrib, sum_add_distrib, ← sum_div, hpow _ (by omega),
        hpow _ (by omega), hpow _ (by omega)]
      by_cases hl : l = 0
      · simp [hl, hN']
      · simp [hl, Nat.pos_of_ne_zero hl |>.not_ge]
  · have he (i : Fin N) : v i ^ 2 / (N * u i) * (u i / v i)^1 * u i ^ k =
        (u i^k + u i^(k+1)/2) / N := by
      have := hu i
      have := hv i
      rw [pow_one, pow_succ]
      field_simp
      rw [hlin]
      ring
    simp_rw [he]
    rw [← sum_div, sum_add_distrib, ← sum_div, hpow _ (by omega), hpow _ (by omega)]
    by_cases hf : k = 0
    · simp [hf, hN']
    · simp [hf]
  · have he (i : Fin N) : v i ^ 2 / (N * u i) * (u i / v i)^2 * u i ^ k =
        u i^(k+1) / N := by
      have := hu i
      have := hv i
      rw [pow_succ (u i) k]
      field_simp
    simp_rw [he]
    rw [← sum_div, hpow _ (by omega), ite_eq_right (by omega : k+1 ≠ 0),
      ite_eq_right (by omega : ¬ 2+k ≤ 1), zero_div]

theorem norm_measure (hζ : IsPrimitiveRoot ζ N) (hN : 1 < N) (hy : 0 < y) (i : Fin N) :
    ‖measure N y (ζ ^ i.val)‖ = ‖1 + y * ζ ^ i.val‖^2 / (N * (2 * y)) := by
  rw [measure, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, phase_norm hζ hN,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, Complex.norm_natCast]
  norm_num

theorem variation (hζ : IsPrimitiveRoot ζ N) (hN : 1 < N) (hy : 0 < y) :
    ∑ i : Fin N, ‖measure N y (ζ ^ i.val)‖ = (retention y)⁻¹ := by
  have hp : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : ∑ i : Fin N, (ζ ^ i.val).re = 0 := by
    rw [← Complex.re_sum]
    have h : ∑ i : Fin N, ζ ^ i.val = 0 := by simpa using phase_sum hζ one_pos hN
    rw [h, Complex.zero_re]
  have h (i : Fin N) : ‖1 + y * ζ ^ i.val‖^2 = 1 + y^2 + (2*y)*(ζ^i.val).re := by
    have hu : Complex.normSq (ζ^i.val) = 1 := by
      rw [← Complex.sq_norm, phase_norm hζ hN, one_pow]
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, hu, one_mul, Complex.conj_re]
    simp [Complex.normSq_ofReal, sq]
    ring
  simp_rw [norm_measure hζ hN hy, h]
  rw [← sum_div, sum_add_distrib, sum_const, ← mul_sum, hs, card_univ, Fintype.card_fin,
    nsmul_eq_mul, retention, inv_div, mul_zero, add_zero]
  field_simp

theorem endpoint_second (hζ : IsPrimitiveRoot ζ N) (hodd : Odd N) (hN : 1 < N)
    (hy : 0 < y) :
    ∑ i : Fin N, ‖measure N y (ζ ^ i.val)‖ * (‖endpoint y (ζ ^ i.val)‖^2 / y) = 2 := by
  have hp : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h (i : Fin N) : ‖measure N y (ζ ^ i.val)‖ * (‖endpoint y (ζ ^ i.val)‖^2 / y) =
      2 / (N : ℝ) := by
    have hne := norm_ne_zero_iff.mpr (denominator_ne hζ hodd hy i)
    rw [norm_measure hζ hN hy, endpoint, norm_div, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, phase_norm hζ hN]
    norm_num
    field_simp
  simp_rw [h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hp]

/-- Independent phases remove exactly the noninjective configurations. -/
theorem filter_all {ι : Type*} [Fintype ι] [DecidableEq ι] (hζ : IsPrimitiveRoot ζ N) (hodd : Odd N)
    (y : ι → ℝ) (hy : ∀ i, 0 < y i)
    (a k : ι → ℕ) (ha : ∀ i, a i ≤ 2) (hk : ∀ i, k i + 2 < N) :
    (∑ f : ι → Fin N, ∏ i, measure N (y i) (ζ ^ (f i).val) *
      endpoint (y i) (ζ ^ (f i).val)^(a i) *
      (2 * y i * ζ ^ (f i).val)^(k i)) = if ∀ i, a i + k i ≤ 1 then 1 else 0 := by
  rw [← Fintype.prod_sum (fun (i : ι) (j : Fin N) =>
    measure N (y i) (ζ ^ j.val) * endpoint (y i) (ζ ^ j.val)^(a i) *
      (2 * y i * ζ ^ j.val)^(k i))]
  simp_rw [fun i => filter_vertex hζ hodd (hy i) (a i) (k i) (ha i) (hk i)]
  split
  · rename_i h; exact prod_eq_one fun i _ => ite_eq_left (h i)
  · rename_i h; push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi.not_ge)

end Lieb.Phase
