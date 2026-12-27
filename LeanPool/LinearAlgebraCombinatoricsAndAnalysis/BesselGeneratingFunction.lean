/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The generating function of the Bessel functions, and their course in the order

For every complex `x` and every `z ≠ 0`,

`exp (x / 2 * (z - z⁻¹)) = ∑ₙ Jₙ(x) zⁿ`, the sum running over the integers

(`Complex.hasSum_besselJ_mul_zpow`), where `Jₙ` is Mathlib's `Complex.besselJ n`. Averaged over
the roots of unity it picks out the orders in an arithmetic progression
(`Complex.hasSum_besselJ_arithmetic_progression`).

For a real argument `x > 0` the values `Jₙ(x)` are positive, strictly decreasing and convex in the
order from the order `x - 1` on (`Complex.besselJ_succ_pos_lt`,
`Complex.two_mul_besselJ_succ_le`). Both follow from the recurrence of three orders, read downwards
from an order so great that the first term of the series prevails.

Adapted and generalized from EulerArchivesProofs, module `E136`.

## References

* *NIST Digital Library of Mathematical Functions*, 10.2.2, 10.6.1, 10.12.1.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §§ 2.1, 2.12.
-/

@[expose] public section

open Filter Finset Topology

namespace Complex

/-- The series of the Bessel function of a natural order. -/
theorem hasSum_besselJ_natCast (n : ℕ) (x : ℂ) :
    HasSum (fun j : ℕ => (-1) ^ j * (x / 2) ^ (n + 2 * j) / (j.factorial * (n + j).factorial))
      (besselJ n x) := by
  have h := ((regularizedHGFunSeries 0 {(n : ℂ) + 1}).hasSum (x := -(x / 2) ^ 2)
    (by simp)).mul_left ((x / 2) ^ (n : ℂ))
  rw [besselJ]
  refine h.congr_fun fun j => ?_
  have e : (n : ℂ) + 1 + j = ((n + j : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, regularizedHGFunCoeff,
    smul_eq_mul, cpow_natCast, neg_pow ((x / 2) ^ 2), ← pow_mul, pow_add]
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, e, Gamma_nat_eq_factorial]
  ring

/-! ### The generating function -/

/-- A pair of natural numbers is given by their difference and the smaller of the two. -/
private def differenceEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2, (-p.1).toNat + p.2)
  invFun q := ((q.1 : ℤ) - q.2, min q.1 q.2)
  left_inv p := by
    ext
    · simp only; lia
    · simp only; lia
  right_inv q := by
    ext
    · simp only; lia
    · simp only; lia

/-- **The generating function of the Bessel functions of integer order**: for all complex `x` and
`z ≠ 0`, the sum of `Jₙ(x) zⁿ` over the integers `n` is `exp (x / 2 * (z - z⁻¹))`. -/
theorem hasSum_besselJ_mul_zpow (x : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ => besselJ n x * z ^ n) (exp (x / 2 * (z - z⁻¹))) := by
  have series (u : ℂ) : HasSum (fun n : ℕ => u ^ n / n.factorial) (exp u) := by
    have := NormedSpace.expSeries_div_hasSum_exp u
    rwa [← exp_eq_exp_ℂ] at this
  have norms (u : ℂ) : Summable fun n : ℕ => ‖u ^ n / (n.factorial : ℂ)‖ :=
    NormedSpace.norm_expSeries_div_summable u
  have h := (series (x / 2 * z)).mul (series (-(x / 2) * z⁻¹))
    (summable_mul_of_summable_norm (norms _) (norms _))
  rw [← exp_add, show x / 2 * z + -(x / 2) * z⁻¹ = x / 2 * (z - z⁻¹) by ring,
    ← differenceEquiv.hasSum_iff] at h
  refine h.prod_fiberwise fun n => ?_
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast, zpow_natCast]
    refine ((hasSum_besselJ_natCast m x).mul_right (z ^ m)).congr_fun fun j => ?_
    simp only [differenceEquiv, Equiv.coe_fn_mk, Function.comp_apply, Int.toNat_natCast,
      Int.toNat_neg_natCast, zero_add]
    rw [mul_pow, mul_pow, pow_add z, inv_pow, neg_pow (x / 2) j]
    have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h2 : ((m + j).factorial : ℂ) ≠ 0 := by exact_mod_cast (m + j).factorial_ne_zero
    field_simp
    ring
  · have e : besselJ ((-(m : ℤ) : ℤ) : ℂ) x = (-1) ^ m * besselJ m x := by
      have := besselJ_neg_int m x
      rw [zpow_natCast] at this
      exact_mod_cast this
    rw [e]
    refine (((hasSum_besselJ_natCast m x).mul_left ((-1) ^ m)).mul_right
      (z ^ (-m : ℤ))).congr_fun fun j => ?_
    simp only [differenceEquiv, Equiv.coe_fn_mk, Function.comp_apply, Int.toNat_natCast,
      Int.toNat_neg_natCast, neg_neg, zero_add, zpow_neg, zpow_natCast]
    rw [mul_pow, mul_pow, inv_pow, pow_add z, neg_pow (x / 2) (m + j), pow_add (-1 : ℂ)]
    have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h2 : ((m + j).factorial : ℂ) ≠ 0 := by exact_mod_cast (m + j).factorial_ne_zero
    field_simp
    ring

private theorem sum_zpow_pow {N : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ N) (n : ℤ) :
    ∑ k ∈ range N, (ζ ^ n) ^ k = if (N : ℤ) ∣ n then (N : ℂ) else 0 := by
  split_ifs with hd
  · simp [(h.zpow_eq_one_iff_dvd n).2 hd]
  · have h1 : ζ ^ n ≠ 1 := fun e => hd ((h.zpow_eq_one_iff_dvd n).1 e)
    have h2 : (ζ ^ n) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

/-- The orders in the progression `N l - r` are picked out of the generating function by a finite
sum over the `N`-th roots of unity. -/
theorem hasSum_besselJ_arithmetic_progression (x : ℂ) {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (h : IsPrimitiveRoot ζ N) (r : ℤ) :
    HasSum (fun l : ℤ => (N : ℂ) * besselJ ((N * l - r : ℤ) : ℂ) x)
      (∑ k ∈ range N, (ζ ^ r) ^ k * exp (x / 2 * (ζ ^ k - (ζ ^ k)⁻¹))) := by
  have z0 : ζ ≠ 0 := h.ne_zero hN
  have h1 : HasSum (fun n : ℤ => ∑ k ∈ range N, (ζ ^ r) ^ k * (besselJ n x * (ζ ^ k) ^ n))
      (∑ k ∈ range N, (ζ ^ r) ^ k * exp (x / 2 * (ζ ^ k - (ζ ^ k)⁻¹))) :=
    hasSum_sum fun k _ => (hasSum_besselJ_mul_zpow x (pow_ne_zero k z0)).mul_left _
  have h2 (n : ℤ) : ∑ k ∈ range N, (ζ ^ r) ^ k * (besselJ n x * (ζ ^ k) ^ n) =
      besselJ n x * if (N : ℤ) ∣ n + r then (N : ℂ) else 0 := by
    rw [← sum_zpow_pow h, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have : (ζ ^ k) ^ n = (ζ ^ n) ^ k := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [this, zpow_add₀ z0, mul_pow]
    ring
  simp only [h2] at h1
  have hi : Function.Injective fun l : ℤ => (N : ℤ) * l - r := fun a b e => by
    have : (N : ℤ) * a = N * b := by simpa using e
    exact mul_left_cancel₀ (by exact_mod_cast hN) this
  rw [← hi.hasSum_iff] at h1
  · refine h1.congr_fun fun l => ?_
    simp [mul_comm]
  · intro n hn
    rw [ite_eq_right, mul_zero]
    rintro ⟨l, hl⟩
    exact hn ⟨l, by simp only; lia⟩

/-! ### The order as a variable, for a real argument -/

/-- The real series of the Bessel function of a natural order at a real argument. -/
theorem hasSum_besselJ_natCast_ofReal_re (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => (-1) ^ j * (x / 2) ^ (n + 2 * j) / (j.factorial * (n + j).factorial))
      (besselJ n x).re := by
  refine (hasSum_re (hasSum_besselJ_natCast n x)).congr_fun fun j => ?_
  rw [← ofReal_re ((-1) ^ j * (x / 2) ^ (n + 2 * j) / (j.factorial * (n + j).factorial))]
  push_cast
  rfl

/-- The Bessel functions of natural order are real at a real argument. -/
theorem besselJ_natCast_ofReal_im (n : ℕ) (x : ℝ) : (besselJ n x).im = 0 := by
  refine (hasSum_im (hasSum_besselJ_natCast n x)).unique (hasSum_zero.congr_fun fun j => ?_)
  rw [← ofReal_im ((-1) ^ j * (x / 2) ^ (n + 2 * j) / (j.factorial * (n + j).factorial))]
  push_cast
  rfl

/-- The recurrence of three orders that follow each other, at a real argument. -/
theorem two_mul_succ_mul_besselJ_re (n : ℕ) (x : ℝ) :
    2 * ((n : ℝ) + 1) * (besselJ (n + 1 : ℕ) x).re =
      x * ((besselJ n x).re + (besselJ (n + 2 : ℕ) x).re) := by
  have h := congrArg re (two_mul_self_mul_besselJ (n + 1) x)
  rw [show (n : ℂ) + 1 - 1 = n by ring, show (n : ℂ) + 1 + 1 = (n + 2 : ℕ) by push_cast; ring,
    ← mul_add, re_ofReal_mul, add_re,
    show (2 : ℂ) * (n + 1) = ((2 * ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul] at h
  exact_mod_cast h

/-- For great orders the first term of the series prevails. -/
private theorem eventually_abs_besselJ_sub_le {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, |(besselJ n x).re - (x / 2) ^ n / n.factorial| ≤
      (x / 2) ^ n / n.factorial / 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = x / 2 := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have h0 : Tendsto (fun n : ℕ => w ^ 2 * Real.exp (w ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (w ^ 2 * Real.exp (w ^ 2))
      |>.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by simp
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have h1 := hasSum_besselJ_natCast_ofReal_re n x
  rw [← hasSum_nat_add_iff' 1, sum_range_one, ← hw] at h1
  simp only [pow_zero, one_mul, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one] at h1
  have h2 : HasSum (fun j : ℕ =>
      w ^ n / n.factorial * (w ^ 2 / (n + 1)) * ((w ^ 2) ^ j / j.factorial))
      (w ^ n / n.factorial * (w ^ 2 / (n + 1)) * Real.exp (w ^ 2)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (w ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have bound (j : ℕ) :
      ‖(-1) ^ (j + 1) * w ^ (n + 2 * (j + 1)) / ((j + 1).factorial * (n + (j + 1)).factorial)‖ ≤
      w ^ n / n.factorial * (w ^ 2 / (n + 1)) * ((w ^ 2) ^ j / j.factorial) := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos w0 _), abs_of_pos (by positivity), div_mul_div_comm, div_mul_div_comm,
      show w ^ (n + 2 * (j + 1)) = w ^ n * w ^ 2 * (w ^ 2) ^ j by ring]
    have f1 : ((n.factorial * (n + 1) : ℕ) : ℝ) ≤ (n + (j + 1)).factorial := by
      have := Nat.factorial_le (show n + 1 ≤ n + (j + 1) by lia)
      rw [Nat.factorial_succ, mul_comm] at this
      exact_mod_cast this
    have f2 : (j.factorial : ℝ) ≤ (j + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    push_cast at f1
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [mul_comm ((j + 1).factorial : ℝ)]
    gcongr
  have h3 := h1.norm_le_of_bounded h2 bound
  rw [Real.norm_eq_abs] at h3
  rw [← hw]
  refine h3.trans ?_
  have : w ^ n / n.factorial * (w ^ 2 / (n + 1)) * Real.exp (w ^ 2) =
      w ^ n / n.factorial * (w ^ 2 * Real.exp (w ^ 2) / (n + 1)) := by ring
  rw [this, div_eq_mul_one_div _ (2 : ℝ)]
  gcongr

/-- **From the order `x - 1` on, the Bessel functions of natural order at `x > 0` are strictly
decreasing in the order**, and those of the following orders are positive. -/
theorem besselJ_succ_pos_lt {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : x ≤ n + 1) :
    0 < (besselJ (n + 1 : ℕ) x).re ∧ (besselJ (n + 1 : ℕ) x).re < (besselJ n x).re := by
  have h0 : Tendsto (fun n : ℕ => 3 * (x / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (3 * (x / 2)) |>.comp (tendsto_add_atTop_nat 1)
      |>.congr fun n => by simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_abs_besselJ_sub_le hx).and
    (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  have big (k : ℕ) (hk : N ≤ k) :
      0 < (besselJ (k + 1 : ℕ) x).re ∧ (besselJ (k + 1 : ℕ) x).re < (besselJ k x).re := by
    obtain ⟨a1, a2⟩ := hN k hk
    obtain ⟨b1, -⟩ := hN (k + 1) (by lia)
    rw [abs_le] at a1 b1
    have p : 0 < (x / 2) ^ k / k.factorial := by positivity
    have e : (x / 2) ^ (k + 1) / (k + 1).factorial =
        (x / 2) ^ k / k.factorial * (3 * (x / 2) / (k + 1)) / 3 := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    have p' : 0 < (x / 2) ^ (k + 1) / (k + 1).factorial := by positivity
    have := mul_lt_mul_of_pos_left a2 p
    constructor <;> linarith [a1.1, b1.1, b1.2]
  suffices ∀ d k : ℕ, k + d = max N n → n ≤ k →
      0 < (besselJ (k + 1 : ℕ) x).re ∧ (besselJ (k + 1 : ℕ) x).re < (besselJ k x).re from
    this (max N n - n) n (by lia) le_rfl
  intro d
  induction d with
  | zero => intro k hk _; exact big k (by lia)
  | succ d ih =>
    intro k hk hnk
    obtain ⟨i1, i2⟩ := ih (k + 1) (by lia) (by lia)
    have r := two_mul_succ_mul_besselJ_re k x
    have hk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
    have p := i1.trans i2
    refine ⟨p, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (hn.trans (add_le_add_left hk' 1)) p.le
    have h2 : 2 * (besselJ (k + 1 : ℕ) x).re ≤ (besselJ k x).re + (besselJ (k + 2 : ℕ) x).re := by
      by_contra! h
      have := mul_lt_mul_of_pos_left h hx
      linarith
    have i2' : (besselJ (k + 2 : ℕ) x).re < (besselJ (k + 1 : ℕ) x).re := i2
    linarith

/-- The Bessel function of a natural order is positive at `0 < x ≤ n`. -/
theorem besselJ_natCast_re_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : x ≤ n) :
    0 < (besselJ n x).re := by
  obtain ⟨h1, h2⟩ := besselJ_succ_pos_lt hx (n := n) (by linarith)
  exact h1.trans h2

/-- **From the order `x - 1` on, the Bessel functions of natural order at `x > 0` are convex in the
order.** -/
theorem two_mul_besselJ_succ_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : x ≤ n + 1) :
    2 * (besselJ (n + 1 : ℕ) x).re ≤ (besselJ n x).re + (besselJ (n + 2 : ℕ) x).re := by
  have r := two_mul_succ_mul_besselJ_re n x
  have h2 := mul_le_mul_of_nonneg_right hn (besselJ_succ_pos_lt hx hn).1.le
  by_contra! h
  have h1 := mul_lt_mul_of_pos_left h hx
  linarith

end Complex
