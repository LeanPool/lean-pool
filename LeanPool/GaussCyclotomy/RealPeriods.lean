/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GaussCyclotomy.Periods
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The distribution of the roots into two and into three periods

C. F. Gauss, *Disquisitiones Arithmeticae* (1801), section VII, arts. 355–358, in *Werke* I
(Göttingen, 1863), pp. 440–449.

* A period with an even number of terms is a sum of cosines (`even_period`, `two_cos`, art. 355).
* The sum of the two periods of `½ (n - 1)` terms is `-1`, and the square of their difference is
  `± n` (`two_periods`, art. 356).
* `4 (x ^ n - 1) / (x - 1) = Y ^ 2 ∓ n Z ^ 2`, where `Y`, `Z` are polynomials with integral
  coefficients (`four_X`, art. 357). The highest terms of `Y` and `Z` are proved too, and the table
  for `n = 3, 5, 7, 11, 13, 17, 19, 23` is checked (`table_357`).
* If `n = 3 m + 1`, the three periods of `m` terms are the roots of
  `x ^ 3 + x ^ 2 - m x - (m + k n) / 9 = 0`, where `4 n = (3 k - 2) ^ 2 + 27 N ^ 2` (`cubic`, art.
  358). The two corollaries in Gauss's handwritten note to that article are `cubic_reduced` and
  `cube_358`.

## Differences from Gauss's text

* In art. 356 the square of the difference of the two periods is taken from Mathlib's theorem on
  quadratic Gauss sums. Gauss calculates the product of the two periods with art. 345.
* In art. 358 two of the relations between the numbers of consecutive residues are proved by the
  exchange of `h` and `1 / h` (mod. `n`), where Gauss compares two expressions of the product
  `p p''`; and equation II follows from `p (p' p'') = p' (p p'')` and `p ≠ p'`, where Gauss uses
  art. 350.
* Which sign belongs to the difference in art. 356 is not determined here. Gauss leaves it for
  another place too.
-/

@[expose] public section

namespace GaussCyclotomy

open Finset Polynomial

/-! ### Art. 355: periods with an even number of terms are real -/

/-- Art. 355: a period of an even number `2 m` of terms consists of `m` periods of two terms. -/
theorem even_period {K : Type*} [Field K] {n : ℕ} (ψ : AddChar (ZMod n) K) {h : ZMod n} {m : ℕ}
    (hm : h ^ m = -1) (a : ZMod n) :
    per ψ h (2 * m) a = ∑ j ∈ range m, per ψ (-1) 2 (a * h ^ j) := by
  rw [mul_comm, per_split, hm]

/-- Art. 355: a period of two terms is twice a cosine, and so each period with an even number of
terms is real. -/
theorem two_cos {n : ℕ} [NeZero n] {r : ℂ} (hr : IsPrimitiveRoot r n) (k : ℕ)
    (hk : r = Complex.exp (2 * Real.pi * k / n * Complex.I)) (l : ℕ) :
    per (br hr) (-1) 2 (l : ZMod n) = ((2 * Real.cos (2 * Real.pi * (k * l) / n) : ℝ) : ℂ) := by
  have h1 : br hr (l : ZMod n) = Complex.exp ((2 * Real.pi * (k * l) / n : ℂ) * Complex.I) := by
    rw [br_natCast, hk, ← Complex.exp_natCast_mul]
    congr 1
    ring
  simp only [per, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, mul_one, pow_one,
    mul_neg, AddChar.map_neg_eq_inv, h1]
  rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg]
  push_cast
  ring

/-! ### Art. 356: the two periods of `½ (n - 1)` terms -/

section Two

variable {K : Type*} [Field K] {n : ℕ} [hn : Fact n.Prime] {r : K} {g : ZMod n} {m : ℕ}

theorem odd_of (hm : n - 1 = 2 * m) : ringChar (ZMod n) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  have := hn.out.two_le
  omega

theorem char_pow (hg : IsPrimitiveRoot g (n - 1)) (hm : n - 1 = 2 * m) (i : ℕ) :
    quadraticChar (ZMod n) (g ^ i) = (-1) ^ i := by
  have hn2 := hn.out.two_le
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg.pow_eq_one
    rw [zero_pow (by omega)] at this
    exact zero_ne_one this
  have h1 : quadraticChar (ZMod n) g = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]
    intro hsq
    have h2 := (ZMod.euler_criterion n hg0).1 hsq
    have h3 := hg.dvd_of_pow_eq_one _ h2
    have := Nat.le_of_dvd (by omega) h3
    omega
  rw [map_pow, h1]

/-- Art. 356: the difference of the two periods is `∑ [𝕽] - ∑ [𝕹]`, where `𝕽` runs through the
quadratic residues and `𝕹` through the nonresidues. -/
theorem diff_periods (hr : IsPrimitiveRoot r n) (hg : IsPrimitiveRoot g (n - 1))
    (hm : n - 1 = 2 * m) (a : ZMod n) :
    per (br hr) (g ^ 2) m a - per (br hr) (g ^ 2) m (a * g) =
      ∑ x, ((quadraticChar (ZMod n) x : ℤ) : K) * br hr (a * x) := by
  rw [sum_primitive hg, hm, sum_range_mul']
  simp only [char_pow hg hm, sum_range_succ, range_zero, sum_empty, zero_add, per]
  rw [MulChar.map_zero, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [Int.cast_zero, zero_mul, zero_add]
  congr 1
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul (-1 : ℤ), ← pow_mul g]
    simp
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_add (-1 : ℤ), pow_mul (-1 : ℤ), pow_add g, ← pow_mul g, mul_assoc]
    simp

/-- Art. 356: the sum of both periods is `-1`, and the square of their difference is `n` if `n` is
of the form `4 k + 1`, and `-n` if it is of the form `4 k + 3`. -/
theorem two_periods [CharZero K] (hr : IsPrimitiveRoot r n) (hg : IsPrimitiveRoot g (n - 1))
    (hm : n - 1 = 2 * m) {a : ZMod n} (ha : a ≠ 0) :
    per (br hr) (g ^ 2) m a + per (br hr) (g ^ 2) m (a * g) = -1 ∧
    (per (br hr) (g ^ 2) m a - per (br hr) (g ^ 2) m (a * g)) ^ 2 =
      if n % 4 = 1 then (n : K) else -n := by
  constructor
  · have h1 := sum_primitive hg (fun x ↦ br hr (a * x))
    have h2 := sum_br hr a
    simp only [ite_eq_right ha, mul_comm _ a] at h2
    rw [h2, hm, sum_range_mul', mul_zero, AddChar.map_zero_eq_one] at h1
    simp only [sum_range_succ, range_zero, sum_empty, zero_add] at h1
    have e0 : per (br hr) (g ^ 2) m a = ∑ k ∈ range m, br hr (a * g ^ (0 + 2 * k)) :=
      sum_congr rfl fun k _ ↦ by rw [zero_add, pow_mul]
    have e1 : per (br hr) (g ^ 2) m (a * g) = ∑ k ∈ range m, br hr (a * g ^ (1 + 2 * k)) :=
      sum_congr rfl fun k _ ↦ by rw [pow_add, pow_mul, pow_one, mul_assoc]
    rw [e0, e1]
    simp only [zero_add] at h1 ⊢
    linear_combination -h1
  · rw [diff_periods hr hg hm]
    let χ : MulChar (ZMod n) K := (quadraticChar (ZMod n)).ringHomComp (Int.castRingHom K)
    have hodd := odd_of (n := n) hm
    have hprim : ((br hr).mulShift a).IsPrimitive :=
      AddChar.IsPrimitive.of_ne_one (by
        intro h
        have h1 := congrArg (fun φ : AddChar (ZMod n) K ↦ φ 1) h
        simp only [AddChar.mulShift_apply, mul_one, one_apply] at h1
        exact ha ((br_inj hr).1 (h1.trans (AddChar.map_zero_eq_one _).symm)))
    have hχ : χ ≠ 1 := by
      intro h
      obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one hodd
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      have h1 := congrArg (fun φ : MulChar (ZMod n) K ↦ φ b) h
      simp only [χ, MulChar.ringHomComp_apply, hb, MulChar.one_apply hb0.isUnit] at h1
      norm_num at h1
    have h := gaussSum_sq hχ ((quadraticChar_isQuadratic (ZMod n)).comp _) hprim
    have e : gaussSum χ ((br hr).mulShift a) =
        ∑ x, ((quadraticChar (ZMod n) x : ℤ) : K) * br hr (a * x) := rfl
    rw [← e, h, ZMod.card]
    have e2 : χ (-1) = ((ZMod.χ₄ n : ℤ) : K) := by
      simp only [χ, MulChar.ringHomComp_apply, quadraticChar_neg_one hodd, ZMod.card]
      rfl
    rw [e2]
    split_ifs with h4
    · rw [ZMod.χ₄_nat_one_mod_four h4]; simp
    · have := hn.out.two_le
      rw [ZMod.χ₄_nat_three_mod_four (by omega)]; simp

/-- Art. 356: the equation whose roots are both periods, `x x + x - ¼ (n - 1) = 0` or
`x x + x + ¼ (n + 1) = 0`. -/
theorem two_periods_equation [CharZero K] (hr : IsPrimitiveRoot r n)
    (hg : IsPrimitiveRoot g (n - 1)) (hm : n - 1 = 2 * m) {a : ZMod n} (ha : a ≠ 0) :
    per (br hr) (g ^ 2) m a * per (br hr) (g ^ 2) m (a * g) =
        (if n % 4 = 1 then -((n : K) - 1) / 4 else ((n : K) + 1) / 4) ∧
    per (br hr) (g ^ 2) m a ^ 2 + per (br hr) (g ^ 2) m a +
        (if n % 4 = 1 then -((n : K) - 1) / 4 else ((n : K) + 1) / 4) = 0 := by
  obtain ⟨h1, h2⟩ := two_periods hr hg hm ha
  have h3 : per (br hr) (g ^ 2) m a * per (br hr) (g ^ 2) m (a * g) =
      (if n % 4 = 1 then -((n : K) - 1) / 4 else ((n : K) + 1) / 4) := by
    split_ifs at h2 ⊢
    · linear_combination (1 / 4 : K) * (per (br hr) (g ^ 2) m a +
        per (br hr) (g ^ 2) m (a * g) - 1) * h1 - 1 / 4 * h2
    · linear_combination (1 / 4 : K) * (per (br hr) (g ^ 2) m a +
        per (br hr) (g ^ 2) m (a * g) - 1) * h1 - 1 / 4 * h2
  refine ⟨h3, ?_⟩
  rw [← h3]
  linear_combination per (br hr) (g ^ 2) m a * h1

end Two

/-- Art. 356: the sums of the cosines and of the sines over residues and nonresidues. Here `χ x` is
`1` for a residue and `-1` for a nonresidue `x` of `n`. -/
theorem trig_sums {n : ℕ} [hn : Fact n.Prime] (hodd : n ≠ 2) {k : ℕ} (hk : ¬ n ∣ k) :
    (n % 4 = 1 →
      ((∑ x : ZMod n, (quadraticChar (ZMod n) x : ℝ) * Real.cos (2 * Real.pi * (k * x.val) / n) =
          √n ∨
        ∑ x : ZMod n, (quadraticChar (ZMod n) x : ℝ) * Real.cos (2 * Real.pi * (k * x.val) / n) =
          -√n) ∧
      ∑ x : ZMod n, (quadraticChar (ZMod n) x : ℝ) * Real.sin (2 * Real.pi * (k * x.val) / n) =
        0)) ∧
    (n % 4 = 3 →
      ((∑ x : ZMod n, (quadraticChar (ZMod n) x : ℝ) * Real.sin (2 * Real.pi * (k * x.val) / n) =
          √n ∨
        ∑ x : ZMod n, (quadraticChar (ZMod n) x : ℝ) * Real.sin (2 * Real.pi * (k * x.val) / n) =
          -√n) ∧
      ∑ x : ZMod n, (quadraticChar (ZMod n) x : ℝ) * Real.cos (2 * Real.pi * (k * x.val) / n) =
        0)) := by
  have hr := Complex.isPrimitiveRoot_exp n hn.out.ne_zero
  have hodd' := hn.out.eq_two_or_odd.resolve_left hodd
  have h2 := hn.out.two_le
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = 2 * m := ⟨(n - 1) / 2, by omega⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod n)ˣ)
  have hg : IsPrimitiveRoot (u : ZMod n) (n - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← ZMod.card_units n, ← Nat.card_eq_fintype_card,
      ← orderOf_eq_card_of_forall_mem_zpowers hu]
    exact IsPrimitiveRoot.orderOf u
  have hk' : (k : ZMod n) ≠ 0 := fun h ↦ hk ((ZMod.natCast_eq_zero_iff k n).1 h)
  have h3 := (two_periods hr hg hm hk').2
  rw [diff_periods hr hg hm] at h3
  have e (x : ZMod n) : br hr (k * x) =
      Complex.exp ((2 * Real.pi * (k * x.val) / n : ℝ) * Complex.I) := by
    have : (k : ZMod n) * x = ((k * x.val : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [this, br_natCast, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hre : (∑ x : ZMod n, ((quadraticChar (ZMod n) x : ℤ) : ℂ) * br hr (k * x)).re =
      ∑ x : ZMod n, (quadraticChar (ZMod n) x : ℝ) * Real.cos (2 * Real.pi * (k * x.val) / n) := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [e, ← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (∑ x : ZMod n, ((quadraticChar (ZMod n) x : ℤ) : ℂ) * br hr (k * x)).im =
      ∑ x : ZMod n, (quadraticChar (ZMod n) x : ℝ) * Real.sin (2 * Real.pi * (k * x.val) / n) := by
    rw [Complex.im_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [e, ← Complex.ofReal_intCast, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [← hre, ← him]
  generalize ∑ x : ZMod n, ((quadraticChar (ZMod n) x : ℤ) : ℂ) * br hr (k * x) = D at h3
  have hs : ((√n : ℝ) : ℂ) ^ 2 = n := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  constructor
  · intro h
    rw [ite_eq_left h, ← hs] at h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h <;> rw [h] <;> simp
  · intro h
    have h4 : D ^ 2 = ((√n : ℝ) * Complex.I) ^ 2 := by
      rw [h3, ite_eq_right (by omega), mul_pow, hs, Complex.I_sq]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h <;> rw [h] <;> simp

/-! ### Art. 357: `4 X = Y Y ∓ n Z Z` -/

/-- If `d d = ± n` with a prime `n`, then `α = β d` with integers `α`, `β` is possible only if both
vanish. -/
theorem int_indep {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : n.Prime) {d : K}
    (hd : d ^ 2 = n ∨ d ^ 2 = -n) {α β : ℤ} (h : (α : K) = β * d) : α = 0 ∧ β = 0 := by
  have hnat : α.natAbs ^ 2 = β.natAbs ^ 2 * n := by
    have h1 : (α : K) ^ 2 = β ^ 2 * d ^ 2 := by rw [h]; ring
    rcases hd with hd | hd <;> rw [hd] at h1
    · have h2 : α ^ 2 = β ^ 2 * n := by exact_mod_cast h1
      zify
      simpa using h2
    · have h2 : α ^ 2 = β ^ 2 * -n := by exact_mod_cast h1
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn.pos
      have h3 : β ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      rw [h3] at h2
      have hb : β = 0 := by simpa using h3
      have ha : α = 0 := by simpa using h2
      simp [ha, hb]
  have hb : β = 0 := by
    by_contra hb
    have hb' : 0 < β.natAbs := Int.natAbs_pos.2 hb
    obtain ⟨c, hc⟩ : β.natAbs ∣ α.natAbs :=
      (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨n, hnat⟩
    rw [hc, mul_pow] at hnat
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hb' 2) hnat
    exact hn.prime.not_isSquare ⟨c, by rw [← this, sq]⟩
  refine ⟨?_, hb⟩
  rw [hb] at hnat
  simpa using hnat

/-- Arts. 348, 357: the coefficients of the equation whose roots are the roots of the period
`(m, a)`, for `a = 1` and `a = g`. -/
theorem half_coeff {K : Type*} [Field K] {n : ℕ} [hn : Fact n.Prime] {r : K}
    (hr : IsPrimitiveRoot r n) {g : ZMod n} (hg : IsPrimitiveRoot g (n - 1)) {m : ℕ}
    (hm : n - 1 = 2 * m) (k : ℕ) :
    ∃ A B C : ℤ,
      (∏ j : Fin m, (X - Polynomial.C (br hr ((g ^ 2) ^ (j : ℕ))))).coeff k =
        A + B * per (br hr) (g ^ 2) m 1 + C * per (br hr) (g ^ 2) m g ∧
      (∏ j : Fin m, (X - Polynomial.C (br hr (g * (g ^ 2) ^ (j : ℕ))))).coeff k =
        A + B * per (br hr) (g ^ 2) m g + C * per (br hr) (g ^ 2) m 1 := by
  let P : (MvPolynomial (Fin m) ℤ)[X] := ∏ i, (X - Polynomial.C (MvPolynomial.X i))
  have hP (s : Fin m → K) : P.map (MvPolynomial.aeval s : MvPolynomial (Fin m) ℤ →ₐ[ℤ] K).toRingHom
      =
      ∏ i, (X - Polynomial.C (s i)) := by
    simp [P, Polynomial.map_prod]
  have hsym : (P.coeff k).IsSymmetric := by
    intro e
    have : P.map (MvPolynomial.rename e : MvPolynomial (Fin m) ℤ →ₐ[ℤ] _).toRingHom = P := by
      have h1 (i : Fin m) : (X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin m) ℤ)).map
          (MvPolynomial.rename e : MvPolynomial (Fin m) ℤ →ₐ[ℤ] _).toRingHom =
          X - Polynomial.C (MvPolynomial.X (e i)) := by simp
      simp only [P, Polynomial.map_prod, h1]
      exact Equiv.prod_comp e
        (fun i ↦ (X - Polynomial.C (MvPolynomial.X i) : (MvPolynomial (Fin m) ℤ)[X]))
    conv_rhs => rw [← this]
    rw [coeff_map]
    rfl
  obtain ⟨A, B, h⟩ := symmetric_periods (br hr) hg (e := 2) (b := m) (c := 1)
    (by rw [mul_one, hm]) 1 (P.coeff k) hsym
  have hone (x y : ZMod n) : per (br hr) x 1 y = br hr y := by simp [per]
  have hco (s : Fin m → K) : (∏ i, (X - Polynomial.C (s i))).coeff k =
      MvPolynomial.aeval s (P.coeff k) := by
    rw [← hP, coeff_map]; rfl
  have hg2 : per (br hr) (g ^ 2) m (g * g) = per (br hr) (g ^ 2) m 1 := by
    have := per_shift (ψ := br hr) (h := g ^ 2) (f := m)
      (by rw [← pow_mul, ← hm, hg.pow_eq_one]) 1 1
    rw [← this]
    congr 1
    ring
  refine ⟨A, B 0, B 1, ?_, ?_⟩
  · have h1 := h 1
    simp only [hone, one_mul, mul_one, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero,
      pow_one] at h1
    rw [hco, h1, add_assoc]
  · have h1 := h g
    simp only [hone, one_mul, mul_one, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero,
      pow_one, hg2] at h1
    rw [hco, h1, add_assoc]

/-- Art. 357 (announced in art. 124): if `n` is an odd prime and `X = x ^ (n - 1) + … + x + 1`, then
`4 X = Y Y - n Z Z` or `4 X = Y Y + n Z Z`, as `n` is of the form `4 k + 1` or `4 k + 3`, where `Y`,
`Z` are polynomials with integral coefficients. Their highest terms are
`Y = 2 x ^ m + x ^ (m - 1) + …`, `Z = x ^ (m - 1) + …`, where `m = ½ (n - 1)`. -/
theorem four_X {n : ℕ} [hn : Fact n.Prime] (hodd : n ≠ 2) :
    ∃ Y Z : ℤ[X],
      4 * ∑ i ∈ range n, (X : ℤ[X]) ^ i =
        Y ^ 2 - (if n % 4 = 1 then (n : ℤ[X]) else -n) * Z ^ 2 ∧
      Y.natDegree = (n - 1) / 2 ∧ Y.coeff ((n - 1) / 2) = 2 ∧ Y.coeff ((n - 1) / 2 - 1) = 1 ∧
      Z.natDegree = (n - 1) / 2 - 1 ∧ Z.coeff ((n - 1) / 2 - 1) = 1 := by
  have hr := Complex.isPrimitiveRoot_exp n hn.out.ne_zero
  have hodd' := hn.out.eq_two_or_odd.resolve_left hodd
  have h2 := hn.out.two_le
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = 2 * m := ⟨(n - 1) / 2, by omega⟩
  have hm' : (n - 1) / 2 = m := by omega
  have hm0 : 1 ≤ m := by omega
  rw [hm']
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod n)ˣ)
  have hg : IsPrimitiveRoot (u : ZMod n) (n - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← ZMod.card_units n, ← Nat.card_eq_fintype_card,
      ← orderOf_eq_card_of_forall_mem_zpowers hu]
    exact IsPrimitiveRoot.orderOf u
  generalize (u : ZMod n) = g at hg
  obtain ⟨hsum, hsq⟩ := two_periods hr hg hm one_ne_zero
  rw [one_mul] at hsum hsq
  set ψ := br hr
  set p := per ψ (g ^ 2) m 1 with hp
  set q := per ψ (g ^ 2) m g with hq
  let z : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ψ ((g ^ 2) ^ (j : ℕ))))
  let z' : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ψ (g * (g ^ 2) ^ (j : ℕ))))
  have hdz : z.natDegree = m := by simp [z, natDegree_finsetProd_X_sub_C_eq_card]
  have hdz' : z'.natDegree = m := by simp [z', natDegree_finsetProd_X_sub_C_eq_card]
  have hz1 : z.coeff m = 1 := by
    rw [← hdz]; exact monic_prod_X_sub_C _ _
  have hz2 : z.coeff (m - 1) = -p := by
    have := prod_X_sub_C_coeff_card_pred (univ : Finset (Fin m))
      (fun j ↦ ψ ((g ^ 2) ^ (j : ℕ))) (by simpa using Nat.pos_of_ne_zero (by omega : m ≠ 0))
    rw [card_univ, Fintype.card_fin] at this
    change z.coeff (m - 1) = -∑ j : Fin m, ψ ((g ^ 2) ^ (j : ℕ)) at this
    rw [this, hp, per, Fin.sum_univ_eq_sum_range (fun j ↦ ψ ((g ^ 2) ^ j))]
    simp only [one_mul]
  have hzz : z * z' = ∑ i ∈ range n, (X : ℂ[X]) ^ i := by
    have h1 := prod_br hr (e := 1) one_ne_zero
    simp only [mul_one] at h1
    rw [← h1]
    have hg0 : g ≠ 0 := by
      rintro rfl
      have := hg.pow_eq_one
      rw [zero_pow (by omega)] at this
      exact zero_ne_one this
    have h3 : ∏ k ∈ univ.erase (0 : ZMod n), (X - Polynomial.C (ψ k)) =
        ∏ i ∈ range (2 * m), (X - Polynomial.C (ψ (g ^ i))) := by
      symm
      refine prod_bij (fun k _ ↦ g ^ k) (fun k _ ↦ ?_) (fun i hi j hj e ↦ ?_) (fun y hy ↦ ?_)
        (fun _ _ ↦ rfl)
      · exact mem_erase.2 ⟨pow_ne_zero _ hg0, mem_univ _⟩
      · rw [← hm] at hi hj
        exact hg.pow_inj (mem_range.1 hi) (mem_range.1 hj) e
      · have : NeZero (n - 1) := ⟨by omega⟩
        obtain ⟨k, hk, e⟩ := hg.eq_pow_of_pow_eq_one
          (ZMod.pow_card_sub_one_eq_one (mem_erase.1 hy).1)
        exact ⟨k, mem_range.2 (by omega), e⟩
    rw [h3]
    have h4 (F : ℕ → ℂ[X]) : ∀ m, ∏ i ∈ range (2 * m), F i =
        (∏ j ∈ range m, F (2 * j)) * ∏ j ∈ range m, F (2 * j + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, prod_range_succ, prod_range_succ, ih, prod_range_succ, prod_range_succ]
        ring
    rw [h4]
    simp only [z, z']
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ X - Polynomial.C (ψ ((g ^ 2) ^ j))),
      Fin.prod_univ_eq_prod_range (fun j ↦ X - Polynomial.C (ψ (g * (g ^ 2) ^ j)))]
    congr 1
    · exact prod_congr rfl fun j _ ↦ by rw [pow_mul]
    · exact prod_congr rfl fun j _ ↦ by rw [pow_succ' g (2 * j), pow_mul]
  choose A B C hABC using half_coeff hr hg hm
  have hABC1 (k : ℕ) : z.coeff k = A k + B k * p + C k * q := (hABC k).1
  have hABC2 (k : ℕ) : z'.coeff k = A k + B k * q + C k * p := (hABC k).2
  let Y : ℤ[X] := ∑ k ∈ range (m + 1), Polynomial.C (2 * A k - B k - C k) * X ^ k
  let Z : ℤ[X] := ∑ k ∈ range (m + 1), Polynomial.C (C k - B k) * X ^ k
  have hcoeff (c : ℕ → ℤ) (k : ℕ) :
      (∑ k ∈ range (m + 1), Polynomial.C (c k) * X ^ k).coeff k = if k ≤ m then c k else 0 := by
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range (m + 1)) k c]
    simp only [mem_range, Nat.lt_succ_iff]
  have hYc (k : ℕ) (hk : k ≤ m) : Y.coeff k = 2 * A k - B k - C k := by
    simp only [Y, hcoeff, ite_eq_left hk]
  have hZc (k : ℕ) (hk : k ≤ m) : Z.coeff k = C k - B k := by
    simp only [Z, hcoeff, ite_eq_left hk]
  have hdY : Y.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by
    simp only [Y, hcoeff, ite_eq_right (not_le.2 hk)]
  have hdZ : Z.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by
    simp only [Z, hcoeff, ite_eq_right (not_le.2 hk)]
  let φ := Int.castRingHom ℂ
  have hz : 2 * z = Y.map φ - Polynomial.C (p - q) * Z.map φ := by
    ext k
    rw [show (2 : ℂ[X]) = Polynomial.C 2 from rfl, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_map,
      coeff_map]
    by_cases hk : k ≤ m
    · rw [hABC1, hYc k hk, hZc k hk]
      simp only [φ, eq_intCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      linear_combination ((B k : ℂ) + C k) * hsum
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hz' : 2 * z' = Y.map φ + Polynomial.C (p - q) * Z.map φ := by
    ext k
    rw [show (2 : ℂ[X]) = Polynomial.C 2 from rfl, coeff_C_mul, coeff_add, coeff_C_mul, coeff_map,
      coeff_map]
    by_cases hk : k ≤ m
    · rw [hABC2, hYc k hk, hZc k hk]
      simp only [φ, eq_intCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      linear_combination ((B k : ℂ) + C k) * hsum
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hd : (p - q) ^ 2 = n ∨ (p - q) ^ 2 = -n := by
    rw [hsq]; split_ifs <;> simp
  have hYm : Y.coeff m = 2 ∧ Z.coeff m = 0 := by
    have h1 := congrArg (fun P : ℂ[X] ↦ P.coeff m) hz
    simp only [show (2 : ℂ[X]) = Polynomial.C 2 from rfl, coeff_C_mul, coeff_sub, coeff_map, hz1,
      φ, eq_intCast] at h1
    have h3 := int_indep hn.out hd (α := Y.coeff m - 2) (β := Z.coeff m) (by
      push_cast
      linear_combination -h1)
    exact ⟨by omega, h3.2⟩
  have hYm1 : Y.coeff (m - 1) = 1 ∧ Z.coeff (m - 1) = 1 := by
    have h1 := congrArg (fun P : ℂ[X] ↦ P.coeff (m - 1)) hz
    simp only [show (2 : ℂ[X]) = Polynomial.C 2 from rfl, coeff_C_mul, coeff_sub, coeff_map, hz2,
      φ, eq_intCast] at h1
    have h3 := int_indep hn.out hd (α := Y.coeff (m - 1) - 1) (β := Z.coeff (m - 1) - 1) (by
      push_cast
      linear_combination -h1 - hsum)
    exact ⟨by omega, by omega⟩
  refine ⟨Y, Z, ?_, ?_, hYm.1, hYm1.1, ?_, hYm1.2⟩
  · apply Polynomial.map_injective φ Int.cast_injective
    have h1 : (4 : ℂ[X]) * ∑ i ∈ range n, X ^ i =
        Y.map φ ^ 2 - Polynomial.C ((p - q) ^ 2) * Z.map φ ^ 2 := by
      rw [← hzz, Polynomial.C_pow]
      linear_combination z' * 2 * hz + (Y.map φ - Polynomial.C (p - q) * Z.map φ) * hz'
    rw [hsq] at h1
    simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow, map_X,
      Polynomial.map_sub, Polynomial.map_ofNat]
    rw [h1]
    split_ifs <;> simp
  · exact le_antisymm hdY (le_natDegree_of_ne_zero (by rw [hYm.1]; norm_num))
  · refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_)
      (le_natDegree_of_ne_zero (by rw [hYm1.2]; norm_num))
    rcases (show k = m ∨ m < k by omega) with rfl | hk
    · exact hYm.2
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Art. 357: the table of the functions `Y`, `Z`. -/
theorem table_357 {R : Type*} [CommRing R] (x : R) :
    4 * ∑ i ∈ range 3, x ^ i = (2 * x + 1) ^ 2 + 3 * 1 ^ 2 ∧
    4 * ∑ i ∈ range 5, x ^ i = (2 * x ^ 2 + x + 2) ^ 2 - 5 * x ^ 2 ∧
    4 * ∑ i ∈ range 7, x ^ i = (2 * x ^ 3 + x ^ 2 - x - 2) ^ 2 + 7 * (x ^ 2 + x) ^ 2 ∧
    4 * ∑ i ∈ range 11, x ^ i =
      (2 * x ^ 5 + x ^ 4 - 2 * x ^ 3 + 2 * x ^ 2 - x - 2) ^ 2 + 11 * (x ^ 4 + x) ^ 2 ∧
    4 * ∑ i ∈ range 13, x ^ i =
      (2 * x ^ 6 + x ^ 5 + 4 * x ^ 4 - x ^ 3 + 4 * x ^ 2 + x + 2) ^ 2 -
        13 * (x ^ 5 + x ^ 3 + x) ^ 2 ∧
    4 * ∑ i ∈ range 17, x ^ i =
      (2 * x ^ 8 + x ^ 7 + 5 * x ^ 6 + 7 * x ^ 5 + 4 * x ^ 4 + 7 * x ^ 3 + 5 * x ^ 2 + x + 2) ^ 2 -
        17 * (x ^ 7 + x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + x) ^ 2 ∧
    4 * ∑ i ∈ range 19, x ^ i =
      (2 * x ^ 9 + x ^ 8 - 4 * x ^ 7 + 3 * x ^ 6 + 5 * x ^ 5 - 5 * x ^ 4 - 3 * x ^ 3 + 4 * x ^ 2 -
        x - 2) ^ 2 + 19 * (x ^ 8 - x ^ 6 + x ^ 5 + x ^ 4 - x ^ 3 + x) ^ 2 ∧
    4 * ∑ i ∈ range 23, x ^ i =
      (2 * x ^ 11 + x ^ 10 - 5 * x ^ 9 - 8 * x ^ 8 - 7 * x ^ 7 - 4 * x ^ 6 + 4 * x ^ 5 + 7 * x ^ 4 +
        8 * x ^ 3 + 5 * x ^ 2 - x - 2) ^ 2 +
        23 * (x ^ 10 + x ^ 9 - x ^ 7 - 2 * x ^ 6 - 2 * x ^ 5 - x ^ 4 + x ^ 2 + x) ^ 2 := by
  simp only [sum_range_succ, range_zero, sum_empty]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ### Art. 358: the cubic equation for three periods -/

/-- Art. 358: the number `4 n`, for a prime `n`, is in one way only the sum of a square and of `27`
times a square. -/
theorem unique_27 {n : ℕ} (hn : n.Prime) {t u t' u' : ℤ} (h : 4 * (n : ℤ) = t ^ 2 + 27 * u ^ 2)
    (h' : 4 * (n : ℤ) = t' ^ 2 + 27 * u' ^ 2) : t ^ 2 = t' ^ 2 ∧ u ^ 2 = u' ^ 2 := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn.pos
  have e1 : (t * t' - 27 * (u * u')) ^ 2 + 27 * (t * u' + t' * u) ^ 2 = 16 * (n : ℤ) ^ 2 := by
    linear_combination (-4 * (n : ℤ)) * h - (t ^ 2 + 27 * u ^ 2) * h'
  have e2 : (t * t' + 27 * (u * u')) ^ 2 + 27 * (t * u' - t' * u) ^ 2 = 16 * (n : ℤ) ^ 2 := by
    linear_combination (-4 * (n : ℤ)) * h - (t ^ 2 + 27 * u ^ 2) * h'
  have e3 : (t * u' + t' * u) * (t * u' - t' * u) = 4 * n * (u' ^ 2 - u ^ 2) := by
    linear_combination (-u' ^ 2) * h + u ^ 2 * h'
  have small (w v : ℤ) (hw : v ^ 2 + 27 * w ^ 2 = 16 * (n : ℤ) ^ 2) (hd : (n : ℤ) ∣ w) : w = 0 := by
    obtain ⟨c, rfl⟩ := hd
    have h1 : 27 * (n : ℤ) ^ 2 * c ^ 2 ≤ 16 * (n : ℤ) ^ 2 := by nlinarith [sq_nonneg v]
    have hc : c ^ 2 < 1 := by
      by_contra! hc
      nlinarith [pow_pos hn0 2]
    have h2 : c ^ 2 = 0 := le_antisymm (by omega) (sq_nonneg c)
    have : c = 0 := by simpa using h2
    simp [this]
  have hp : Prime (n : ℤ) := Nat.prime_iff_prime_int.1 hn
  have h0 : (t * u' + t' * u) * (t * u' - t' * u) = 0 := by
    rcases hp.dvd_or_dvd (⟨4 * (u' ^ 2 - u ^ 2), by rw [e3]; ring⟩ :
      (n : ℤ) ∣ (t * u' + t' * u) * (t * u' - t' * u)) with hd | hd
    · rw [small _ _ e1 hd, zero_mul]
    · rw [small _ _ e2 hd, mul_zero]
  rw [h0] at e3
  have hu : u' ^ 2 - u ^ 2 = 0 := by
    rcases mul_eq_zero.1 e3.symm with h1 | h1
    · omega
    · exact h1
  constructor <;> linarith

section Three

variable {K : Type*} [Field K] {n : ℕ} [hn : Fact n.Prime] {r : K} {g : ZMod n} {m : ℕ}

/-- The class of a number: `c (g ^ i) = i` (mod. `3`). Gauss's collections `𝕶`, `𝕶'`, `𝕶''` are the
classes `0`, `1`, `2`. -/
theorem exists_class (hg : IsPrimitiveRoot g (n - 1)) (hm : n - 1 = 3 * m) :
    ∃ c : ZMod n → ZMod 3, ∀ i : ℕ, c (g ^ i) = i := by
  have h2 := hn.out.two_le
  have : NeZero (n - 1) := ⟨by omega⟩
  have hex (x : ZMod n) : ∃ k : ℕ, x ≠ 0 → x = g ^ k := by
    by_cases hx : x = 0
    · exact ⟨0, fun h ↦ absurd hx h⟩
    · obtain ⟨k, -, e⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
      exact ⟨k, fun _ ↦ e.symm⟩
  choose k hk using hex
  refine ⟨fun x ↦ (k x : ZMod 3), fun i ↦ ?_⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg.pow_eq_one
    rw [zero_pow (by omega)] at this
    exact zero_ne_one this
  have h1 := hk (g ^ i) (pow_ne_zero _ hg0)
  have h3 : i ≡ k (g ^ i) [MOD n - 1] := by
    have hN : 0 < n - 1 := by omega
    refine hg.pow_inj (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) ?_
    have e (j : ℕ) : g ^ (j % (n - 1)) = g ^ j := by
      conv_rhs => rw [← Nat.mod_add_div j (n - 1), pow_add, pow_mul, hg.pow_eq_one, one_pow,
        mul_one]
    rw [e, e]
    exact h1
  rw [hm] at h3
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 (h3.of_mul_right m)).symm

/-- The number of `x` in the class `i` such that `x + 1` is in the class `j`; it is Gauss's
`(𝕶 𝕶')` etc. -/
def cnt (c : ZMod n → ZMod 3) (i j : ZMod 3) : ℕ :=
  #{x : ZMod n | x ≠ 0 ∧ x + 1 ≠ 0 ∧ c x = i ∧ c (x + 1) = j}

theorem class_mul (hg : IsPrimitiveRoot g (n - 1)) {c : ZMod n → ZMod 3}
    (hc : ∀ i : ℕ, c (g ^ i) = i) {x y : ZMod n} (hx : x ≠ 0) (hy : y ≠ 0) :
    c (x * y) = c x + c y := by
  have h2 := hn.out.two_le
  have : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨i, -, rfl⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  obtain ⟨j, -, rfl⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy)
  rw [← pow_add, hc, hc, hc]
  push_cast
  rfl

theorem class_neg (hg : IsPrimitiveRoot g (n - 1)) {c : ZMod n → ZMod 3}
    (hc : ∀ i : ℕ, c (g ^ i) = i) {x : ZMod n} (hx : x ≠ 0) : c (-x) = c x := by
  have hone : c 1 = 0 := by simpa using hc 0
  have h1 : c (-1) + c (-1) = 0 := by
    rw [← class_mul hg hc (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 one_ne_zero)]
    simpa using hone
  have h2 : c (-1) = 0 := by
    revert h1
    generalize c (-1) = y
    revert y
    decide
  rw [← neg_one_mul, class_mul hg hc (neg_ne_zero.2 one_ne_zero) hx, h2, zero_add]

theorem class_inv (hg : IsPrimitiveRoot g (n - 1)) {c : ZMod n → ZMod 3}
    (hc : ∀ i : ℕ, c (g ^ i) = i) {x : ZMod n} (hx : x ≠ 0) : c x⁻¹ = -c x := by
  have hone : c 1 = 0 := by simpa using hc 0
  have := class_mul hg hc hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, hone] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

/-- Art. 358, first: `(𝕶 𝕶') = (𝕶' 𝕶)` etc., by the exchange of `h` and `n - h - 1`. -/
theorem cnt_symm (hg : IsPrimitiveRoot g (n - 1)) {c : ZMod n → ZMod 3}
    (hc : ∀ i : ℕ, c (g ^ i) = i) (i j : ZMod 3) : cnt c i j = cnt c j i := by
  refine card_bij (fun x _ ↦ -x - 1) (fun x hx ↦ ?_) (fun x _ y _ h ↦ ?_) (fun x hx ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have e1 : -x - 1 = -(x + 1) := by ring
    have e2 : -x - 1 + 1 = -x := by ring
    rw [e2, e1, class_neg hg hc h2, class_neg hg hc h1]
    exact ⟨neg_ne_zero.2 h2, neg_ne_zero.2 h1, h4, h3⟩
  · linear_combination -h
  · simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    refine ⟨-x - 1, ?_, by ring⟩
    have e1 : -x - 1 = -(x + 1) := by ring
    have e2 : -x - 1 + 1 = -x := by ring
    simp only [mem_filter, mem_univ, true_and]
    rw [e2, e1, class_neg hg hc h2, class_neg hg hc h1]
    exact ⟨neg_ne_zero.2 h2, neg_ne_zero.2 h1, h4, h3⟩

/-- Art. 358: `(𝕶'' 𝕶) = (𝕶' 𝕶')`, `(𝕶'' 𝕶'') = (𝕶' 𝕶)`, here by the exchange of `h` and
`1 / h`. -/
theorem cnt_inv (hg : IsPrimitiveRoot g (n - 1)) {c : ZMod n → ZMod 3}
    (hc : ∀ i : ℕ, c (g ^ i) = i) (i j : ZMod 3) : cnt c i j = cnt c (-i) (j - i) := by
  have key (i j : ZMod 3) (x : ZMod n) (hx : x ≠ 0 ∧ x + 1 ≠ 0 ∧ c x = i ∧ c (x + 1) = j) :
      x⁻¹ ≠ 0 ∧ x⁻¹ + 1 ≠ 0 ∧ c x⁻¹ = -i ∧ c (x⁻¹ + 1) = j - i := by
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have e : x⁻¹ + 1 = (x + 1) * x⁻¹ := by field_simp; ring
    refine ⟨inv_ne_zero h1, ?_, ?_, ?_⟩
    · rw [e]; exact mul_ne_zero h2 (inv_ne_zero h1)
    · rw [class_inv hg hc h1, h3]
    · rw [e, class_mul hg hc h2 (inv_ne_zero h1), class_inv hg hc h1, h3, h4, sub_eq_add_neg]
  refine card_bij (fun x _ ↦ x⁻¹) (fun x hx ↦ ?_) (fun x _ y _ h ↦ inv_injective h)
    (fun x hx ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact key i j x hx
  · simp only [mem_filter, mem_univ, true_and] at hx
    refine ⟨x⁻¹, ?_, inv_inv x⟩
    simp only [mem_filter, mem_univ, true_and]
    have := key _ _ x hx
    rwa [neg_neg, sub_neg_eq_add, sub_add_cancel] at this

theorem sum_class (hg : IsPrimitiveRoot g (n - 1)) (hm : n - 1 = 3 * m) {c : ZMod n → ZMod 3}
    (hc : ∀ i : ℕ, c (g ^ i) = i) {M : Type*} [AddCommMonoid M] (F : ZMod n → M) (i : ℕ)
    (hi : i < 3) :
    ∑ k ∈ range m, F (g ^ i * (g ^ 3) ^ k) = ∑ x with x ≠ 0 ∧ c x = i, F x := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg.pow_eq_one
    have := hn.out.two_le
    rw [zero_pow (by omega)] at *
    exact zero_ne_one ‹_›
  rw [sum_filter, sum_primitive hg, hm, sum_range_mul']
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add, pow_ne_zero _ hg0,
    not_false_eq_true, true_and, hc]
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  symm
  rw [sum_eq_single i]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_mul, h3, zero_mul, add_zero, ite_eq_left rfl, pow_add, pow_mul]
  · intro j hj hji
    refine sum_eq_zero fun k _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_mul, h3, zero_mul, add_zero, ite_eq_right]
    intro h
    rw [ZMod.natCast_eq_natCast_iff] at h
    exact hji (Nat.ModEq.eq_of_lt_of_lt h (mem_range.1 hj) hi)
  · intro h
    exact absurd (mem_range.2 hi) h

theorem per_class (hg : IsPrimitiveRoot g (n - 1)) (hm : n - 1 = 3 * m) (ψ : AddChar (ZMod n) K)
    {c : ZMod n → ZMod 3} (hc : ∀ i : ℕ, c (g ^ i) = i) (s t : ℕ) {y : ZMod n} (hy : y ≠ 0)
    (ht : c y = t) : per ψ (g ^ 3) m (g ^ s * y) = per ψ (g ^ 3) m (g ^ (s + t)) := by
  have h2 := hn.out.two_le
  have : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨k, -, rfl⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy)
  rw [hc, ZMod.natCast_eq_natCast_iff] at ht
  have hf : (g ^ 3) ^ m = 1 := by rw [← pow_mul, ← hm, hg.pow_eq_one]
  have e (j : ℕ) : per ψ (g ^ 3) m (g ^ s * g ^ j) = per ψ (g ^ 3) m (g ^ s * g ^ (j % 3)) := by
    conv_lhs => rw [← Nat.mod_add_div j 3, pow_add, pow_mul, ← mul_assoc]
    exact per_shift hf _ _
  rw [e, show k % 3 = t % 3 from ht, ← e, pow_add]

/-- Art. 358: the product of two of the three periods, by art. 345. Here `s` is any number and
`i = 0, 1, 2`. -/
theorem prod_three (hg : IsPrimitiveRoot g (n - 1)) (hm : n - 1 = 3 * m) (ψ : AddChar (ZMod n) K)
    {c : ZMod n → ZMod 3} (hc : ∀ i : ℕ, c (g ^ i) = i) (s i : ℕ) (hi : i < 3) :
    per ψ (g ^ 3) m (g ^ (s + i)) * per ψ (g ^ 3) m (g ^ s) =
      (if i = 0 then (m : K) else 0) +
        ∑ t ∈ range 3, (cnt c i t : K) * per ψ (g ^ 3) m (g ^ (s + t)) := by
  have hf : (g ^ 3) ^ m = 1 := by rw [← pow_mul, ← hm, hg.pow_eq_one]
  have h1 := per_mul_scale (ψ := ψ) hf (g ^ i) 1 (g ^ s)
  rw [mul_one, ← pow_add] at h1
  rw [h1, sum_class hg hm hc (fun x ↦ per ψ (g ^ 3) m (g ^ s * (x + 1))) i hi]
  have hpt (x : ZMod n) : per ψ (g ^ 3) m (g ^ s * (x + 1)) = (if x + 1 = 0 then (m : K) else 0) +
      ∑ t ∈ range 3, if x + 1 ≠ 0 ∧ c (x + 1) = (t : ℕ) then per ψ (g ^ 3) m (g ^ (s + t))
        else 0 := by
    by_cases hx : x + 1 = 0
    · simp [hx, per_zero]
    · obtain ⟨t, ht, hct⟩ : ∃ t < 3, c (x + 1) = (t : ℕ) :=
        ⟨(c (x + 1)).val, ZMod.val_lt _, (ZMod.natCast_zmod_val _).symm⟩
      rw [ite_eq_right hx, zero_add, per_class hg hm ψ hc s t hx hct, sum_eq_single t]
      · rw [ite_eq_left ⟨hx, hct⟩]
      · intro t' ht' hne
        rw [ite_eq_right]
        rintro ⟨-, h⟩
        rw [hct, ZMod.natCast_eq_natCast_iff] at h
        exact hne (Nat.ModEq.eq_of_lt_of_lt h ht (mem_range.1 ht')).symm
      · intro h
        exact absurd (mem_range.2 ht) h
  rw [sum_congr rfl fun x _ ↦ hpt x, sum_add_distrib]
  congr 1
  · have e (x : ZMod n) : x + 1 = 0 ↔ x = -1 := ⟨fun h ↦ by linear_combination h, fun h ↦ by
      rw [h]; ring⟩
    have hneg : c (-1) = 0 := by
      rw [class_neg hg hc one_ne_zero]; simpa using hc 0
    simp only [e, sum_ite_eq', mem_filter, mem_univ, true_and, hneg]
    have hone : (-1 : ZMod n) ≠ 0 := neg_ne_zero.2 one_ne_zero
    interval_cases i
    · simp
    · rw [ite_eq_right (by rintro ⟨-, h⟩; exact absurd h (by decide)), ite_eq_right (by norm_num)]
    · rw [ite_eq_right (by rintro ⟨-, h⟩; exact absurd h (by decide)), ite_eq_right (by norm_num)]
  · rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, cnt, filter_filter]
    congr 3
    ext x
    simp only [mem_filter, mem_univ, true_and]
    tauto

/-- Art. 358: the whole theory of the three periods `p`, `p'`, `p''` of `m = ⅓ (n - 1)` terms: the
four reductions with the three integers `a`, `b`, `c`, and the equations I and II between them. -/
theorem reductions [CharZero K] (hr : IsPrimitiveRoot r n) (hg : IsPrimitiveRoot g (n - 1))
    (hm : n - 1 = 3 * m) (hm0 : m ≠ 0) :
    let p := per (br hr) (g ^ 3) m 1
    let p' := per (br hr) (g ^ 3) m g
    let p'' := per (br hr) (g ^ 3) m (g ^ 2)
    ∃ a b c : ℤ, p * p = m + (a - 1) * p + b * p' + c * p'' ∧
      p * p' = b * p + c * p' + a * p'' ∧ p * p'' = c * p + a * p' + b * p'' ∧
      p' * p'' = a * p + b * p' + c * p'' ∧ p' * p' = m + (a - 1) * p' + b * p'' + c * p ∧
      p'' * p'' = m + (a - 1) * p'' + b * p + c * p' ∧
      p + p' + p'' = -1 ∧ a + b + c = m ∧
      a * a + b * b + c * c - a = a * b + b * c + a * c := by
  intro p p' p''
  have h2 := hn.out.two_le
  obtain ⟨c, hc⟩ := exists_class hg hm
  have hsum : p + p' + p'' = -1 := by
    have := sum_periods hg hr hm
    simpa [sum_range_succ] using this
  have hf : (g ^ 3) ^ m = 1 := by rw [← pow_mul, ← hm, hg.pow_eq_one]
  have e0 : per (br hr) (g ^ 3) m (g ^ 0) = p := by rw [pow_zero]
  have e1 : per (br hr) (g ^ 3) m (g ^ 1) = p' := by rw [pow_one]
  have e2 : per (br hr) (g ^ 3) m (g ^ 2) = p'' := rfl
  have e3 : per (br hr) (g ^ 3) m (g ^ 3) = p := by
    have := per_shift (ψ := br hr) hf 1 1
    rwa [one_mul, pow_one] at this
  have e4 : per (br hr) (g ^ 3) m (g ^ 4) = p' := by
    have := per_shift (ψ := br hr) hf g 1
    rwa [pow_one, ← pow_succ'] at this
  have hz2 : ((2 : ℕ) : ZMod 3) = -1 := by decide
  -- the relations between the nine numbers
  have n20 : cnt c 2 0 = cnt c 1 1 := by rw [cnt_inv hg hc 2 0]; rfl
  have n22 : cnt c 2 2 = cnt c 1 0 := by rw [cnt_inv hg hc 2 2]; rfl
  have n01 : cnt c 0 1 = cnt c 1 0 := cnt_symm hg hc 0 1
  have n02 : cnt c 0 2 = cnt c 1 1 := by rw [cnt_symm hg hc 0 2, n20]
  have n21 : cnt c 2 1 = cnt c 1 2 := cnt_symm hg hc 2 1
  have hrow (i : ℕ) (hi : i < 3) : (m : ℤ) = (if i = 0 then 1 else 0) +
      (cnt c i 0 + cnt c i 1 + cnt c i 2) := by
    have h := prod_three hg hm (1 : AddChar (ZMod n) ℚ) hc 0 i hi
    have h1 (x : ZMod n) : per (1 : AddChar (ZMod n) ℚ) (g ^ 3) m x = m := by simp [per]
    simp only [h1, sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] at h
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have h3 : (m : ℚ) = (if i = 0 then 1 else 0) + (cnt c i 0 + cnt c i 1 + cnt c i 2) := by
      apply mul_right_cancel₀ hmQ
      rw [h]
      split_ifs <;> ring
    split_ifs at h3 ⊢ <;> exact_mod_cast h3
  have r1 := hrow 1 (by norm_num)
  have r0 := hrow 0 (by norm_num)
  simp only [one_ne_zero, ite_false, ite_true, zero_add, Nat.cast_one, Nat.cast_zero, n01,
    n02] at r0 r1
  have P (s i : ℕ) (hi : i < 3) := prod_three hg hm (br hr) hc s i hi
  have P00 := P 0 0 (by norm_num)
  have P10 := P 1 0 (by norm_num)
  have P20 := P 2 0 (by norm_num)
  have P01 := P 0 1 (by norm_num)
  have P02 := P 0 2 (by norm_num)
  have P11 := P 1 1 (by norm_num)
  have c00 : (cnt c 0 0 : K) = (cnt c 1 2 : K) - 1 := by
    have : (cnt c 0 0 : ℤ) = cnt c 1 2 - 1 := by linarith
    exact_mod_cast congrArg (Int.cast : ℤ → K) this
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, ite_true, one_ne_zero, OfNat.ofNat_ne_zero, ite_false, add_zero, e0, e1, e2, e3,
    e4, n20, n22, n01, n02, n21, c00, Nat.reduceAdd] at P00 P10 P20 P01 P02 P11
  have hne : p - p' ≠ 0 := by
    intro h
    have hg3 : IsPrimitiveRoot (g ^ 3) m := hg.pow (by omega) hm
    have hg0 : g ≠ 0 := by
      rintro rfl
      have := hg.pow_eq_one
      rw [zero_pow (by omega)] at this
      exact zero_ne_one this
    obtain ⟨i, j, hij⟩ := per_inj hr hg3 hm0 one_ne_zero hg0 (sub_eq_zero.1 h)
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
    have h4 := congrArg c hij
    rw [one_mul, ← pow_mul, ← pow_mul, ← pow_succ', hc, hc, Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul, h3, zero_mul, zero_mul, zero_add] at h4
    exact absurd h4 (by decide)
  set a : K := (cnt c 1 2 : K) with ha
  set b : K := (cnt c 1 0 : K) with hb
  set d : K := (cnt c 1 1 : K) with hd
  have q1 : p * p = m + (a - 1) * p + b * p' + d * p'' := by linear_combination P00
  have q2 : p * p' = b * p + d * p' + a * p'' := by linear_combination P01
  have q3 : p * p'' = d * p + a * p' + b * p'' := by linear_combination P02
  have q4 : p' * p'' = a * p + b * p' + d * p'' := by linear_combination P11
  have q5 : p' * p' = m + (a - 1) * p' + b * p'' + d * p := by linear_combination P10
  have q6 : p'' * p'' = m + (a - 1) * p'' + b * p + d * p' := by linear_combination P20
  have hII : a * a + b * b + d * d - a = a * b + b * d + a * d := by
    apply mul_right_cancel₀ hne
    linear_combination p' * q3 - p * q4 - a * q1 - b * q2 - d * q3 + d * q2 + a * q5 + b * q4
  refine ⟨cnt c 1 2, cnt c 1 0, cnt c 1 1, ?_, ?_, ?_, ?_, ?_, ?_, hsum, ?_, ?_⟩
  · simpa using q1
  · simpa using q2
  · simpa using q3
  · simpa using q4
  · simpa using q5
  · simpa using q6
  · linarith
  · apply Int.cast_injective (α := K)
    push_cast
    exact hII

/-- Art. 358: the number `4 n` is `(3 k - 2)² + 27 (b - c)²`, where `k = 2 a - b - c`. -/
theorem four_n {m a b c : ℤ} (h1 : a + b + c = m)
    (h2 : a * a + b * b + c * c - a = a * b + b * c + a * c) :
    4 * (3 * m + 1) = (3 * (2 * a - b - c) - 2) ^ 2 + 27 * (b - c) ^ 2 := by
  subst h1
  linear_combination -36 * h2

/-- Art. 358: the solution. If `4 n = M M + 27 N N` with `M ≡ 1` (mod. `3`), and `M = 3 k - 2`,
then the three periods are the roots of `x³ + x x - m x - C = 0`, where `C = (m + k n) / 9`, an
integer. -/
theorem cubic [CharZero K] (hr : IsPrimitiveRoot r n) (hg : IsPrimitiveRoot g (n - 1))
    (hm : n - 1 = 3 * m) (hm0 : m ≠ 0) {k N : ℤ}
    (hMN : 4 * (n : ℤ) = (3 * k - 2) ^ 2 + 27 * N ^ 2) :
    ∃ C : ℤ, 9 * C = m + k * n ∧
      (X - Polynomial.C (per (br hr) (g ^ 3) m 1)) * (X - Polynomial.C (per (br hr) (g ^ 3) m g)) *
        (X - Polynomial.C (per (br hr) (g ^ 3) m (g ^ 2))) =
        X ^ 3 + X ^ 2 - Polynomial.C (m : K) * X - Polynomial.C (C : K) := by
  obtain ⟨a, b, c, q1, q2, q3, q4, q5, q6, hsum, hI, hII⟩ := reductions hr hg hm hm0
  have hnm : (n : ℤ) = 3 * m + 1 := by have := hn.out.two_le; omega
  have h4 := four_n hI hII
  rw [← hnm] at h4
  obtain ⟨e1, e2⟩ := unique_27 hn.out hMN h4
  have hk : k = 2 * a - b - c := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with h | h <;> omega
  refine ⟨a * a - b * c, ?_, ?_⟩
  · rw [hk, hnm, ← hI]
    linear_combination 3 * hII
  · generalize per (br hr) (g ^ 3) m 1 = p at *
    generalize per (br hr) (g ^ 3) m g = p' at *
    generalize per (br hr) (g ^ 3) m (g ^ 2) = p'' at *
    have hIK : (a : K) + b + c = m := by exact_mod_cast hI
    have hIIK : (a : K) * a + b * b + c * c - a = a * b + b * c + a * c := by exact_mod_cast hII
    have hB : p * p' + p' * p'' + p * p'' = -m := by
      linear_combination q2 + q3 + q4 + (p + p' + p'') * hIK + m * hsum
    have hC : p * p' * p'' = a * a - b * c := by
      linear_combination p * q4 + a * q1 + b * q2 + c * q3 - a * hIK +
        (a * b + b * c + a * c : K) * hsum + p * hIIK
    have eA := congrArg (Polynomial.C : K → K[X]) hsum
    have eB := congrArg (Polynomial.C : K → K[X]) hB
    have eC := congrArg (Polynomial.C : K → K[X]) hC
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_sub,
      Polynomial.C_1] at eA eB eC
    push_cast
    simp only [Polynomial.C_sub, Polynomial.C_mul]
    linear_combination (-X ^ 2) * eA + X * eB - eC

/-- Art. 358, Gauss's note: if `3 x + 1 = y`, the equation becomes `y³ - 3 n y - M n = 0`. -/
theorem cubic_reduced [CharZero K] {x m' n' k C : K} (hn' : n' = 3 * m' + 1)
    (hC : 9 * C = m' + k * n') :
    x ^ 3 + x ^ 2 - m' * x - C = 0 ↔
      (3 * x + 1) ^ 3 - 3 * n' * (3 * x + 1) - (3 * k - 2) * n' = 0 := by
  have e : (3 * x + 1) ^ 3 - 3 * n' * (3 * x + 1) - (3 * k - 2) * n' =
      27 * (x ^ 3 + x ^ 2 - m' * x - C) := by
    subst hn'
    linear_combination 3 * hC
  rw [e, mul_eq_zero, or_iff_right (by norm_num)]

/-- Art. 358, Gauss's note: if `ε` is a cube root of unity, then
`(p + ε p' + ε² p'')³ = ½ n (M + N √-27)`; here `√-27 = 3 (ε - ε²)`. -/
theorem cube_358 [CharZero K] (hr : IsPrimitiveRoot r n) (hg : IsPrimitiveRoot g (n - 1))
    (hm : n - 1 = 3 * m) (hm0 : m ≠ 0) {ε : K} (hε : ε ^ 2 + ε + 1 = 0) :
    ∃ M N : ℤ, 4 * (n : ℤ) = M ^ 2 + 27 * N ^ 2 ∧ M % 3 = 1 ∧ (3 * (ε - ε ^ 2)) ^ 2 = -27 ∧
      (per (br hr) (g ^ 3) m 1 + ε * per (br hr) (g ^ 3) m g +
        ε ^ 2 * per (br hr) (g ^ 3) m (g ^ 2)) ^ 3 =
        n / 2 * (M + N * (3 * (ε - ε ^ 2))) := by
  obtain ⟨a, b, c, q1, q2, q3, q4, q5, q6, hsum, hI, hII⟩ := reductions hr hg hm hm0
  have hnm : (n : ℤ) = 3 * m + 1 := by have := hn.out.two_le; omega
  have h4 := four_n hI hII
  rw [← hnm] at h4
  refine ⟨3 * (2 * a - b - c) - 2, b - c, h4, by omega, ?_, ?_⟩
  · linear_combination (9 * ε ^ 2 - 27 * ε + 27) * hε
  have hnK : (n : K) = 3 * m + 1 := by exact_mod_cast hnm
  generalize per (br hr) (g ^ 3) m 1 = p at *
  generalize per (br hr) (g ^ 3) m g = p' at *
  generalize per (br hr) (g ^ 3) m (g ^ 2) = p'' at *
  have hIK : (a : K) + b + c = m := by exact_mod_cast hI
  have hB : p * p' + p' * p'' + p * p'' = -m := by
    linear_combination q2 + q3 + q4 + (p + p' + p'') * hIK + m * hsum
  have h3 : ε ^ 3 = 1 := by linear_combination (ε - 1) * hε
  have hJ : (p + ε * p' + ε ^ 2 * p'') ^ 2 =
      ((3 * a - 1) + 3 * b * ε + 3 * c * ε ^ 2) * (p + ε ^ 2 * p' + ε * p'') := by
    linear_combination q1 + 2 * q4 + ε * (2 * q2 + q6) + ε ^ 2 * (q5 + 2 * q3) + m * hε +
      (2 * p' * p'' + ε * p'' ^ 2 - (3 * b + 3 * c * ε) * p' - 3 * c * p'') * h3
  have hN : (p + ε * p' + ε ^ 2 * p'') * (p + ε ^ 2 * p' + ε * p'') = n := by
    have h1 : p ^ 2 + p' ^ 2 + p'' ^ 2 - (p * p' + p' * p'' + p * p'') = n := by
      rw [hnK]
      linear_combination (p + p' + p'' - 1) * hsum - 3 * hB
    rw [← h1]
    linear_combination (p' ^ 2 + p'' ^ 2 + p' * p'' * ε) * h3 +
      (p * p' + p * p'' + p' * p'') * hε
  have e : (p + ε * p' + ε ^ 2 * p'') ^ 3 =
      ((3 * a - 1) + 3 * b * ε + 3 * c * ε ^ 2) * n := by
    rw [← hN]
    linear_combination (p + ε * p' + ε ^ 2 * p'') * hJ
  rw [e]
  push_cast
  linear_combination (n * (3 / 2) * (b + c) : K) * hε

end Three

end GaussCyclotomy
