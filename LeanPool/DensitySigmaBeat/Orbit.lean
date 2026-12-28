/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.DensitySigmaBeat.Evolution
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact returns of rational two-sector beats

A finite-order rational unit phasor has doubled integral real and imaginary
coordinates. Its unit norm forces one coordinate to vanish. The half-angle
coordinate excludes the negative real unit, leaving zero turn and the two
quarter turns. Outside those cases a nonzero relative phasor never repeats.
-/

namespace LeanPool.DensitySigmaBeat

open QuadraticAlgebra
open scoped QuadraticAlgebra

private abbrev RationalComplex := QuadraticAlgebra Rat (-1) 0

private theorem twiceReal_integral {z : RationalComplex} (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (2 * z.re) := by
  apply (isIntegral_algebraMap_iff (B := RationalComplex)).mp
  have h : algebraMap Rat RationalComplex (2 * z.re) = z + star z := by
    ext <;> simp
    ring
  rw [h]
  exact hz.add (map_isIntegral_int (starAlgEquiv : RationalComplex ≃ₐ[Rat] RationalComplex) hz)

private theorem imaginary_unit_integral : IsIntegral ℤ (ω : RationalComplex) := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  have h : (ω : RationalComplex) ^ 2 = -1 := by
    ext <;> norm_num [pow_two]
  rw [h]
  exact isIntegral_one.neg

private theorem real_or_imaginary_zero_of_finite_order {z : RationalComplex}
    (hnorm : z.norm = 1) (hz : IsOfFinOrder z) : z.re = 0 ∨ z.im = 0 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hn (hpow ▸ isIntegral_one)
  obtain ⟨a : ℤ, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (twiceReal_integral hi)
  have hreal : (ω * z : RationalComplex).re = -z.im := by simp
  obtain ⟨b : ℤ, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (twiceReal_integral (imaginary_unit_integral.mul hi))
  change (a : ℚ) = 2 * z.re at ha
  change (b : ℚ) = 2 * (ω * z : RationalComplex).re at hb
  rw [hreal] at hb
  have hnorm' : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [QuadraticAlgebra.norm_def, pow_two] using hnorm
  have hsum : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = 4 := by rw [ha, hb]; nlinarith
  have hsum' : a ^ 2 + b ^ 2 = 4 := by exact_mod_cast hsum
  have hab : a = 0 ∨ b = 0 := by
    have hal : -2 ≤ a := by nlinarith [sq_nonneg b]
    have hau : a ≤ 2 := by nlinarith [sq_nonneg b]
    have hbl : -2 ≤ b := by nlinarith [sq_nonneg a]
    have hbu : b ≤ 2 := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num at *
  rcases hab with ha0 | hb0
  · left
    rw [ha0, Int.cast_zero] at ha
    linarith
  · right
    rw [hb0, Int.cast_zero] at hb
    linarith

private theorem unitTurn_cases_of_finite_order {q : Rat}
    (h : IsOfFinOrder (asQuadratic (unitTurn q))) : q = 0 ∨ q = 1 ∨ q = -1 := by
  have hu : (asQuadratic (unitTurn q)).norm = 1 := by
    rw [asQuadratic_norm, unitTurn_normSq]
  rcases real_or_imaginary_zero_of_finite_order hu h with hreal | himag
  · change cosTurn q = 0 at hreal
    have h : 1 - q * q = 0 := (div_eq_zero_iff.mp hreal).resolve_right (turn_denom_ne q)
    have hfac : (q - 1) * (q + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with hq | hq
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl (sinTurn_eq_zero_iff.mp himag)

private theorem unitTurn_orderOf {q : Rat} (h : q = 1 ∨ q = -1) :
    orderOf (asQuadratic (unitTurn q)) = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro hpow
    have heq := congrArg QuadraticAlgebra.re hpow
    rcases h with rfl | rfl
    · norm_num [asQuadratic, unitTurn, cosTurn, sinTurn, pow_two] at heq
    · norm_num [asQuadratic, unitTurn, cosTurn, sinTurn, pow_two] at heq
  · rcases h with rfl | rfl
    · ext <;> norm_num [asQuadratic, unitTurn, cosTurn, sinTurn, pow_succ]
    · ext <;> norm_num [asQuadratic, unitTurn, cosTurn, sinTurn, pow_succ]

private theorem rotatePow_quadratic (q : Rat) (n : Nat) (z : Phasor) :
    asQuadratic (rotatePow q n z) = asQuadratic (unitTurn q) ^ n * asQuadratic z := by
  induction n with
  | zero => simp [rotatePow_zero]
  | succ n ih => rw [rotatePow, rotateBy, asQuadratic_mul, ih, ← mul_assoc, ← pow_succ']

private theorem rotatePow_return_iff {q : Rat} {n : Nat} {z : Phasor}
    (hz : z ≠ zeroPhasor) :
    rotatePow q n z = z ↔ n = 0 ∨ q = 0 ∨ (q = 1 ∨ q = -1) ∧ 4 ∣ n := by
  have hunit : IsUnit (asQuadratic z) := by
    rw [isUnit_iff_norm_isUnit, asQuadratic_norm]
    exact (normSq_pos_of_ne hz).ne'.isUnit
  rw [← asQuadratic_injective.eq_iff, rotatePow_quadratic]
  have hcancel : ∀ x : RationalComplex, x * asQuadratic z = asQuadratic z ↔ x = 1 := by
    intro x
    simpa only [one_mul] using hunit.mul_left_inj (b := x) (c := 1)
  rw [hcancel]
  constructor
  · intro h
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Or.inl rfl
    rcases unitTurn_cases_of_finite_order (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h⟩) with
        hzero | hquarter
    · exact Or.inr (Or.inl hzero)
    · exact Or.inr (Or.inr ⟨hquarter, by
        simpa only [unitTurn_orderOf hquarter] using orderOf_dvd_of_pow_eq_one h⟩)
  · rintro (rfl | rfl | ⟨hq, hn⟩)
    · exact pow_zero _
    · rw [unitTurn_zero]
      exact one_pow _
    · exact orderOf_dvd_iff_pow_eq_one.mp (by simpa only [unitTurn_orderOf hq] using hn)

public section

/-- For positive widths and a nonzero initial relative phasor, the return times are all
times at zero turn, the multiples of four at either quarter turn, and only zero otherwise. -/
theorem relative_orbit_return_iff {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) {s : BeatState} (hs : relative s ≠ zeroPhasor) (n : Nat) :
    relative (evolve p s n) = relative s ↔
      n = 0 ∨ beatTurn p = 0 ∨ (beatTurn p = 1 ∨ beatTurn p = -1) ∧ 4 ∣ n := by
  rw [relative_evolve_rotation hA hB, rotatePow_return_iff hs]

/-- At a turn other than zero or either quarter turn, a nonzero relative phasor
takes distinct values at every pair of distinct time steps. -/
theorem relative_orbit_injective {p : BeatParams} (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    {s : BeatState} (hs : relative s ≠ zeroPhasor) (h0 : beatTurn p ≠ 0)
    (h1 : beatTurn p ≠ 1) (hneg : beatTurn p ≠ -1) :
    Function.Injective (fun n => relative (evolve p s n)) := by
  have hreturn {m n : Nat} (hmn : m ≤ n)
      (h : relative (evolve p s m) = relative (evolve p s n)) : n ≤ m := by
    rw [relative_evolve_rotation hA hB, relative_evolve_rotation hA hB,
      ← Nat.add_sub_of_le hmn, rotatePow_add_count] at h
    have hdiff := rotatePow_injective _ _ h.symm
    rcases (rotatePow_return_iff hs).mp hdiff with hzero | heq | ⟨heq | heq, _⟩
    · exact Nat.sub_eq_zero_iff_le.mp hzero
    · exact (h0 heq).elim
    · exact (h1 heq).elim
    · exact (hneg heq).elim
  intro m n h
  rcases le_total m n with hmn | hnm
  · exact le_antisymm hmn (hreturn hmn h)
  · exact le_antisymm (hreturn hnm h.symm) hnm

end

end LeanPool.DensitySigmaBeat
