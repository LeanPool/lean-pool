/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Order.Field.Subfield
public import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Algebraic elements over a real closed field

* `IsRealClosed.exists_algebraMap_eq_of_isAlgebraic`: an element of an ordered field that is
  algebraic over a real closed subfield lies in it. Its minimal polynomial is irreducible, so of
  degree at most two. A root `x` of a monic quadratic `X² + b X + c` lies in the real closed field:
  if `b² - 4c = s²` there, then `x = (-b ± s)/2`; otherwise `4c - b² = w²` there, and
  `(2x + b)² + w² = 0` in the ordered field forces `x = -b/2`.
* `IsRealClosed.isRealClosed_algebraicClosure`: the relative algebraic closure of a field in a
  real closed field is real closed: square roots and roots of odd-degree polynomials exist in the
  big field and are algebraic over the closure, hence over the field, hence in the closure.
-/

@[expose] public section

namespace IsRealClosed

open Polynomial

/-- A root in an ordered field of a monic quadratic over a real closed subfield lies in it. -/
private theorem exists_algebraMap_eq_of_quadratic {F K : Type*} [Field F] [IsRealClosed F]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra F K] {x : K} (b c : F)
    (hx : x ^ 2 + algebraMap F K b * x + algebraMap F K c = 0) :
    ∃ y : F, algebraMap F K y = x := by
  rcases isSquare_or_isSquare_neg (b ^ 2 - 4 * c) with ⟨s, hs⟩ | ⟨w, hw⟩
  · have hs' := congrArg (algebraMap F K) hs
    simp only [map_sub, map_mul, map_pow, map_ofNat] at hs'
    have h : (2 * x + algebraMap F K b - algebraMap F K s) *
        (2 * x + algebraMap F K b + algebraMap F K s) = 0 := by
      linear_combination 4 * hx + hs'
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨(s - b) / 2, by
        simp only [map_div₀, map_sub, map_ofNat]; linear_combination -h / 2⟩
    · exact ⟨(-s - b) / 2, by
        simp only [map_div₀, map_sub, map_neg, map_ofNat]; linear_combination -h / 2⟩
  · have hw' := congrArg (algebraMap F K) hw
    simp only [map_neg, map_sub, map_mul, map_pow, map_ofNat] at hw'
    have h : (2 * x + algebraMap F K b) ^ 2 + algebraMap F K w ^ 2 = 0 := by
      linear_combination 4 * hx - hw'
    have h0 := ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h).1
    exact ⟨-b / 2, by
      simp only [map_div₀, map_neg, map_ofNat]
      linear_combination -(pow_eq_zero_iff two_ne_zero).1 h0 / 2⟩

/-- An element of an ordered field that is algebraic over a real closed subfield lies in it. -/
theorem exists_algebraMap_eq_of_isAlgebraic {F K : Type*} [Field F] [IsRealClosed F] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [Algebra F K] {x : K} (hx : IsAlgebraic F x) :
    ∃ c : F, algebraMap F K c = x := by
  have hi : IsIntegral F x := hx.isIntegral
  have hle := Polynomial.natDegree_le_two_of_irreducible _ (minpoly.irreducible hi)
  have hpos := minpoly.natDegree_pos hi
  have hmon := (minpoly.monic hi).coeff_natDegree
  have hev := minpoly.aeval F x
  rw [aeval_eq_sum_range] at hev
  interval_cases h : (minpoly F x).natDegree
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hmon, Algebra.smul_def, map_one] at hev
    exact ⟨-(minpoly F x).coeff 0, by simp only [map_neg]; linear_combination -hev⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hmon, Algebra.smul_def, map_one] at hev
    exact exists_algebraMap_eq_of_quadratic ((minpoly F x).coeff 1) ((minpoly F x).coeff 0)
      (by linear_combination hev)

/-- An element algebraic over the relative algebraic closure of `E` in `M` lies in it. -/
private theorem mem_algebraicClosure_of_isAlgebraic {E M : Type*} [Field E] [Field M]
    [Algebra E M] {r : M} (hr : IsAlgebraic (algebraicClosure E M) r) :
    r ∈ algebraicClosure E M :=
  mem_algebraicClosure_iff.2 (hr.restrictScalars E)

/-- The relative algebraic closure of a field in a real closed ordered field is real closed. -/
theorem isRealClosed_algebraicClosure {E M : Type*} [Field E] [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [IsRealClosed M] [Algebra E M] :
    IsRealClosed (algebraicClosure E M).toSubfield := by
  refine of_linearOrderedField (fun {x} hx => ?_) (fun {f} hf => ?_)
  · obtain ⟨r, hr⟩ := (nonneg_iff_isSquare (R := M)).1 (show (0 : M) ≤ x from hx)
    have halg : IsAlgebraic (algebraicClosure E M) r := by
      refine ⟨X ^ 2 - C (x : algebraicClosure E M), X_pow_sub_C_ne_zero two_pos _, ?_⟩
      simp [hr, sq]
    exact ⟨⟨r, mem_algebraicClosure_of_isAlgebraic halg⟩, Subtype.ext hr⟩
  · have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf.pos
    obtain ⟨r, hr⟩ := exists_isRoot_of_odd_natDegree
      (f := f.map (algebraMap (algebraicClosure E M).toSubfield M)) (by rwa [natDegree_map])
    have hroot : aeval r f = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
    have halg : IsAlgebraic (algebraicClosure E M) r := ⟨f, hf0, hroot⟩
    refine ⟨⟨r, mem_algebraicClosure_of_isAlgebraic halg⟩, ?_⟩
    apply (algebraMap (algebraicClosure E M).toSubfield M).injective
    rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval]
    exact hroot

end IsRealClosed
