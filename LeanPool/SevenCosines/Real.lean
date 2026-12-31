/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Signs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Data.Set.Card

/-! # Real cosine points and algebraic coordinates -/

@[expose] public section

namespace Sept
noncomputable section
open Real
/-- The algebraic closure of the rational numbers inside the complex numbers. -/
abbrev Qbar := ↥(algebraicClosure ℚ ℂ)
/-- The real cosines of rational multiples of two pi. -/
def C : Set ℝ := {x | ∃ q : ℚ, x = Real.cos (2 * π * q)}
/-- The first coordinates of points of C × C lying on the given affine line. -/
def solutions (a b : ℝ) : Set ℝ := {x | x ∈ C ∧ a + b * x ∈ C}
/-- The predicate that a complex number is a root of unity of positive order. -/
def Root (z : ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = 1
/-- The ordered pairs of roots of unity satisfying the affine equation on their traces. -/
def pairs (a b : ℝ) : Set (ℂ × ℂ) :=
  {p | Root p.1 ∧ Root p.2 ∧ tr p.2 = 2 * (a : ℂ) + (b : ℂ) * tr p.1}

theorem cos_root {t : ℝ} (ht : t ∈ C) : ∃ z, Root z ∧ tr z = 2 * (t : ℂ) := by
  obtain ⟨q, rfl⟩ := ht
  let w := ((2 * π * (q : ℝ) : ℝ) : ℂ) * Complex.I
  refine ⟨Complex.exp w, ⟨q.den, q.den_pos, ?_⟩, ?_⟩
  · rw [← Complex.exp_natCast_mul]
    convert Complex.exp_int_mul_two_pi_mul_I q.num using 2
    unfold w
    push_cast
    rw [Rat.cast_def]
    have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  · rw [Complex.ofReal_cos]
    unfold tr
    rw [← Complex.exp_neg]
    unfold w Complex.cos
    rw [neg_mul]
    ring

theorem lift_root {t : ℝ} (ht : t ∈ C) :
    ∃ (z : Qbar) (n : ℕ), 0 < n ∧ z ^ n = 1 ∧ ((tr z : Qbar) : ℂ) = 2 * (t : ℂ) := by
  obtain ⟨z, ⟨n, hn, hz⟩, he⟩ := cos_root ht
  have ha : IsAlgebraic ℚ z := IsAlgebraic.of_pow hn (by rw [hz]; exact isAlgebraic_one)
  let w : Qbar := ⟨z, mem_algebraicClosure_iff.mpr ha⟩
  refine ⟨w, n, hn, Subtype.ext ?_, ?_⟩
  · simpa [w] using hz
  · simpa [w, tr] using he

theorem common {ι : Type} [Finite ι] (u : ι → ℝ) (hu : ∀ i, u i ∈ C) :
    ∃ (w : ι → Qbar) (n : ℕ), 0 < n ∧ (∀ i, w i ^ n = 1) ∧
       (∀ i, ((tr (w i) : Qbar) : ℂ) = 2 * (u i : ℂ)) := by
  classical
  let := Fintype.ofFinite ι
  choose w n hn hw hx using fun i ↦ lift_root (hu i)
  refine ⟨w, ∏ i, n i, Finset.prod_pos fun i _ ↦ hn i, fun i ↦ ?_, hx⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rw [hk, pow_mul, hw, one_pow]

theorem lift_line {ι : Type} [Nontrivial ι] {x y : ι → Qbar} {a b : ℂ}
    (hx : Function.Injective x) (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : ∀ i, (y i : ℂ) = a + b * (x i : ℂ)) :
    ∃ A B : Qbar, (A : ℂ) = a ∧ (B : ℂ) = b ∧ Line x y A B := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let B := (y i - y j) / (x i - x j)
  let A := y i - B * x i
  have hB : (B : ℂ) = b := by
    have H : (x i : ℂ) - (x j : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hx.ne hij (Subtype.ext h)
    simp [B, hy]
    field_simp
  have hA : (A : ℂ) = a := by simp [A, hB, hy]
  refine ⟨A, B, hA, hB, hx, fun h ↦ ha ?_, fun h ↦ hb ?_, fun k ↦ Subtype.ext ?_⟩
  · simp [← hA, h]
  · simp [← hB, h]
  · change (y k : ℂ) = ((A + B * x k : Qbar) : ℂ)
    simp [hA, hB, hy]

end
end Sept
