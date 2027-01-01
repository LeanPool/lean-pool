/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Sign constraints from cyclotomic automorphisms -/

@[expose] public section

namespace Sept
noncomputable section
open Polynomial
variable {K ι : Type} [Field K] [CharZero K]

/-- The trace-like expression formed by a root of unity and its inverse. -/
def tr (z : K) := z + z⁻¹

theorem powerAuto [IsAlgClosed K] [Normal ℚ K] {N j : ℕ} (hN : N ≠ 0)
    (hj : j.Coprime N) : ∃ f : K ≃ₐ[ℚ] K, ∀ z, z ^ N = 1 → f z = z ^ j := by
  let : NeZero N := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  have ha := IsAlgebraic.of_pow (R := ℚ) (r := ζ) (Nat.pos_of_ne_zero hN)
    (by rw [hζ.pow_eq_one]; exact isAlgebraic_one)
  have hirr := cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hN)
  obtain ⟨f, hf⟩ := minpoly.exists_algEquiv_of_root' (x := ζ ^ j) ha (by
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible hirr,
        (hζ.pow_of_coprime j hj).minpoly_eq_cyclotomic_of_irreducible hirr]
    exact minpoly.aeval _ _)
  refine ⟨f, fun z hz ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hf, ← pow_mul, Nat.mul_comm, pow_mul]

/-- An injective family of points satisfying an affine relation with nonzero intercept and slope. -/
structure Line (x y : ι → K) (a b : K) : Prop where
  inj : Function.Injective x
  nz : a ≠ 0
  slope : b ≠ 0
  eq : ∀ i, y i = a + b * x i

variable {x y : ι → K} {a b : K}

omit [CharZero K] in
theorem Line.injY (L : Line x y a b) : Function.Injective y := by
  intro i j h
  rw [L.eq, L.eq] at h
  exact L.inj (mul_left_cancel₀ L.slope (add_left_cancel h))

omit [CharZero K] in
theorem Line.swap (L : Line x y a b) : Line y x (-a / b) (1 / b) := by
  refine ⟨L.injY, div_ne_zero (neg_ne_zero.mpr L.nz) L.slope, one_div_ne_zero L.slope, ?_⟩
  intro i
  rw [L.eq]
  have hb := L.slope
  field_simp
  ring

/-- Interpret the Boolean tag as the positive or negative unit of a field. -/
def sign (e : Bool) : K := if e then -1 else 1

omit [CharZero K] in
theorem sign_ne (e : Bool) : (sign e : K) ≠ 0 := by
  cases e
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

theorem uniform [Fintype ι] (L : Line x y a b) (h : 4 < Fintype.card ι)
    (f : K ≃ₐ[ℚ] K) (u v : ι → Bool)
    (hx : ∀ i, f (x i) = sign (u i) * x i)
    (hy : ∀ i, f (y i) = sign (v i) * y i) :
    ∃ e d : Bool, (∀ i, x i ≠ 0 → u i = e) ∧ (∀ i, y i ≠ 0 → v i = d) := by
  obtain ⟨i, j, hij, H⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i ↦ (u i, v i))
    (by simpa using h)
  obtain ⟨hu, hv⟩ := Prod.mk.inj H
  have P (k : ι) : sign (v k) * y k = f a + (f b * sign (u k)) * x k := by
    rw [← hy k, L.eq, map_add, map_mul, hx, mul_assoc]
  have h1 := P i
  have h2 := P j
  rw [← hu, ← hv] at h2
  rw [L.eq] at h1 h2
  have h3 : f b * sign (u i) = sign (v i) * b := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (L.inj.ne hij))
    linear_combination h2 - h1
  have h4 : f a = sign (v i) * a := by rw [h3] at h1; linear_combination -h1
  have both (k : ι) : (x k ≠ 0 → u k = u i) ∧ (y k ≠ 0 → v k = v i) := by
    have Hk := P k
    rw [h4] at Hk
    have Y := L.eq k
    have A := L.nz
    have B := L.slope
    generalize u i = e, v i = d, u k = g, v k = l at *
    cases e <;> cases d <;> cases g <;> cases l <;>
      simp only [sign, Bool.false_eq_true, ite_false, ite_true] at h3 Hk <;> grind
  exact ⟨u i, v i, fun k ↦ (both k).1, fun k ↦ (both k).2⟩

omit [CharZero K] in
theorem root_sign {z : K} {n : ℕ} (hz : z ^ (4 * n) = 1) :
    ∃ e : Bool, z ^ (2 * n) = sign e := by
  have h : (z ^ (2 * n)) ^ 2 = 1 := by rw [← pow_mul, show 2 * n * 2 = 4 * n by omega, hz]
  rcases sq_eq_one_iff.mp h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem root_pow {z : K} {j : ℕ} {e : Bool} (h : z ^ j = sign e) :
    tr (z ^ (1 + j)) = sign e * tr z := by
  rw [pow_add, pow_one, h]
  cases e <;> simp [tr, sign]; ring

end
end Sept
