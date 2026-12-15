/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Finite.Basic

/-! # The ternary tower

The coordinates of an element of a quadratic extension are the old coordinates
of its real part, followed by the old coordinates of its imaginary part. Thus
the smaller fields occur as initial segments of the coordinate system.
-/

@[expose] public section

namespace Carbery

/-- At height `d` the ambient field has `2 ^ d` ternary coordinates.
The fields at indices above `d` are interpreted as the whole ambient field. -/
structure DigitTower (d : ℕ) where
  /-- The ambient finite field of the tower. -/
  F : Type
  [fieldF : Field F]
  [charF : CharP F 3]
  /-- The additive coordinates in the chosen ternary basis. -/
  digits : F ≃+ (Fin (2 ^ d) → ZMod 3)
  /-- The subfield at the given height, with indices beyond the tower
  interpreted as the ambient field. -/
  K : ℕ → Subfield F
  mem_K : ∀ i x, x ∈ K i ↔ ∀ j, 2 ^ i ≤ j.val → digits x j = 0
  stable : ∀ i (x y : F), x ∈ K i →
    (∀ j, j.val < 2 ^ i → digits y j = 0) →
    ∀ j, j.val < 2 ^ i → digits (x * y) j = 0

attribute [instance] DigitTower.fieldF DigitTower.charF

namespace DigitTower

variable {d : ℕ} (T : DigitTower d)

/-- The elements with zero prefix in the field at level `i`. -/
def V (i : ℕ) : AddSubgroup T.F where
  carrier := {x | ∀ j, j.val < 2 ^ i → T.digits x j = 0}
  zero_mem' := by simp
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  neg_mem' hx j hj := by simp [hx j hj]

theorem mem_V (i : ℕ) (x : T.F) :
    x ∈ T.V i ↔ ∀ j, j.val < 2 ^ i → T.digits x j = 0 := Iff.rfl

theorem K_mono : Monotone T.K := by
  intro i k hik x hx
  exact (T.mem_K k x).2 fun j hj ↦ (T.mem_K i x).1 hx j
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hik).trans hj)

theorem V_anti : Antitone T.V := by
  intro i k hik x hx j hj
  exact hx j (hj.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hik))

theorem eq_zero_of_mem {i : ℕ} {x : T.F} (hk : x ∈ T.K i) (hv : x ∈ T.V i) : x = 0 := by
  apply T.digits.injective
  funext j
  rw [map_zero, Pi.zero_apply]
  by_cases h : j.val < 2 ^ i
  · exact hv j h
  · exact (T.mem_K i x).1 hk j (Nat.le_of_not_gt h)

theorem mul_mem_V {i : ℕ} {x y : T.F} (hx : x ∈ T.K i) (hy : y ∈ T.V i) :
    x * y ∈ T.V i := T.stable i x y hx hy

noncomputable instance : Fintype T.F := Fintype.ofEquiv _ T.digits.toEquiv.symm

theorem card : Fintype.card T.F = 3 ^ (2 ^ d) := by
  simp [Fintype.card_congr T.digits.toEquiv]

/-- The one-coordinate digit representation of the field of order three. -/
def baseDigits : ZMod 3 ≃+ (Fin (2 ^ 0) → ZMod 3) where
  toFun x _ := x
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by funext j; apply congrArg f; apply Fin.ext; have := j.isLt; simp at this; omega
  map_add' _ _ := rfl

/-- The tower of height zero over the field of order three. -/
def base : DigitTower 0 where
  F := ZMod 3
  digits := baseDigits
  K _ := ⊤
  mem_K i x := by
    have h : 0 < 2 ^ i := pow_pos (by decide) _
    constructor
    · intro _ j hj
      have := j.isLt
      simp at this
      omega
    · simp
  stable i x y _ hy j _ := by
    have h : (0 : ℕ) < 2 ^ i := pow_pos (by decide) _
    have e := hy 0 h
    change y = 0 at e
    change x * y = 0
    simp [e]

theorem twice (d : ℕ) : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by simp [pow_succ, Nat.mul_two]

/-- Embed a coordinate into the first half of the doubled basis. -/
def lo (j : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
  ⟨j.val, by rw [twice]; have := j.isLt; omega⟩

/-- Embed a coordinate into the second half of the doubled basis. -/
def hi (j : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
  ⟨2 ^ d + j.val, by rw [twice]; have := j.isLt; omega⟩

variable (s : T.F)

/-- Read a digit of the constant or quadratic-generator component. -/
def nextDigit (z : QuadraticAlgebra T.F s 0) (j : Fin (2 ^ (d + 1))) : ZMod 3 :=
  if h : j.val < 2 ^ d then T.digits z.re ⟨j.val, h⟩
  else T.digits z.im ⟨j.val - 2 ^ d, by have := j.isLt; have := twice d; omega⟩

@[simp] theorem nextDigit_lo (z : QuadraticAlgebra T.F s 0) (j : Fin (2 ^ d)) :
    nextDigit T s z (lo j) = T.digits z.re j := by simp [nextDigit, lo, j.isLt]

@[simp] theorem nextDigit_hi (z : QuadraticAlgebra T.F s 0) (j : Fin (2 ^ d)) :
    nextDigit T s z (hi j) = T.digits z.im j := by simp [nextDigit, hi]

theorem halves {P : Fin (2 ^ (d + 1)) → Prop}
    (hl : ∀ j, P (lo j)) (hh : ∀ j, P (hi j)) : ∀ j, P j := by
  intro j
  by_cases hj : j.val < 2 ^ d
  · exact hl ⟨j.val, hj⟩
  · have hs := j.isLt
    have := twice d
    let k : Fin (2 ^ d) := ⟨j.val - 2 ^ d, by omega⟩
    have he : hi k = j := by apply Fin.ext; change 2 ^ d + (j.val - 2 ^ d) = j.val; omega
    exact he ▸ hh k

/-- The additive digit representation of the quadratic extension. -/
def nextDigits : QuadraticAlgebra T.F s 0 ≃+ (Fin (2 ^ (d + 1)) → ZMod 3) where
  toFun := nextDigit T s
  invFun f := ⟨T.digits.symm (fun j ↦ f (lo j)), T.digits.symm (fun j ↦ f (hi j))⟩
  left_inv z := by ext <;> simp
  right_inv f := by
    apply funext
    apply halves <;> simp
  map_add' z w := by
    apply funext
    apply halves <;> simp [Pi.add_apply]

theorem prefix_small (i : ℕ) (h : i ≤ d) (z : QuadraticAlgebra T.F s 0) :
    (∀ j, j.val < 2 ^ i → nextDigit T s z j = 0) ↔ z.re ∈ T.V i := by
  constructor
  · intro hz j hj
    simpa using hz (lo j) hj
  · intro hz
    apply halves
    · intro j hj
      simpa using hz j hj
    · intro j hj
      have hdim := Nat.pow_le_pow_right (by decide : 0 < 2) h
      change 2 ^ d + j.val < 2 ^ i at hj
      omega

theorem suffix_small (i : ℕ) (h : i ≤ d) (z : QuadraticAlgebra T.F s 0) :
    (∀ j, 2 ^ i ≤ j.val → nextDigit T s z j = 0) ↔ z.re ∈ T.K i ∧ z.im = 0 := by
  have hdim := Nat.pow_le_pow_right (by decide : 0 < 2) h
  constructor
  · intro hz
    constructor
    · apply (T.mem_K _ _).2
      intro j hj
      simpa using hz (lo j) hj
    · apply T.digits.injective
      funext j
      have hs : 2 ^ i ≤ (hi j).val := by change 2 ^ i ≤ 2 ^ d + j.val; omega
      simpa using hz (hi j) hs
  · rintro ⟨hr, him⟩
    apply halves
    · intro j hj
      simpa using (T.mem_K _ _).1 hr j hj
    · simp [him]

/-- Extend the tower by adjoining a square root of a nonsquare. -/
noncomputable def step : DigitTower (d + 1) := by
  classical
  have hchar : ringChar T.F ≠ 2 := by rw [ringChar.eq T.F 3]; decide
  let s := (FiniteField.exists_nonsquare hchar).choose
  have hs : ¬IsSquare s := (FiniteField.exists_nonsquare hchar).choose_spec
  letI : Fact (∀ r : T.F, r ^ 2 ≠ s + 0 * r) :=
    ⟨by intro r hr; apply hs; exact ⟨r, by simpa [sq] using hr.symm⟩⟩
  let L := QuadraticAlgebra T.F s 0
  let emb : T.F →+* L := algebraMap _ _
  letI : CharP L 3 := charP_of_injective_ringHom (f := emb) emb.injective 3
  refine { F := L, digits := nextDigits T s,
           K := fun i ↦ if i ≤ d then (T.K i).map emb else ⊤,
           mem_K := ?_, stable := ?_ }
  · intro i z
    change (z ∈ (if i ≤ d then (T.K i).map emb else ⊤)) ↔
      (∀ j, 2 ^ i ≤ j.val → nextDigit T s z j = 0)
    by_cases h : i ≤ d
    · rw [ite_eq_left h, suffix_small T s i h]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hx, hz⟩
        exact ⟨z.re, hx, QuadraticAlgebra.ext rfl hz.symm⟩
    · rw [ite_eq_right h]
      have hdim := Nat.pow_le_pow_right (by decide : 0 < 2) (show d + 1 ≤ i by omega)
      exact ⟨fun _ j hj ↦ False.elim (Nat.not_le_of_lt (j.isLt.trans_le hdim) hj), fun _ ↦ trivial⟩
  · intro i x y hx hy
    change x ∈ (if i ≤ d then (T.K i).map emb else ⊤) at hx
    change (∀ j, j.val < 2 ^ i → nextDigit T s y j = 0) at hy
    change ∀ j, j.val < 2 ^ i → nextDigit T s (x * y) j = 0
    by_cases h : i ≤ d
    · rw [ite_eq_left h] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [prefix_small T s i h] at hy ⊢
      simpa [emb, L] using T.mul_mem_V hu hy
    · have hdim := Nat.pow_le_pow_right (by decide : 0 < 2) (show d + 1 ≤ i by omega)
      have hzero : y = 0 := by
        apply (nextDigits T s).injective
        funext j
        rw [map_zero, Pi.zero_apply]
        exact hy j (j.isLt.trans_le hdim)
      intro j _
      rw [hzero, mul_zero]
      exact congrFun (map_zero (nextDigits T s)) j

/-- The successive quadratic extensions and all their coordinate complements. -/
noncomputable def build : (d : ℕ) → DigitTower d
  | 0 => base
  | d + 1 => (build d).step

end DigitTower
end Carbery
