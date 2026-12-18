/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem

/-!
# Reading words as lists of signed variables

A letter records a single occurrence and the coefficient following it.
The leading coefficient of a nonempty reading can be moved to the end by
conjugation, which preserves the exponent matrix and the normal closure.
-/

@[expose] public section

namespace IdentitySystem
noncomputable section

open Monoid

universe u

variable {G : Type u} [Group G] {m : ℕ}

namespace Normalize

/-- One signed variable with its accompanying coefficient. -/
structure Letter (G : Type u) (m : ℕ) where
  /-- The variable named by the letter. -/
  color : Fin m
  /-- The exponent of the letter. -/
  sign : ℤ
  /-- The coefficient accompanying the variable. -/
  coeff : G
  unit : sign = 1 ∨ sign = -1

/-- Interpret the signed letter as a word in the coefficient-variable free product. -/
def Letter.value (d : Letter G m) : Word G m :=
  (Coprod.inr (FreeGroup.of d.color) : Word G m) ^ d.sign * Coprod.inl d.coeff

/-- Multiply a finite list of signed, coefficient-labeled letters in order. -/
def readLetters (l : List (Letter G m)) : Word G m :=
  (l.map Letter.value).prod

@[simp] theorem read_nil : readLetters ([] : List (Letter G m)) = 1 := rfl

@[simp] theorem read_cons (d : Letter G m) (l : List (Letter G m)) :
    readLetters (d :: l) = d.value * readLetters l := by
  simp only [readLetters, List.map_cons, List.prod_cons]

/-- Prepending a free word preserves the initial-coefficient convention. -/
private theorem prepend_free (f : FreeGroup (Fin m)) (x : Word G m)
    (hx : ∃ (g : G) (l : List (Letter G m)), x = Coprod.inl g * readLetters l) :
    ∃ (g : G) (l : List (Letter G m)), Coprod.inr f * x = Coprod.inl g * readLetters l := by
  induction f using FreeGroup.induction_on generalizing x with
  | one => simpa using hx
  | of j =>
    obtain ⟨g, l, rfl⟩ := hx
    exact ⟨1, ⟨j, 1, g, Or.inl rfl⟩ :: l, by simp [Letter.value, mul_assoc]⟩
  | inv_of j _ =>
    obtain ⟨g, l, rfl⟩ := hx
    exact ⟨1, ⟨j, -1, g, Or.inr rfl⟩ :: l, by simp [Letter.value, mul_assoc]⟩
  | mul a b ha hb =>
    rw [map_mul, mul_assoc]
    exact ha _ (hb x hx)

theorem exists_reading (x : Word G m) :
    ∃ (g : G) (l : List (Letter G m)), x = Coprod.inl g * readLetters l := by
  induction x using Coprod.induction_on' with
  | one => exact ⟨1, [], by simp⟩
  | inl_mul g x ih =>
    obtain ⟨h, l, rfl⟩ := ih
    exact ⟨g * h, l, by rw [map_mul, mul_assoc]⟩
  | inr_mul f x ih => exact prepend_free f x ih

theorem reading_ne_nil {x : Word G m} {g : G} {l : List (Letter G m)}
    (he : x = Coprod.inl g * readLetters l) {j : Fin m} (h : exponent x j ≠ 0) : l ≠ [] := by
  rintro rfl
  exact h (by simp [he])

/-- Absorb a final coefficient in the last letter without inserting new variables. -/
theorem append_coefficient (l : List (Letter G m)) (hl : l ≠ []) (g : G) :
    ∃ r : List (Letter G m), r ≠ [] ∧ readLetters r = readLetters l * Coprod.inl g := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons d l ih =>
    by_cases h : l = []
    · subst l
      exact ⟨[{ d with coeff := d.coeff * g }], by simp, by simp [Letter.value, mul_assoc]⟩
    · obtain ⟨r, _, hr⟩ := ih h
      exact ⟨d :: r, by simp, by rw [read_cons, hr, read_cons, mul_assoc]⟩

/-- Move the leading coefficient to the end. The resulting word begins with a variable. -/
theorem exists_cyclic_reading (x : Word G m) {j : Fin m} (h : exponent x j ≠ 0) :
    ∃ (g : G) (l : List (Letter G m)), l ≠ [] ∧
      readLetters l = (Coprod.inl g)⁻¹ * x * Coprod.inl g := by
  obtain ⟨g, l, he⟩ := exists_reading x
  obtain ⟨r, hr, hv⟩ := append_coefficient l (reading_ne_nil he h) g
  exact ⟨g, r, hr, by rw [he, inv_mul_cancel_left, hv]⟩

/-- The order on the positions is the list order, including repeated letters. -/
theorem read_finRange (l : List (Letter G m)) :
    ((List.finRange l.length).map (fun i => (l.get i).value)).prod = readLetters l := by
  change ((List.finRange l.length).map (Letter.value ∘ l.get)).prod = _
  rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
  rfl

end Normalize

/-- Each row may be conjugated independently. -/
theorem normalClosure_conj (w a : Fin m → Word G m) :
    Subgroup.normalClosure (Set.range (fun i => a i * w i * (a i)⁻¹)) =
      Subgroup.normalClosure (Set.range w) := by
  have le (r t : Fin m → Word G m) :
      Subgroup.normalClosure (Set.range (fun i => t i * r i * (t i)⁻¹)) ≤
        Subgroup.normalClosure (Set.range r) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    have hi : r i ∈ Subgroup.normalClosure (Set.range r) :=
      Subgroup.subset_normalClosure ⟨i, rfl⟩
    exact Subgroup.Normal.conj_mem (r i) hi (t i)
  apply le_antisymm (le w a)
  have he : (fun i => (a i)⁻¹ * (a i * w i * (a i)⁻¹) * ((a i)⁻¹)⁻¹) = w := by
    funext i
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_inv, mul_assoc,
      inv_mul_cancel, mul_one]
  simpa only [he] using le (fun i => a i * w i * (a i)⁻¹) (fun i => (a i)⁻¹)

theorem target_conj_iff (w a : Fin m → Word G m) :
    target (fun i => a i * w i * (a i)⁻¹) ↔ target w := by
  simp only [target_iff, exponent_conj, normalClosure_conj]

end
end IdentitySystem
