/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem

/-!
# Reduction to finite products of conjugates

A nonempty expression starts with a signed row. It can be multiplied with
another such expression, or conjugated by a coefficient or a signed letter.
The identity is handled separately, so a diagram attached to an expression
always contains at least one disk.
-/

@[expose] public section

namespace IdentitySystem
noncomputable section

open Monoid

universe u

variable {G : Type u} [Group G] {m : Nat}

/-- The elementary operations needed to realize a product by a marked diagram. -/
inductive NonemptyProduct (w : Fin m → Word G m) : Word G m → Prop where
  | pos (i : Fin m) : NonemptyProduct w (w i)
  | neg (i : Fin m) : NonemptyProduct w (w i)⁻¹
  | mul {x y} : NonemptyProduct w x → NonemptyProduct w y → NonemptyProduct w (x * y)
  | conjCoefficient {x} (g : G) : NonemptyProduct w x →
      NonemptyProduct w (Coprod.inl g * x * (Coprod.inl g)⁻¹)
  | conjGenerator {x} (j : Fin m) : NonemptyProduct w x →
      NonemptyProduct w (Coprod.inr (FreeGroup.of j) * x * (Coprod.inr (FreeGroup.of j))⁻¹)
  | conjInverse {x} (j : Fin m) : NonemptyProduct w x →
      NonemptyProduct w ((Coprod.inr (FreeGroup.of j))⁻¹ * x * Coprod.inr (FreeGroup.of j))

variable {w : Fin m → Word G m} {x : Word G m}

namespace NonemptyProduct

/-- Inverting a product reverses its factors and changes the signs of its rows. -/
theorem inv (h : NonemptyProduct w x) : NonemptyProduct w x⁻¹ := by
  induction h with
  | pos i => exact neg i
  | neg i => simpa only [inv_inv] using pos (w := w) i
  | mul _ _ hx hy => rw [mul_inv_rev]; exact hy.mul hx
  | conjCoefficient g _ ih =>
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using ih.conjCoefficient g
  | conjGenerator j _ ih =>
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using ih.conjGenerator j
  | conjInverse j _ ih =>
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using ih.conjInverse j

/-- A conjugating word can be introduced one coefficient or signed letter at a time. -/
theorem conj (h : NonemptyProduct w x) (a : Word G m) :
    NonemptyProduct w (a * x * a⁻¹) := by
  induction a using Coprod.induction_on generalizing x with
  | inl g => exact h.conjCoefficient g
  | inr y =>
    induction y using FreeGroup.induction_on generalizing x with
    | one => simpa using h
    | of j => exact h.conjGenerator j
    | inv_of j _ => simpa only [map_inv, inv_inv] using h.conjInverse j
    | mul a b ha hb =>
      simpa only [map_mul, mul_inv_rev, mul_assoc] using ha (hb h)
  | mul a b ha hb =>
    simpa only [mul_inv_rev, mul_assoc] using ha (hb h)

/-- Every nonempty expression lies in the normal closure. -/
theorem mem (h : NonemptyProduct w x) :
    x ∈ Subgroup.normalClosure (Set.range w) := by
  let N := Subgroup.normalClosure (Set.range w)
  have hc {y : Word G m} (hy : y ∈ N) (a : Word G m) : a * y * a⁻¹ ∈ N :=
    Subgroup.Normal.conj_mem y hy a
  induction h with
  | pos i => exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  | neg i => exact N.inv_mem (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  | mul _ _ hx hy => exact N.mul_mem hx hy
  | conjCoefficient g _ ih => exact hc ih (Coprod.inl g)
  | conjGenerator j _ ih => exact hc ih (Coprod.inr (FreeGroup.of j))
  | conjInverse j _ ih =>
    simpa only [inv_inv] using hc ih (Coprod.inr (FreeGroup.of j))⁻¹

end NonemptyProduct

/-- The extra disjunct accounts for the empty product, including when there are no rows. -/
theorem mem_normalClosure_iff :
    x ∈ Subgroup.normalClosure (Set.range w) ↔ x = 1 ∨ NonemptyProduct w x := by
  let H : Subgroup (Word G m) := {
    carrier := {y | y = 1 ∨ NonemptyProduct w y}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro a b (rfl | ha) hb
      · simpa only [one_mul] using hb
      · rcases hb with rfl | hb
        · rw [mul_one]; exact Or.inr ha
        · exact Or.inr (ha.mul hb)
    inv_mem' := by
      rintro a (rfl | ha)
      · exact Or.inl inv_one
      · exact Or.inr ha.inv }
  have : H.Normal := by
    constructor
    rintro a (rfl | ha) b
    · exact Or.inl (by simp)
    · exact Or.inr (ha.conj b)
  constructor
  · have hle : Subgroup.normalClosure (Set.range w) ≤ H := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      exact Or.inr (.pos i)
    exact fun h => hle h
  · rintro (rfl | h)
    · exact Subgroup.one_mem _
    · exact h.mem

/-- It suffices to rule out nontrivial coefficients on the outside of a
nonempty expression. No realization of an empty diagram is required. -/
theorem target_iff_nonemptyProduct (w : Fin m → Word G m) :
    target w ↔
      ((∀ i j, exponent (w i) j = if i = j then 1 else 0) →
        ∀ g : G, NonemptyProduct w (Coprod.inl g) → g = 1) := by
  rw [target_iff]
  constructor
  · exact fun h hw g hg => h hw g hg.mem
  · intro h hw g hg
    rcases mem_normalClosure_iff.mp hg with he | hp
    · simpa using congrArg (Coprod.fst : Word G m →* G) he
    · exact h hw g hp

/-- One oriented occurrence of a row and a path to its disk. -/
structure SignedConjugate (G : Type u) [Group G] (m : Nat) where
  /-- The conjugating word. -/
  path : Word G m
  /-- The equation row being conjugated. -/
  row : Fin m
  /-- The choice of the equation word or its inverse. -/
  positive : Bool

namespace SignedConjugate

/-- Evaluate the selected signed conjugate of a system equation. -/
def value (w : Fin m → Word G m) (d : SignedConjugate G m) : Word G m :=
  d.path * (if d.positive then w d.row else (w d.row)⁻¹) * d.path⁻¹

/-- Prepending the same path to every disk conjugates their ordered product. -/
theorem prepend (w : Fin m → Word G m) (a : Word G m) (l : List (SignedConjugate G m)) :
    ((l.map (fun d => { d with path := a * d.path })).map (value w)).prod =
      a * (l.map (value w)).prod * a⁻¹ := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    simp only [value, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem realized (w : Fin m → Word G m) (d : SignedConjugate G m) :
    NonemptyProduct w (value w d) := by
  apply NonemptyProduct.conj
  split
  · exact .pos _
  · exact .neg _

end SignedConjugate

/-- Explicit list form of the elementary construction. -/
theorem nonemptyProduct_iff_list :
    NonemptyProduct w x ↔
      ∃ l : List (SignedConjugate G m), l ≠ [] ∧ (l.map (SignedConjugate.value w)).prod = x := by
  have shift {y : Word G m} (a : Word G m)
      (h : ∃ l : List (SignedConjugate G m), l ≠ [] ∧ (l.map (SignedConjugate.value w)).prod = y) :
      ∃ l : List (SignedConjugate G m), l ≠ [] ∧
        (l.map (SignedConjugate.value w)).prod = a * y * a⁻¹ := by
    obtain ⟨l, hl, rfl⟩ := h
    exact ⟨l.map (fun d => { d with path := a * d.path }),
      fun he => hl (List.map_eq_nil_iff.mp he), SignedConjugate.prepend w a l⟩
  constructor
  · intro h
    induction h with
    | pos i => exact ⟨[⟨1, i, true⟩], by simp, by simp [SignedConjugate.value]⟩
    | neg i => exact ⟨[⟨1, i, false⟩], by simp, by simp [SignedConjugate.value]⟩
    | mul _ _ hx hy =>
      obtain ⟨l, hl, rfl⟩ := hx
      obtain ⟨r, _, rfl⟩ := hy
      exact ⟨l ++ r, fun he => hl (List.append_eq_nil_iff.mp he).1, by simp⟩
    | conjCoefficient g _ ih => exact shift (Coprod.inl g) ih
    | conjGenerator j _ ih => exact shift (Coprod.inr (FreeGroup.of j)) ih
    | conjInverse j _ ih =>
      simpa only [inv_inv] using shift (Coprod.inr (FreeGroup.of j))⁻¹ ih
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact False.elim (hl rfl)
    | cons d l ih =>
      rw [List.map_cons, List.prod_cons]
      by_cases h : l = []
      · subst l
        simpa using d.realized w
      · exact (d.realized w).mul (ih h)

/-- The coefficient test expressed entirely using nonempty lists of signed conjugates. -/
theorem target_iff_list (w : Fin m → Word G m) :
    target w ↔
      ((∀ i j, exponent (w i) j = if i = j then 1 else 0) →
        ∀ (g : G) (l : List (SignedConjugate G m)), l ≠ [] →
          (l.map (SignedConjugate.value w)).prod = Coprod.inl g → g = 1) := by
  rw [target_iff_nonemptyProduct]
  constructor
  · exact fun h hw g l hl he => h hw g (nonemptyProduct_iff_list.mpr ⟨l, hl, he⟩)
  · intro h hw g hg
    obtain ⟨l, hl, he⟩ := nonemptyProduct_iff_list.mp hg
    exact h hw g l hl he

end
end IdentitySystem
