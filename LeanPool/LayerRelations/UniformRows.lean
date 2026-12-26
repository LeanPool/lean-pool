/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# Literal substitutions with two columns

Exact-width equality for binary uniform substitutions, including width zero. The relation is
defined by literal iterated substitution followed by coding.
-/

@[expose] public section

namespace NP13
variable {Q B : Type}

/-- Nicolas–Pritykin's level relation, with the morphism extended by concatenation. -/
def At (φ : Q → List Q) (h : Q → B) (n : ℕ) (x y : Q) : Prop :=
  (((fun w : List Q => w.flatMap φ)^[n]) [x]).map h =
  (((fun w : List Q => w.flatMap φ)^[n]) [y]).map h

/-- The number of different level relations, taken over all nonnegative levels. -/
noncomputable def R (φ : Q → List Q) (h : Q → B) : ℕ :=
  Nat.card (Set.range (At φ h))

/-- Read column zero before column one. -/
def binary (δ : Q → Bool → Q) (x : Q) : List Q := [δ x false, δ x true]

/-- Same signature as LayerCount.Rel, specialized to binary columns. -/
def Rel (δ : Q → Bool → Q) (h : Q → B) (n : ℕ) (x y : Q) : Prop :=
  ∀ w : List Bool, w.length = n → h (w.foldl δ x) = h (w.foldl δ y)

/-- Apply simultaneous substitution n times to a list of letters. -/
def image (φ : Q → List Q) (n : ℕ) (w : List Q) : List Q :=
  (fun v : List Q => v.flatMap φ)^[n] w

theorem image_append (φ : Q → List Q) (n : ℕ) (v w : List Q) :
    image φ n (v ++ w) = image φ n v ++ image φ n w := by
  unfold image
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, List.flatMap_append]

theorem image_binary (δ : Q → Bool → Q) (n : ℕ) (x : Q) :
    image (binary δ) (n + 1) [x] =
      image (binary δ) n [δ x false] ++ image (binary δ) n [δ x true] := by
  rw [← image_append]
  unfold image
  rw [Function.iterate_succ_apply]
  simp [binary]

theorem image_length (δ : Q → Bool → Q) (n : ℕ) (x : Q) :
    (image (binary δ) n [x]).length = 2 ^ n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [image_binary, List.length_append, ih, ih, pow_succ, Nat.mul_two]

theorem at_next (δ : Q → Bool → Q) (h : Q → B) (n : ℕ) (x y : Q) :
    At (binary δ) h (n + 1) x y ↔
    At (binary δ) h n (δ x false) (δ y false) ∧
    At (binary δ) h n (δ x true) (δ y true) := by
  change (image (binary δ) (n + 1) [x]).map h = (image (binary δ) (n + 1) [y]).map h ↔ _
  rw [image_binary, image_binary, List.map_append, List.map_append]
  constructor
  · intro eq
    have pair := List.append_inj eq (by simp only [List.length_map, image_length])
    exact pair
  · rintro ⟨a, b⟩
    exact congrArg₂ List.append a b

theorem at_iff_rel (δ : Q → Bool → Q) (h : Q → B) (n : ℕ) (x y : Q) :
    At (binary δ) h n x y ↔ Rel δ h n x y := by
  induction n generalizing x y with
  | zero =>
    change [h x] = [h y] ↔ _
    simp [Rel]
  | succ n ih =>
    rw [at_next, ih, ih]
    constructor
    · rintro ⟨a, b⟩ ( _ | ⟨d, w⟩ ) len
      · simp at len
      · have l : w.length = n := Nat.succ.inj len
        cases d
        · exact a w l
        · exact b w l
    · intro p
      exact ⟨fun w l => p (false :: w) (by simp [l]), fun w l => p (true :: w) (by simp [l])⟩

theorem count_ge [Finite Q] (φ : Q → List Q) (h : Q → B) (d : ℕ)
    (separate : ∀ n m, n ≤ m → At φ h n = At φ h m → d ∣ m - n) :
    d ≤ R φ h := by
  let pick : Fin d → Set.range (At φ h) := fun i => ⟨At φ h i, ⟨i, rfl⟩⟩
  have inj : Function.Injective pick := by
    intro i j he
    have eq : At φ h i = At φ h j := congrArg Subtype.val he
    apply Fin.ext
    rcases le_total (i : ℕ) j with hij | hji
    · have zero := Nat.eq_zero_of_dvd_of_lt (separate i j hij eq)
        (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)
      omega
    · have zero := Nat.eq_zero_of_dvd_of_lt (separate j i hji eq.symm)
        (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
      omega
  have card := Nat.card_le_card_of_injective pick inj
  rw [Nat.card_fin] at card
  exact card

end NP13
