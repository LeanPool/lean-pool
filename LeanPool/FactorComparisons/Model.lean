/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

/-!
# The factor equality problem

A column gives the next digits of two starting positions and their common length. Folding
columns from the left reads the most significant digit first. The empty word and any all-zero
prefix leave the initial query unchanged.
-/

@[expose] public section

namespace FactorBound

variable {k m : ℕ} {A : Type}

/-- One digit for each starting position and one for the common length. -/
abbrev Col (k : ℕ) := (Bool → Fin k) × Fin k

/-- Two addresses and the length of the factors to compare. -/
structure Query where
  /-- The address on each of the two position tracks. -/
  pos : Bool → ℕ
  /-- The common length on the third track. -/
  len : ℕ

/-- The query represented by the empty input. -/
def initial : Query := ⟨fun _ => 0, 0⟩

/-- Append one synchronized column at the least significant end. -/
def extend (q : Query) (d : Col k) : Query :=
  ⟨fun b => q.pos b * k + (d.1 b).val, q.len * k + d.2.val⟩

/-- Agreement at every offset strictly below the common length. -/
def equalAt (h : ℕ → A) (q : Query) : Prop :=
  ∀ i < q.len, h (q.pos false + i) = h (q.pos true + i)

/-- Update a single input value in base k. -/
def appendDigit (n : ℕ) (b : Fin k) := n * k + b.val

/-- The output agrees with the sequence on every word, including padded ones. -/
def Generates (h : ℕ → A) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → A) : Prop :=
  ∀ w, τ (List.foldl δ q w) = h (List.foldl appendDigit 0 w)

/-- The comparing automaton may omit transitions. -/
def accepts {n : ℕ} (s : Fin n) (f : Fin n → Col k → Option (Fin n))
    (out : Fin n → Bool) (w : List (Col k)) : Prop :=
  (w.foldl (fun u c => u.bind (fun a => f a c)) (some s)).any out = true

end FactorBound
