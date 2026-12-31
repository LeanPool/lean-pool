/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings
meta import LeanPoolLinters.Challenge

/-! # Encoding satisfying assignments by induced sun vertex sets in weakly chordal graphs -/

open SunFormula SunCanonical SunHost

challenge_pair

public theorem inducedSunCoding :
    ∀ (q r : Nat) (F : Formula q r),
    ∃ A : Fin (11*q + 76*r + 6) → Fin (11*q + 76*r + 6) → Bool,
      let R := fun i j => A i j = true
      (∃ B, SunWeak.CliqueMatching R B) ∧ SunWeak.WeaklyChordal R ∧
      (∃ (p : Fin q → Fin (11*q + 76*r + 6))
         (f : Assignment q → Fin (11*q + 76*r + 6) → Prop)
         (g : (Fin (11*q + 76*r + 6) → Prop) → Assignment q),
        (∀ i j, p i = p j → i = j) ∧
        (∀ a i, f a (p i) ↔ a i = true) ∧
        (∀ S i, g S i = true ↔ S (p i)) ∧
        InverseOn (Satisfies F) (SunImage R) f g) ∧
      (∀ n, HasCount (Satisfies F) n ↔ HasCount (SunImage R) n) ∧
      (∃ n, n ≤ 2 ^ q ∧ HasCount (Satisfies F) n ∧ HasCount (SunImage R) n) :=
  SunCoding.inducedSunCoding

public theorem uniformSunCoding :
    ∀ (q r : Nat) (F : Formula q r),
    ∃ A : Fin (11*q + 228*r + 6) → Fin (11*q + 228*r + 6) → Bool,
      let R := fun i j => A i j = true
      (∃ B, SunWeak.CliqueMatching R B) ∧ SunWeak.WeaklyChordal R ∧
      (∀ k S, Induces R k S → k = 3*q + 43*r + 3) ∧
      (∃ (p : Fin q → Fin (11*q + 228*r + 6))
         (f : Assignment q → Fin (11*q + 228*r + 6) → Prop)
         (g : (Fin (11*q + 228*r + 6) → Prop) → Assignment q),
        (∀ i j, p i = p j → i = j) ∧
        (∀ a i, f a (p i) ↔ a i = true) ∧
        (∀ S i, g S i = true ↔ S (p i)) ∧
        InverseOn (Satisfies F) (SunImage R) f g) ∧
      (∀ n, HasCount (Satisfies F) n ↔ HasCount (SunImage R) n) ∧
      (∃ n, n ≤ 2 ^ q ∧ HasCount (Satisfies F) n ∧ HasCount (SunImage R) n) :=
  SunCoding.uniformSunCoding
