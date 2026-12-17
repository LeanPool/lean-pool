/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OhbaNRW
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Finset OhbaNRW

public theorem problem_ohba.{u, v} :
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ},
      G.Colorable k → Fintype.card V ≤ 2 * k + 1 → ∀ C : Type v, ChoosableWith G C k :=
  OhbaNRW.ohba

public theorem problem_ohba_chromatic_choosable.{u, v} :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ 2 * G.chromaticNumber.toNat + 1 →
        (∀ C : Type v, ChoosableWith G C G.chromaticNumber.toNat) ∧
          ∀ k, ChoosableWith G (Fin k) k → G.chromaticNumber.toNat ≤ k :=
  OhbaNRW.ohba_chromatic_choosable

public theorem problem_ohba_core.{u, v} :
    ∀ {V : Type u} {C : Type v} [Nonempty C]
      (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ),
      numParts p S ≤ k → S.card ≤ 2 * k + 1 → (∀ w ∈ S, k ≤ (L w).card) →
        Colourable p S L :=
  OhbaNRW.ohba_core

public theorem problem_K33_not_two_choosable :
    ¬ ChoosableWith (completeBipartiteGraph (Fin 3) (Fin 3)) ℕ 2 :=
  OhbaNRW.K33_not_two_choosable

public theorem problem_cocktailParty_choosable.{u} :
    ∀ (k : ℕ) (C : Type u), ChoosableWith (cocktailParty k) C k :=
  OhbaNRW.cocktailParty_choosable

public theorem problem_K222_three_choosable :
    ChoosableWith (cocktailParty 3) ℕ 3 :=
  OhbaNRW.K222_three_choosable
