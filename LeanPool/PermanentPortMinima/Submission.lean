/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima
meta import LeanPoolLinters.Challenge

/-! # Sharp support bounds for integer two-port permanent junctions -/

challenge_pair

open PortPermanent PortFour

public theorem minimumSupport :
    ∀ {n : Nat} (a b : Fin n) (c : Int),
      ((∃ A : Matrix n n, Port A a b c) ↔
        4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) ∧
      (∀ A : Matrix n n, Port A a b c → n + 6 ≤ nonzeroCount A) ∧
      ((4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) →
        ∃ A : Matrix n n, Port A a b c ∧ nonzeroCount A = n + 6 ∧
          ∀ B : Matrix n n, Port B a b c → nonzeroCount A ≤ nonzeroCount B) :=
  PortGlobal.classification

public theorem jointMinima :
    ∀ (a b : Index) (c : Int),
      ((∃ M : Square, Port M a b c) ↔ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) ∧
      (∀ M : Square, Port M a b c →
         10 ≤ nonzeroCount M ∧ minimumLarge c ≤ largeCount M) ∧
      ((a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) →
        ∃ M : Square, Port M a b c ∧ nonzeroCount M = 10 ∧
          largeCount M = minimumLarge c ∧
          ∀ B : Square, Port B a b c →
            nonzeroCount M ≤ nonzeroCount B ∧ largeCount M ≤ largeCount B) :=
  PortFour.classification
