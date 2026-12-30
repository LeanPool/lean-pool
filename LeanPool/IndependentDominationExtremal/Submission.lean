/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal
meta import LeanPoolLinters.Challenge

/-! # A sharp bound for independent domination after deleting maximum-degree vertices -/

challenge_pair

open MaxInd

public theorem upperBound :
    ∀ {V : Type} (L : List V) (A : V → V → Prop),
      (L.Nodup) →
      (∀ x, x ∈ L) →
      (∀ x y, A x y → A y x) →
      (∀ x, ¬ A x x) →
      (independent A (maxSet L A)) →
      (alphaTwo A (fun x => ¬ maxSet L A x)) →
      ∃ S, maximalIndependent A S ∧ 128 * sz L S ≤ 256 + 3 * L.length :=
  MaxInd.upperBound

public theorem attainment :
    ∀ (t : Nat),
      (1 ≤ t) →
      ∃ (V : Type) (L : List V) (A : V → V → Prop),
        L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 384*t ∧
        (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
        independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
        hasIndependentDomination L A (9*t+2) :=
  MaxInd.attainment

public theorem exactOrders :
    ∀ (n : Nat),
      (0 < n) →
      ((∃ (V : Type) (L : List V) (A : V → V → Prop) (k : Nat),
        L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = n ∧
        (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
        independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
        hasIndependentDomination L A k ∧ 128*k = 256 + 3*n) ↔ 384 ∣ n) :=
  MaxInd.exactOrders

public theorem belowFortyFive :
    ∀ {V : Type} (L : List V) (A : V → V → Prop),
      (L.Nodup) →
      (∀ x, x ∈ L) →
      (∀ x y, A x y → A y x) →
      (∀ x, ¬ A x x) →
      (independent A (maxSet L A)) →
      (alphaTwo A (fun x => ¬ maxSet L A x)) →
      (L.length ≤ 44) →
      ∃ S, maximalIndependent A S ∧ sz L S ≤ 2 :=
  MaxInd.belowFortyFive

public theorem firstExample :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 45 ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A 3 :=
  MaxInd.firstExample

public theorem atFortyFive :
    ∀ {V : Type} (L : List V) (A : V → V → Prop),
      (L.Nodup) →
      (∀ x, x ∈ L) →
      (∀ x y, A x y → A y x) →
      (∀ x, ¬ A x x) →
      (independent A (maxSet L A)) →
      (alphaTwo A (fun x => ¬ maxSet L A x)) →
      (∀ S, maximalIndependent A S → 3 ≤ sz L S) →
      (L.length = 45) →
      sz L (maxSet L A) = 9 ∧ (∀ u, maxSet L A u → sz L (A u) = 24) :=
  MaxInd.atFortyFive
