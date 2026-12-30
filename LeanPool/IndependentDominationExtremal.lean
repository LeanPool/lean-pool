/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Minimum
public import LeanPool.IndependentDominationExtremal.FortyFive

/-!
# A sharp bound for independent domination after deleting maximum-degree vertices

Source: url:https://github.com/Ranbaixin/independent-domination-extremal/tree/dfbc8ee169ab9a63dde2703e1d07599f165ab631
Authors: Ran Baixin
Status: verified
Main declarations: `MaxInd.upperBound`, `MaxInd.attainment`, `MaxInd.exactOrders`,
  `MaxInd.belowFortyFive`, `MaxInd.firstExample`, `MaxInd.atFortyFive`
Tags: independent-domination, maximum-degree, extremal-graph-theory
MSC: 05C69, 05C35
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ran Baixin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
@[expose] public section
namespace MaxInd
variable {V : Type}

/-- There is an independent dominating set of size at most 2 + 3n/128. -/
theorem upperBound (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x)) :
    ∃ S, maximalIndependent A S ∧ 128 * sz L S ≤ 256 + 3 * L.length :=
  independentDomination L A hn hc hs hlo hi ha

/-- Every positive t gives a connected graph on 384t vertices with minimum 9t + 2. -/
theorem attainment (t : Nat) (ht : 1 ≤ t) :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 384*t ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A (9*t+2) :=
  sharpFamily t ht

/-- Equality is attainable in connected graphs precisely at the positive multiples of 384. -/
theorem exactOrders (n : Nat) (hn : 0 < n) :
    (∃ (V : Type) (L : List V) (A : V → V → Prop) (k : Nat),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = n ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A k ∧ 128*k = 256 + 3*n) ↔ 384 ∣ n :=
  equalityOrders n hn

/-- Up to order 44, some independent dominating set has at most two vertices. -/
theorem belowFortyFive (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (h44 : L.length ≤ 44) :
    ∃ S, maximalIndependent A S ∧ sz L S ≤ 2 :=
  smallMaximal L A hn hc hs hlo hi ha h44

/-- At order 45 the known grid gives a connected example with minimum three. -/
theorem firstExample :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 45 ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A 3 :=
  fortyFiveWitness


/-- A 45-vertex graph in the class with minimum at least three has
nine maximum-degree vertices and their common degree is 24. -/
theorem atFortyFive (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S)
    (h45 : L.length = 45) :
    sz L (maxSet L A) = 9 ∧ (∀ u, maxSet L A u → sz L (A u) = 24) := by
  obtain ⟨hm, _, _, hu⟩ := parameters45 L A hn hc hs hlo hi ha hq h45
  exact ⟨hm, fun u h => (hu u h).2⟩

end MaxInd
