/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Global Local -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- The induced relation has no isolated vertex and no vertex with two distinct out-neighbours.
-/
def globalGood (G : V → V → Prop) (e : Finset V) : Prop :=
  (∀ u ∈ e, ∃ v ∈ e, G u v ∨ G v u) ∧
  (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, G u v → G u w → v = w)

open scoped Classical in
/-- The three vertices are distinct and their set satisfies the Fon-Der-Flaass rule. -/
def globalGoodOrd (G : V → V → Prop) (u v w : V) : Prop :=
  u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ globalGood G {u, v, w}

open scoped Classical in
theorem globalLocal_eq (G : V → V → Prop) (ho : oriented G) (u v w : V) :
    bit (globalGoodOrd G u v w) =
      bit (adj G u v) * bit (adj G u w) +
      bit (adj G v u) * bit (adj G v w) +
      bit (adj G w u) * bit (adj G w v) -
      2 * (bit (adj G u v) * bit (adj G u w) * bit (adj G v w)) -
      (bit (G u v) * bit (G u w) +
       bit (G v u) * bit (G v w) +
       bit (G w u) * bit (G w v)) -
      (bit (u = v) * bit (G u w) +
       bit (u = w) * bit (G u v) +
       bit (v = w) * bit (G v u)) := by
  by_cases huv : u = v
  · subst v
    by_cases huw : u = w
    · subst w
      simp [globalGoodOrd, adj, bit, ho.1]
    · by_cases hu : G u w
      · simp [globalGoodOrd, adj, bit, ho.1, huw, hu, ho.2 _ _ hu]
      · by_cases hw : G w u <;>
          simp [globalGoodOrd, adj, bit, ho.1, huw, hu, hw]
  · by_cases huw : u = w
    · subst w
      by_cases hu : G u v
      · simp [globalGoodOrd, adj, bit, ho.1, huv, hu, ho.2 _ _ hu, Ne.symm huv]
      · by_cases hv : G v u <;>
          simp [globalGoodOrd, adj, bit, ho.1, huv, hu, hv, Ne.symm huv]
    · by_cases hvw : v = w
      · subst w
        by_cases hu : G u v
        · simp [globalGoodOrd, adj, bit, ho.1, huv, hu, ho.2 _ _ hu]
        · by_cases hv : G v u <;>
            simp [globalGoodOrd, adj, bit, ho.1, huv, hu, hv]
      · by_cases e1 : G u v <;> by_cases e2 : G v u <;>
          by_cases e3 : G u w <;> by_cases e4 : G w u <;>
          by_cases e5 : G v w <;> by_cases e6 : G w v
        all_goals first
          | exact False.elim (ho.2 _ _ e1 e2)
          | exact False.elim (ho.2 _ _ e3 e4)
          | exact False.elim (ho.2 _ _ e5 e6)
          | norm_num [globalGoodOrd, globalGood, adj, bit, ho.1, huv, huw, hvw,
              Ne.symm huv, Ne.symm huw, Ne.symm hvw,
              e1, e2, e3, e4, e5, e6, Finset.mem_insert, Finset.mem_singleton]

end Fdf
