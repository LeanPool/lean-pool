/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.Data.List.Destutter
import Mathlib.Tactic

/-!
# Removing repeated tilt values from lists

Removing consecutive equal values preserves the first and last tilt values of a finite list.
These identities keep the endpoints fixed when constructing the strict subdivisions in
Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

namespace LPP.NoThreeGeodesics

/-- Collapsing equal runs retains the initial value, `eq:chain-eta`. -/
theorem destutter_head? {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (a : α) (l : List α) : (l.destutter' R a).head? = some a := by
  induction l generalizing a with
  | nil => simp [List.destutter']
  | cons b l ih =>
      by_cases h : R a b <;> simp [List.destutter', h, ih]

/-- Collapsing weak scalar steps preserves the final scalar value, `eq:chain-eta`. -/
theorem destutter_last_value
    {α : Type*} (s : α → ℝ) (R : ℝ → ℝ → Prop) [DecidableRel R] :
    ∀ (a : α) (l : List α),
      List.IsChain (fun x y => R (s x) (s y) ∨ s x = s y) (a :: l) →
      ((l.destutter' (fun x y => R (s x) (s y)) a).getLast?).map s =
        ((a :: l).getLast?).map s := by
  intro a l
  induction l generalizing a with
  | nil => simp [List.destutter'_nil]
  | cons b l ih =>
      cases l with
      | nil =>
          intro hchain
          have hab : R (s a) (s b) ∨ s a = s b := by
            simpa using (List.isChain_pair.mp hchain)
          by_cases hR : R (s a) (s b)
          · simp [List.destutter', hR]
          · rcases hab with hR' | heq
            · exact (hR hR').elim
            · have hout : List.destutter' (fun x y => R (s x) (s y)) a [b] = [a] := by
                simp [List.destutter', hR]
              rw [hout]
              simp [heq]
      | cons c l =>
          intro hchain
          rcases List.isChain_cons_cons.mp hchain with ⟨hab, htail⟩
          rcases List.isChain_cons_cons.mp htail with ⟨hbc, hrest⟩
          by_cases hR : R (s a) (s b)
          · have ih' := ih b htail
            have hne : (c :: l).destutter' (fun x y => R (s x) (s y)) b ≠ [] := by
              exact List.destutter'_ne_nil (c :: l) (fun x y => R (s x) (s y))
            have hout : List.destutter' (fun x y => R (s x) (s y)) a (b :: c :: l) =
                a :: (c :: l).destutter' (fun x y => R (s x) (s y)) b := by
              simp [List.destutter'_cons, hR]
            have hlastAppend :
                (a :: (c :: l).destutter' (fun x y => R (s x) (s y)) b).getLast? =
                  ((c :: l).destutter' (fun x y => R (s x) (s y)) b).getLast? := by
              rw [show a :: (c :: l).destutter' (fun x y => R (s x) (s y)) b =
                  [a] ++ (c :: l).destutter' (fun x y => R (s x) (s y)) b by rfl]
              exact List.getLast?_append_of_ne_nil [a] hne
            rw [hout, hlastAppend, List.getLast?_cons_cons]
            exact ih'
          · have heq : s a = s b := by
              rcases hab with hR' | heq
              · exact (hR hR').elim
              · exact heq
            have hnew : List.IsChain (fun x y => R (s x) (s y) ∨ s x = s y)
                (a :: c :: l) := by
              apply List.isChain_cons_cons.mpr
              refine ⟨?_, hrest⟩
              rcases hbc with hR' | hEq
              · exact Or.inl (by simpa [heq] using hR')
              · exact Or.inr (heq.trans hEq)
            have ih' := ih a hnew
            simpa [List.destutter', hR, List.getLast?_cons_cons] using ih'

end LPP.NoThreeGeodesics
