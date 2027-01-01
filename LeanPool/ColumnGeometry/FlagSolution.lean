/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.FlagMass

/-!
# Simultaneously optimal flags for one fixed pair of codes

We combine the support lower bounds and two nested chains. The minimization is
over subcodes of the specified row code and its extension at the indicated ranks.
-/

@[expose] public section

namespace Flag48
open LeanPool.ColumnGeometry LeanPool.ColumnGeometry.Sharp Finset Module

noncomputable section

open scoped Classical in
/-- Each member has the prescribed rank and support, minimal over all
    subcodes of that rank. The subcodes form one nested chain. -/
def Optimal (V : Code) (n : ℕ) (b : Bool) (F : ℕ → Code) : Prop :=
  Monotone F ∧ ∀ r ≤ n, F r ≤ V ∧ finrank (ZMod 2) (F r) = r ∧
    support (F r) = required b r ∧
    ∀ U : Code, U ≤ V → finrank (ZMod 2) U = r → required b r ≤ support U

open scoped Classical in
/-- The fixed row code and its extension by the all-one vector realize
    both complete support hierarchies with a common flag through dimension six. -/
theorem two_flags :
    finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C ∧
    finrank (ZMod 2) D = 9 ∧
    ∃ F G : ℕ → Code, Optimal C 8 false F ∧ Optimal D 9 true G ∧
      ∀ r ≤ 6, F r = G r := by
  have dd : finrank (ZMod 2) D = 9 := by
    have u := Submodule.finrank_mono (subset true 9)
    rw [dimension true 9 (by decide)] at u
    exact le_antisymm dimD u
  refine ⟨spec.1, spec.2.1, spec.2.2, dd, chain false, chain true,
    ⟨grow false, ?_⟩, ⟨grow true, ?_⟩, common⟩
  · intro r hr
    refine ⟨subset false r, dimension false r hr, attains false r hr, ?_⟩
    intro U sub dim
    by_cases q : r ≤ 5
    · exact low (sub.trans leCD) dim q false
    by_cases p : r = 6
    · rw [p] at dim ⊢
      exact highD (sub.trans leCD) 6 (by decide) (by decide) dim
    exact highC sub r (by omega) hr dim
  · intro r hr
    refine ⟨subset true r, dimension true r hr, attains true r hr, ?_⟩
    intro U sub dim
    by_cases q : r ≤ 5
    · exact low sub dim q true
    exact highD sub r (by omega) hr dim

end

end Flag48
