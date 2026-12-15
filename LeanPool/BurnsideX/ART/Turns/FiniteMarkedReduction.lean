/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

/-! # Removing irrelevant labels while retaining an existential marked state -/

@[expose] public section

namespace ART

/-- Repeatedly erase labels outside a fixed relevant set. Each step may
change the marked state, but preserves the stated invariant. No equality of
absolute occurrence positions in different ambient words is assumed. -/
theorem finite_subset_erase_to_filter {ι σ : Type*} [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] (S : Finset ι) (P : Finset ι → σ → Prop)
    (hstep : ∀ U ⊆ S, ∀ x, P U x → ∀ i ∈ U, ¬p i → ∃ y, P (U.erase i) y)
    (T : Finset ι) (hT : T ⊆ S) (x : σ) (hx : P T x) :
    ∃ y, P (T.filter p) y := by
  classical
  have reduce : ∀ U ⊆ S, ∀ y, P U y → ∃ z, P (U.filter p) z := by
    intro U
    refine Finset.strongInductionOn U ?_
    intro U ih hU y hy
    by_cases hall : ∀ i ∈ U, p i
    · rw [Finset.filter_eq_self.mpr hall]
      exact ⟨y, hy⟩
    · push Not at hall
      obtain ⟨i, hi, hnot⟩ := hall
      obtain ⟨next, hnext⟩ := hstep U hU y hy i hi hnot
      have hsubset : U.erase i ⊆ S := (Finset.erase_subset i U).trans hU
      obtain ⟨last, hlast⟩ := ih (U.erase i) (Finset.erase_ssubset hi) hsubset next hnext
      have hiNot : i ∉ U.filter p := fun hmem => hnot (Finset.mem_filter.mp hmem).2
      refine ⟨last, ?_⟩
      simpa only [Finset.filter_erase, Finset.erase_eq_of_notMem hiNot] using hlast
  exact reduce T hT x hx

end ART
