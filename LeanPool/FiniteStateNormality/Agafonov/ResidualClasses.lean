/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.KamaeWeissTarget
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Quot
public import Mathlib.Logic.Equiv.List

/-!
# Residual Classes
-/

@[expose] public section

namespace Agafonov
variable {α : Type u}

/-- Right residual equivalence, as a quotient relation on all finite prefixes. -/
def rightResidualSetoid (S : List α → Prop) : Setoid (List α) where
  r := RightEquivalent S
  iseqv := ⟨RightEquivalent.refl S, RightEquivalent.symm, RightEquivalent.trans⟩

/-- The entire residual-state space; no finiteness assumption is imposed. -/
abbrev ResidualState (S : List α → Prop) := Quotient (rightResidualSetoid S)

instance instCountableResidualState [Countable α] (S : List α →
  Prop) : Countable (ResidualState S) := inferInstance

/-- Residual equivalence class of a prefix for the selection language. -/
def residualClass (S : List α → Prop) (u : List α) : ResidualState S :=
  Quotient.mk (rightResidualSetoid S) u

@[simp] theorem residualClass_eq_iff (S : List α → Prop) (u v : List α) :
    residualClass S u = residualClass S v ↔ RightEquivalent S u v :=
  Quotient.eq

/-- Acceptance is well-defined on residual classes. -/
def residualAccepts (S : List α → Prop) : ResidualState S → Prop :=
  Quotient.lift S (fun _ _ h => propext h.mem_iff)

@[simp] theorem residualAccepts_class (S : List α → Prop) (u : List α) :
    residualAccepts S (residualClass S u) ↔ S u := Iff.rfl

/-- The paper's `S / ~S`, as a subset of the generally infinite quotient. -/
def selectedResidualClasses (S : List α → Prop) : Set (ResidualState S) :=
  {q | residualAccepts S q}

/-- The finite-list target is exactly finiteness of the selected quotient classes. -/
theorem finiteSelectedResiduals_iff_finite_classes (S : List α → Prop) :
    FiniteSelectedResiduals S ↔ (selectedResidualClasses S).Finite := by
  classical
  constructor
  · rintro ⟨L, hL, hcover⟩
    apply ((List.finite_toSet L).image (residualClass S)).subset
    intro q hq
    induction q using Quotient.inductionOn with
    | h u =>
      obtain ⟨r, hr, he⟩ := hcover u hq
      exact ⟨r, hr, (residualClass_eq_iff S u r).mpr he |>.symm⟩
  · intro hf
    let L := hf.toFinset.toList
    refine ⟨L.map Quotient.out, ?_, ?_⟩
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      have hqa : residualAccepts S q := hf.mem_toFinset.mp (Finset.mem_toList.mp hq)
      have he : residualClass S q.out = q := Quotient.out_eq q
      change residualAccepts S (residualClass S q.out)
      rw [he]
      exact hqa
    · intro u hu
      have hq : residualClass S u ∈ L :=
        Finset.mem_toList.mpr (hf.mem_toFinset.mpr hu)
      refine ⟨(residualClass S u).out, List.mem_map.mpr ⟨_, hq, rfl⟩, ?_⟩
      apply (residualClass_eq_iff S _ _).mp
      exact (Quotient.out_eq (residualClass S u)).symm

/-- The right-congruence law descends one-symbol transitions to residual states. -/
def residualStep (S : List α → Prop) (q : ResidualState S) (a : α) : ResidualState S :=
  Quotient.lift (s := rightResidualSetoid S) (fun u => residualClass S (u ++ [a]))
    (fun _ _ h => (residualClass_eq_iff S _ _).mpr (h.append_right [a])) q

@[simp] theorem residualStep_class (S : List α → Prop) (u : List α) (a : α) :
    residualStep S (residualClass S u) a = residualClass S (u ++ [a]) := rfl

/-- The exact quotient machine from Kamae and Weiss, retaining an unrestricted state space. -/
noncomputable def residualSelector (S : List α → Prop) : Selector α (ResidualState S) := by
  classical
  exact { step := residualStep S
          keep := fun q => decide (residualAccepts S q)
          start := residualClass S [] }

@[simp] theorem residualSelector_keep_class (S : List α → Prop) (u : List α) :
    (residualSelector S).keep (residualClass S u) = (languageSelector S).keep u := rfl

theorem residualSelector_run (S : List α → Prop) (u v : List α) :
    (residualSelector S).run (residualClass S u) v = residualClass S (u ++ v) := by
  induction v generalizing u with
  | nil => simp [Selector.run]
  | cons a v ih =>
    change (residualSelector S).run (residualClass S (u ++ [a])) v = _
    simpa only [List.append_assoc, List.singleton_append] using ih (u ++ [a])

/-- Quotienting prefixes preserves every finite selected word, not merely its length. -/
theorem residualSelector_select (S : List α → Prop) (u v : List α) :
    (residualSelector S).select (residualClass S u) v = (languageSelector S).select u v := by
  induction v generalizing u with
  | nil => rfl
  | cons a v ih =>
    change (if (languageSelector S).keep u then
      a :: (residualSelector S).select (residualClass S (u ++ [a])) v else
      (residualSelector S).select (residualClass S (u ++ [a])) v) =
      (if (languageSelector S).keep u then
        a :: (languageSelector S).select (u ++ [a]) v else
        (languageSelector S).select (u ++ [a]) v)
    rw [ih]

theorem residualSelector_produces_iff (S : List α → Prop) (x y : ℕ → α) :
    (residualSelector S).Produces x y ↔ (languageSelector S).Produces x y := by
  change (∀ n, (residualSelector S).select (residualClass S []) (prefixList x n) =
    prefixList y ((residualSelector S).select (residualClass S []) (prefixList x n)).length) ↔ _
  simp only [residualSelector_select]
  rfl

theorem residualSelector_infiniteOutput_iff (S : List α → Prop) (x : ℕ → α) :
    (residualSelector S).InfiniteOutput x ↔ (languageSelector S).InfiniteOutput x := by
  change (∀ k, ∃ n, k ≤ ((residualSelector S).select (residualClass S [])
    (prefixList x n)).length) ↔ _
  simp only [residualSelector_select]
  rfl

/-- Exactly the accepting states are finite; no finiteness of the remaining states is used. -/
theorem finiteSelectedResiduals_iff_finite_keep_states (S : List α → Prop) :
    FiniteSelectedResiduals S ↔ {q | (residualSelector S).keep q = true}.Finite := by
  simpa only [residualSelector, decide_eq_true_eq, selectedResidualClasses] using
    finiteSelectedResiduals_iff_finite_classes S

theorem residualSelector_properOutput_iff (S : List α → Prop) (x : ℕ → α) :
    ProperOutput (residualSelector S) x ↔ ProperOutput (languageSelector S) x := by
  change (∃ c : ℕ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ≤ c * ((residualSelector S).select (residualClass S []) (prefixList x n)).length) ↔ _
  simp only [residualSelector_select]
  rfl

end Agafonov
