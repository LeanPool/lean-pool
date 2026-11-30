/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Uniqueness of a first exit for a Lipschitz ODE

Source: manuscript §2.4, draft Lemma 2.3 (published as Lemma 7.1), lines 265–274; corrected
forward passage in
`coord/PROOF_ROUTE.md`, Section 2 item 4. DAG: G09F_FirstExitUniqueness.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Hilbert16

/-- Solutions of one Lipschitz ODE starting at the same point have the same first
exit time through a scalar level and agree up to that time.

Source: corrected forward Dulac passage, PROOF_ROUTE Section 2 item 4. Apply Mathlib's
ODE uniqueness on `[0,min T S]`. If one exit occurred earlier, the common point would
both attain the exit level (on the shorter path) and lie strictly below it (on the
longer path). Thus the times agree and interval uniqueness supplies path equality.
The exit test need not be continuous or monotone: its strict first-exit property is
an explicit hypothesis. No equality of extensions beyond the exit is asserted. -/
theorem first_exit_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {B : Set E} {K : ℝ≥0} (hF : LipschitzOnWith K F B)
    {path other : ℝ → E} {T S : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hpath : ∀ t ∈ Icc 0 T, HasDerivAt path (F (path t)) t)
    (hother : ∀ t ∈ Icc 0 S, HasDerivAt other (F (other t)) t)
    (hpath_mem : MapsTo path (Icc 0 T) B) (hother_mem : MapsTo other (Icc 0 S) B)
    (hstart : path 0 = other 0) (level : E → ℝ) (b : ℝ)
    (hpath_end : level (path T) = b) (hother_end : level (other S) = b)
    (hpath_before : ∀ t ∈ Ico 0 T, level (path t) < b)
    (hother_before : ∀ t ∈ Ico 0 S, level (other t) < b) :
    S = T ∧ EqOn other path (Icc 0 T) := by
  have hleft : Icc (0 : ℝ) (min T S) ⊆ Icc 0 T :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hright : Icc (0 : ℝ) (min T S) ⊆ Icc 0 S :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have heq : EqOn path other (Icc 0 (min T S)) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ B)
      (fun _ _ ↦ hF)
      (fun t ht ↦ (hpath t (hleft ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hpath t (hleft (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht ↦ hpath_mem (hleft (Ico_subset_Icc_self ht)))
      (fun t ht ↦ (hother t (hright ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hother t (hright (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht ↦ hother_mem (hright (Ico_subset_Icc_self ht))) hstart
  have htimes : S = T := by
    rcases lt_trichotomy S T with hlt | he | hgt
    · have he := heq ⟨hS, by simp [min_eq_right hlt.le]⟩
      have hbad := hpath_before S ⟨hS, hlt⟩
      rw [he, hother_end] at hbad
      exact (lt_irrefl _ hbad).elim
    · exact he
    · have he := heq ⟨hT, by simp [min_eq_left hgt.le]⟩
      have hbad := hother_before T ⟨hT, hgt⟩
      rw [← he, hpath_end] at hbad
      exact (lt_irrefl _ hbad).elim
  refine ⟨htimes, ?_⟩
  intro t ht
  exact (heq (by simpa [htimes] using ht)).symm

end Hilbert16
