/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Data.Nat.Find

/-! The first successful test and its measurable level sets (pl:4998, pl:5101). -/

@[expose] public section

namespace FPPCurvature

open Set

variable {Ω : Type*}

/-- The index of the first success: the least `j < J` with `x ∈ G j`, or `J` if there is none
(pl:5101, `j_*`; indices from `0`). -/
noncomputable def firstSuccess (J : ℕ) (G : ℕ → Set Ω) (x : Ω) : ℕ := by
  classical
  exact if h : ∃ j, j < J ∧ x ∈ G j then Nat.find h else J

/-- The first-success exchange (pl:4998): apply `σ j` at the first success `j`, the identity if
there is none. -/
noncomputable def firstSuccessMap (J : ℕ) (G : ℕ → Set Ω) (σ : ℕ → Ω → Ω) (x : Ω) : Ω :=
  if firstSuccess J G x < J then σ (firstSuccess J G x) x else x

theorem firstSuccess_lt_iff (J : ℕ) (G : ℕ → Set Ω) (x : Ω) :
    firstSuccess J G x < J ↔ ∃ j, j < J ∧ x ∈ G j := by
  classical
  unfold firstSuccess
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => (Nat.find_spec h).1⟩
  · rename_i h
    exact ⟨fun hj => (Nat.lt_irrefl J hj).elim, fun hex => (h hex).elim⟩

theorem firstSuccess_le (J : ℕ) (G : ℕ → Set Ω) (x : Ω) : firstSuccess J G x ≤ J := by
  classical
  by_cases h : ∃ j, j < J ∧ x ∈ G j
  · exact ((firstSuccess_lt_iff J G x).2 h).le
  · simp only [firstSuccess, dite_eq_right h, le_rfl]

theorem firstSuccess_eq_iff {J : ℕ} {G : ℕ → Set Ω} {x : Ω} {j : ℕ} (hj : j < J) :
    firstSuccess J G x = j ↔ x ∈ G j ∧ ∀ i < j, x ∉ G i := by
  classical
  unfold firstSuccess
  split
  · rename_i h
    constructor
    · rintro rfl
      exact ⟨(Nat.find_spec h).2, fun i hi hxi => Nat.find_min h hi ⟨hi.trans hj, hxi⟩⟩
    · rintro ⟨hx, hprior⟩
      apply le_antisymm (Nat.find_min' h ⟨hj, hx⟩)
      exact le_of_not_gt fun hlt => hprior _ hlt (Nat.find_spec h).2
  · rename_i h
    exact ⟨fun heq => (hj.ne heq.symm).elim, fun hx => (h ⟨j, hj, hx.1⟩).elim⟩

private theorem firstSuccess_eq_cutoff_iff {J : ℕ} {G : ℕ → Set Ω} {x : Ω} :
    firstSuccess J G x = J ↔ ∀ i < J, x ∉ G i := by
  constructor
  · intro h i hi hxi
    have hlt := (firstSuccess_lt_iff J G x).2 ⟨i, hi, hxi⟩
    exact hlt.ne h
  · intro h
    apply le_antisymm (firstSuccess_le J G x)
    exact le_of_not_gt fun hlt => by
      obtain ⟨i, hi, hxi⟩ := (firstSuccess_lt_iff J G x).1 hlt
      exact h i hi hxi

variable [MeasurableSpace Ω]

theorem measurableSet_firstSuccess_eq {J : ℕ} {G : ℕ → Set Ω} (hG : ∀ j < J, MeasurableSet (G j))
    (j : ℕ) : MeasurableSet {x | firstSuccess J G x = j} := by
  have measurable_noEarlier (k : ℕ) (hk : k ≤ J) :
      MeasurableSet {x | ∀ i < k, x ∉ G i} := by
    have hset : {x | ∀ i < k, x ∉ G i} = ⋂ i : Fin k, (G (i : ℕ))ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
      exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩
    rw [hset]
    exact MeasurableSet.iInter fun i => (hG i (i.isLt.trans_le hk)).compl
  rcases lt_trichotomy j J with hj | hcutoff | hj
  · have hset : {x | firstSuccess J G x = j} = G j ∩ {x | ∀ i < j, x ∉ G i} :=
      Set.ext fun _ => firstSuccess_eq_iff hj
    rw [hset]
    exact (hG j hj).inter (measurable_noEarlier j hj.le)
  · subst j
    have hset : {x | firstSuccess J G x = J} = {x | ∀ i < J, x ∉ G i} :=
      Set.ext fun _ => firstSuccess_eq_cutoff_iff
    rw [hset]
    exact measurable_noEarlier J le_rfl
  · have hset : {x | firstSuccess J G x = j} = (∅ : Set Ω) := by
      ext x
      exact iff_of_false (fun hx => hj.not_ge (hx ▸ firstSuccess_le J G x)) (notMem_empty x)
    rw [hset]
    exact MeasurableSet.empty

end FPPCurvature
