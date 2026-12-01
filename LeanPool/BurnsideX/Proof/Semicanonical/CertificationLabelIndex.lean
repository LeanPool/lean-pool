/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover

/-! # The unique enumeration label of an eligible marked occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every eligible literal maximal occurrence has exactly one label in
the complete certification family, with the prescribed aligned root.
Completeness identifies its marked position, long-period uniqueness fixes
the root, and strict order of starting positions fixes the label. -/
theorem exists_unique_rank_certification_label_index
    {m n r N : ℕ} (hn : 16 ≤ n)
    {B : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    (hCert : RankCertificationFamilyHypotheses m n r N B E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a : FreeGroup (Fin m)) (K : ℕ)
    (hx : IsMaximalRankOccurrence n r B x.1 x.2.1 x.2.2)
    (ha : a ^ n ∈ relators n r)
    (hperiod : x.2.1 <+: (List.replicate K a.toWord).flatten)
    (hlong : 78 * a.toWord.length ≤ x.2.1.length) :
    ∃! k : Fin N, familyOcc ∅ k = x ∧ familyRoots ∅ k = a := by
  have hr : 0 < r := ((isMaximalRankOccurrence_iff n r B x.1 x.2.1 x.2.2).mp hx).1
  have hmem : x ∈ Set.range (familyOcc ∅) := by
    rw [hCert.complete]
    exact ⟨hx, a, ha, K, hperiod, hlong⟩
  obtain ⟨k, hk⟩ := hmem
  have hkActive : k ∈ Finset.univ \ (∅ : Finset (Fin N)) := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hstage := hCert.stage ∅
  obtain ⟨J, hchosenPeriod⟩ := hstage.fractional k hkActive
  have hroot : familyRoots ∅ k = a := eq_of_aligned_rank_periods_long n r hn hr
    (familyRoots ∅ k) a (hstage.relator k hkActive) ha (familyOcc ∅ k).2.1 J K hchosenPeriod
      (by simpa only [hk] using hperiod) (hstage.sixteen_periods hkActive)
  refine ⟨k, ⟨hk, hroot⟩, ?_⟩
  intro other hother
  exact hCert.ordered.injective
    (congrArg (fun y : List (Fin m × Bool) × List (Fin m × Bool) × List
        (Fin m × Bool) => y.1.length)
      (hother.1.trans hk.symm))

end BurnsideX.Proof
