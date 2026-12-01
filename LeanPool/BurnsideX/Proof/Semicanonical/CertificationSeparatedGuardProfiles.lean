/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationGuardedPrefixCubes
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.SeparatedGuardRetention
public import LeanPool.BurnsideX.ART.Turns.FiniteLocality

/-! # Actual suffix-guard profiles from two original current-rank markers -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-! The fixed base may contain labels to the right of the varying mask. -/

theorem rank_certification_suffix_guard_at_every_mask_of_markers_from_base
    {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (base selected : Finset (Fin N)) (hDisjoint : Disjoint selected base) (a c : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (basePrefix tail : List (Fin m × Bool))
    (hBase : (words base).toWord = basePrefix ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hMarkers : ∀ i ∈ selected, ∃ P between : List (Fin m × Bool),
      (familyOcc base i).2.2 = P ++ (List.replicate 15 a.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail) :
    ∀ S : Finset (Fin N), S ⊆ selected → ∃ outputHead : List (Fin m × Bool),
      (words (base ∪ S)).toWord = outputHead ++ (List.replicate 15 c.toWord).flatten ++ tail := by
  classical
  intro S hSselected
  by_cases hEmpty : S = ∅
  · subst S
    exact ⟨basePrefix, by simpa only [Finset.union_empty] using hBase⟩
  have hNonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let i := S.max' hNonempty
  let V := S.erase i
  let T := base ∪ V
  have hi : i ∈ S := Finset.max'_mem S hNonempty
  have hiBase : i ∉ base := by
    intro hiBase
    exact (Finset.disjoint_left.mp hDisjoint) (hSselected hi) hiBase
  have hiT : i ∉ T := by
    simp only [T, Finset.mem_union, not_or]
    exact ⟨hiBase, Finset.notMem_erase i S⟩
  have hInsert : insert i T = base ∪ S := by
    dsimp only [T, V]
    rw [← Finset.union_insert, Finset.insert_erase hi]
  have hLeft (q : Fin N) (hq : q ∈ V) : q < i := by
    have hmem := Finset.mem_erase.mp hq
    exact lt_of_le_of_ne (Finset.le_max' S q hmem.2) hmem.1
  let value := fun U : Finset (Fin N) => ((signedOcc U i).2.2, signedRight U i)
  have hFace (U : Finset (Fin N)) (_hU : U ⊆ T) (q : Fin N) (hq : q ∈ T \ U)
      (hRemove : ¬(¬(q < i))) : value (insert q U) = value U := by
    have hqi : q < i := by simpa only [not_not] using hRemove
    have hTransport := hSigned.face U q (Finset.mem_sdiff.mp hq).2 i (ne_of_gt hqi)
    exact Prod.ext (hTransport.after_context hqi).1 (hTransport.after_context hqi).2
  have hFilter : T.filter (fun q => ¬q < i) = base.filter (fun q => ¬q < i) := by
    ext q
    simp only [T, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hMem, hKeep⟩
      rcases hMem with hBaseMem | hVarying
      · exact ⟨hBaseMem, hKeep⟩
      · exact False.elim (hKeep (hLeft q hVarying))
    · rintro ⟨hBaseMem, hKeep⟩
      exact ⟨Or.inl hBaseMem, hKeep⟩
  have hContext : value T = value base :=
    (finite_subset_locality (fun q : Fin N => ¬q < i) T value hFace T (Finset.Subset.refl _)).trans
      ((congrArg value hFilter).trans
        (finite_subset_locality (fun q : Fin N => ¬q < i) T value hFace base
          (by dsimp only [T]; exact Finset.subset_union_left)).symm)
  have hContextRight : (signedOcc T i).2.2 = (signedOcc base i).2.2 := congrArg Prod.fst hContext
  have hOld := ((hSigned.side T i).unprocessed hiT).1
  have hOriginal := ((hSigned.side base i).unprocessed hiBase).1
  have hRight : (familyOcc T i).2.2 = (familyOcc base i).2.2 := by
    simpa only [hOld, hOriginal] using hContextRight
  have hactive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiT⟩
  obtain ⟨K, hfrac⟩ := (hFamily.stage T).fractional i hactive
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, _hTurn, hForward, _hD, hE,
      _hL, hR, _hRaw, hWord, _hLong, _hPrefix, _hBudget⟩ :=
    exists_long_type_two_rank_turn m n hm hn hbound r hr hprev (familyRoots T i) (words T)
      ((hFamily.stage T).relator i hactive) (hFamily.stage T).canonical
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2
      ((hFamily.stage T).maximal i hactive) K hfrac
      ((hFamily.stage T).sixteen_periods hactive)
      ((hFamily.stage T).upper_le_n_sub_fortysix hactive)
  have hB : B = words (base ∪ S) := by
    have hsame := hForward.trans (hFamily.face T i hactive).2.1.symm
    simpa only [hInsert] using hsame
  rw [hB] at hWord
  obtain ⟨P, between, hMarkersI⟩ := hMarkers i (hSselected hi)
  obtain ⟨_rest, outputHead, _hFirst, _hNonempty, _hTail, _hHead, hOutput⟩ :=
    second_rank_guard_retained_in_triangle_output (by omega) hr a c e₁ e₂ e₃ q (words (base ∪ S))
        ha hE
      (familyOcc T i).2.2 P between tail (p.toWord ++ d₃.toWord ++ middle)
      hR (hRight.trans hMarkersI) (by simpa only [List.append_assoc] using hWord)
  exact ⟨outputHead, hOutput⟩

/-- Preserve the original empty-base API. -/
theorem rank_certification_suffix_guard_at_every_mask_of_original_markers
    {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (selected : Finset (Fin N)) (a c : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (basePrefix tail : List (Fin m × Bool))
    (hBase : A.toWord = basePrefix ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hMarkers : ∀ i ∈ selected, ∃ P between : List (Fin m × Bool),
      (familyOcc ∅ i).2.2 = P ++ (List.replicate 15 a.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail) :
    ∀ S : Finset (Fin N), S ⊆ selected → ∃ outputHead : List (Fin m × Bool),
      (words S).toWord = outputHead ++ (List.replicate 15 c.toWord).flatten ++ tail := by
  classical
  intro S hS
  have h := rank_certification_suffix_guard_at_every_mask_of_markers_from_base
    hm hn hbound hr hprev hFamily hSigned ∅ selected (by simp) a c ha basePrefix tail
    (by simpa only [hFamily.source] using hBase) hMarkers S hS
  simpa only [Finset.empty_union] using h

end BurnsideX.Proof
