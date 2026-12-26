/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationProfiles

/-! # Coherent marked sides of both orientations at every certification corner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem erase_and_restore_pair {ι : Type*} [DecidableEq ι] {T : Finset ι} {i j : ι}
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    let U := T.erase j
    let V := U.erase i
    insert i V = U ∧ insert j U = T ∧ insert j V = T.erase i ∧ insert i (insert j V) = T := by
  have hiU : i ∈ T.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
  have hFinalIndex : insert j ((T.erase j).erase i) = T.erase i := by
    rw [Finset.erase_right_comm,
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hj⟩)]
  exact ⟨Finset.insert_erase hiU, Finset.insert_erase hj, hFinalIndex,
    by rw [hFinalIndex, Finset.insert_erase hi]⟩

private theorem observer_boundary_of_active_neighbor {period length count : ℕ} {isolated : Prop}
    (hlower : (16 + 31 * count) * period ≤ length) (h : 0 < count ∨ isolated) :
    47 * period ≤ length ∨ isolated :=
  h.imp (fun hpos => (Nat.mul_le_mul_right period (by omega)).trans hlower) id

/-- Choose the proved complementary profiles once for all labels, and
assemble their processed sides with the original active-family sides. Both
orientations retain fixed protected cores and actual cross-face transport. -/
theorem exists_rank_certification_signed_family (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {N : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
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
    (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots) :
    ∃ signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideCores : Fin N → Bool → List (Fin m × Bool),
    ∃ sideCoreRoots : Fin N → Bool → FreeGroup (Fin m),
      RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots := by
  classical
  have hprofiles (j : Fin N) :=
    exists_rank_certification_complement_profile_hypotheses m n hm hn hbound r hr hprev hCert j
  choose observerCores observerCoreRoots observerOcc observerRoots observerLeft observerRight
      hprofile
    using hprofiles
  let signedOcc := fun T j => if j ∈ T then observerOcc j (T.erase j) else familyOcc T j
  let signedRoots := fun T j => if j ∈ T then observerRoots j (T.erase j) else familyRoots T j
  let signedLeft := fun T j => if j ∈ T then observerLeft j (T.erase j) else familyLeft T j
  let signedRight := fun T j => if j ∈ T then observerRight j (T.erase j) else familyRight T j
  let sideCores := fun j (b : Bool) => if b then observerCores j else cores j
  let sideCoreRoots := fun j (b : Bool) => if b then observerCoreRoots j else coreRoots j
  have erase_subset (T : Finset (Fin N)) (j : Fin N) : T.erase j ⊆ Finset.univ.erase j :=
    Finset.erase_subset_erase j (Finset.subset_univ T)
  have hside (T : Finset (Fin N)) (j : Fin N) :
      RankTurnFamilySideHypotheses m n r lengths words familyOcc familyRoots
        T j (signedOcc T j) (signedRoots T j) := by
    by_cases hj : j ∈ T
    · have hO := (hprofile j).stage (T.erase j) (erase_subset T j)
      have hindex : insert j (T.erase j) = T := Finset.insert_erase hj
      simp only [signedOcc, signedRoots, ite_eq_left hj]
      exact {
        canonical := (hCert.stage T).canonical
        maximal := by simpa only [hindex] using hO.maximal
        relator := hO.relator
        fractional := hO.fractional
        period_length := hO.period_length
        lower := (Nat.mul_le_mul_right (lengths j) (by omega :
          16 ≤ 16 + 31 * ((Finset.univ \ insert j (T.erase j)).filter (E j)).card)).trans hO.lower
        output := by simpa only [ite_eq_left hj] using ((hprofile j).recovery (T.erase j)
            (erase_subset T j)).1
        unprocessed := fun hnot => False.elim (hnot hj)
        processed := fun _ => (hprofile j).budgets (T.erase j) (erase_subset T j) }
    · have hjActive : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have hstage := hCert.stage T
      simp only [signedOcc, signedRoots, ite_eq_right hj]
      exact {
        canonical := hstage.canonical
        maximal := hstage.maximal j hjActive
        relator := hstage.relator j hjActive
        fractional := hstage.fractional j hjActive
        period_length := hstage.period_length j hjActive
        lower := by
          simpa only [hstage.period_length j hjActive] using hstage.sixteen_periods hjActive
        output := by simpa only [ite_eq_right hj] using (hCert.face T j hjActive).2.1
        unprocessed := fun _ => ⟨rfl, rfl⟩
        processed := fun hyes => False.elim (hj hyes) }
  have hcores (j : Fin N) (b : Bool) :
      sideCoreRoots j b ^ n ∈ relators n r ∧
      (sideCoreRoots j b).toWord.length = lengths j ∧
      (∃ K : ℕ, sideCores j b <+: (List.replicate K (sideCoreRoots j b).toWord).flatten) ∧
      16 * lengths j ≤ (sideCores j b).length := by
    cases b with
    | false =>
      have hstage := hCert.stage ∅
      have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by
        simp only [Finset.sdiff_empty, Finset.mem_univ]
      exact ⟨hstage.core_relator j hj, hstage.core_period_length j hj,
        hstage.core_fractional j hj, hstage.core_long j hj⟩
    | true =>
      have hO := (hprofile j).stage ∅ (Finset.empty_subset _)
      exact ⟨hO.core_relator, hO.core_period_length, hO.core_fractional, hO.core_long⟩
  have hordered (T : Finset (Fin N)) : StrictMono (fun j => (signedOcc T j).1.length) := by
    intro i j hij
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · let U := T.erase j
        let V := U.erase i
        have hU : U ⊆ Finset.univ.erase j := erase_subset T j
        have hV : V ⊆ Finset.univ.erase i := erase_subset U i
        obtain ⟨hInserti, hInsertj, hFinalIndex, hTIndex⟩ :
            insert i V = U ∧ insert j U = T ∧ insert j V = T.erase i ∧
              insert i (insert j V) = T :=
          erase_and_restore_pair hi hj (ne_of_lt hij)
        have hOi := (hprofile i).stage V hV
        rw [hInserti] at hOi
        have hjActive : j ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j, Finset.notMem_erase j T⟩
        have hjProfile : j ∈ (Finset.univ.erase i) \ V := Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩,
            fun hjV => (Finset.notMem_erase j T) (Finset.mem_of_mem_erase hjV)⟩
        have ht := (hprofile i).face V hV j hjProfile
        rw [hTIndex, hFinalIndex] at ht
        obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiag⟩ := (hprofile j).diagram U hU
        rw [hInsertj] at hDiag
        have hstage := hCert.stage U
        have hB := (hCert.face U j hjActive).2.1
        rw [hInsertj] at hB
        obtain ⟨K, hperiod⟩ := hstage.fractional j hjActive
        obtain ⟨J, hObserverPeriod⟩ := hOi.fractional
        have hObserverLong : 16 * (observerRoots i V).toWord.length ≤ (observerOcc i V).2.1.length
            := by
          rw [hOi.period_length]
          exact (Nat.mul_le_mul_right (lengths i) (by omega :
            16 ≤ 16 + 31 * ((Finset.univ \ U).filter (E i)).card)).trans hOi.lower
        have hboundary : 47 * (observerRoots i V).toWord.length ≤ (observerOcc i V).2.1.length ∨
            IsRankIsolatedToRight n r (words U) (observerOcc i V) (familyOcc U j) := by
          rw [hOi.period_length]
          apply observer_boundary_of_active_neighbor hOi.lower
          by_cases hedge : E j i
          · have heij : E i j := (hCert.graph i j).mpr ((hCert.graph j i).mp hedge).symm
            exact Or.inl (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjActive, heij⟩⟩)
          · exact Or.inr (hOi.separated_right j hjActive hij hedge)
        have hbefore := left_occurrence_start_lt_designated_complement m n hm hn hbound r hr hprev
          (words U) (words T) (familyRoots U j) hstage.canonical (hstage.relator j hjActive)
          (familyOcc U j).1 (familyOcc U j).2.1 (familyOcc U j).2.2 K (hstage.maximal j hjActive)
          hperiod (hstage.sixteen_periods hjActive) (hstage.upper_le_n_sub_fortysix hjActive) hB
          p d₁ d₂ d₃ e (observerRoots j U) middle tail
          (observerRoots i V) hOi.relator (observerOcc i V).1 (observerOcc i V).2.1 (observerOcc i
              V).2.2
          J hObserverPeriod hObserverLong hOi.maximal (hOi.order_right j hjActive hij) hboundary
          (observerOcc i (T.erase i)) ht.maximal (ht.before_context hij).1 (observerOcc j U)
          (by simpa only [hstage.period_length j hjActive] using hDiag)
        simpa only [signedOcc, ite_eq_left hi, ite_eq_left hj, U] using hbefore
      · have hOi := (hprofile i).stage (T.erase i) (erase_subset T i)
        rw [Finset.insert_erase hi] at hOi
        have hjActive : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        simpa only [signedOcc, ite_eq_left hi, ite_eq_right hj] using hOi.order_right j hjActive hij
    · by_cases hj : j ∈ T
      · have hOj := (hprofile j).stage (T.erase j) (erase_subset T j)
        rw [Finset.insert_erase hj] at hOj
        have hiActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        simpa only [signedOcc, ite_eq_right hi, ite_eq_left hj] using hOj.order_left i hiActive hij
      · have hiActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        have hjActive : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        simpa only [signedOcc, ite_eq_right hi, ite_eq_right hj] using
          (hCert.stage T).ordered i hiActive j hjActive hij
  refine ⟨signedOcc, signedRoots, signedLeft, signedRight, sideCores, sideCoreRoots, {
    side := hside
    ordered := hordered
    core_relator := fun j b => (hcores j b).1
    core_period_length := fun j b => (hcores j b).2.1
    core_fractional := fun j b => (hcores j b).2.2.1
    core_long := fun j b => (hcores j b).2.2.2
    core_decomposition := ?_
    face := ?_
    processed_diagram := ?_ }⟩
  · intro T j
    by_cases hj : j ∈ T
    · have hO := (hprofile j).stage (T.erase j) (erase_subset T j)
      simpa only [signedOcc, signedLeft, signedRight, sideCores, ite_eq_left hj, ite_true] using
          hO.core_decomposition
    · have hjActive : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      simpa only [signedOcc, signedLeft, signedRight, sideCores, ite_eq_right hj,
          Bool.false_eq_true, ite_false]
        using (hCert.stage T).core_decomposition j hjActive
  · intro T i hi j hne
    by_cases hj : j ∈ T
    · have hjNew : j ∈ insert i T := Finset.mem_insert.mpr (Or.inr hj)
      have hiProfile : i ∈ (Finset.univ.erase j) \ T.erase j :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩,
          fun hiErase => hi (Finset.mem_of_mem_erase hiErase)⟩
      have hindex : insert j (insert i (T.erase j)) = insert i T := by
        rw [Finset.insert_comm, Finset.insert_erase hj]
      have herase : (insert i T).erase j = insert i (T.erase j) := Finset.erase_insert_of_ne
          hne.symm
      simpa only [signedOcc, signedRoots, signedLeft, signedRight, sideCores,
        ite_eq_left hj, ite_eq_left hjNew, ite_true, herase, hindex] using
        (hprofile j).face (T.erase j) (erase_subset T j) i hiProfile
    · have hjNew : j ∉ insert i T := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hmem
        · exact hne heq
        · exact hj hmem
      have hiActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have hjActive : j ∈ (Finset.univ \ T).erase i :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      simpa only [signedOcc, signedRoots, signedLeft, signedRight, sideCores,
        ite_eq_right hj, ite_eq_right hjNew, Bool.false_eq_true, ite_false] using
        (hCert.face T i hiActive).2.2 j hjActive
  · intro T j hj
    simpa only [signedOcc, signedRoots, ite_eq_left hj, Finset.insert_erase hj] using
      (hprofile j).diagram (T.erase j) (erase_subset T j)

end BurnsideX.Proof
