/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeCutOverlap
public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamilyInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleBounds

/-! # Literal old overlaps accounting for a large signed shrink -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)

include hm hn hbound hprev in
private theorem body_lengths_eq_of_end_in_common_prefix
    (A B : FreeGroup (Fin m)) (P T₁ T₂ L u R L' v S : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T₁) (hwordB : B.toWord = P ++ T₂)
    (hmaxA : IsMaximalRankOccurrence n r A L u R)
    (hmaxB : IsMaximalRankOccurrence n r B L' v S)
    (hstart : L' = L) (hinside : L.length + u.length < P.length) : u.length = v.length := by
  obtain ⟨tail, _, _, _, htransfer⟩ := exists_maximalRankOccurrence_in_common_prefix
    m n hm hn hbound r hprev A B P T₁ T₂ L u R hwordA hwordB hmaxA hinside
  have heq := maximalRankOccurrence_start_injOn n r B
    (x₁ := (L, u, tail ++ T₂)) (x₂ := (L', v, S)) htransfer hmaxB
    (congrArg List.length hstart.symm)
  exact congrArg (fun o => o.2.1.length) heq

end

section

variable {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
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

include hm hn hbound hr hprev hFamily hSigned in
/-- A large difference across an insertion face supplies the literal old
overlap on the face having the longer observer, in either direction. -/
private theorem rank_certification_right_overlap_of_large_insert_difference
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hji : j < i) :
    let U := insert i T
    let body := fun V k => (signedOcc V k).2.1
    (∀ V W : Finset (Fin N),
      ((V = T ∧ W = U) ∨ (V = U ∧ W = T)) →
      (body W j).length + 30 * lengths j < (body V j).length →
      ∃ o : List (Fin m × Bool), o <:+ body V j ∧
        o <+: body V i ∧ 15 * lengths j < o.length ∧
        (body V j).length < (body W j).length + (15 * lengths j + o.length) ∧
        (signedOcc V j).1.length + (body V j).length = (signedOcc V i).1.length + o.length) := by
  let U := insert i T
  let old := signedOcc T j
  let new := signedOcc U j
  have hiActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
  have hiU : i ∈ U := Finset.mem_insert_self _ _
  have hstage := hFamily.stage T
  have hcenterOld := (hSigned.side T i).unprocessed hi
  have hcenterNew := hSigned.side U i
  have hOld := hSigned.side T j
  have hNew := hSigned.side U j
  have hLeft : new.1 = old.1 := (hSigned.face T i hi j (ne_of_lt hji)).before_context hji |>.1
  obtain ⟨K, hfrac⟩ := hstage.fractional i hiActive
  obtain ⟨J₁, hfracOld⟩ := hOld.fractional
  obtain ⟨J₂, hfracNew⟩ := hNew.fractional
  obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hdiag₀⟩ := hSigned.processed_diagram U i hiU
  have hPeriodOld := hstage.period_length i hiActive
  obtain ⟨p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, _, hL, hR, _, hwordU, hCenterStart, _⟩ :=
    exists_full_rank_complement_diagram m n hm hn hbound r hr hprev
      (words T) (words U) (familyRoots T i) hstage.canonical (hstage.relator i hiActive)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2 K
      (hstage.maximal i hiActive) hfrac (hstage.sixteen_periods hiActive)
      (hstage.upper_le_n_sub_fortysix hiActive) (hFamily.face T i hiActive).2.1
      p₀ d₀₁ d₀₂ d₀₃ e₀ (signedRoots U i) middle₀ tail₀ (signedOcc U i)
      (by simpa only [U, Finset.erase_insert hi, hPeriodOld] using hdiag₀)
  let suffixOld := (familyOcc T i).2.1 ++ e₂.toWord ++ q.toWord
  let suffixNew := middle ++ e₃.toWord ++ q.toWord
  have hwordT : (words T).toWord = p.toWord ++ d₁.toWord ++ suffixOld := by
    simpa only [hL, hR, suffixOld, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r (words T) _ _ _).mp (hstage.maximal i hiActive)).2.1
  have hwordU' : (words U).toWord = p.toWord ++ d₃.toWord ++ suffixNew := by
    simpa only [suffixNew, List.append_assoc] using hwordU
  have hprefixT : (words T).toWord = p.toWord ++ (d₁.toWord ++ suffixOld) :=
    hwordT.trans (List.append_assoc _ _ _)
  have hprefixU : (words U).toWord = p.toWord ++ (d₃.toWord ++ suffixNew) :=
    hwordU'.trans (List.append_assoc _ _ _)
  have hNearOld (hin : old.1.length + old.2.1.length < p.toWord.length) :
      old.2.1.length = new.2.1.length :=
    body_lengths_eq_of_end_in_common_prefix hm hn hbound hprev
      (words T) (words U) p.toWord _ _ old.1 old.2.1 old.2.2 new.1 new.2.1 new.2.2
      hprefixT hprefixU hOld.maximal hNew.maximal hLeft hin
  have hNearNew (hin : new.1.length + new.2.1.length < p.toWord.length) :
      old.2.1.length = new.2.1.length :=
    (body_lengths_eq_of_end_in_common_prefix hm hn hbound hprev
      (words U) (words T) p.toWord _ _ new.1 new.2.1 new.2.2 old.1 old.2.1 old.2.2
      hprefixU hprefixT hNew.maximal hOld.maximal hLeft.symm hin).symm
  have hReachOld (hne : old.2.1.length ≠ new.2.1.length) :
      max new.1.length p.toWord.length ≤ new.1.length + old.2.1.length := by
    rw [hLeft]
    exact max_le (Nat.le_add_right _ _) (Nat.le_of_not_gt (fun hin => hne (hNearOld hin)))
  have hReachNew (hne : old.2.1.length ≠ new.2.1.length) :
      max old.1.length p.toWord.length ≤ old.1.length + new.2.1.length := by
    rw [← hLeft]
    exact max_le (Nat.le_add_right _ _) (Nat.le_of_not_gt (fun hin => hne (hNearNew hin)))
  have hBeforeOld : old.1.length < (familyOcc T i).1.length := by
    simpa only [hcenterOld.1] using hSigned.ordered T hji
  have hCutOld : (familyOcc T i).1.length ≤ p.toWord.length + d₁.toWord.length := by
    rw [hL, List.length_append]
  dsimp only
  intro V W hMask hShrink
  rcases hMask with ⟨hV, hW⟩ | ⟨hV, hW⟩
  · subst V
    subst W
    have hne : old.2.1.length ≠ new.2.1.length :=
      ne_of_gt ((Nat.le_add_right _ _).trans_lt hShrink)
    have hShrink' : new.2.1.length + 30 * (signedRoots T j).toWord.length < old.2.1.length :=
      hOld.period_length.symm ▸ hShrink
    have h := exists_overlap_of_large_shrink_at_free_cut hm hn hbound hr hprev
      (words T) d₁ (signedRoots T j) p.toWord suffixOld old.1 old.2.1 old.2.2
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2 hwordT hD.free.1
      hOld.maximal (hstage.maximal i hiActive) hOld.relator J₁ hfracOld
      hBeforeOld hCutOld new.2.1.length (hReachNew hne) hShrink'
    simpa only [hOld.period_length, hcenterOld.1] using h
  · subst V
    subst W
    have hne : old.2.1.length ≠ new.2.1.length :=
      ne_of_lt ((Nat.le_add_right _ _).trans_lt hShrink)
    have hShrink' : old.2.1.length + 30 * (signedRoots U j).toWord.length < new.2.1.length :=
      hNew.period_length.symm ▸ hShrink
    have h := exists_overlap_of_large_shrink_at_free_cut hm hn hbound hr hprev
      (words U) d₃ (signedRoots U j) p.toWord suffixNew new.1 new.2.1 new.2.2
      (signedOcc U i).1 (signedOcc U i).2.1 (signedOcc U i).2.2 hwordU' hD.free.2.2
      hNew.maximal hcenterNew.maximal hNew.relator J₂ hfracNew
      (hSigned.ordered U hji) hCenterStart old.2.1.length (hReachOld hne) hShrink'
    simpa only [hNew.period_length] using h

include hm hn hbound hr hprev hFamily hSigned in
/-- A right-neighbour toggle with a large shrink exposes a suffix of the
observer which is a prefix of the neighbor on the larger, original corner. -/
theorem rank_certification_exists_right_positioned_overlap_of_large_signed_shrink
    (T : Finset (Fin N)) (i j : Fin N) (hji : j < i)
    (hShrink : (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length +
      30 * lengths j < (signedOcc T j).2.1.length) :
    let U := if i ∈ T then T.erase i else insert i T
    ∃ o : List (Fin m × Bool), o <:+ (signedOcc T j).2.1 ∧
      o <+: (signedOcc T i).2.1 ∧ 15 * lengths j < o.length ∧
      (signedOcc T j).2.1.length < (signedOcc U j).2.1.length + (15 * lengths j + o.length) ∧
      (signedOcc T j).1.length + (signedOcc T j).2.1.length = (signedOcc T i).1.length +
          o.length := by
  by_cases hi : i ∈ T
  · have h := rank_certification_right_overlap_of_large_insert_difference
      hm hn hbound hr hprev hFamily hSigned (T.erase i) i j (Finset.notMem_erase i T) hji
    have hResult := h T (T.erase i) (Or.inr ⟨(Finset.insert_erase hi).symm, rfl⟩)
      (by simpa only [ite_eq_left hi] using hShrink)
    simpa only [ite_eq_left hi] using hResult
  · have h := rank_certification_right_overlap_of_large_insert_difference
      hm hn hbound hr hprev hFamily hSigned T i j hi hji
    have hResult := h T (insert i T) (Or.inl ⟨rfl, rfl⟩)
      (by simpa only [ite_eq_right hi] using hShrink)
    simpa only [ite_eq_right hi] using hResult

include hm hn hbound hr hprev hFamily hSigned in
/-- A left-neighbour toggle with a large shrink exposes a prefix of the
same original observer, matching a suffix of the neighbor. -/
theorem rank_certification_exists_left_positioned_overlap_of_large_signed_shrink
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hShrink : (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length +
      30 * lengths j < (signedOcc T j).2.1.length) :
    let U := if i ∈ T then T.erase i else insert i T
    ∃ o : List (Fin m × Bool), o <+: (signedOcc T j).2.1 ∧
      o <:+ (signedOcc T i).2.1 ∧ 15 * lengths j < o.length ∧
      (signedOcc T j).2.1.length < (signedOcc U j).2.1.length + (15 * lengths j + o.length) ∧
      (signedOcc T i).1.length + (signedOcc T i).2.1.length = (signedOcc T j).1.length +
          o.length := by
  classical
  let S := T.image Fin.rev
  let U := if i ∈ T then T.erase i else insert i T
  have hFamilyInv := rank_certification_family_inv hm hn hbound hr hprev hFamily
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound hr hprev hFamily hSigned
  have hMirror (V : Finset (Fin N)) : (V.image Fin.rev).image Fin.rev = V := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hCur : S.image Fin.rev = T := hMirror T
  have hMem : i.rev ∈ S ↔ i ∈ T := by
    constructor
    · intro h
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h
      exact Fin.rev_injective heq ▸ hk
    · intro h
      exact Finset.mem_image.mpr ⟨i, h, rfl⟩
  have hNext : (if i.rev ∈ S then S.erase i.rev else insert i.rev S).image Fin.rev = U := by
    by_cases hi : i ∈ T
    · rw [ite_eq_left (hMem.mpr hi), Finset.image_erase Fin.rev_injective, hCur, Fin.rev_rev]
      exact (ite_eq_left hi).symm
    · rw [ite_eq_right (fun h => hi (hMem.mp h))]
      change (insert i.rev (T.image Fin.rev)).image Fin.rev = U
      rw [← Finset.image_insert, hMirror]
      exact (ite_eq_right hi).symm
  have h := rank_certification_exists_right_positioned_overlap_of_large_signed_shrink
    hm hn hbound hr hprev hFamilyInv hSignedInv S i.rev j.rev (Fin.rev_lt_rev.mpr hij)
    (by simpa only [hNext, hCur, Fin.rev_rev, FreeGroup.invRev_length] using hShrink)
  dsimp only at h
  obtain ⟨o, hObs, hCenter, hLong, hBudget, hPos⟩ := h
  refine ⟨FreeGroup.invRev o, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hCur, Fin.rev_rev, FreeGroup.invRev_invRev] using invRev_isSuffix hObs
  · simpa only [hCur, Fin.rev_rev, FreeGroup.invRev_invRev] using invRev_isPrefix hCenter
  · simpa only [Fin.rev_rev, FreeGroup.invRev_length] using hLong
  · simpa only [hNext, hCur, Fin.rev_rev, FreeGroup.invRev_length] using hBudget
  · let observer := signedOcc T j
    let center := signedOcc T i
    have hObsWord := ((isMaximalRankOccurrence_iff n r (words T) _ _ _).mp
      (hSigned.side T j).maximal).2.1
    have hCenterWord := ((isMaximalRankOccurrence_iff n r (words T) _ _ _).mp
      (hSigned.side T i).maximal).2.1
    have hTotal : center.1.length + center.2.1.length + center.2.2.length =
        observer.1.length + observer.2.1.length + observer.2.2.length := by
      simpa only [List.length_append, ← Nat.add_assoc] using
        congrArg List.length (hCenterWord.symm.trans hObsWord)
    have hReflected : observer.2.2.length + observer.2.1.length = center.2.2.length + o.length := by
      simpa only [hCur, Fin.rev_rev, FreeGroup.invRev_length] using hPos
    rw [FreeGroup.invRev_length]
    apply Nat.add_right_cancel (m := center.2.2.length)
    calc
      center.1.length + center.2.1.length + center.2.2.length =
          observer.1.length + observer.2.1.length + observer.2.2.length := hTotal
      _ = observer.1.length + (observer.2.2.length + observer.2.1.length) := by
        rw [Nat.add_assoc, Nat.add_comm observer.2.1.length observer.2.2.length]
      _ = observer.1.length + (center.2.2.length + o.length) := by rw [hReflected]
      _ = (observer.1.length + o.length) + center.2.2.length := by
        rw [Nat.add_assoc, Nat.add_comm center.2.2.length o.length]

include hm hn hbound hr hprev hFamily hSigned in
/-- The literal suffix-prefix overlap and its lower length estimate. -/
theorem rank_certification_exists_right_overlap_of_large_signed_shrink
    (T : Finset (Fin N)) (i j : Fin N) (hji : j < i)
    (hShrink : (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length +
      30 * lengths j < (signedOcc T j).2.1.length) :
    let U := if i ∈ T then T.erase i else insert i T
    ∃ o : List (Fin m × Bool), o <:+ (signedOcc T j).2.1 ∧
      o <+: (signedOcc T i).2.1 ∧ 15 * lengths j < o.length ∧
      (signedOcc T j).2.1.length < (signedOcc U j).2.1.length + (15 * lengths j + o.length) := by
  obtain ⟨o, ho, hi, hLong, hBudget, _⟩ :=
    rank_certification_exists_right_positioned_overlap_of_large_signed_shrink
      hm hn hbound hr hprev hFamily hSigned T i j hji hShrink
  exact ⟨o, ho, hi, hLong, hBudget⟩

include hm hn hbound hr hprev hFamily hSigned in
/-- The literal prefix-suffix overlap and its lower length estimate. -/
theorem rank_certification_exists_left_overlap_of_large_signed_shrink
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hShrink : (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length +
      30 * lengths j < (signedOcc T j).2.1.length) :
    let U := if i ∈ T then T.erase i else insert i T
    ∃ o : List (Fin m × Bool), o <+: (signedOcc T j).2.1 ∧
      o <:+ (signedOcc T i).2.1 ∧ 15 * lengths j < o.length ∧
      (signedOcc T j).2.1.length < (signedOcc U j).2.1.length + (15 * lengths j + o.length) := by
  obtain ⟨o, ho, hi, hLong, hBudget, _⟩ :=
    rank_certification_exists_left_positioned_overlap_of_large_signed_shrink
      hm hn hbound hr hprev hFamily hSigned T i j hij hShrink
  exact ⟨o, ho, hi, hLong, hBudget⟩

omit hm hn hbound hr hprev hFamily [DecidableRel E] in
include hSigned in
/-- In a certification family whose interaction graph is the cover relation,
an actual shrinking toggle must be an immediate neighbor. -/
theorem rank_certification_adjacent_of_large_signed_shrink
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j)
    (hShrink : (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length +
      30 * lengths j < (signedOcc T j).2.1.length) :
    i ⋖ j ∨ j ⋖ i := by
  apply (hE i j).mp
  apply Classical.byContradiction
  intro hNot
  have hBody : (signedOcc T j).2.1 =
      (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1 := by
    by_cases hi : i ∈ T
    · have hFace := hSigned.face (T.erase i) i (Finset.notMem_erase i T) j hne.symm
      simpa only [ite_eq_left hi, Finset.insert_erase hi] using (hFace.noninteracting hNot).1
    · have hFace := hSigned.face T i hi j hne.symm
      simpa only [ite_eq_right hi] using (hFace.noninteracting hNot).1.symm
  rw [hBody] at hShrink
  exact (not_lt_of_ge (Nat.le_add_right _ _)) hShrink

end

end BurnsideX.Proof
