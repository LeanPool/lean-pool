/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleTransport
public import LeanPool.BurnsideX.Proof.Turns.ProtectedCoreCut

/-! # Exact maximal-body transport outside a certification corridor -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}

/-- Erasing a processed label strictly before the left boundary transports
the whole intervening maximal occurrence through the boundary core's common
suffix, retaining its right context and its position in the ordered gap. -/
theorem rank_certification_corridor_erase_left
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (cut : ℕ) (k i : Fin N) (hk : k ∈ T)
    (hki : k < i) (hicut : i.val + 1 = cut)
    (M u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r (words T) M u R)
    (hleft : ∀ j : Fin N, j.val < cut → (signedOcc T j).1.length < M.length)
    (hright : ∀ j : Fin N, cut ≤ j.val → M.length < (signedOcc T j).1.length) :
    ∃ M' : List (Fin m × Bool),
      IsMaximalRankOccurrence n r (words (T.erase k)) M' u R ∧
      (∀ j : Fin N, j.val < cut → (signedOcc (T.erase k) j).1.length < M'.length) ∧
      (∀ j : Fin N, cut ≤ j.val → M'.length < (signedOcc (T.erase k) j).1.length) := by
  have hne : k ≠ i := ne_of_lt hki
  have hstep := rank_certification_signed_toggle_transport hSigned T k i hne
  simp only [ite_eq_left hk] at hstep
  have hown : (if i ∈ T.erase k then true else false) = (if i ∈ T then true else false) := by
    have hmem : i ∈ T.erase k ↔ i ∈ T :=
      ⟨Finset.mem_of_mem_erase, fun hi => Finset.mem_erase.mpr ⟨hne.symm, hi⟩⟩
    simp only [hmem]
  obtain ⟨K, hfrac⟩ := hSigned.core_fractional i (if i ∈ T then true else false)
  have hlong : 16 * (sideCoreRoots i (if i ∈ T then true else false)).toWord.length ≤
      (sideCores i (if i ∈ T then true else false)).length := by
    rw [hSigned.core_period_length]
    exact hSigned.core_long i _
  have hcut := (maximal_occurrence_protected_core_cuts m n hm hn hbound r hprev
    (words T) (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
    (signedLeft T i) (sideCores i (if i ∈ T then true else false)) (signedRight T i)
    M u R (hSigned.side T i).maximal hmax (hSigned.core_decomposition T i)
    (sideCoreRoots i (if i ∈ T then true else false)) (hSigned.core_relator i _) K hfrac hlong).1
      (hleft i (by omega))
  have hwordOld := ((isMaximalRankOccurrence_iff n r (words T)
    (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2).mp
      (hSigned.side T i).maximal).2.1
  have hwordNew := ((isMaximalRankOccurrence_iff n r (words (T.erase k))
    (signedOcc (T.erase k) i).1 (signedOcc (T.erase k) i).2.1
      (signedOcc (T.erase k) i).2.2).mp (hSigned.side (T.erase k) i).maximal).2.1
  let Q := sideCores i (if i ∈ T then true else false) ++ signedRight T i ++ (signedOcc T i).2.2
  have hwordOld' : (words T).toWord = ((signedOcc T i).1 ++ signedLeft T i) ++ Q := by
    rw [hwordOld, hSigned.core_decomposition T i]
    simp only [Q, List.append_assoc]
  have hwordNew' : (words (T.erase k)).toWord =
      ((signedOcc (T.erase k) i).1 ++ signedLeft (T.erase k) i) ++ Q := by
    rw [hwordNew, hSigned.core_decomposition (T.erase k) i, hown,
      (hstep.after_context hki).1, (hstep.after_context hki).2]
    simp only [Q, List.append_assoc]
  have hwordZ := ((isMaximalRankOccurrence_iff n r (words T) M u R).mp hmax).2.1
  have hlenOld := congrArg List.length hwordOld'
  have hlenZ := congrArg List.length hwordZ
  simp only [List.length_append] at hlenOld hlenZ
  obtain ⟨S, hS, _, hM, hnew⟩ := exists_maximalRankOccurrence_in_common_suffix
    m n hm hn hbound r hprev (words T) (words (T.erase k))
    ((signedOcc T i).1 ++ signedLeft T i)
    ((signedOcc (T.erase k) i).1 ++ signedLeft (T.erase k) i) Q M u R
    hwordOld' hwordNew' hmax (by omega)
  have hSpos : 0 < S.length := List.length_pos_iff.mpr hS
  refine ⟨((signedOcc (T.erase k) i).1 ++ signedLeft (T.erase k) i) ++ S, hnew, ?_, ?_⟩
  · intro j hj
    have hji : j ≤ i := by change j.val ≤ i.val; omega
    have horder := (hSigned.ordered (T.erase k)).monotone hji
    simp only [List.length_append]
    omega
  · intro j hj
    have hkj : k < j := by change k.val < j.val; omega
    have hstepj := rank_certification_signed_toggle_transport hSigned T k j (ne_of_lt hkj)
    simp only [ite_eq_left hk] at hstepj
    have hOldEnd := hmax.end_lt_of_start_lt (words T) M u R
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
      (hSigned.side T j).maximal (hright j hj)
    have hOldJ := congrArg List.length ((isMaximalRankOccurrence_iff n r (words T)
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2).mp
        (hSigned.side T j).maximal).2.1
    have hNewJ := congrArg List.length ((isMaximalRankOccurrence_iff n r (words (T.erase k))
      (signedOcc (T.erase k) j).1 (signedOcc (T.erase k) j).2.1
        (signedOcc (T.erase k) j).2.2).mp (hSigned.side (T.erase k) j).maximal).2.1
    have hNewZ := congrArg List.length ((isMaximalRankOccurrence_iff n r (words (T.erase k))
      (((signedOcc (T.erase k) i).1 ++ signedLeft (T.erase k) i) ++ S) u R).mp hnew).2.1
    rw [(hstepj.after_context hkj).1] at hNewJ
    simp only [List.length_append] at hOldJ hNewJ hNewZ
    exact hnew.start_lt_of_end_lt (words (T.erase k)) _ u R
      (signedOcc (T.erase k) j).1 (signedOcc (T.erase k) j).2.1
      (signedOcc (T.erase k) j).2.2 (hSigned.side (T.erase k) j).maximal
        (by simp only [List.length_append]; omega)

/-- The symmetric corridor transport uses the right boundary's common
prefix and retains the entire maximal body and its left context. -/
theorem rank_certification_corridor_erase_right
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (cut : ℕ) (k i : Fin N) (hk : k ∈ T)
    (hik : i < k) (hicut : i.val = cut)
    (M u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r (words T) M u R)
    (hleft : ∀ j : Fin N, j.val < cut → (signedOcc T j).1.length < M.length)
    (hright : ∀ j : Fin N, cut ≤ j.val → M.length < (signedOcc T j).1.length) :
    ∃ R' : List (Fin m × Bool),
      IsMaximalRankOccurrence n r (words (T.erase k)) M u R' ∧
      (∀ j : Fin N, j.val < cut → (signedOcc (T.erase k) j).1.length < M.length) ∧
      (∀ j : Fin N, cut ≤ j.val → M.length < (signedOcc (T.erase k) j).1.length) := by
  have hne : k ≠ i := (ne_of_lt hik).symm
  have hstep := rank_certification_signed_toggle_transport hSigned T k i hne
  simp only [ite_eq_left hk] at hstep
  have hown : (if i ∈ T.erase k then true else false) = (if i ∈ T then true else false) := by
    have hmem : i ∈ T.erase k ↔ i ∈ T :=
      ⟨Finset.mem_of_mem_erase, fun hi => Finset.mem_erase.mpr ⟨hne.symm, hi⟩⟩
    simp only [hmem]
  obtain ⟨K, hfrac⟩ := hSigned.core_fractional i (if i ∈ T then true else false)
  have hlong : 16 * (sideCoreRoots i (if i ∈ T then true else false)).toWord.length ≤
      (sideCores i (if i ∈ T then true else false)).length := by
    rw [hSigned.core_period_length]
    exact hSigned.core_long i _
  have hcut := (maximal_occurrence_protected_core_cuts m n hm hn hbound r hprev
    (words T) (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
    (signedLeft T i) (sideCores i (if i ∈ T then true else false)) (signedRight T i)
    M u R (hSigned.side T i).maximal hmax (hSigned.core_decomposition T i)
    (sideCoreRoots i (if i ∈ T then true else false)) (hSigned.core_relator i _) K hfrac hlong).2
      (hright i (by omega))
  have hwordOld := ((isMaximalRankOccurrence_iff n r (words T)
    (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2).mp
      (hSigned.side T i).maximal).2.1
  have hwordNew := ((isMaximalRankOccurrence_iff n r (words (T.erase k))
    (signedOcc (T.erase k) i).1 (signedOcc (T.erase k) i).2.1
      (signedOcc (T.erase k) i).2.2).mp (hSigned.side (T.erase k) i).maximal).2.1
  let P := (signedOcc T i).1 ++ signedLeft T i ++ sideCores i (if i ∈ T then true else false)
  have hwordOld' : (words T).toWord = P ++ (signedRight T i ++ (signedOcc T i).2.2) := by
    rw [hwordOld, hSigned.core_decomposition T i]
    simp only [P, List.append_assoc]
  have hwordNew' : (words (T.erase k)).toWord =
      P ++ (signedRight (T.erase k) i ++ (signedOcc (T.erase k) i).2.2) := by
    rw [hwordNew, hSigned.core_decomposition (T.erase k) i, hown,
      (hstep.before_context hik).1, (hstep.before_context hik).2]
    simp only [P, List.append_assoc]
  obtain ⟨S, hS, hP, _, hnew⟩ := exists_maximalRankOccurrence_in_common_prefix
    m n hm hn hbound r hprev (words T) (words (T.erase k)) P
    (signedRight T i ++ (signedOcc T i).2.2)
    (signedRight (T.erase k) i ++ (signedOcc (T.erase k) i).2.2) M u R
    hwordOld' hwordNew' hmax (by simpa only [P, List.length_append] using hcut)
  refine ⟨S ++ (signedRight (T.erase k) i ++ (signedOcc (T.erase k) i).2.2), hnew, ?_, ?_⟩
  · intro j hj
    have hjk : j < k := by change j.val < k.val; omega
    have hstepj := rank_certification_signed_toggle_transport hSigned T k j (ne_of_lt hjk).symm
    simp only [ite_eq_left hk] at hstepj
    simpa only [(hstepj.before_context hjk).1] using hleft j hj
  · intro j hj
    have hSpos : 0 < S.length := List.length_pos_iff.mpr hS
    have hPlen := congrArg List.length hP
    simp only [P, List.length_append] at hPlen
    have hbody := congrArg List.length (hSigned.core_decomposition (T.erase k) i)
    rw [hown] at hbody
    simp only [List.length_append] at hbody
    have hMi : M.length < (signedOcc (T.erase k) i).1.length := by
      apply hnew.start_lt_of_end_lt (words (T.erase k)) M u _
        (signedOcc (T.erase k) i).1 (signedOcc (T.erase k) i).2.1
        (signedOcc (T.erase k) i).2.2 (hSigned.side (T.erase k) i).maximal
      rw [(hstep.before_context hik).2] at hbody
      rw [(hstep.before_context hik).1]
      omega
    have hij : i ≤ j := by change i.val ≤ j.val; omega
    exact lt_of_lt_of_le hMi ((hSigned.ordered (T.erase k)).monotone hij)

/-- Outside the two labels bordering an ordered gap, a processed-label
erasure transports every maximal occurrence in that gap with exactly the
same body. The outside context opposite the erased label is retained. -/
theorem rank_certification_corridor_erase
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (cut : ℕ) (hcut : cut ≤ N) (k : Fin N) (hk : k ∈ T)
    (houtside : k.val + 1 < cut ∨ cut < k.val)
    (M u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r (words T) M u R)
    (hleft : ∀ j : Fin N, j.val < cut → (signedOcc T j).1.length < M.length)
    (hright : ∀ j : Fin N, cut ≤ j.val → M.length < (signedOcc T j).1.length) :
    ∃ M' R' : List (Fin m × Bool),
      IsMaximalRankOccurrence n r (words (T.erase k)) M' u R' ∧
      (∀ j : Fin N, j.val < cut → (signedOcc (T.erase k) j).1.length < M'.length) ∧
      (∀ j : Fin N, cut ≤ j.val → M'.length < (signedOcc (T.erase k) j).1.length) ∧
      (k.val + 1 < cut → R' = R) ∧ (cut < k.val → M' = M) := by
  rcases houtside with hbefore | hafter
  · let i : Fin N := ⟨cut - 1, by omega⟩
    obtain ⟨M', hmax', hleft', hright'⟩ := rank_certification_corridor_erase_left
      hm hn hbound hprev hSigned T cut k i hk (by change k.val < i.val; dsimp [i]; omega)
      (by dsimp [i]; omega) M u R hmax hleft hright
    exact ⟨M', R, hmax', hleft', hright', fun _ => rfl, fun h => by omega⟩
  · let i : Fin N := ⟨cut, by omega⟩
    obtain ⟨R', hmax', hleft', hright'⟩ := rank_certification_corridor_erase_right
      hm hn hbound hprev hSigned T cut k i hk (by change i.val < k.val; dsimp [i]; omega)
      rfl M u R hmax hleft hright
    exact ⟨M, R', hmax', hleft', hright', fun h => by omega, fun _ => rfl⟩

end BurnsideX.Proof
