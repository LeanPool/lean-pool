/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ActualCorrectionGapPositions

/-! # Coherent source positions for gaps with two held occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_signed_two_held_gap_with_coherent_source_position
    {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hj : j ∉ T) (hij : i < j)
    (hTargetLong : 47 * (signedRoots T j).toWord.length ≤ (signedOcc T j).2.1.length)
    (hLeftLong : 47 * (signedRoots (insert i T) i).toWord.length ≤
      (signedOcc (insert i T) i).2.1.length)
    (M Gleft G : List (Fin m × Bool))
    (hSourceGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ M)
    (hLeftGap : (signedOcc (insert i T) j).1 =
      (signedOcc (insert i T) i).1 ++ (signedOcc (insert i T) i).2.1 ++ Gleft)
    (hFinalGap : (signedOcc (insert j (insert i T)) j).1 =
      (signedOcc (insert j (insert i T)) i).1 ++
        (signedOcc (insert j (insert i T)) i).2.1 ++ G) :
    ∃ P Z S before after : List (Fin m × Bool),
      M = before ++ Z ++ after ∧ G = P ++ Z ++ S ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: P) ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: S) ∧
      (Z ≠ [] → (words (insert i T)).toWord =
        (signedOcc (insert j (insert i T)) i).1 ++
          (signedOcc (insert j (insert i T)) i).2.1 ++ P ++ Z ++ after ++
            (signedOcc T j).2.1 ++ (signedOcc T j).2.2) := by
  classical
  obtain ⟨P, Zleft, hGleft, hP, hSuffix, hRightBody⟩ :=
    rank_signed_right_gap_has_one_free_cap_and_source_suffix hm hn hbound hs hprev
      hFamily hSigned T i j hi hij hTargetLong M hSourceGap Gleft hLeftGap
  obtain ⟨Zright, S, hG, hPrefix, hS, hLeftBody⟩ :=
    rank_signed_left_gap_has_source_prefix_and_one_free_cap hm hn hbound hs hprev
      hFamily hSigned (insert i T) i j
        (by simp only [Finset.mem_insert]; exact not_or.mpr ⟨hij.ne.symm, hj⟩)
        hij hLeftLong Gleft hLeftGap G hFinalGap
  by_cases hShort : Zright.length ≤ P.length
  · have hZrightP : Zright <+: P := List.prefix_of_prefix_length_le hPrefix
        (by rw [hGleft]; exact List.prefix_append P Zleft) hShort
    refine ⟨Zright, [], S, [], M, ?_, ?_, ?_, hS, ?_⟩
    · simp only [List.nil_append]
    · simpa only [List.append_nil] using hG
    · intro b hb hSub
      exact hP b hb (hSub.trans hZrightP.isInfix)
    · intro h
      exact False.elim (h rfl)
  · have hPPrefix : P <+: Zright := List.prefix_of_prefix_length_le
        (by rw [hGleft]; exact List.prefix_append P Zleft) hPrefix (by omega)
    obtain ⟨Z, hZ⟩ := hPPrefix
    obtain ⟨after, hAfter⟩ := hPrefix
    obtain ⟨before, hBefore⟩ := hSuffix
    have hZleft : Zleft = Z ++ after := by
      apply List.append_cancel_left (as := P)
      simpa only [hGleft, ← hZ, List.append_assoc] using hAfter.symm
    have hRightNonempty : Zright ≠ [] := by
      intro h
      simp only [h, List.length_nil] at hShort
      omega
    have hZNonempty : Z ≠ [] := by
      intro h
      have hLen := congrArg List.length hZ
      simp only [h, List.append_nil] at hLen
      omega
    have hZleftNonempty : Zleft ≠ [] := by
      intro h
      have hLen := congrArg List.length hZleft
      simp only [h, List.length_nil, List.length_append] at hLen
      exact hZNonempty (List.length_eq_zero_iff.mp (by omega))
    have hBodyI := hLeftBody hRightNonempty
    have hBodyJ := hRightBody hZleftNonempty
    have hLeftI := ((hSigned.face (insert i T) j
      (by simp only [Finset.mem_insert]; exact not_or.mpr ⟨hij.ne.symm, hj⟩)
      i hij.ne).before_context hij).1
    have hRightJ := ((hSigned.face T i hi j hij.ne.symm).after_context hij).1
    refine ⟨P, Z, S, before, after, ?_, ?_, hP, hS, ?_⟩
    · simpa only [hZleft, List.append_assoc] using hBefore.symm
    · simpa only [← hZ, List.append_assoc] using hG
    · intro _
      have hWord := ((isMaximalRankOccurrence_iff n s (words (insert i T)) _ _ _).mp
        (hSigned.side (insert i T) j).maximal).2.1
      simpa only [hLeftGap, hGleft, hZleft, hBodyJ, hRightJ, hLeftI, hBodyI,
        List.append_assoc] using hWord

end BurnsideX.Proof
