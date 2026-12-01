/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.GuardedGapFaces
public import LeanPool.BurnsideX.Proof.Turns.SeparatedGuardRetention
public import LeanPool.BurnsideX.Proof.Semicanonical.ForeignPowerEssentialChains
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedBodyGapLocality

/-! # A foreign power retained through the same two held boundary faces

The right face is taken first.  Its actual incoming left cap leaves all
but the last copy in a literal prefix.  Isolation identifies the unchanged
left mark at that corner.  The second face's actual incoming right cap
then leaves all but the first copy in its supplied outgoing tail.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable
    {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hm hn hbound hs hprev hFamily hSigned

theorem rank_foreign_power_suffix_retained_at_output_cut_after_left_face
    (T : Finset (Fin N)) (i : Fin N) (hi : i ∉ T)
    (a c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (count : ℕ) (hCount : 1 ≤ count) (before retainedTail : List (Fin m × Bool))
    (hSuffixI : (signedOcc T i).2.2 = before ++ (List.replicate count a.toWord).flatten ++
        retainedTail) :
    ∃ P Q : List (Fin m × Bool),
      (words (insert i T)).toWord = P ++ (List.replicate (count - 1) a.toWord).flatten ++ Q ∧
        (signedOcc (insert i T) i).1.length ≤ P.length := by
  classical
  have hAvoid (D : FreeGroup (Fin m)) (hD : IsPowerFreeModulo n (s - 1) 15 D) :
      ¬a.toWord <:+: D.toWord := by
    intro hInfix
    exact (isPowerFreeModulo_iff n (s - 1) 15 D).mp hD c
      (root_properties_of_pow_mem_relators n s (by omega) (by omega) c hc).1
      (relator_not_mem_earlier_of_definition n s (by omega) (by omega) (c ^ n) hc)
      (hMarker.trans hInfix)
  have hiActive : i ∈ Finset.univ \ T := by
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using hi
  have hStage := hFamily.stage (T)
  have hOriginalI := (hSigned.side (T) i).unprocessed hi
  have hFamilySuffix : (familyOcc (T) i).2.2 = before ++
      (List.replicate count a.toWord).flatten ++ retainedTail := by
    simpa only [hOriginalI.1] using hSuffixI
  obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hDiagI⟩ :=
    hSigned.processed_diagram (insert i (T)) i (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert hi] at hDiagI
  obtain ⟨K, hPeriodI⟩ := hStage.fractional i hiActive
  have hOutputI : words (insert i (T)) = rankCanonicalForm n (s - 1)
      (FreeGroup.mk (familyOcc (T) i).1 * (familyRoots (T) i ^ n)⁻¹ *
        FreeGroup.mk (familyOcc (T) i).2.1 * FreeGroup.mk (familyOcc (T) i).2.2) := by
    simpa only [hi, ite_false, hOriginalI.1, hOriginalI.2] using (hSigned.side (T) i).output
  obtain ⟨p₂, q₂, d₁', d₂', d₃', e₁', e₂', e₃', middle', _hLeftTriangle, hRightTriangle,
      _hLeftCut, hRightCut, _hRaw, hOutput, hContainsStart, _hContainsEnd⟩ :=
    exists_full_rank_complement_diagram m n hm hn hbound s (by omega) hprev
      (words (T)) (words (insert i (T))) (familyRoots (T) i)
      hStage.canonical (hStage.relator i hiActive)
      (familyOcc (T) i).1 (familyOcc (T) i).2.1 (familyOcc (T) i).2.2 K
      (hStage.maximal i hiActive) hPeriodI (hStage.sixteen_periods hiActive)
      (hStage.upper_le_n_sub_fortysix hiActive) hOutputI
      p₀ d₀₁ d₀₂ d₀₃ e₀ (signedRoots (insert i (T)) i) middle₀ tail₀
      (signedOcc (insert i (T)) i)
      (by simpa only [hStage.period_length i hiActive] using hDiagI)
  have hOneSplit : (List.replicate count a.toWord).flatten =
      a.toWord ++ (List.replicate (count - 1) a.toWord).flatten := by
    conv_lhs => rw [show count = 1 + (count - 1) by omega, List.replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
  have hCut : e₂'.toWord ++ q₂.toWord = before ++ a.toWord ++ [] ++
      (List.replicate (count - 1) a.toWord).flatten ++ retainedTail := by
    simpa only [hOneSplit, List.append_nil, List.append_assoc] using hRightCut.symm.trans
        hFamilySuffix
  obtain ⟨rest, _hRest, _hNonempty, hQ⟩ := second_guard_retained_after_avoiding_prefix
    e₂'.toWord q₂.toWord before a.toWord [] (List.replicate (count - 1) a.toWord).flatten
      retainedTail hCut (hAvoid e₂' hRightTriangle.free.2.1)
  refine ⟨p₂.toWord ++ d₃'.toWord ++ middle' ++ e₃'.toWord ++ rest, retainedTail, ?_, ?_⟩
  · simpa only [hQ, List.append_nil, List.append_assoc] using hOutput
  · have hPrefixLength : p₂.toWord.length + d₃'.toWord.length ≤
        (p₂.toWord ++ d₃'.toWord ++ middle' ++ e₃'.toWord ++ rest).length := by
      simp only [List.length_append]
      omega
    exact hContainsStart.trans hPrefixLength

end

end BurnsideX.Proof
