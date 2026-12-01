/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ForeignPowerEssentialChains
public import LeanPool.BurnsideX.Proof.Semicanonical.GuardedGapFaces

/-! # An actual prefix cut closed by eight foreign periods

The cut separates actual original labels by their starts. The intrinsic
small-interior hypothesis puts the next label beyond the tested power.
The existing consecutive-cut theorem then retains four aligned periods
in the actual gap, and the existing signed-face theorem closes the edge.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
    familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCert hSigned in
/-- The complete original label cut before a displayed eight-period block
has no essential edge across it. Both endpoints are the actual supplied
family's occurrences; no raw short occurrence is inserted as a label. -/
theorem rank_prefix_cut_closed_by_eight_foreign_periods
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words signedOcc
      signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k)) (hc : c ^ n ∈ relators n s)
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (P Q : List (Fin m × Bool))
    (hWord : A.toWord = P ++ (List.replicate 8 a.toWord).flatten ++ Q)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate 8 a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (K : ℕ)
    (hLeft : ∀ i : Fin N, i.val < K → (familyOcc ∅ i).1.length ≤ P.length)
    (hRight : ∀ i : Fin N, K ≤ i.val → P.length < (familyOcc ∅ i).1.length) :
    ∀ i j : Fin N, i ⋖ j → i.val < K → K ≤ j.val → ¬interacts i j := by
  classical
  intro i j hij hi hj
  have hActive : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hMax : IsMaximalRankOccurrence n s A
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 := by
    simpa only [hCert.source] using (hCert.stage ∅).maximal j hActive
  obtain ⟨J, hPeriod⟩ := (hCert.stage ∅).fractional j hActive
  have hTerminal : P.length + (List.replicate 8 a.toWord).flatten.length ≤
      (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length := by
    by_contra hNot
    have hFactor : (List.replicate 8 a.toWord).flatten <:+: A.toWord := ⟨P, Q, hWord.symm⟩
    have hReduced := FreeGroup.isReduced_toWord.infix hFactor
    have hLocalWord : (FreeGroup.mk (List.replicate 8 a.toWord).flatten).toWord =
        [] ++ (List.replicate 8 a.toWord).flatten ++ [] := by
      rw [FreeGroup.toWord_mk, hReduced.reduce_eq]
      simp only [List.nil_append, List.append_nil]
    obtain ⟨L, R, _, hL, hR, _, _, hLocal⟩ := hMax.in_common_middle
      m n hm hn hbound s hprev A (FreeGroup.mk (List.replicate 8 a.toWord).flatten)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 P Q [] []
      (List.replicate 8 a.toWord).flatten hWord hLocalWord (hRight j hj) (by omega)
    apply hSmall
    refine ⟨L, (familyOcc ∅ j).2.1, R, hL, hR, ?_, familyRoots ∅ j, J,
      (hCert.stage ∅).relator j hActive, hPeriod, ?_⟩
    · simpa only [List.nil_append, List.append_nil] using hLocal
    · simpa only [(hCert.stage ∅).period_length j hActive] using (hCert.original_bounds j).1
  obtain ⟨k, l, G, hkl, hik, hlj, hGap, hPower⟩ :=
    exists_rank_consecutive_boundary_gap_of_foreign_power hm hn hbound hs hprev hCert
      a ha hcan hnot 4 8 (by omega) P Q hWord hSmall i j hij.le (hLeft i hi) hTerminal
  have hCover := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
  have hCover' := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkl)
  have hki : k = i := Fin.ext (by change i.val ≤ k.val at hik; change l.val ≤ j.val at hlj; omega)
  have hlj' : l = j := Fin.ext (by change i.val ≤ k.val at hik; change l.val ≤ j.val at hlj; omega)
  subst k
  subst l
  obtain ⟨before, after, hG⟩ := hPower
  have hZero (v : Fin N) := (hSigned.side ∅ v).unprocessed (by simp)
  exact rank_no_interaction_of_four_foreign_periods_in_actual_gap hCert hSigned
    hm hn hbound hs hprev sequence interacts allowedLeft allowedRight hPolicy i j hij.lt
    a c ha hcan hnot hc hMarker before after
    (by simpa only [(hZero i).1, (hZero j).1, ← hG, List.append_assoc] using hGap)

end

end BurnsideX.Proof
