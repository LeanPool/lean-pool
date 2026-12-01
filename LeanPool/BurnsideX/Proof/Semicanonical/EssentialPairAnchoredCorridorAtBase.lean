/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.EssentialInteractionBoundedBase
public import LeanPool.BurnsideX.Proof.Rank.PeriodicSpanBoundary
public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerCount

/-! # Anchored marker budgets at the actual winner mask

The endpoint labels and their original essential edge are retained at an
actual lambda-bounded signed corner. The right endpoint may have fewer than78
periods. Its END, rather than its START, bounds the corridor.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s Ns : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin Ns → Fin Ns → Prop} [DecidableRel E]
    {lengths : Fin Ns → ℕ} {cores : Fin Ns → List (Fin m × Bool)}
    {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s Ns A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s Ns E lengths words familyOcc
        familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (sequence : ℕ → Bool) (interacts : Fin Ns → Fin Ns → Prop)
    (allowedLeft allowedRight : Fin Ns → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s Ns sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)

variable (base : Finset (Fin Ns))
    (hBase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ))

include hFamily hSigned hm hn hbound hs hprev hPolicy hBase

theorem rank_no_interaction_of_three_guards_and_foreign_tail_at_bounded_base
    (i j : Fin Ns) (hij : i ⋖ j)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (P G T Q : List (Fin m × Bool)) (K : ℕ)
    (hWord : (words base).toWord = P ++ G ++ T ++ Q)
    (hTail : T <:+: (List.replicate K a.toWord).flatten)
    (hLong : 2 * a.toWord.length ≤ T.length)
    (c d e : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (hd : d ^ n ∈ relators n s) (he : e ^ n ∈ relators n s)
    (between₁ between₂ : List (Fin m × Bool))
    (hGuards : (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten <:+: G)
    (hBefore : (signedOcc base i).1.length + (signedOcc base i).2.1.length ≤ P.length)
    (hAfter : (P ++ G ++ T).length ≤
      (signedOcc base j).1.length + (signedOcc base j).2.1.length) : ¬interacts i j := by
  have hWordI := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side base i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp
    (hSigned.side base j).maximal).2.1
  obtain ⟨J, hPeriodJ⟩ := (hSigned.side base j).fractional
  have hRightStart := rank_fractional_occurrence_starts_after_foreign_periodic_span
    m n hm hn hbound s hs hprev a (signedRoots base j) ha hcan hnot
      (hSigned.side base j).relator K J (words base) (P ++ G) T Q
      (signedOcc base j).1 (signedOcc base j).2.1 (signedOcc base j).2.2
      (by simpa only [List.append_assoc] using hWord) hWordJ hTail hLong hPeriodJ
      (by simpa only [List.length_append] using hAfter)
  have hLeftPrefix : (signedOcc base i).1 ++ (signedOcc base i).2.1 <+: (words base).toWord :=
    ⟨(signedOcc base i).2.2, hWordI.symm⟩
  have hRightPrefix : (signedOcc base j).1 <+: (words base).toWord :=
    ⟨(signedOcc base j).2.1 ++ (signedOcc base j).2.2,
      by simpa only [List.append_assoc] using hWordJ.symm⟩
  obtain ⟨actualGap, hGap⟩ := List.prefix_of_prefix_length_le hLeftPrefix hRightPrefix (by
    simp only [List.length_append] at hRightStart ⊢
    omega)
  have hGapWord : (words base).toWord = ((signedOcc base i).1 ++ (signedOcc base i).2.1) ++
      actualGap ++
      ((signedOcc base j).2.1 ++ (signedOcc base j).2.2) := by
    simpa only [← hGap, List.append_assoc] using hWordJ
  have hGInside : G <:+: actualGap := by
    apply isInfix_of_literal_interval_containment (words base).toWord P G (T ++ Q)
      ((signedOcc base i).1 ++ (signedOcc base i).2.1) actualGap
      ((signedOcc base j).2.1 ++ (signedOcc base j).2.2)
      (by simpa only [List.append_assoc] using hWord) hGapWord
    · simpa only [List.length_append] using hBefore
    · have hGapLength := congrArg List.length hGap
      simp only [List.length_append] at hGapLength hRightStart ⊢
      omega
  exact rank_no_essential_interaction_of_three_guards_at_bounded_base
    hFamily hSigned hm hn hbound (by omega) hprev sequence interacts allowedLeft allowedRight
        hPolicy
    base hBase i j hij actualGap hGap.symm c d e hc hd he between₁ between₂
      (hGuards.trans hGInside)

end

end BurnsideX.Proof
