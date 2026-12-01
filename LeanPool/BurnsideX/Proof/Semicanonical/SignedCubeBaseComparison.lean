/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SignedComplementMarkUniqueness
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleTransport
public import LeanPool.BurnsideX.ART.Word.ShiftedMaskToggle

/-! # Comparing actual signed cubes from a common marked base corner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Propagate one full marked identification through a restricted signed
cube. Every non-own mark is fixed by its retained outside context; the own
mark uses the separately stated inverse-diagram uniqueness obligation. -/
theorem rank_signed_cubes_eq_of_marked_base {m n r N M : ℕ}
    {E : Fin N → Fin N → Prop} {otherE : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hother : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (hupper : ∀ T i, i ∉ T → (familyOcc T i).2.1.length ≤
      (n - 46) * (familyRoots T i).toWord.length)
    (hotherUpper : ∀ T i, i ∉ T → (otherFamilyOcc T i).2.1.length ≤
      (n - 46) * (otherFamilyRoots T i).toWord.length)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g)
    (base : Finset (Fin N)) (otherBase : Finset (Fin M))
    (hsource : words base = otherWords otherBase)
    (hinitial : ∀ j, signedOcc base (f j) = otherSignedOcc otherBase (g j) ∧
      signedRoots base (f j) = otherSignedRoots otherBase (g j)) :
    ∀ T : Finset (Fin K),
      words (base ∆ T.image f) = otherWords (otherBase ∆ T.image g) ∧
      ∀ j, signedOcc (base ∆ T.image f) (f j) =
          otherSignedOcc (otherBase ∆ T.image g) (g j) ∧
        signedRoots (base ∆ T.image f) (f j) =
          otherSignedRoots (otherBase ∆ T.image g) (g j) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    simpa [Finset.symmDiff_def] using And.intro hsource hinitial
  | @insert i T hi ih =>
    have htoggle := toggle_shifted_image_eq f hf.injective base T i hi
    have htoggle' := toggle_shifted_image_eq g hg.injective otherBase T i hi
    have hside := h.side (base ∆ T.image f) (f i)
    have hside' := hother.side (otherBase ∆ T.image g) (g i)
    have hword : words (base ∆ (insert i T).image f) =
        otherWords (otherBase ∆ (insert i T).image g) := by
      rw [← htoggle, ← htoggle', hside.output, hside'.output, (ih.2 i).1, (ih.2 i).2]
    refine ⟨hword, ?_⟩
    intro j
    by_cases hji : j = i
    · subst j
      have hown := rank_signed_complement_data_eq_of_same_side h hother hupper hotherUpper hm hn
          hbound hr hprev
        (base ∆ T.image f) (otherBase ∆ T.image g) (f i) (g i)
        ih.1 (ih.2 i).1 (ih.2 i).2
      simpa only [htoggle, htoggle'] using hown
    · have hstep := rank_certification_signed_toggle_transport h
        (base ∆ T.image f) (f i) (f j) (fun heq => hji (hf.injective heq).symm)
      have hstep' := rank_certification_signed_toggle_transport hother
        (otherBase ∆ T.image g) (g i) (g j) (fun heq => hji (hg.injective heq).symm)
      rw [htoggle] at hstep
      rw [htoggle'] at hstep'
      have hjSide := h.side (base ∆ (insert i T).image f) (f j)
      have hjSide' := hother.side (otherBase ∆ (insert i T).image g) (g j)
      obtain ⟨L, hL⟩ := hjSide.fractional
      obtain ⟨J, hJ⟩ := hjSide'.fractional
      apply maximal_rank_occurrence_data_eq_of_common_context n r (by omega) hr
        (words (base ∆ (insert i T).image f))
        (signedOcc (base ∆ (insert i T).image f) (f j))
        (otherSignedOcc (otherBase ∆ (insert i T).image g) (g j))
        (signedRoots (base ∆ (insert i T).image f) (f j))
        (otherSignedRoots (otherBase ∆ (insert i T).image g) (g j)) L J
        hjSide.maximal (by simpa only [hword] using hjSide'.maximal)
        hjSide.relator hjSide'.relator hL hJ
        (by simpa only [hjSide.period_length] using hjSide.lower)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact Or.inl ((hstep.before_context (hf hlt)).1.trans
          ((congrArg (fun t => t.1) (ih.2 j).1).trans
            (hstep'.before_context (hg hlt)).1.symm))
      · exact Or.inr ((hstep.after_context (hf hgt)).1.trans
          ((congrArg (fun t => t.2.2) (ih.2 j).1).trans
            (hstep'.after_context (hg hgt)).1.symm))

end BurnsideX.Proof
