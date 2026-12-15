/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # Exact reflection of literal certified-side policies -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The endpoint phase used for an inverse root is an involution when the
marked word is inverted too. This is an identity in the existing free group. -/
theorem inverse_rank_root_phase_involutive {m : ℕ}
    (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) :
    (FreeGroup.mk (FreeGroup.invRev u))⁻¹ *
        ((FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)⁻¹ * FreeGroup.mk (FreeGroup.invRev u) = a := by
  simp only [← FreeGroup.inv_mk, mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel, mul_one]

/-- Reversal exchanges the two literal policies, including the actual
scan words, the essential edges and their relative sequence thresholds. -/
theorem rank_winner_certified_policy_inv {m n s N : ℕ}
    (sequence : ℕ → Bool) (lengths : Fin N → ℕ)
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (h : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words signedOcc signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight) :
    let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
      (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    let mirror := fun T : Finset (Fin N) => T.image Fin.rev
    RankWinnerCertifiedPolicyHypotheses m n s N sequence (fun j => lengths j.rev)
      (fun T => (words (mirror T))⁻¹)
      (fun T j => inverseOcc (signedOcc (mirror T) j.rev))
      (fun T j => inverseRoot (signedOcc (mirror T) j.rev).2.1 (signedRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (signedRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (signedLeft (mirror T) j.rev))
      (fun i j => interacts i.rev j.rev)
      (fun j own => allowedRight j.rev own) (fun j own => allowedLeft j.rev own) := by
  classical
  dsimp only
  have hmem (T : Finset (Fin N)) (j : Fin N) : j.rev ∈ T.image Fin.rev ↔ j ∈ T := by
    constructor
    · intro hj
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hj
      exact Fin.rev_injective heq ▸ hi
    · intro hj
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hmirror (T : Finset (Fin N)) : (T.image Fin.rev).image Fin.rev = T := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have htoggle (T : Finset (Fin N)) (i : Fin N) :
      (if i ∈ T then T.erase i else insert i T).image Fin.rev =
        if i.rev ∈ T.image Fin.rev then (T.image Fin.rev).erase i.rev
          else insert i.rev (T.image Fin.rev) := by
    by_cases hi : i ∈ T
    · simp only [ite_eq_left hi, ite_eq_left ((hmem T i).mpr hi),
        Finset.image_erase Fin.rev_injective]
    · simp only [ite_eq_right hi, ite_eq_right (fun h => hi ((hmem T i).mp h)),
        Finset.image_insert]
  have hsym (i j : Fin N) : interacts i j ↔ interacts j i := by
    rw [h.interaction i j, h.interaction j i]
    constructor
    · rintro ⟨hne, T, hsub, hchange⟩
      exact ⟨hne.symm, T, by simpa only [Finset.pair_comm] using hsub, Or.symm hchange⟩
    · rintro ⟨hne, T, hsub, hchange⟩
      exact ⟨hne.symm, T, by simpa only [Finset.pair_comm] using hsub, Or.symm hchange⟩
  have hcover (i j : Fin N) : i.rev ⋖ j.rev ↔ j ⋖ i := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    change N - (i.val + 1) + 1 = N - (j.val + 1) ↔ j.val + 1 = i.val
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hcoverL (i j : Fin N) : i.rev ⋖ j ↔ j.rev ⋖ i := by
    simpa only [Fin.rev_rev] using hcover i j.rev
  have hcoverR (i j : Fin N) : i ⋖ j.rev ↔ j ⋖ i.rev := by
    simpa only [Fin.rev_rev] using hcover i.rev j
  refine { interaction := ?_, right := ?_, left := ?_ }
  · intro i j
    constructor
    · intro hij
      obtain ⟨hne, T, hsub, hchange⟩ := (h.interaction i.rev j.rev).mp hij
      refine ⟨fun heq => hne (congrArg Fin.rev heq), T.image Fin.rev, ?_, ?_⟩
      · simpa only [Finset.image_insert, Finset.image_singleton, Fin.rev_rev] using
          (Finset.image_subset_image (f := Fin.rev) hsub)
      · rcases hchange with hj | hi
        · left
          simpa only [FreeGroup.invRev_length, htoggle, hmirror] using or_comm.mp hj
        · right
          simpa only [FreeGroup.invRev_length, htoggle, hmirror] using or_comm.mp hi
    · rintro ⟨hne, T, hsub, hchange⟩
      apply (h.interaction i.rev j.rev).mpr
      refine ⟨fun heq => hne (Fin.rev_injective heq), T.image Fin.rev, ?_, ?_⟩
      · simpa only [Finset.image_insert, Finset.image_singleton] using
          (Finset.image_subset_image (f := Fin.rev) hsub)
      · rcases hchange with hj | hi
        · left
          simpa only [FreeGroup.invRev_length, htoggle] using or_comm.mp hj
        · right
          simpa only [FreeGroup.invRev_length, htoggle] using or_comm.mp hi
  · intro j own
    rw [h.left j.rev own]
    dsimp only
    simp only [Fin.rev_rev]
    constructor
    · rintro (hnone | ⟨hfalse, hno⟩ | ⟨ha, t, g, mask, W, hscan, hedges, hlow⟩)
      · exact Or.inl (fun k hjk => hnone k.rev ((hcover k j).mpr hjk))
      · refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
        intro k hjk hint
        exact hno k.rev ((hcover k j).mpr hjk) ((hsym _ _).mp hint)
      · refine Or.inr (Or.inr ⟨ha, t, g, mask, W, hscan, ?_, hlow⟩)
        intro i k hik hstart hend
        exact (hsym _ _).mp (hedges i k hik hstart hend)
    · rintro (hnone | ⟨hfalse, hno⟩ | ⟨ha, t, g, mask, W, hscan, hedges, hlow⟩)
      · exact Or.inl (fun k hkj => hnone k.rev ((hcoverR k j).mp hkj))
      · refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
        intro k hkj hint
        apply hno k.rev ((hcoverR k j).mp hkj)
        simpa only [Fin.rev_rev] using (hsym _ _).mp hint
      · refine Or.inr (Or.inr ⟨ha, t, g, mask, W, hscan, ?_, hlow⟩)
        intro i k hik hstart hend
        exact (hsym _ _).mp (hedges i k hik hstart hend)
  · intro j own
    rw [h.right j.rev own]
    dsimp only
    simp only [hmirror, Fin.rev_rev, inv_inv, FreeGroup.invRev_invRev,
      inverse_rank_root_phase_involutive]
    constructor
    · rintro (hnone | ⟨hfalse, hno⟩ | ⟨ha, t, g, mask, W, hscan, hedges, hlow⟩)
      · exact Or.inl (fun k hkj => hnone k.rev ((hcover j k).mpr hkj))
      · refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
        intro k hkj hint
        exact hno k.rev ((hcover j k).mpr hkj) ((hsym _ _).mp hint)
      · refine Or.inr (Or.inr ⟨ha, t, g, mask, W, hscan, ?_, hlow⟩)
        intro i k hik hstart hend
        exact (hsym _ _).mp (hedges i k hik hstart hend)
    · rintro (hnone | ⟨hfalse, hno⟩ | ⟨ha, t, g, mask, W, hscan, hedges, hlow⟩)
      · exact Or.inl (fun k hjk => hnone k.rev ((hcoverL j k).mp hjk))
      · refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
        intro k hjk hint
        have hnot := hno k.rev ((hcoverL j k).mp hjk)
        apply hnot
        simpa only [Fin.rev_rev] using (hsym _ _).mp hint
      · refine Or.inr (Or.inr ⟨ha, t, g, mask, W, hscan, ?_, hlow⟩)
        intro i k hik hstart hend
        exact (hsym _ _).mp (hedges i k hik hstart hend)

end BurnsideX.Proof
