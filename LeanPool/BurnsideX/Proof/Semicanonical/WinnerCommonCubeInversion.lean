/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonCubeInterface

/-! # Reflection of the same actual common marked cube and its base face -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Reflect both actual cubes and reverse the common-label order. The
endpoint phase agrees with `rank_winner_comparison_data_inv`; the same base
face is reflected, and the two measure-table neighbour axes are exchanged. -/
theorem rank_winner_marked_cube_comparison_inv {m N M K : ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    (h : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords
      signedOcc otherSignedOcc signedRoots otherSignedRoots lengths otherLengths
      cost otherCost oldIndex newIndex baseNew) :
    let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool) =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
      (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    RankWinnerMarkedCubeComparisonHypotheses m N M K
      (fun T => (words (T.image Fin.rev))⁻¹)
      (fun T => (otherWords (T.image Fin.rev))⁻¹)
      (fun T j => inverseOcc (signedOcc (T.image Fin.rev) j.rev))
      (fun T j => inverseOcc (otherSignedOcc (T.image Fin.rev) j.rev))
      (fun T j => inverseRoot (signedOcc (T.image Fin.rev) j.rev).2.1
        (signedRoots (T.image Fin.rev) j.rev))
      (fun T j => inverseRoot (otherSignedOcc (T.image Fin.rev) j.rev).2.1
        (otherSignedRoots (T.image Fin.rev) j.rev))
      (fun j => lengths j.rev) (fun j => otherLengths j.rev)
      (fun j l own q => cost j.rev q own l)
      (fun j l own q => otherCost j.rev q own l)
      (fun k => (oldIndex k.rev).rev) (fun k => (newIndex k.rev).rev)
      (baseNew.image Fin.rev) := by
  classical
  dsimp only
  have hmirror {P : ℕ} (T : Finset (Fin P)) :
      (T.image Fin.rev).image Fin.rev = T := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hImage {P Q : ℕ} (f : Fin P → Fin Q) (T : Finset (Fin P)) :
      (T.image (fun k => (f k.rev).rev)).image Fin.rev =
        (T.image Fin.rev).image f := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev]
  have hNewMask (T : Finset (Fin K)) :
      (baseNew.image Fin.rev ∆ T.image (fun k => (newIndex k.rev).rev)).image Fin.rev =
        baseNew ∆ (T.image Fin.rev).image newIndex := by
    rw [Finset.image_symmDiff _ _ Fin.rev_injective, hmirror, hImage]
  refine {
    old_order := fun i j hij => Fin.rev_lt_rev.mpr
      (h.old_order (Fin.rev_lt_rev.mpr hij))
    new_order := fun i j hij => Fin.rev_lt_rev.mpr
      (h.new_order (Fin.rev_lt_rev.mpr hij))
    base_face := ?_
    corner_words := ?_
    marks := ?_
    roots := ?_
    periods := ?_
    old_marginal := ?_
    new_marginal := ?_ }
  · rcases h.base_face with hempty | ⟨k, hk⟩
    · left
      rw [hempty, Finset.image_empty]
    · right
      refine ⟨k.rev, ?_⟩
      simp only [hk, Finset.image_singleton, Fin.rev_rev]
  · intro T
    simp only [hImage, hNewMask]
    exact congrArg Inv.inv (h.corner_words (T.image Fin.rev))
  · intro T k
    simp only [hImage, hNewMask, Fin.rev_rev]
    rw [h.marks (T.image Fin.rev) k.rev]
  · intro T k
    simp only [hImage, hNewMask, Fin.rev_rev]
    rw [h.marks (T.image Fin.rev) k.rev, h.roots (T.image Fin.rev) k.rev]
  · intro k
    simpa only [Fin.rev_rev] using h.periods k.rev
  · intro p hnot
    have hmissing : ∀ k, oldIndex k ≠ p.rev := by
      intro k hk
      apply hnot k.rev
      simp only [Fin.rev_rev, hk]
    obtain ⟨l, q, hsmall⟩ := h.old_marginal p.rev hmissing
    exact ⟨q, l, hsmall⟩
  · intro p hnot
    have hmissing : ∀ k, newIndex k ≠ p.rev := by
      intro k hk
      apply hnot k.rev
      simp only [Fin.rev_rev, hk]
    obtain ⟨l, q, hsmall⟩ := h.new_marginal p.rev hmissing
    exact ⟨q, l, hsmall⟩

end BurnsideX.Proof
