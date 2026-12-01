/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SignedOrderedMixBound
public import LeanPool.BurnsideX.Proof.Semicanonical.Equivalence
public import LeanPool.BurnsideX.ART.Word.OrderedMaskPath

/-! # A bounded measured connection between two small signed-family masks -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
  {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight :
    Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCert hSigned

/-- The actual left-to-right mask path connects two n/2+46-bounded words
inside the auxiliary n/2+77 band. Every nontrivial step turns the prescribed
signed occurrence of at least sixteen periods. -/
theorem rank_signed_masks_equivalent_of_kappa_bounds
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (S T : Finset (Fin N))
    (hS : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) (words S))
    (hT : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) (words T)) :
    IsSemicanonicalTurnEquivalent n r (words S) (words T) := by
  classical
  obtain ⟨mix, hzero, hlast, hmix, hsteps⟩ := exists_ordered_mask_interpolation S T
  let P := fun X : FreeGroup (Fin m) => X ∈ canonicalWords n (r - 1) ∧
    ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) X
  have hhalf : (63 : ℚ) ≤ (n : ℚ) / 2 := by
    apply (le_div_iff₀ (show (0 : ℚ) < 2 from zero_lt_two)).mpr
    have hcast : ((63 * 2 : ℕ) : ℚ) ≤ n :=
      Nat.cast_le.mpr ((Nat.le_add_right 126 365).trans hbound)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hκ : (109 : ℚ) ≤ (n : ℚ) / 2 + 46 := by
    have hsum : (63 : ℚ) + 46 = 109 := by
      have hcast : ((63 + 46 : ℕ) : ℚ) = ((109 : ℕ) : ℚ) := rfl
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hcast
    exact hsum ▸ add_le_add_left hhalf (46 : ℚ)
  have hsum : (46 : ℚ) + 31 = 77 := by
    have hcast : ((46 + 31 : ℕ) : ℚ) = ((77 : ℕ) : ℚ) := rfl
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hcast
  have hdomain (k : ℕ) : P (words (mix k)) := by
    refine ⟨(hCert.stage (mix k)).canonical, ?_⟩
    have h := not_hasLargeRankPower_ordered_signed_mask_mix hCert hSigned hm hn hbound hr
      hprev hE ((n : ℚ) / 2 + 46) hκ S T (mix k) k (hmix k) hS hT
    simpa only [add_assoc, hsum] using h
  have hstep (k : ℕ) (hk : k < N) :
      Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ IsRankTurnAtLeast n r 15 X Y)
        (words (mix k)) (words (mix (k + 1))) := by
    rcases hsteps k hk with heq | heq
    · rw [heq]
    · let j : Fin N := ⟨k, hk⟩
      have hside := hSigned.side (mix k) j
      obtain ⟨J, hperiod⟩ := hside.fractional
      have hmeasure : (15 : ℚ) * ((signedRoots (mix k) j).toWord.length : ℚ) ≤
          ((signedOcc (mix k) j).2.1.length : ℚ) := by
        have hnat : 15 * (signedRoots (mix k) j).toWord.length ≤
            (signedOcc (mix k) j).2.1.length := by
          rw [hside.period_length]
          have hlow := hside.lower
          omega
        exact_mod_cast hnat
      apply Relation.ReflTransGen.single
      refine ⟨hdomain k, hdomain (k + 1), ?_⟩
      apply (isRankTurnAtLeast_iff n r 15 _ _).mpr
      refine ⟨hside.canonical, (signedOcc (mix k) j).1, (signedOcc (mix k) j).2.1,
        (signedOcc (mix k) j).2.2, signedRoots (mix k) j, J, hside.maximal,
        hside.relator, hperiod, hmeasure, ?_⟩
      rw [heq]
      exact hside.output
  have hprefix : ∀ k, k ≤ N →
      Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ IsRankTurnAtLeast n r 15 X Y)
        (words (mix 0)) (words (mix k)) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hstep k (by omega))
  have hpath := hprefix N le_rfl
  have hstart := hdomain 0
  have hend := hdomain N
  rw [hzero, hlast] at hpath
  rw [hzero] at hstart
  rw [hlast] at hend
  apply (isSemicanonicalTurnEquivalent_iff n r (words S) (words T)).mpr
  simpa only [P] using And.intro hstart (And.intro hend hpath)

end

end BurnsideX.Proof
