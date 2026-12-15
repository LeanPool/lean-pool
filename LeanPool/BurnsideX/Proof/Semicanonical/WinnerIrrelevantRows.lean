/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCapEffects

/-! # Noninteraction and the actual profile rows -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Actual signed rows are independent of a noninteracting neighbour.
The OR policy excludes each directed cap effect separately; no geometric
reciprocity or winner decision is needed. -/
theorem rank_winner_certified_irrelevant_rows {m n s N : ℕ}
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {sequence : ℕ → Bool} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words
      familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight) :
    (∀ j, (∀ i, i ⋖ j → ¬interacts i j) → ∀ l own q,
      cost j l own q = cost j false own q) ∧
    (∀ j, (∀ i, j ⋖ i → ¬interacts j i) → ∀ l own q,
      cost j l own q = cost j l own false) := by
  classical
  have hgeom (i j : Fin N) (hcover : i ⋖ j ∨ j ⋖ i) (T : Finset (Fin N))
      (hT : T ⊆ {j}) (hi : i ∉ T)
      (hcap : (signedLeft T j).length ≠ (signedLeft (insert i T) j).length ∨
        (signedRight T j).length ≠ (signedRight (insert i T) j).length) : interacts i j := by
    apply (hPolicy.interaction i j).mpr
    have hne : i ≠ j := by
      rcases hcover with hij | hji
      · exact ne_of_lt hij.lt
      · exact ne_of_gt hji.lt
    refine ⟨hne, T, ?_, Or.inl ?_⟩
    · intro k hk
      exact Finset.mem_insert_of_mem (hT hk)
    · simpa only [ite_eq_right hi] using hcap
  have hsym (i j : Fin N) (hij : interacts i j) : interacts j i := by
    obtain ⟨hne, T, hT, hchange⟩ := (hPolicy.interaction i j).mp hij
    exact (hPolicy.interaction j i).mpr
      ⟨hne.symm, T, by simpa only [Finset.pair_comm] using hT, Or.symm hchange⟩
  constructor
  · intro j hnone l own q
    have hbase : cost j false own false = cost j true own false := by
      by_cases hpre : ∃ i, i ⋖ j
      · by_contra hne
        obtain ⟨i, hij⟩ := hpre
        obtain ⟨T, hT, hi, hcap⟩ := rank_certification_left_row_ne_cap_effect
          hSigned hTables i j hij own hne
        exact hnone i hij (hgeom i j (Or.inl hij) T hT hi hcap)
      · exact hTables.left_boundary j (fun i hi => hpre ⟨i, hi⟩) own false
    cases l with
    | false => rfl
    | true =>
      cases q with
      | false => exact hbase.symm
      | true =>
        have hrectangle := hTables.rectangle j own
        linarith only [hbase, hrectangle]
  · intro j hnone l own q
    have hbase : cost j false own false = cost j false own true := by
      by_cases hnext : ∃ i, j ⋖ i
      · by_contra hne
        obtain ⟨i, hji⟩ := hnext
        obtain ⟨T, hT, hi, hcap⟩ := rank_certification_right_row_ne_cap_effect
          hSigned hTables i j hji own hne
        exact hnone i hji (hsym i j (hgeom i j (Or.inr hji) T hT hi hcap))
      · exact hTables.right_boundary j (fun i hi => hnext ⟨i, hi⟩) false own
    cases q with
    | false => rfl
    | true =>
      cases l with
      | false => exact hbase.symm
      | true =>
        have hrectangle := hTables.rectangle j own
        linarith only [hbase, hrectangle]

/-- Higher: actual noninteraction removes the corresponding bit from the
measure row. This is a scalar consequence of physical occurrence compatibility;
it asserts no independence of a tie frame chosen by minimizing witnesses. -/
theorem rank_winner_irrelevant_profile_rows (m n : ℕ) (_hm : 2 ≤ m) (_hn : Odd n)
    (_hbound : 491 ≤ n) (s : ℕ) (_hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (_hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (_hA : A ∈ canonicalWords n (s - 1))
    (_hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
    (∀ j, (∀ i, i ⋖ j → ¬interacts i j) → ∀ l own q,
      cost j l own q = cost j false own q) ∧
    (∀ j, (∀ i, j ⋖ i → ¬interacts j i) → ∀ l own q,
      cost j l own q = cost j l own false) := by
  exact rank_winner_certified_irrelevant_rows hRun.signed hRun.tables hRun.policy

end BurnsideX.Proof
