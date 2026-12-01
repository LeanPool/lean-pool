/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerComparisonInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPolicyScans
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerIrrelevantRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversionTables

/-! # Literal certification and comparison-policy compatibility

Essential interaction is not cover adjacency. Favorable essential sides must
be certified by actual scans. At an irrelevant direction the source uses the
original bit; only a proved row-independence law allows comparison candidates
to vary it. This module does not identify scalar minima with physical cuts.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: actual certification at an essentially interacting adjacent pair
includes every orientation that is favorable in any local comparison.
The high-scan domination theorem supplies the exclusion after the paper
witness/full-cover traversal correspondence is proved. -/
theorem rank_winner_essential_favorable_sides_certified (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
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
    (∀ j i, i ⋖ j → interacts i j → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedLeft j own) ∧
    (∀ j i, j ⋖ i → interacts j i → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedRight j own) := by
  classical
  have hrows := rank_winner_irrelevant_profile_rows m n hm hn hbound s hs triangles hprev
    A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
    sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
    cost interacts allowedLeft allowedRight minimum corners choice hRun
  have hcover (i j : Fin N) : i.rev ⋖ j.rev ↔ j ⋖ i := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    change N - (i.val + 1) + 1 = N - (j.val + 1) ↔ j.val + 1 = i.val
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hunique {i j k : Fin N} (hij : i ⋖ j) (hik : i ⋖ k) : j = k := by
    apply Fin.ext
    have h₁ := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
    have h₂ := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    omega
  have hrowRight (i k : Fin N) (hik : i ⋖ k) (hnot : ¬interacts i k) :
      ∀ l own q, cost i l own q = cost i l own false := by
    apply hrows.2 i
    intro j hij
    simpa only [hunique hij hik] using hnot
  have hrowLeft (i k : Fin N) (hik : i ⋖ k) (hnot : ¬interacts i k) :
      ∀ l own q, cost k l own q = cost k false own q := by
    apply hrows.1 k
    intro j hjk
    have hji : j = i := by
      apply Fin.ext
      have h₁ := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
      have h₂ := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)
      omega
    simpa only [hji] using hnot
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound (by omega : 0 < s)
    hprevCore hRun.family hRun.signed
  have hTablesInv := rank_certification_measure_tables_inv hRun.tables
  constructor
  · intro j i hij hessential own hfavorable
    have hrowInv (k l : Fin N) (hkl : k ⋖ l)
        (hnot : ¬interacts l.rev k.rev) (q own z : Bool) :
        cost k.rev z own q = cost k.rev false own q :=
      hrowLeft l.rev k.rev ((hcover l k).mpr hkl) hnot z own q
    have hfavorableInv : ∃ l q l' q',
        cost i q own l ≤ cost i q' (!own) l' := by
      obtain ⟨l, q, l', q', h⟩ := hfavorable
      exact ⟨q, l, q', l', h⟩
    obtain ⟨ha, t, g, mask, W, hscan, hedges, hlow⟩ :=
      exists_rank_favorable_essential_right_scan hSignedInv hTablesInv rankCertificationSequence
        rankCertificationSequence_one (fun k l => interacts l.rev k.rev) hrowInv j.rev i.rev
          ((hcover j i).mpr hij) (by simpa only [Fin.rev_rev] using hessential) own
          (by simpa only [Fin.rev_rev] using hfavorableInv)
    apply (hRun.policy.left j own).mpr
    right
    right
    dsimp only
    exact ⟨ha, t, g, mask, W, hscan, hedges, hlow⟩
  · intro j i hji hessential own hfavorable
    obtain ⟨ha, t, g, mask, W, hscan, hedges, hlow⟩ :=
      exists_rank_favorable_essential_right_scan hRun.signed hRun.tables rankCertificationSequence
        rankCertificationSequence_one interacts hrowRight j i hji hessential own hfavorable
    apply (hRun.policy.right j own).mpr
    right
    right
    exact ⟨ha, t, g, mask, W, hscan, hedges, hlow⟩

/-- Enlarge only the comparison policies, keeping the actual minima. A
changed irrelevant bit has identical cost; an actual essential comparison
uses the original certified policy. -/
theorem exists_rank_winner_comparison_of_literal_policies {m n s N : ℕ}
    (A : FreeGroup (Fin m))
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
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hfavorable : (∀ j i, i ⋖ j → interacts i j → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedLeft j own) ∧
    (∀ j i, j ⋖ i → interacts j i → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedRight j own))
    (hrows : (∀ j, (∀ i, i ⋖ j → ¬interacts i j) → ∀ l own q,
      cost j l own q = cost j false own q) ∧
    (∀ j, (∀ i, j ⋖ i → ¬interacts j i) → ∀ l own q,
      cost j l own q = cost j l own false)) :
    ∃ compareLeft compareRight : Fin N → Bool → Prop,
      RankWinnerComparisonPolicyHypotheses N cost minimum compareLeft compareRight := by
  classical
  let compareLeft := fun j own => allowedLeft j own ∨ ∀ i, i ⋖ j → ¬interacts i j
  let compareRight := fun j own => allowedRight j own ∨ ∀ i, j ⋖ i → ¬interacts j i
  refine ⟨compareLeft, compareRight, ?_⟩
  refine { left := ?_, right := ?_, left_boundary := ?_, right_boundary := ?_, minimum_le := ?_ }
  · intro j i hij own hcomparison
    by_cases hno : ∀ k, k ⋖ j → ¬interacts k j
    · exact Or.inr hno
    · have heffect : interacts i j := by
        by_contra hnot
        apply hno
        intro k hkj
        have hki : k = i := by
          apply Fin.ext
          have ha := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
          have hb := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkj)
          omega
        simpa only [hki] using hnot
      exact Or.inl (hfavorable.1 j i hij heffect own hcomparison)
  · intro j i hji own hcomparison
    by_cases hno : ∀ k, j ⋖ k → ¬interacts j k
    · exact Or.inr hno
    · have heffect : interacts j i := by
        by_contra hnot
        apply hno
        intro k hjk
        have hki : k = i := by
          apply Fin.ext
          have ha := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji)
          have hb := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)
          omega
        simpa only [hki] using hnot
      exact Or.inl (hfavorable.2 j i hji heffect own hcomparison)
  · intro j hnone own
    exact Or.inr (fun i hi => False.elim (hnone i hi))
  · intro j hnone own
    exact Or.inr (fun i hi => False.elim (hnone i hi))
  · intro j own p hp
    let l := if (∀ i, i ⋖ j → ¬interacts i j) then false else p.1
    let q := if (∀ i, j ⋖ i → ¬interacts j i) then false else p.2
    have hl : allowedLeft j l := by
      by_cases hno : ∀ i, i ⋖ j → ¬interacts i j
      · apply (hRun.policy.left j l).mpr
        right
        left
        exact ⟨by simp only [l, ite_eq_left hno], hno⟩
      · rw [show l = p.1 by simp only [l, ite_eq_right hno]]
        rcases hp.1 with hallowed | hirrelevant
        · exact hallowed
        · exact False.elim (hno hirrelevant)
    have hq : allowedRight j q := by
      by_cases hno : ∀ i, j ⋖ i → ¬interacts j i
      · apply (hRun.policy.right j q).mpr
        right
        left
        exact ⟨by simp only [q, ite_eq_left hno], hno⟩
      · rw [show q = p.2 by simp only [q, ite_eq_right hno]]
        rcases hp.2 with hallowed | hirrelevant
        · exact hallowed
        · exact False.elim (hno hirrelevant)
    have hlrow : cost j l own q = cost j p.1 own q := by
      by_cases hno : ∀ i, i ⋖ j → ¬interacts i j
      · rw [show l = false by simp only [l, ite_eq_left hno]]
        exact (hrows.1 j hno p.1 own q).symm
      · rw [show l = p.1 by simp only [l, ite_eq_right hno]]
    have hqrow : cost j p.1 own q = cost j p.1 own p.2 := by
      by_cases hno : ∀ i, j ⋖ i → ¬interacts j i
      · rw [show q = false by simp only [q, ite_eq_left hno]]
        exact (hrows.2 j hno p.1 own p.2).symm
      · rw [show q = p.2 by simp only [q, ite_eq_right hno]]
    calc
      cost j (minimum j own).1 own (minimum j own).2 ≤ cost j l own q :=
        hRun.minimum_le j own (l, q) ⟨hl, hq⟩
      _ = cost j p.1 own p.2 := hlrow.trans hqrow

/-- Assemble certified-comparison compatibility from the two mathematical
bridges, preserving the run's actual minima and physical decision. -/
theorem exists_rank_winner_comparison_from_bridges (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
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
    ∃ compareLeft compareRight : Fin N → Bool → Prop,
      RankWinnerComparisonPolicyHypotheses N cost minimum compareLeft compareRight := by
  have hfavorable := rank_winner_essential_favorable_sides_certified
    m n hm hn hbound s hs triangles hprev A hA hsmall N lengths cores coreRoots words familyOcc
        familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
        signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
        corners choice hRun
  have hrows := rank_winner_irrelevant_profile_rows
    m n hm hn hbound s hs triangles hprev A hA hsmall N lengths cores coreRoots words familyOcc
        familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
        signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
        corners choice hRun
  exact exists_rank_winner_comparison_of_literal_policies A lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
      minimum corners choice
    hRun hfavorable hrows

end BurnsideX.Proof
