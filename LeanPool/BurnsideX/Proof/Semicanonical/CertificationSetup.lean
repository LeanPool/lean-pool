/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LongFamilyEnumeration
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedFamily
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCoupledReserve
public import Mathlib.Order.SuccPred.Nat

/-! # Complete certification data for an arbitrary μ-bounded canonical word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every μ-bounded preceding-rank canonical word has a complete ordered
long-occurrence family, coherent signed words, and actual quantitative measure
tables. All these data are constructed from preceding ranks; none is assumed
as an extra hypothesis of the main theorem. -/
theorem exists_rank_certification_setup (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hbounded : ¬HasLargeRankPower n r ((n : ℚ) - 122) A) :
    ∃ N : ℕ,
    let E := fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val
    ∃ lengths : Fin N → ℕ,
    ∃ cores : Fin N → List (Fin m × Bool), ∃ coreRoots : Fin N → FreeGroup (Fin m),
    ∃ words : Finset (Fin N) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideCores : Fin N → Bool → List (Fin m × Bool),
    ∃ sideCoreRoots : Fin N → Bool → FreeGroup (Fin m),
    ∃ cost : Fin N → Bool → Bool → Bool → ℚ,
      RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
        words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots ∧
      RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots ∧
      RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost := by
  obtain ⟨N, occ, roots, hordered, hdata, hcomplete⟩ :=
    exists_ordered_mu_rank_family n r hbound hr A hbounded
  let E := fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val
  have hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i := by
    intro i j
    simp only [E, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  obtain ⟨cores, coreRoots, words, familyOcc, familyRoots, familyLeft, familyRight,
      sideOcc, sideRoots, hCert⟩ :=
    exists_rank_certification_family m n hm hn hbound r hr hprev A hA N occ roots
      hdata hordered hcomplete E hE
  obtain ⟨signedOcc, signedRoots, signedLeft, signedRight, sideCores, sideCoreRoots, hSigned⟩ :=
    exists_rank_certification_signed_family m n hm hn hbound r hr hprev hCert
  obtain ⟨cost, hTables⟩ := exists_rank_certification_measure_tables hSigned hE (by omega) hr
    (fun _ => rank_certification_coupled_row_reserve hm hn hbound hr hprev hCert hSigned)
  exact ⟨N, (fun i => (roots i).toWord.length), cores, coreRoots, words,
    familyOcc, familyRoots, familyLeft, familyRight, sideOcc, sideRoots,
    signedOcc, signedRoots, signedLeft, signedRight, sideCores, sideCoreRoots, cost,
    hCert, hSigned, hTables⟩

end BurnsideX.Proof
