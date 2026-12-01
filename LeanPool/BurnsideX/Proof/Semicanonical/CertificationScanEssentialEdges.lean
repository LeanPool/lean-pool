/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # An actual continuing scan cannot cross an irrelevant edge -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Once the initial edge is essential, every edge traversed by an actual
scan is essential. A later irrelevant edge would leave its current cost
unchanged, contrary to the strict continuation comparison. -/
theorem rank_certification_scan_essential_edges_of_initial_edge
    {m n s N : ℕ} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (interacts : Fin N → Fin N → Prop)
    (hrows : ∀ i k, i ⋖ k → ¬interacts i k → ∀ l own q,
      cost i l own q = cost i l own false)
    (j : Fin N) {t : ℕ} {ha : j.val + 1 < N} {b : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hscan : RankCertificationScanWordHypotheses m n s N lengths words signedOcc signedRoots
      j.val t ha b threshold g mask W)
    (hfirst : ∀ i, j ⋖ i → interacts j i) :
    ∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k := by
  intro i k hik hji hkt
  have hikVal := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
  by_cases hij : i.val = j.val
  · have hij' : i = j := Fin.ext hij
    subst i
    exact hfirst k hik
  · by_contra hnot
    let q := i.val - j.val
    have hq : 1 ≤ q := by dsimp only [q]; omega
    have hqt : q < t := by dsimp only [q]; omega
    have hi : (⟨j.val + q, by omega⟩ : Fin N) = i :=
      Fin.ext (by dsimp only [q]; omega)
    have hk : (⟨j.val + q + 1, by omega⟩ : Fin N) = k :=
      Fin.ext (by dsimp only [q]; omega)
    have hcross := hscan.rows q hq hqt
    dsimp only at hcross
    rw [hi, hk] at hcross
    have hcurrent := rank_certification_measure_of_choice hTables g i
    have hnext := rank_certification_measure_after_next_choice_toggle hTables g i k hikVal.symm
    rw [← hscan.mask_eq] at hcurrent hnext
    rw [hcurrent, hnext] at hcross
    have heq : cost i (g (i.val - 1)) (g i.val) (g (i.val + 1)) =
        cost i (g (i.val - 1)) (g i.val) (!(g (i.val + 1))) :=
      (hrows i k hik hnot _ _ _).trans (hrows i k hik hnot _ _ _).symm
    exact (not_lt_of_ge hcross.1) (heq.symm ▸ hcross.2)

end BurnsideX.Proof
