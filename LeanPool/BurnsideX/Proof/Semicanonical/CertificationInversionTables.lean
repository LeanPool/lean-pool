/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface
public import Mathlib.Order.SuccPred.Nat

/-! # Exact inversion of actual certification measure tables -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Literal inversion preserves each measure and exchanges the two
neighbour bits. Thus the original rows themselves, with reversed indices
and exchanged arguments, form the complete inverted measure interface. -/
theorem rank_certification_measure_tables_inv {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost) :
    RankCertificationMeasureTablesHypotheses m n N (fun j => lengths j.rev)
      (fun T j => (FreeGroup.invRev (signedOcc (T.image Fin.rev) j.rev).2.2,
        FreeGroup.invRev (signedOcc (T.image Fin.rev) j.rev).2.1,
        FreeGroup.invRev (signedOcc (T.image Fin.rev) j.rev).1))
      (fun j l own q => cost j.rev q own l) := by
  classical
  have hcover (i j : Fin N) : i.rev ⋖ j.rev ↔ j ⋖ i := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    change N - (i.val + 1) + 1 = N - (j.val + 1) ↔ j.val + 1 = i.val
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hmem (T : Finset (Fin N)) (j : Fin N) : j.rev ∈ T.image Fin.rev ↔ j ∈ T := by
    constructor
    · intro hj
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hj
      exact Fin.rev_injective heq ▸ hi
    · intro hj
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  refine {
    period_pos := fun j => hTables.period_pos j.rev
    represents := ?_
    rectangle := ?_
    left_boundary := ?_
    right_boundary := ?_
    lower := fun j l own q => hTables.lower j.rev q own l
    complement_budget := fun j l q => hTables.complement_budget j.rev q l
    diameter := fun j own l q l' q' => hTables.diameter j.rev own q l q' l'
    coupled_reserve := fun j own l q l' q' k =>
      hTables.coupled_reserve j.rev own q l q' l' k }
  · intro j own T l q hT hleft hright
    have hjnot : j ∉ T := by
      intro hj
      exact (Finset.mem_erase.mp (hT hj)).1 rfl
    have hsub : T.image Fin.rev ⊆ Finset.univ.erase j.rev := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
      intro heq
      subst i
      exact hjnot ((hmem T j).mp hi)
    have hleft' : ∀ i, i ⋖ j.rev → (i ∈ T.image Fin.rev ↔ q = true) := by
      intro i hi
      have hji : j ⋖ i.rev := by
        have h := hcover i.rev j
        rw [Fin.rev_rev] at h
        exact h.mp hi
      have hmi : i ∈ T.image Fin.rev ↔ i.rev ∈ T := by
        simpa only [Fin.rev_rev] using hmem T i.rev
      exact hmi.trans (hright i.rev hji)
    have hright' : ∀ i, j.rev ⋖ i → (i ∈ T.image Fin.rev ↔ l = true) := by
      intro i hi
      have hij : i.rev ⋖ j := by
        have h := hcover j i.rev
        rw [Fin.rev_rev] at h
        exact h.mp hi
      have hmi : i ∈ T.image Fin.rev ↔ i.rev ∈ T := by
        simpa only [Fin.rev_rev] using hmem T i.rev
      exact hmi.trans (hleft i.rev hij)
    have h := hTables.represents j.rev own (T.image Fin.rev) q l hsub hleft' hright'
    cases own <;> simpa using h
  · intro j own
    rw [hTables.rectangle j.rev own, add_comm (cost j.rev true own false)]
  · intro j hnone own q
    apply hTables.right_boundary j.rev ?_ q own
    intro i hi
    have hij : i.rev ⋖ j := by
      have h := hcover j i.rev
      rw [Fin.rev_rev] at h
      exact h.mp hi
    exact hnone i.rev hij
  · intro j hnone l own
    apply hTables.left_boundary j.rev ?_ own l
    intro i hi
    have hji : j ⋖ i.rev := by
      have h := hcover i.rev j
      rw [Fin.rev_rev] at h
      exact h.mp hi
    exact hnone i.rev hji

end BurnsideX.Proof
