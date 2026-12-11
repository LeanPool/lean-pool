/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedPathOrder
import Mathlib.Tactic

/-!
# Order of paths calibrated by recovering cocycles

Recovering cocycles in southeast order have ordered selected paths when they use the same tie
rule. Each calibrated ray lies between its two tie-rule paths, as used in Theorem 3.5(f) and (h)
of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann LPP.GeodesicGeometry

namespace LPP.NoThreeGeodesics

private theorem ray_fst_le_of_no_crossing
    (u : Lattice) (π ρ : ℕ → Lattice)
    (hπ : IsUpRightRay π) (hρ : IsUpRightRay ρ)
    (hπStart : π 0 = u) (hρStart : ρ 0 = u)
    (hNoCross : ∀ n, π n = ρ n →
      π (n + 1) = π n + (1, 0) → ρ (n + 1) = ρ n + (1, 0))
    (n : ℕ) : (π n).1 ≤ (ρ n).1 := by
  induction n with
  | zero => rw [hπStart, hρStart]
  | succ n ih =>
      -- On a common level, equal first coordinates identify a common vertex.
      have hπLevel := hπ.level n
      have hρLevel := hρ.level n
      rw [hπStart] at hπLevel
      rw [hρStart] at hρLevel
      by_cases hEq : (π n).1 = (ρ n).1
      · have hVertex : π n = ρ n := Prod.ext hEq (by omega)
        rcases hπ n with hEast | hNorth
        · have hNext := hNoCross n hVertex hEast
          rw [hEast, hNext, hVertex]
        · rcases hρ n with hEast' | hNorth'
          · rw [hNorth, hEast', hVertex]
            simp only [Prod.fst_add]
            omega
          · rw [hNorth, hNorth', hVertex]
      · -- Distinct ordered lattice vertices cannot cross in one unit step.
        rcases hπ n with hπStep | hπStep <;>
          rcases hρ n with hρStep | hρStep <;>
          rw [hπStep, hρStep] <;>
          simp only [Prod.fst_add] <;> omega

private theorem signed_path_ray
    (B : LatticeField) (tieEast : Bool) (u : Lattice) :
    IsUpRightRay (signedCocyclePath B tieEast u) := by
  intro n
  simpa only [signedCocyclePath_eq_iterate, Function.iterate_succ_apply'] using
    signedCocycleSuccessor_step B tieEast
      ((signedCocycleSuccessor B tieEast)^[n] u)

private theorem signed_path_succ
    (B : LatticeField) (tieEast : Bool) (u : Lattice) (n : ℕ) :
    signedCocyclePath B tieEast u (n + 1) =
      signedCocycleSuccessor B tieEast (signedCocyclePath B tieEast u n) := by
  simp only [signedCocyclePath_eq_iterate, Function.iterate_succ_apply']

/--
Recovering fields in southeast order have ordered selected paths with the same tie rule. The
common-vertex recovery argument is used in the proofs of Theorem 3.5(f) and (h).
-/
theorem recovering_signedCocyclePath_fst_le
    (ω : WeightEnvironment) (B C : LatticeField)
    (hB : recoversEnvironment ω B) (hC : recoversEnvironment ω C)
    (hOrder : cocycleSoutheastLE B C) (tieEast : Bool) (u : Lattice) (n : ℕ) :
    (signedCocyclePath B tieEast u n).1 ≤
      (signedCocyclePath C tieEast u n).1 := by
  apply ray_fst_le_of_no_crossing u _ _
    (signed_path_ray B tieEast u) (signed_path_ray C tieEast u)
    (by simp only [signedCocyclePath_eq_iterate, Function.iterate_zero_apply])
    (by simp only [signedCocyclePath_eq_iterate, Function.iterate_zero_apply])
  intro k hVertex hEast
  rw [signed_path_succ, hVertex] at hEast
  rw [signed_path_succ]
  let x := signedCocyclePath C tieEast u k
  change signedCocycleSuccessor B tieEast x = x + (1, 0) at hEast
  change signedCocycleSuccessor C tieEast x = x + (1, 0)
  by_contra hNotEast
  have hNorth := (signedCocycleSuccessor_step C tieEast x).resolve_left hNotEast
  -- Opposite steps at a common vertex force ties in both recovering fields.
  have hBCal := signedCocycleSuccessor_calibrated ω B hB tieEast x
  have hCCal := signedCocycleSuccessor_calibrated ω C hC tieEast x
  rw [hEast] at hBCal
  rw [hNorth] at hCCal
  have hCTie : C x (x + (1, 0)) = ω x :=
    le_antisymm ((hOrder x).1.trans hBCal.le)
      ((hC x).symm.trans_le (min_le_left _ _))
  have hBTie : B x (x + (0, 1)) = ω x :=
    le_antisymm ((hOrder x).2.trans hCCal.le)
      ((hB x).symm.trans_le (min_le_right _ _))
  -- Both paths must therefore take their common prescribed tie step.
  have hTest := (signedCocycleSuccessor_eq_east_iff B tieEast x).mp hEast
  cases tieEast with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hBCal, hBTie, lt_self_iff_false] at hTest
  | true =>
      apply hNotEast
      apply (signedCocycleSuccessor_eq_east_iff C true x).mpr
      simp only [↓reduceIte, hCTie, hCCal, le_refl]

/--
Every calibrated ray lies between the north-tie and east-tie paths of its own recovering field,
by the common-vertex argument in the proof of Theorem 3.5(f).
-/
theorem calibrated_ray_between_recovering_paths
    (ω : WeightEnvironment) (B : LatticeField)
    (hB : recoversEnvironment ω B) (u : Lattice) (π : ℕ → Lattice)
    (hRay : IsUpRightRay π) (hStart : π 0 = u)
    (hCal : ∀ n, B (π n) (π (n + 1)) = ω (π n)) (n : ℕ) :
    (signedCocyclePath B false u n).1 ≤ (π n).1 ∧
      (π n).1 ≤ (signedCocyclePath B true u n).1 := by
  constructor
  · apply ray_fst_le_of_no_crossing u _ _ (signed_path_ray B false u) hRay rfl hStart
    intro k hVertex hEast
    rw [signed_path_succ, hVertex] at hEast
    have hStrict := (signedCocycleSuccessor_eq_east_iff B false (π k)).mp hEast
    change B (π k) (π k + (1, 0)) < B (π k) (π k + (0, 1)) at hStrict
    rcases hRay k with hπEast | hπNorth
    · exact hπEast
    · -- A north calibrated edge rules out the strict east choice.
      have hNorth := hCal k
      rw [hπNorth] at hNorth
      have hLower := (hB (π k)).symm.trans_le (min_le_left _ _)
      exact False.elim (not_lt_of_ge (hNorth ▸ hLower) hStrict)
  · apply ray_fst_le_of_no_crossing u _ _ hRay (signed_path_ray B true u) hStart rfl
    intro k hVertex hEast
    rw [signed_path_succ, ← hVertex]
    apply (signedCocycleSuccessor_eq_east_iff B true (π k)).mpr
    -- An east calibrated edge is minimal, so the east-tie path takes it.
    have hEastCal := hCal k
    rw [hEast] at hEastCal
    change B (π k) (π k + (1, 0)) ≤ B (π k) (π k + (0, 1))
    exact hEastCal.trans_le ((hB (π k)).symm.trans_le (min_le_right _ _))

end LPP.NoThreeGeodesics
