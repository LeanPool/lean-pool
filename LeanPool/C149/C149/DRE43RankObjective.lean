/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalPhysicalObjective
public import LeanPool.C149.C149.ScalarSupportMax
public import LeanPool.C149.C149.EndpointPlaneObjective
public import LeanPool.C149.C149.DRE43PlaneObjective
public import LeanPool.C149.C149.HelperPlaneRank
public import LeanPool.C149.RankCountEnvelope
public import Mathlib.Tactic

/-! C149/C003-B DRE43 physical rank-stratified upper support, not sharpness. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE43RankObjective
open C149.DRE43LocalPhysicalObjective C149.ScalarSupportMax
open C149.EndpointPlaneObjective C149.DRE43PlaneObjective
open C149.HelperPlaneRank C149.HelperPlaneWhitening
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C149DRE43RankCount

variable {N : ℕ} {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}

/-- The local support bound for the plane indexed by i, selected by its degree. -/
def localUpper (d : PairedNormalForm P) (i : Fin N)
    (alpha beta A S : ℝ) : ℝ :=
  (if degree d i=0 then (1:ℝ) else 0)*beta*A +
  (if degree d i=1 then (1:ℝ) else 0)*S +
  (if degree d i=2 then (1:ℝ) else 0)*alpha*A

theorem localUpper_sum (d : PairedNormalForm P)
    (alpha beta A S : ℝ) :
    (∑ i : Fin N, localUpper d i alpha beta A S) =
      planeValue (count d 0) (count d 1) (count d 2)
        alpha beta A S := by
  simp only [localUpper, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hc (j : ℕ) :
      (∑ i : Fin N, if degree d i=j then (1:ℝ) else 0) =
      (count d j : ℝ) := by
    simp [count]
  rw [hc 0, hc 1, hc 2]
  rfl

theorem local_scalar_eq_source (p q c alpha beta lambda z : ℝ) :
    scalarSupport p q c alpha beta lambda z =
      supportObjective p q c alpha beta lambda z := by
  rw [supportObjective_eq_source_formula]
  rfl

theorem actual_plane_le_localUpper {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c alpha beta lambda : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hba : alpha ≤ beta) (hla : lambda ≤ 1 - c ^ 2)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) :
    planeObjective (repeatedHelper N p q) (planeProjection d i)
      c alpha beta lambda F W ≤
      localUpper d i alpha beta (1-c^2-lambda)
        (supportMax p q c alpha beta lambda hp hq hpq1 hc hc1) / (N:ℝ) := by
  let S := supportMax p q c alpha beta lambda hp hq hpq1 hc hc1
  have hS : ∀ z, 4*p*q≤z → z≤1 →
      scalarSupport p q c alpha beta lambda z≤S := by
    intro z hz0 hz1
    rw [local_scalar_eq_source]
    exact objective_le_supportMax p q c alpha beta lambda
      hp hq hpq1 hc hc1 z ⟨hz0,hz1⟩
  by_cases hd0 : degree d i=0
  · rw [actual_zero_plane_objective hN p q hp hq hpq1
      F W hF hW hComp d i hd0 c alpha beta lambda hc hc1]
    simp [localUpper, hd0]
  by_cases hd1 : degree d i=1
  · have hloc := actual_plane_objective_le_support_bound
      hN p q hp hq hqp hpq1 c alpha beta lambda S
      hc hc1 hba hla hS F W hF hW hComp d i hd1
    simpa [localUpper, hd0, hd1, S] using hloc
  have hd2 : degree d i=2 := by
    have hle := degree_le_two d i
    omega
  rw [actual_two_plane_objective hN p q hp hq hpq1
      F W hF hW hComp d i hd2 c alpha beta lambda hc hc1]
  simp [localUpper, hd2]

end C149.DRE43RankObjective
