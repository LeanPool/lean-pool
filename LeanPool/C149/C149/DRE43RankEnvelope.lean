/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43RankObjective
public import LeanPool.C149.C149.DRE43RateSupport
public import LeanPool.C149.C149.ProjectionPlaneNormalForm
public import Mathlib.Tactic

/-! C149/C003-B DRE43 actual complex physical rank-stratified upper bound.
No source sharpness or all-input optimizer assertion is made. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE43RankEnvelope
open C149.DRE43RankObjective C149.DRE43PlaneObjective
open C149.HelperPlaneRank C149.HelperPlaneWhitening
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C149.ScalarSupportMax C149DRE43RankCount

/-- The actual completed physical objective obeys the source rank envelope.
The paired normal form is constructible from the physical whitened projection. -/
theorem actual_objective_le_rankEnvelope {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c alpha beta lambda : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hba : alpha ≤ beta) (hla : lambda ≤ 1 - c ^ 2)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W)) :
    C149.DRE43Completion.objective (repeatedHelper N p q)
      c alpha beta lambda F W ≤
      rankEnvelope N W.rank alpha beta (1-c^2-lambda)
        (supportMax p q c alpha beta lambda hp hq hpq1 hc hc1) := by
  let S := supportMax p q c alpha beta lambda hp hq hpq1 hc hc1
  have hgap : (alpha+beta)*(1-c^2-lambda)≤2*S := by
    have h := (supportMax_rank_premises p q c alpha beta lambda
      hp hq hqp.le hpq1 hc hc1 hba (by simpa [aValue] using hla)).1
    simpa [S, aValue] using h
  have hcounts := actual_frame_rank_count N hN p q hp hq W hW d
  have hloc (i : Fin N) := actual_plane_le_localUpper
    hN p q hp hq hqp hpq1 c alpha beta lambda hc hc1 hba hla
    F W hF hW hComp d i
  rw [repeatedHelper_objective_eq_actual_plane_sum
    (repeatedHelper N p q) d F W hF hW c alpha beta lambda hc hc1]
  calc
    (∑ i : Fin N, planeObjective (repeatedHelper N p q)
      (planeProjection d i) c alpha beta lambda F W)
      ≤ ∑ i : Fin N,
        localUpper d i alpha beta (1-c^2-lambda) S / (N:ℝ) :=
          Finset.sum_le_sum (fun i _ => hloc i)
    _ = (∑ i : Fin N,
          localUpper d i alpha beta (1-c^2-lambda) S)/(N:ℝ) := by
          rw [Finset.sum_div]
    _ = planeValue (count d 0) (count d 1) (count d 2)
          alpha beta (1-c^2-lambda) S/(N:ℝ) := by
          rw [localUpper_sum]
    _ ≤ rankEnvelope N W.rank alpha beta (1-c^2-lambda) S :=
          plane_value_le_rank_envelope alpha beta (1-c^2-lambda) S
            hN hcounts.1 hcounts.2 hgap

end C149.DRE43RankEnvelope
