/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Locality and independence of the failure counts in Lemma `usable`. -/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Metric

namespace FPPFluctuations.Usable

open BoundJ

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- All tests in a group are determined by this annulus. -/
noncomputable def usableTestAnnulus (z : Pt 1) (j : ℕ) : Set (Pt 1) :=
  annulus z ((2 : ℝ) ^ j / 2) (4 * (2 : ℝ) ^ j)

private theorem annulus_eq_diff (z : Pt 1) (a b : ℝ) :
    annulus z a b = closedBall z b \ ball z a := by
  ext x
  simp only [annulus, mem_ofPred_eq, mem_sdiff, mem_closedBall, mem_ball, not_lt, and_comm]

private theorem usable_annulus_frontier_null (z : Pt 1) (a b : ℝ) :
    volume (frontier (annulus z a b)) = 0 := by
  rw [annulus_eq_diff, sdiff_eq_compl_inter]
  apply measure_mono_null (frontier_inter_subset _ _)
  rw [frontier_compl]
  have hc : volume (frontier (closedBall z b)) = 0 :=
    measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume z b)
  have ho : volume (frontier (ball z a)) = 0 :=
    measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume z a)
  exact measure_union_null (measure_mono_null inter_subset_left ho)
    (measure_mono_null inter_subset_right hc)

private theorem usable_testAnnulus_disjoint (z : Pt 1) {i j : ℕ} (hij : i + 4 ≤ j) :
    Disjoint (usableTestAnnulus z i) (usableTestAnnulus z j) := by
  have hp : (2 : ℝ) ^ (i + 4) ≤ 2 ^ j :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone hij
  rw [pow_add] at hp
  norm_num at hp
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hi := hx.2
  have hj := hy.1
  have hpos : 0 < (2 : ℝ) ^ i := by positivity
  linarith only [hi, hj, hp, hpos]

theorem usable_iIndepFun_of_annuli (X : Setting 1) (z : Pt 1) (J : Finset ℕ)
    (N : ℕ → X.Ω → ℕ) (hN : ∀ j ∈ J, Measurable[X.info (usableTestAnnulus z j)] (N j))
    (r : ℕ) :
    iIndepFun (fun j : {j : ℕ // j ∈ J ∧ j % 4 = r} => N j) X.P := by
  let ι := {j : ℕ // j ∈ J ∧ j % 4 = r}
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (X.iIndep_info ι (fun j => usableTestAnnulus z j)
    (fun j => by
      unfold usableTestAnnulus
      rw [annulus_eq_diff]
      exact measurableSet_closedBall.diff measurableSet_ball)
    (fun j => usable_annulus_frontier_null z _ _) ?_)
    (fun j => (hN j j.property.1).comap_le)
  intro i j hij
  have hne : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
  have hmod : (i : ℕ) % 4 = (j : ℕ) % 4 := i.property.2.trans j.property.2.symm
  have hgap : (i : ℕ) + 4 ≤ j ∨ (j : ℕ) + 4 ≤ i := by omega
  have hd : Disjoint (usableTestAnnulus z i) (usableTestAnnulus z j) :=
    hgap.elim (usable_testAnnulus_disjoint z) (fun h => (usable_testAnnulus_disjoint z h).symm)
  exact hd.mono interior_subset interior_subset

end FPPFluctuations.Usable
