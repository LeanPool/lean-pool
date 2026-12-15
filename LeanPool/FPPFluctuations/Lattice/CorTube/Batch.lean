/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorTube.Geometry
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.CorTube.Regional
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorChart.Tube
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import Mathlib.Algebra.BigOperators.Pi
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Concatenation of a batch of segment copies in a box of controlled radius. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corTube_internalEdges_mono {B D : Set (Vertex 1)} (h : B ⊆ D) :
    corInternalEdges B ⊆ corInternalEdges D :=
  fun _ he w hw => h (he w hw)

theorem corTube_measure_cheapPath_mono {P : Measure (Config 1)} {A B : Set (Edge 1)}
    {u v : Vertex 1} {s t : ℝ} (hAB : A ⊆ B) (hst : s ≤ t) :
    P (corCheapPath A u v s) ≤ P (corCheapPath B u v t) :=
  measure_mono (fun _ ⟨p, hp, him, hc⟩ => ⟨p, hp, him.mono hAB, hc.trans hst⟩)

theorem corTube_measure_cheapPath_self (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (A : Set (Edge 1)) (x : Vertex 1) : P (corCheapPath A x x 0) = 1 := by
  have he : corCheapPath A x x 0 = univ := eq_univ_of_forall fun _ =>
    ⟨.nil, SimpleGraph.Walk.IsPath.nil, corWalkIn.nil _ _, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  rw [he, measure_univ]

/-- Add one segment to a batch using a box that contains the shifted box for the remaining copies.
-/
theorem corTube_measure_batch {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {k : ℤ} {m q : ℕ} (u : Fin q → Vertex 1) (hu : ∀ i, u i ∈ corBox k 0 m)
    (t : Fin q → ℝ) (a : Fin q → ℕ) (x : Vertex 1) :
    (∏ i, P (corTubeSegment k m 0 (u i) (t i)) ^ a i) ≤
      P (corCheapPath (corInternalEdges (corBox k x (((∑ i, a i) + 1) * m)))
        x (x + corTubePosition u a) (∑ i, (a i : ℝ) * t i)) := by
  classical
  let p (i : Fin q) := P (corTubeSegment k m 0 (u i) (t i))
  generalize hs : (∑ i, a i) = N
  induction N using Nat.strong_induction_on generalizing a x with
  | ind N ih =>
    by_cases hz : ∀ i, a i = 0
    · simp [hz, corTubePosition, corTube_measure_cheapPath_self]
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      let d : Fin q → ℕ := Pi.single i 1
      let b : Fin q → ℕ := a - d
      have ha : a = d + b := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [d, b]
          omega
        · simp [b, d, Pi.single_eq_of_ne hj]
      have hparts : N = (∑ j, b j) + 1 := by
        calc
          N = ∑ j, a j := hs.symm
          _ = (∑ j, b j) + 1 := by
            simp only [ha, Pi.add_apply, Finset.sum_add_distrib]
            simp [d, add_comm]
      have hrec := ih (∑ j, b j) (by omega) b (x + u i) rfl
      let A := corInternalEdges (corBox k x m)
      let B := corInternalEdges (corBox k (x + u i) (((∑ j, b j) + 1) * m))
      let D := corInternalEdges (corBox k x ((N + 1) * m))
      have hA : A ⊆ D := corTube_internalEdges_mono (corCoarse_box_mono (by
        rw [Nat.add_mul, one_mul]; exact Nat.le_add_left _ _))
      have hB : B ⊆ D := by
        apply corTube_internalEdges_mono
        intro y hy
        have h := corCoarse_radius_sub_le_add k x (x + u i) y
        have hd : corRadius k (x + u i - x) ≤ m := by
          simpa only [add_sub_cancel_left, corBox, Set.mem_ofPred_eq, sub_zero] using hu i
        have hh : corRadius k (y - (x + u i)) ≤ ((∑ j, b j) + 1) * m := hy
        change corRadius k (y - x) ≤ (N + 1) * m
        rw [hparts, Nat.add_mul, one_mul]
        exact h.trans (add_le_add hh hd)
      have hdpos : corTubePosition u d = u i := by
        simp [corTubePosition, d, Pi.single_apply, ite_smul]
      have hpos : x + corTubePosition u a = x + u i + corTubePosition u b := by
        rw [ha, corTube_position_add, hdpos, add_assoc]
      have hdprod : ∏ j, p j ^ d j = p i := by
        simp [d, Pi.single_apply]
      have hprod : ∏ j, p j ^ a j = p i * ∏ j, p j ^ b j := by
        simp only [ha, Pi.add_apply, pow_add, Finset.prod_mul_distrib, hdprod]
      have hdcost : ∑ j, (d j : ℝ) * t j = t i := by
        simp [d, Pi.single_apply, apply_ite Nat.cast, ite_mul]
      have hcost : ∑ j, (a j : ℝ) * t j = t i + ∑ j, (b j : ℝ) * t j := by
        simp only [ha, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, hdcost]
      change (∏ j, p j ^ a j) ≤ _
      rw [hpos, hprod, hcost]
      have hmul : p i * (∏ j, p j ^ b j) ≤
          p i * P (corCheapPath B (x + u i) (x + u i + corTubePosition u b)
            (∑ j, (b j : ℝ) * t j)) := by gcongr
      refine hmul.trans ?_
      dsimp only [p]
      rw [← measure_corTubeSegment_translate hP k m x (u i) (t i)]
      exact measure_corTube_cheapPath_append hP hA hB _ _ _ _ _

end FPPLattice
