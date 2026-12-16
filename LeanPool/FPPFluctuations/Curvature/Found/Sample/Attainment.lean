/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Sample
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Almost sure finiteness of the set of paths of bounded primary cost (pl:241–248). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem found_finite_walk_length_le (n : ℕ) (u : Vertex 1) :
    {q : Σ v, (latticeGraph 1).Walk u v | q.2.length ≤ n}.Finite := by
  induction n generalizing u with
  | zero =>
    apply (Set.finite_singleton (⟨u, SimpleGraph.Walk.nil⟩ :
      Σ v, (latticeGraph 1).Walk u v)).subset
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Set.mem_singleton _
    | cons h q =>
      exact (Nat.not_succ_le_zero _ hp).elim
  | succ n ih =>
    let prepend (a : (latticeGraph 1).neighborSet u)
        (q : Σ v, (latticeGraph 1).Walk a.val v) : Σ v, (latticeGraph 1).Walk u v :=
      ⟨q.1, q.2.cons a.property⟩
    have hfinite : (⋃ a : (latticeGraph 1).neighborSet u,
        prepend a '' {q : Σ v, (latticeGraph 1).Walk a.val v | q.2.length ≤ n}).Finite :=
      Set.finite_iUnion (fun a => (ih a.val).image (prepend a))
    refine ((Set.finite_singleton ⟨u, SimpleGraph.Walk.nil⟩).union hfinite).subset ?_
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Or.inl (Set.mem_singleton _)
    | @cons _ x _ h q =>
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x, h⟩, ⟨⟨_, q⟩, Nat.le_of_succ_le_succ hp, rfl⟩⟩)

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

theorem ae_finite_isPath_walkCost_le (hW : AssumptionW 1 F) :
    ∀ᵐ ω ∂sampleLaw F, ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v |
        q.2.IsPath ∧ walkCost (primaryField ω) q.2 ≤ M}.Finite := by
  let P := (sampleLaw F).map primaryField
  have hP : IsIIDWeights P F := isIIDWeights_map_primaryField F
  have : IsProbabilityMeasure P := Infra.FPP.IsIIDWeights.isProbabilityMeasure hP
  have hp : MeasurePreserving primaryField (sampleLaw F) P := ⟨measurable_primaryField, rfl⟩
  obtain ⟨c₁, c₂, C, hc₁, hc₂, hC, hbound⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  have hsum : Summable (fun n : ℕ => C * Real.exp (-(c₂ * n))) := by
    refine ((Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc₂)).mul_left C).congr ?_
    intro n
    rw [mul_comm (n : ℝ) (-c₂), neg_mul]
  refine hp.quasiMeasurePreserving.ae
    (p := fun ω => ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost ω q.2 ≤ M}.Finite) ?_
  rw [ae_all_iff]
  intro u
  let E (n : ℕ) : Set (Config 1) :=
    {ω | ∃ (v : Vertex 1) (p : (latticeGraph 1).Walk u v), p.IsPath ∧ n ≤ p.length ∧
      (walkCost ω p : ℝ) ≤ c₁ * p.length}
  have hfin : (∑' n, P (E n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hC.le (Real.exp_nonneg _)) hsum]
    exact tsum_le_tsum (hbound P hP u)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨n, hn⟩ := hω.exists
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / c₁)
  refine (found_finite_walk_length_le (max n N) u).subset ?_
  rintro ⟨v, p⟩ ⟨hpath, hcost⟩
  change p.length ≤ max n N
  by_contra! hlong
  have hlen : N < p.length := (le_max_right n N).trans_lt hlong
  have hlarge : (M : ℝ) < c₁ * (p.length : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc₁).mp (hN.trans (by exact_mod_cast hlen))
  exact hn ⟨v, p, hpath, (le_max_left n N).trans hlong.le,
    (NNReal.coe_le_coe.mpr hcost).trans hlarge.le⟩

end FPPCurvature
