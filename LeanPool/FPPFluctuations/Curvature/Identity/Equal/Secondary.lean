/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Data.Set.Finite.Lattice

/-! Positive secondary costs ensure attainment among the prefixes and suffixes
that realize a finite primary array value. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP
open scoped NNReal

private theorem equal_finite_walk_length_le (n : ℕ) (u : Vertex 1) :
    {q : Σ v, (latticeGraph 1).Walk u v | q.2.length ≤ n}.Finite := by
  induction n generalizing u with
  | zero =>
    apply (Set.finite_singleton (⟨u, Walk.nil⟩ :
      Σ v, (latticeGraph 1).Walk u v)).subset
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Set.mem_singleton _
    | cons h q => exact (Nat.not_succ_le_zero _ hp).elim
  | succ n ih =>
    let prepend (a : (latticeGraph 1).neighborSet u)
        (q : Σ v, (latticeGraph 1).Walk a.val v) : Σ v, (latticeGraph 1).Walk u v :=
      ⟨q.1, q.2.cons a.property⟩
    have hfinite : (⋃ a : (latticeGraph 1).neighborSet u,
        prepend a '' {q : Σ v, (latticeGraph 1).Walk a.val v | q.2.length ≤ n}).Finite :=
      Set.finite_iUnion (fun a => (ih a.val).image (prepend a))
    refine ((Set.finite_singleton ⟨u, Walk.nil⟩).union hfinite).subset ?_
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Or.inl (Set.mem_singleton _)
    | @cons _ x _ h q =>
      exact Or.inr (mem_iUnion.mpr ⟨⟨x, h⟩, ⟨⟨_, q⟩, Nat.le_of_succ_le_succ hp, rfl⟩⟩)

private theorem equal_length_le_walkCost (σ : Config 1) (hσ : ∀ e, 1 ≤ σ e)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : (p.length : ℝ≥0) ≤ walkCost σ p := by
  induction p with
  | nil => simp only [Walk.length_nil, Nat.cast_zero, walkCost, Walk.darts_nil,
      List.map_nil, List.sum_nil, le_refl]
  | cons h p ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, walkCost_cons, add_comm]
    exact add_le_add (hσ ⟨_, h⟩) ih

private theorem equal_exists_least_secondary (σ : Config 1) (hσ : ∀ e, 1 ≤ σ e) (u : Vertex 1)
    (S : Set (Σ v, (latticeGraph 1).Walk u v)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ q ∈ S, walkCost σ p.2 ≤ walkCost σ q.2 := by
  obtain ⟨p₀, hp₀⟩ := hS
  let T := {p ∈ S | walkCost σ p.2 ≤ walkCost σ p₀.2}
  obtain ⟨n, hn⟩ := exists_nat_ge (walkCost σ p₀.2)
  have hsub : T ⊆ {p : Σ v, (latticeGraph 1).Walk u v | p.2.length ≤ n} := by
    intro p hp
    exact_mod_cast (equal_length_le_walkCost σ hσ p.2).trans (hp.2.trans hn)
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image T (fun q => walkCost σ q.2)
    ((equal_finite_walk_length_le n u).subset hsub) ⟨p₀, hp₀, le_rfl⟩
  refine ⟨p, hp.1, fun q hq => ?_⟩
  by_cases h : walkCost σ q.2 ≤ walkCost σ p₀.2
  · exact hmin q ⟨hq, h⟩
  · exact hp.2.trans (le_of_not_ge h)

theorem equal_secArrival_attain (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : RSample) (hσ : ∀ e, 1 ≤ secondaryField ω e) (c : ℕ) (y : ℤ)
    (ht : secArrival μ t L pr J ω c y ≠ ⊤) :
    ∃ (x : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 x) (cutSite L c y)),
      IsLayeredWalk L 0 c p ∧
      arrival μ t L pr J (primaryField ω) 0 x + (kernelCost μ t (primaryField ω) p : EReal) =
        arrival μ t L pr J (primaryField ω) c y ∧
      secArrival μ t L pr J ω c y = ((walkCost (secondaryField ω) p : ℝ) : EReal) := by
  let P (x : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 x) (cutSite L c y)) :=
    IsLayeredWalk L 0 c p ∧
      arrival μ t L pr J (primaryField ω) 0 x + (kernelCost μ t (primaryField ω) p : EReal) =
        arrival μ t L pr J (primaryField ω) c y
  let S : Set (Σ v, (latticeGraph 1).Walk (cutSite L c y) v) :=
    {q | ∃ (x : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 x) (cutSite L c y)),
      P x p ∧ q = ⟨cutSite L 0 x, p.reverse⟩}
  have hlt : secArrival μ t L pr J ω c y < ⊤ := lt_top_iff_ne_top.mpr ht
  rw [secArrival] at hlt
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp hlt
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp hx
  obtain ⟨hp, _⟩ := iInf_lt_iff.mp hp
  obtain ⟨q, hq, hmin⟩ := equal_exists_least_secondary (secondaryField ω) hσ _ S
    ⟨⟨_, p.reverse⟩, x, p, hp, rfl⟩
  obtain ⟨x, p, hp, rfl⟩ := hq
  refine ⟨x, p, hp.1, hp.2, ?_⟩
  unfold secArrival
  refine (iInf_le_of_le x (iInf₂_le p hp)).antisymm (le_iInf fun x' => le_iInf₂ fun q hq => ?_)
  have he := hmin ⟨_, q.reverse⟩ ⟨x', q, hq, rfl⟩
  simp only [walkCost_reverse] at he
  exact EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr he)

theorem equal_secContinuation_attain (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : RSample) (hσ : ∀ e, 1 ≤ secondaryField ω e) (c : ℕ) (y : ℤ)
    (ht : secContinuation μ t L pr ω c y ≠ ⊤) :
    ∃ (w : ℤ) (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m w)),
      IsLayeredWalk L c pr.m q ∧
      (kernelCost μ t (primaryField ω) q : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal) =
        continuation μ t L pr (primaryField ω) c y ∧
      secContinuation μ t L pr ω c y = ((walkCost (secondaryField ω) q : ℝ) : EReal) := by
  let P (w : ℤ) (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m w)) :=
    IsLayeredWalk L c pr.m q ∧
      (kernelCost μ t (primaryField ω) q : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal) =
        continuation μ t L pr (primaryField ω) c y
  let S : Set (Σ v, (latticeGraph 1).Walk (cutSite L c y) v) :=
    {p | ∃ (w : ℤ) (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m w)),
      P w q ∧ p = ⟨cutSite L pr.m w, q⟩}
  have hlt : secContinuation μ t L pr ω c y < ⊤ := lt_top_iff_ne_top.mpr ht
  rw [secContinuation] at hlt
  obtain ⟨w, hw⟩ := iInf_lt_iff.mp hlt
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp hw
  obtain ⟨hq, _⟩ := iInf_lt_iff.mp hq
  obtain ⟨p, hp, hmin⟩ := equal_exists_least_secondary (secondaryField ω) hσ _ S
    ⟨⟨_, q⟩, w, q, hq, rfl⟩
  obtain ⟨w, q, hq, rfl⟩ := hp
  refine ⟨w, q, hq.1, hq.2, ?_⟩
  unfold secContinuation
  refine (iInf_le_of_le w (iInf₂_le q hq)).antisymm (le_iInf fun w' => le_iInf₂ fun q' hq' => ?_)
  exact EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr (hmin ⟨_, q'⟩ ⟨w', q', hq', rfl⟩))

end FPPCurvature
