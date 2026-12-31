/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorActivate.Defs
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
import LeanPool.FPPFluctuations.Lattice.CorActivate.Middle
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorContact.Prefixes
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Opposite late strict prefixes would give disjoint cheap crossings. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corActivate_min_arrival_of_no_pair {μ : PtNorm 1} {k N : ℤ} (hk : |k| ≤ 1) (hN : 0 ≤ N)
    {x : Vertex 1} {r s : ℕ} (hrs : r ≤ s) {h u saving margin optimum allowance cutoff : ℝ}
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hmargin : allowance + 3 * u + 2 * h ≤ margin)
    (hsaving : margin < saving)
    {B : Set (Vertex 1)} (hB : B ⊆ corBox k x r) {ω ξ : Config 1}
    (hout : ∀ e ∈ corStripEdges k 0 N \ corInternalEdges (corBox k x r), ω e = ξ e)
    (hω : corFineUpper μ k N x r u ω)
    (hξ : corFineLower μ k N x r s h (corInternalEdges B) ξ)
    (hsep : ∀ a ∈ B, ∀ b ∈ B, ∀ v ∈ B, ∀ w : Vertex 1, corRadius k (w - x) = r →
      μ.val (point (b - a)) < μ.val (point (w - v)) - h)
    (hno : ξ ∉ corCheapPair μ (corFillEdges k N x r) B (saving - margin))
    {S T : Finset ℤ} {G H f : ℤ → ℝ} {c : ℝ}
    (hopt : ∀ a : Bool, ∀ i j : ℤ, (if a then i ∈ S else i ∈ T) →
      ∀ p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j),
        corWalkIn (corStripEdges k 0 N) p →
        optimum ≤ (if a then G i else H i + c) + (walkCost ω p : ℝ) + f j)
    (hexit : ∀ v ∈ B, ∀ (j : ℤ) (δ : (latticeGraph 1).Walk v (corVtx k N j)),
      corWalkIn (corStripEdges k 0 N) δ →
      optimum - saving + allowance - cutoff ≤ (walkCost ξ δ : ℝ) + f j)
    {v w : Vertex 1}
    (hv : corRouteThroughStrict k N S T G H f c ξ v true
      ((optimum - saving + allowance : ℝ) : EReal))
    (hw : corRouteThroughStrict k N S T G H f c ξ w false
      ((optimum - saving + allowance : ℝ) : EReal)) :
    min (corArrivalMin k N (↑S) (↑T) G H c ξ v)
      (corArrivalMin k N (↑S) (↑T) G H c ξ w) ≤ (cutoff : EReal) := by
  classical
  by_contra! h
  have hcross (a : Bool) {v : Vertex 1}
      (hv : corRouteThroughStrict k N S T G H f c ξ v a
        ((optimum - saving + allowance : ℝ) : EReal))
      (hvLate : (cutoff : EReal) < corArrivalMin k N (↑S) (↑T) G H c ξ v) :
      ∃ (s t : B) (γ : (latticeGraph 1).Walk s.val t.val),
        γ.IsPath ∧ corWalkIn (corFillEdges k N x r) γ ∧
        (∀ e ∈ γ.edges, ∀ z ∈ e,
          if a then corArrival k N (↑S) G 0 ξ z < corArrival k N (↑T) H c ξ z
          else corArrival k N (↑T) H c ξ z < corArrival k N (↑S) G 0 ξ z) ∧
        (walkCost ξ γ : ℝ) ≤ μ.val (point (t.val - s.val)) - (saving - margin) := by
    obtain ⟨i, j, α, δ, hα, hδ, hi, hlabel, hpref, hbudget⟩ := hv
    let offer := if a then G i else H i + c
    change ((offer + (walkCost ξ α : ℝ) : ℝ) : EReal) = _ at hpref
    rw [← hpref, ← EReal.coe_add, EReal.coe_le_coe_iff] at hbudget
    rw [← hpref, EReal.coe_lt_coe_iff] at hvLate
    have hδAvoid : ∀ z ∈ δ.support, z ∉ B := by
      intro z hz hzB
      let tail := δ.dropUntil z hz
      have ht : corWalkIn (corStripEdges k 0 N) tail :=
        fun d hd => hδ d (δ.darts_dropUntil_subset_darts hz hd)
      have hc : walkCost ξ tail ≤ walkCost ξ δ := by
        conv_rhs => rw [← δ.take_spec hz, walkCost_append]
        exact le_add_self
      linarith only [hbudget, hvLate, hexit z hzB j tail ht, NNReal.coe_le_coe.mpr hc]
    have hroute : offer + (walkCost ξ (α.append δ) : ℝ) + f j ≤
        optimum - saving + allowance := by
      simpa only [walkCost_append, NNReal.coe_add, add_assoc] using hbudget
    obtain ⟨s, t, γ, hγ, hγin, hsub, hc⟩ := corActivate_middle_of_route hk hrs hh hu
      hmargin hsaving hB hout hω hξ hsep (cor_contact_inStrip_left hN i) α δ hα hδ hδAvoid
      (hopt a i j hi) hroute
    refine ⟨s, t, γ, hγ, hγin, ?_, hc⟩
    intro e he z hz
    have hzs := Walk.mem_support_of_mem_edges (hsub he) hz
    cases a
    · simp only [Bool.false_eq_true, ite_false] at hi hlabel ⊢
      rw [corArrivalMin, min_eq_right hlabel.le] at hpref
      apply corArrival_lt_corArrival_of_mem_support k N ξ H G c 0 hi α hα _ hlabel hzs
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add]
      exact hpref
    · simp only [ite_true] at hi hlabel ⊢
      rw [corArrivalMin, min_eq_left hlabel.le] at hpref
      apply corArrival_lt_corArrival_of_mem_support k N ξ G H 0 c hi α hα _ hlabel hzs
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, add_zero]
      exact hpref
  obtain ⟨a, b, γ, hγ, hγin, htype, hcost⟩ := hcross true hv (h.trans_le (min_le_left _ _))
  obtain ⟨a', b', δ, hδ, hδin, htype', hcost'⟩ := hcross false hw (h.trans_le (min_le_right _ _))
  refine hno ⟨a, b, a', b', γ, δ, hγ, hδ, hγin, hδin, ?_, hcost, hcost'⟩
  intro e he he'
  induction e using Sym2.inductionOn with
  | _ z z' =>
    exact (htype _ he z (Sym2.mem_mk_left _ _)).not_gt
      (htype' _ he' z (Sym2.mem_mk_left _ _))

end FPPLattice
