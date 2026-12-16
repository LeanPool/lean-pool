/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorErase.Bypass
public import LeanPool.FPPFluctuations.Lattice.CorErase.Costs
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Bounds
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A capped family arrival is determined by the exterior when the cap precedes
every arrival to the refill region. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem corErase_min_arrival_le_of_exterior {k N : ℤ} {B : Set (Vertex 1)}
    {ω ξ : Config 1} (hout : ∀ e ∉ corInternalEdges B, ω e = ξ e)
    (hk : |k| ≤ 1) (hN : 2 ≤ N) {I : Finset ℤ} (hI : I.Nonempty) (G : ℤ → ℝ) (c t : ℝ)
    (hfirst : ∀ z ∈ B, corInStrip k 0 N z → (t : EReal) ≤ corArrival k N (↑I) G c ω z)
    {y : Vertex 1} (hy : corInStrip k 0 N y) :
    min (t : EReal) (corArrival k N (↑I) G c ω y) ≤ corArrival k N (↑I) G c ξ y := by
  obtain ⟨j, _, hj⟩ := corErase_exists_arrival_eq_offer hk hN ω hI G c hy
  let L := min t (G j + c + corEraseDist k N ω (corVtx k 0 j) y)
  have hL : (L : EReal) = min (t : EReal) (corArrival k N (↑I) G c ω y) := by
    rw [hj]
    exact Monotone.map_min (fun _ _ h => EReal.coe_le_coe_iff.mpr h)
  rw [← hL]
  change (L : EReal) ≤ ⨅ i : (↑I : Set ℤ), ((G i + c : ℝ) : EReal) +
    (corTime k 0 N ξ (corVtx k 0 i) y : EReal)
  apply le_iInf
  intro i
  rw [add_comm]
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mp
  rw [← EReal.coe_sub]
  apply corCoarse_le_timeIn_of_forall_walkCost
  intro γ hγ
  rw [← EReal.coe_le_coe_iff, EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real]
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mpr
  rw [add_comm]
  by_cases hv : ∃ z ∈ γ.support, z ∈ B
  · obtain ⟨z, hz, pre, post, heq, hpre⟩ := corErase_exists_first_visit (· ∈ B) γ hv
    have hpres : corWalkIn (corStripEdges k 0 N) pre := fun d hd =>
      hγ d (by rw [← heq, Walk.darts_append]; exact List.mem_append_left _ hd)
    have hzs := corErase_inStrip_of_mem_support (cor_contact_inStrip_left (by omega) (i : ℤ))
      pre hpres pre.end_mem_support
    have hcost : (walkCost ω pre : ℝ≥0∞) ≤ (walkCost ξ γ : ℝ≥0∞) := by
      rw [corErase_walkCost_congr_of_darts hout pre hpre, ← heq, walkCost_append, ENNReal.coe_add]
      exact le_self_add
    rw [hL]
    exact (min_le_left _ _).trans ((hfirst z hz hzs).trans
      ((corArrival_le_offer k N ω G c i.prop z).trans (add_le_add_right
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((corTimeIn_le_walkCost ω hpres).trans hcost))
          _)))
  · have hcost := corErase_walkCost_congr_of_darts hout γ fun d hd h =>
        hv ⟨d.fst, γ.dart_fst_mem_support_of_mem_darts hd, h⟩
    rw [← hcost, hL]
    exact (min_le_right _ _).trans ((corArrival_le_offer k N ω G c i.prop y).trans
      (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hγ)) _))

theorem corErase_cap_arrival_eq_of_exterior {k N : ℤ} {B : Set (Vertex 1)}
    {ω ξ : Config 1} (hout : ∀ e ∉ corInternalEdges B, ω e = ξ e)
    (hk : |k| ≤ 1) (hN : 2 ≤ N) {I : Finset ℤ} (hI : I.Nonempty) (G : ℤ → ℝ) (c t : ℝ)
    (hfirst : ∀ z ∈ B, corInStrip k 0 N z → (t : EReal) ≤ corArrival k N (↑I) G c ω z)
    {y : Vertex 1} (hy : corInStrip k 0 N y) :
    min (t : EReal) (corArrival k N (↑I) G c ξ y) =
      min (t : EReal) (corArrival k N (↑I) G c ω y) := by
  have ha {z : Vertex 1} (hz : corInStrip k 0 N z) :=
    corErase_min_arrival_le_of_exterior hout hk hN hI G c t hfirst hz
  have hb (z) (hz : z ∈ B) (hzs : corInStrip k 0 N z) :
      (t : EReal) ≤ corArrival k N (↑I) G c ξ z :=
    (le_min le_rfl (hfirst z hz hzs)).trans (ha hzs)
  have hc := corErase_min_arrival_le_of_exterior (fun e he => (hout e he).symm) hk hN hI G c t hb hy
  exact le_antisymm (le_min (min_le_left _ _) hc) (le_min (min_le_left _ _) (ha hy))

theorem corErase_strict_of_cap {a b a' b' t : EReal}
    (ha : min t a' = min t a) (hb : min t b' = min t b) (hlt : a < b) (ht : a < t) :
    a' < b' := by
  have h : min t a' < min t b' := by
    rw [ha, hb, min_eq_right ht.le]
    exact lt_min ht hlt
  have ht' : a' < t := by
    by_contra! hge
    rw [min_eq_left hge] at h
    exact h.not_ge (min_le_left _ _)
  rw [min_eq_right ht'.le] at h
  exact h.trans_le (min_le_right _ _)

end FPPLattice
