/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorErase.Geometry
public import LeanPool.FPPFluctuations.Lattice.CorErase.Early
import LeanPool.FPPFluctuations.Lattice.CorContact.Prefixes
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A strict incoming prefix from a distant start reaches a shell before
any competitive route can enter the resampled box. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corErase_prefix_survives {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    {ω ξ : Config 1} {p x : Vertex 1} {s b : ℕ} {I J : Finset ℤ}
    (hI : I.Nonempty) (hJ : J.Nonempty) (G H : ℤ → ℝ) (c d t : ℝ)
    {i : ℤ} (hi : i ∈ I)
    (γ : (latticeGraph 1).Walk (corVtx k 0 i) x) (hγ : corWalkIn (corStripEdges k 0 N) γ)
    (hmin : ((G i + c + (walkCost ω γ : ℝ) : ℝ) : EReal) = corArrival k N (↑I) G c ω x)
    (hstrict : corArrival k N (↑I) G c ω x < corArrival k N (↑J) H d ω x)
    (hnear : x ∈ corBox k p b) (hfar : b ≤ corRadius k (corVtx k 0 i - p))
    (hout : ∀ e ∉ corInternalEdges (corBox k p s), ω e = ξ e)
    (hfirst : ∀ z ∈ corBox k p s, corInStrip k 0 N z →
      (t : EReal) ≤ min (corArrival k N (↑I) G c ω z) (corArrival k N (↑J) H d ω z))
    (hlate : ∀ z, corInStrip k 0 N z → corRadius k (z - p) = b →
      corArrival k N (↑I) G c ω x < ((t + corEraseDist k N ω z x : ℝ) : EReal)) :
    ∃ z, corInStrip k 0 N z ∧ z ∈ corBox k p b ∧
      corArrival k N (↑I) G c ξ z < corArrival k N (↑J) H d ξ z := by
  classical
  obtain ⟨z, hz, hzb⟩ := corErase_crosses_radius hk γ.reverse hnear hfar
  rw [Walk.support_reverse, List.mem_reverse] at hz
  have hzs := corErase_inStrip_of_mem_support (cor_contact_inStrip_left (by omega) i) γ hγ hz
  have hxs := corErase_inStrip_of_mem_support (cor_contact_inStrip_left (by omega) i)
    γ hγ γ.end_mem_support
  let pre := γ.takeUntil z hz
  let post := γ.dropUntil z hz
  have hpre : corWalkIn (corStripEdges k 0 N) pre := fun e he =>
    hγ e (γ.darts_takeUntil_subset_darts hz he)
  have hpost : corWalkIn (corStripEdges k 0 N) post := fun e he =>
    hγ e (γ.darts_dropUntil_subset_darts hz he)
  have hcost : (walkCost ω pre : ℝ) + (walkCost ω post : ℝ) = walkCost ω γ := by
    exact_mod_cast (show walkCost ω pre + walkCost ω post = walkCost ω γ by
      rw [← walkCost_append]
      exact congrArg (walkCost ω) (γ.take_spec hz))
  have hsuf := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hpost)
  change (corTime k 0 N ω z x : EReal) ≤ ((walkCost ω post : ℝ≥0∞) : EReal) at hsuf
  rw [← corErase_dist_coe hk hN ω hzs hxs,
    EReal.coe_nnreal_eq_coe_real, EReal.coe_le_coe_iff] at hsuf
  have ht := hlate z hzs hzb
  rw [← hmin, EReal.coe_lt_coe_iff] at ht
  have hzval := corErase_arrival_le_offer hk hN ω G c hi hzs
  have hpreCost := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hpre)
  change (corTime k 0 N ω (corVtx k 0 i) z : EReal) ≤ ((walkCost ω pre : ℝ≥0∞) : EReal) at hpreCost
  rw [← corErase_dist_coe hk hN ω (cor_contact_inStrip_left (by omega) i) hzs,
    EReal.coe_nnreal_eq_coe_real, EReal.coe_le_coe_iff] at hpreCost
  have hzt : corArrival k N (↑I) G c ω z < (t : EReal) :=
    hzval.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith only [ht, hsuf, hcost, hpreCost]))
  have hmin' := hmin
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real] at hmin'
  have hzStrict := corArrival_lt_corArrival_of_mem_support k N ω G H c d hi γ hγ
    hmin' hstrict hz
  refine ⟨z, hzs, hzb.le, corErase_strict_of_cap ?_ ?_ hzStrict hzt⟩
  · exact corErase_cap_arrival_eq_of_exterior hout hk hN hI G c t
      (fun q hq hqs => (hfirst q hq hqs).trans (min_le_left _ _)) hzs
  · exact corErase_cap_arrival_eq_of_exterior hout hk hN hJ H d t
      (fun q hq hqs => (hfirst q hq hqs).trans (min_le_right _ _)) hzs

end FPPLattice
