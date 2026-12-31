/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Avoid
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! The finite-price candidates and avoiding infimum of the cylinder problem. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph MeasureTheory Set CurvatureVariance.Infra.FPP

/-- Countable candidates for sparse comparison in a cylinder. -/
abbrev CylinderCandidate (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ)
    (h : ℝ) (D : EReal) (φ : ℤ → ℤ → EReal) :=
  {w : (Σ y : ℤ, Σ z : ℤ, (latticeGraph 1).Walk (cutSite L κ y) (cutSite L (κ + m) z)) //
    IsLayeredWalk L κ (κ + m) w.2.2 ∧ w.2.2.IsPath ∧
    (∀ v ∈ w.2.2.support, v ∈ cylinderRegion μ t L m κ h D) ∧ φ w.1 w.2.1 ≠ ⊤}

variable {μ : PtNorm 1} {t : ℝ} {L m : ℕ} {κ : ℤ} {h : ℝ} {D : EReal} {φ : ℤ → ℤ → EReal}

/-- The entry price plus the reduced cost along a cylinder candidate walk. -/
noncomputable def cylinderCandidateCost (w : CylinderCandidate μ t L m κ h D φ) (ω : Config 1) : ℝ
  :=
  (φ w.val.1 w.val.2.1).toReal + reducedCost μ t (deriv (slopeCost μ) t) ω w.val.2.2

theorem cylinder_candidate_cost_measurable (w : CylinderCandidate μ t L m κ h D φ) :
    Measurable (cylinderCandidateCost w) :=
  measurable_const.add ((measurable_walkCost_real w.val.2.2).sub_const _)

theorem cylinder_candidate_ereal_cost (hφ : ∀ a b, φ a b ≠ ⊥)
    (w : CylinderCandidate μ t L m κ h D φ) (ω : Config 1) :
    (cylinderCandidateCost w ω : EReal) =
      φ w.val.1 w.val.2.1 + (reducedCost μ t (deriv (slopeCost μ) t) ω w.val.2.2 : EReal) := by
  rw [cylinderCandidateCost, EReal.coe_add, EReal.coe_toReal w.property.2.2.2 (hφ _ _)]

theorem cylinder_value_le_walk {a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L κ a) (cutSite L (κ + m) b))
    (hl : IsLayeredWalk L κ (κ + m) p) (hr : ∀ v ∈ p.support, v ∈ cylinderRegion μ t L m κ h D)
    (ω : Config 1) :
    cylinderValue μ t L m κ h D φ ω ≤ φ a b + (reducedCost μ t (deriv (slopeCost μ) t) ω p : EReal)
      := by
  unfold cylinderValue
  exact iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le p (iInf_le _ ⟨hl, hr⟩)))

theorem cylinder_value_measurable :
    Measurable (cylinderValue μ t L m κ h D φ) := by
  unfold cylinderValue
  exact Measurable.iInf fun a => Measurable.iInf fun b => Measurable.iInf fun p =>
    Measurable.iInf fun _ => measurable_const.add ((measurable_walkCost_real p).sub_const
      _).coe_real_ereal

theorem cylinder_candidate_minimum {a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L κ a) (cutSite L (κ + m) b))
    (hl : IsLayeredWalk L κ (κ + m) p) (hr : ∀ v ∈ p.support, v ∈ cylinderRegion μ t L m κ h D)
    (ha : φ a b ≠ ⊤) (hφ : ∀ a b, φ a b ≠ ⊥) (ω : Config 1)
    (hmin : φ a b + (reducedCost μ t (deriv (slopeCost μ) t) ω p : EReal) =
      cylinderValue μ t L m κ h D φ ω) :
    (∀ w : CylinderCandidate μ t L m κ h D φ,
      (cylinderValue μ t L m κ h D φ ω).toReal ≤ cylinderCandidateCost w ω) ∧
    ∃ w : CylinderCandidate μ t L m κ h D φ,
      cylinderCandidateCost w ω = (cylinderValue μ t L m κ h D φ ω).toReal := by
  classical
  have hs := p.darts_bypass_sublist_darts
  let w : CylinderCandidate μ t L m κ h D φ :=
    ⟨⟨a, b, p.bypass⟩, ⟨fun d hd => hl.1 d (hs.subset hd), hl.2.sublist (hs.map _)⟩,
      p.bypass_isPath, fun _ hv => hr _ (p.support_bypass_subset_support hv), ha⟩
  have hc : cylinderValue μ t L m κ h D φ ω = (cylinderCandidateCost w ω : EReal) := by
    rw [cylinder_candidate_ereal_cost hφ]
    refine le_antisymm (cylinder_value_le_walk _ w.property.1 w.property.2.2.1 ω) ?_
    rw [← hmin]
    exact add_le_add_right (EReal.coe_le_coe_iff.mpr (sub_le_sub_right
      (NNReal.coe_le_coe.mpr (walkCost_bypass_le ω p)) _)) _
  refine ⟨fun v => ?_, ⟨w, by rw [hc, EReal.toReal_coe]⟩⟩
  rw [hc, EReal.toReal_coe, ← EReal.coe_le_coe_iff, ← hc, cylinder_candidate_ereal_cost hφ]
  exact cylinder_value_le_walk _ v.property.1 v.property.2.2.1 ω

theorem cylinder_test_candidate_slack (hφ : ∀ a b, φ a b ≠ ⊥)
    (w : CylinderCandidate μ t L m κ h D φ) {H v : ℝ} {ω : Config 1}
    (htest : IsCylinderTestWalk μ t L m κ h D φ H v ω w.val.2.2)
    (hmin : ∃ k : CylinderCandidate μ t L m κ h D φ,
      (cylinderCandidateCost k ω : EReal) = cylinderValue μ t L m κ h D φ ω) :
    cylinderCandidateCost w ω ≤ (cylinderValue μ t L m κ h D φ ω).toReal + v * scaleR μ (m * L) t
      := by
  obtain ⟨k, hk⟩ := hmin
  have ht := htest.2.2.2.2.1
  rwa [← cylinder_candidate_ereal_cost hφ w ω, ← hk, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← EReal.toReal_coe (cylinderCandidateCost k ω), hk] at ht

theorem cylinder_erase_test (hL : 1 ≤ L) {a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L κ a) (cutSite L (κ + m) b))
    {H v : ℝ} {ω : Config 1} (htest : IsCylinderTestWalk μ t L m κ h D φ H v ω p) :
    ∃ w : CylinderCandidate μ t L m κ h D φ,
      IsCylinderTestWalk μ t L m κ h D φ H v ω w.val.2.2 ∧
      walkEdgeSet w.val.2.2 ⊆ walkEdgeSet p ∧
      ∀ c : ℤ, κ ≤ c → c ≤ κ + m → walkCutHeight L c w.val.2.2 = walkCutHeight L c p := by
  obtain ⟨q, hq, hpath, hsupp, he, hc, hh⟩ :=
    cylinder_walk_erase hL (Int.le_add_of_nonneg_right (Int.natCast_nonneg m)) p htest.1
  obtain ⟨_, hr, ht, hb, hv, hconf, hcost⟩ := htest
  have hred : reducedCost μ t (deriv (slopeCost μ) t) ω q ≤
      reducedCost μ t (deriv (slopeCost μ) t) ω p :=
    sub_le_sub_right (NNReal.coe_le_coe.mpr (hc ω)) _
  let w : CylinderCandidate μ t L m κ h D φ :=
    ⟨⟨a, b, q⟩, hq, hpath, fun x hx => hr x (hsupp hx), ht⟩
  have hsv := (add_le_add_right (EReal.coe_le_coe_iff.mpr hred) (φ a b)).trans hv
  exact ⟨w, ⟨hq, w.property.2.2.1, ht, hb, hsv, fun x hx => hconf x (hsupp hx), hred.trans hcost⟩,
      he, hh⟩

end FPPCurvature
