/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.ArrayValues
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.WindowExchange

/-! Exact window array identities from the paired splices (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

/-- If the left-window lexicographic optimizers share a band edge after alignment, and the
weights agree on the exchanged pieces, both arrival arrays match up to additive constants. -/
theorem splice_match_arrivals (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pe pf : LayerProblem) (J : Cls) (ω τ : RSample) {ce cf : ℕ}
    (hce₀ : 1 ≤ ce) (hce : ce ≤ pe.m) (hcf₀ : 1 ≤ cf) (hcf : cf ≤ pf.m)
    (k v : ℤ) (hc : (cf : ℤ) + k = ce) (W : Set ℤ)
    (hA : ArraysAttained μ t L pe ω) (hB : ArraysAttained μ t L pf τ) :
    let a := fun y => arrival μ t L pe J (primaryField ω) ce (y + v)
    let b := arrival μ t L pf J (primaryField τ) cf
    let a₂ := fun y => secArrival μ t L pe J ω ce (y + v)
    let b₂ := secArrival μ t L pf J τ cf
    (∀ y ∈ W, ∀ z ∈ W, ∀ (u u' : ℤ)
      (p : (latticeGraph 1).Walk (cutSite L 0 u) (cutSite L ce (y + v)))
      (q : (latticeGraph 1).Walk (cutSite L 0 u') (cutSite L cf z)),
      IsLayeredWalk L 0 ce p → IsLayeredWalk L 0 cf q →
      arrival μ t L pe J (primaryField ω) 0 u + (kernelCost μ t (primaryField ω) p : EReal) = a y →
      arrival μ t L pf J (primaryField τ) 0 u' + (kernelCost μ t (primaryField τ) q : EReal) = b z →
      ∃ x ∈ walkEdgeSet p, x ∈ walkEdgeSet (upperShiftWalk k v q) ∧
        ∀ x' : Edge 1, (x' ∈ walkEdgeSet p ∨ x' ∈ walkEdgeSet (upperShiftWalk k v q)) →
          layerOf L x ≤ layerOf L x' → layerOf L x' < (ce : ℤ) →
          primaryField ω x' = translate (-(vtx (k * L) v)) (primaryField τ) x' ∧
            secondaryField ω x' = translate (-(vtx (k * L) v)) (secondaryField τ) x') →
    ArraysMatchOn W b a ∧ ArraysMatchOn W b₂ a₂ := by
  dsimp only
  intro hshare
  let a := fun y => arrival μ t L pe J (primaryField ω) ce (y + v)
  let b := arrival μ t L pf J (primaryField τ) cf
  let a₂ := fun y => secArrival μ t L pe J ω ce (y + v)
  let b₂ := secArrival μ t L pf J τ cf
  have he (y : ℤ) :
      a y = ((a y).toReal : EReal) ∧ a₂ y = ((a₂ y).toReal : EReal) := by
    obtain ⟨j, _, p, hj, _, _, hs⟩ := hA.1 J ce hce₀ hce (y + v)
    change a y = (j : EReal) at hj
    change a₂ y = _ at hs
    rw [hj, hs, EReal.toReal_coe, EReal.toReal_coe]
    exact ⟨rfl, rfl⟩
  have hf (y : ℤ) :
      b y = ((b y).toReal : EReal) ∧ b₂ y = ((b₂ y).toReal : EReal) := by
    obtain ⟨j, _, p, hj, _, _, hs⟩ := hB.1 J cf hcf₀ hcf y
    change b y = (j : EReal) at hj
    change b₂ y = _ at hs
    rw [hj, hs, EReal.toReal_coe, EReal.toReal_coe]
    exact ⟨rfl, rfl⟩
  refine splice_ereal_arraysMatchOn W b b₂ a a₂ (fun y _ => (hf y).1) (fun y _ => (hf y).2)
    (fun y _ => (he y).1) (fun y _ => (he y).2) ?_
  intro y hy z hz
  obtain ⟨a₀, u, p, ha, hp, hpa, hs⟩ := hA.1 J ce hce₀ hce (y + v)
  obtain ⟨b₀, u', q, hb, hq, hqb, hw⟩ := hB.1 J cf hcf₀ hcf z
  have hpa' : arrival μ t L pe J (primaryField ω) 0 u + (kernelCost μ t (primaryField ω) p : EReal)
  = a y :=
    hpa.trans ha.symm
  have hqb' : arrival μ t L pf J (primaryField τ) 0 u' + (kernelCost μ t (primaryField τ) q : EReal)
  = b z :=
    hqb.trans hb.symm
  obtain ⟨x, hxp, hxq, hcommon⟩ := hshare y hy z hz u u' p q hp hq hpa' hqb'
  have heq₁ : (walkCost (secondaryField ω) p : ℝ) = (a₂ y).toReal := by
    change a₂ y = _ at hs
    rw [hs, EReal.toReal_coe]
  have heq₂ : (walkCost (secondaryField τ) q : ℝ) = (b₂ z).toReal := by
    change b₂ z = _ at hw
    rw [hw, EReal.toReal_coe]
  have hlex := splice_arrival_cross_transport μ t hL pe pf J ω τ k v hc p q hp hq
    (he z).1 (hf y).1 (he z).2 (hf y).2 (hpa'.trans (he y).1) (hqb'.trans (hf z).1)
    heq₁ heq₂ hxp hxq hcommon
  simpa only [add_comm] using hlex

/-- The suffix splice gives the two continuation shifts after alignment. -/
theorem splice_match_continuations (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pe pf : LayerProblem) (ω τ : RSample) {ce cf : ℕ}
    (hce : ce ≤ pe.m) (hcf : cf ≤ pf.m)
    (k v : ℤ) (hc : (cf : ℤ) + k = ce) (W : Set ℤ)
    (hA : ArraysAttained μ t L pe ω) (hB : ArraysAttained μ t L pf τ) :
    let a := fun y => continuation μ t L pe (primaryField ω) ce (y + v)
    let b := continuation μ t L pf (primaryField τ) cf
    let a₂ := fun y => secContinuation μ t L pe ω ce (y + v)
    let b₂ := secContinuation μ t L pf τ cf
    (∀ y ∈ W, ∀ z ∈ W, ∀ (u u' : ℤ)
      (p : (latticeGraph 1).Walk (cutSite L ce (y + v)) (cutSite L pe.m u))
      (q : (latticeGraph 1).Walk (cutSite L cf z) (cutSite L pf.m u')),
      IsLayeredWalk L ce pe.m p → IsLayeredWalk L cf pf.m q →
      (kernelCost μ t (primaryField ω) p : EReal) +
        ((-((pe.q - deriv (slopeCost μ) t) * u) : ℝ) : EReal) = a y →
      (kernelCost μ t (primaryField τ) q : EReal) +
        ((-((pf.q - deriv (slopeCost μ) t) * u') : ℝ) : EReal) = b z →
      ∃ x ∈ walkEdgeSet p, x ∈ walkEdgeSet (upperShiftWalk k v q) ∧
        ∀ x' : Edge 1, (x' ∈ walkEdgeSet p ∨ x' ∈ walkEdgeSet (upperShiftWalk k v q)) →
          (ce : ℤ) ≤ layerOf L x' → layerOf L x' ≤ layerOf L x →
          primaryField ω x' = translate (-(vtx (k * L) v)) (primaryField τ) x' ∧
            secondaryField ω x' = translate (-(vtx (k * L) v)) (secondaryField τ) x') →
    ArraysMatchOn W b a ∧ ArraysMatchOn W b₂ a₂ := by
  dsimp only
  intro hshare
  let a := fun y => continuation μ t L pe (primaryField ω) ce (y + v)
  let b := continuation μ t L pf (primaryField τ) cf
  let a₂ := fun y => secContinuation μ t L pe ω ce (y + v)
  let b₂ := secContinuation μ t L pf τ cf
  have he (y : ℤ) :
      a y = ((a y).toReal : EReal) ∧ a₂ y = ((a₂ y).toReal : EReal) := by
    obtain ⟨j, _, p, hj, _, _, hs⟩ := hA.2 ce hce (y + v)
    change a y = (j : EReal) at hj
    change a₂ y = _ at hs
    rw [hj, hs, EReal.toReal_coe, EReal.toReal_coe]
    exact ⟨rfl, rfl⟩
  have hf (y : ℤ) :
      b y = ((b y).toReal : EReal) ∧ b₂ y = ((b₂ y).toReal : EReal) := by
    obtain ⟨j, _, p, hj, _, _, hs⟩ := hB.2 cf hcf y
    change b y = (j : EReal) at hj
    change b₂ y = _ at hs
    rw [hj, hs, EReal.toReal_coe, EReal.toReal_coe]
    exact ⟨rfl, rfl⟩
  refine splice_ereal_arraysMatchOn W b b₂ a a₂ (fun y _ => (hf y).1) (fun y _ => (hf y).2)
    (fun y _ => (he y).1) (fun y _ => (he y).2) ?_
  intro y hy z hz
  obtain ⟨a₀, u, p, ha, hp, hpa, hs⟩ := hA.2 ce hce (y + v)
  obtain ⟨b₀, u', q, hb, hq, hqb, hw⟩ := hB.2 cf hcf z
  obtain ⟨x, hxp, hxq, hcommon⟩ := hshare y hy z hz u u' p q hp hq (hpa.trans ha.symm) (hqb.trans
  hb.symm)
  have heq₁ : (walkCost (secondaryField ω) p : ℝ) = (a₂ y).toReal := by
    change a₂ y = _ at hs
    rw [hs, EReal.toReal_coe]
  have heq₂ : (walkCost (secondaryField τ) q : ℝ) = (b₂ z).toReal := by
    change b₂ z = _ at hw
    rw [hw, EReal.toReal_coe]
  change a y = _ at ha
  change b z = _ at hb
  have hea : kernelCost μ t (primaryField ω) p - (pe.q - deriv (slopeCost μ) t) * u = (a y).toReal
  := by
    rw [ha, EReal.toReal_coe]
    simpa only [← EReal.coe_add, EReal.coe_eq_coe_iff, ← sub_eq_add_neg] using hpa
  have heb : kernelCost μ t (primaryField τ) q - (pf.q - deriv (slopeCost μ) t) * u' = (b z).toReal
  := by
    rw [hb, EReal.toReal_coe]
    simpa only [← EReal.coe_add, EReal.coe_eq_coe_iff, ← sub_eq_add_neg] using hqb
  have hlex := splice_continuation_cross_transport μ t hL pe pf ω τ hce hcf k v hc p q hp hq
    (he z).1 (hf y).1 (he z).2 (hf y).2 hea heb heq₁ heq₂ hxp hxq hcommon
  simpa only [add_comm] using hlex

end FPPCurvature
