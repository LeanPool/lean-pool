/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
public import Mathlib.Order.Prod.Lex.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.CrossCosts
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.LexSums
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.WindowCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-! The arrival and continuation cross inequalities at aligned windows (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem splice_kernelCost_copy {u v u' v' : Vertex 1}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (p : (latticeGraph 1).Walk u v)
    (hu : u = u') (hv : v = v') :
    kernelCost μ t ω (p.copy hu hv) = kernelCost μ t ω p := by
  subst u' v'
  rw [Walk.copy_rfl_rfl]

private theorem splice_walkCost_copy {u v u' v' : Vertex 1}
    (ω : Config 1) (p : (latticeGraph 1).Walk u v) (hu : u = u') (hv : v = v') :
    walkCost ω (p.copy hu hv) = walkCost ω p := by
  unfold walkCost
  rw [Walk.darts_copy]

private theorem splice_walkCost_shift {L : ℕ} {a b y z : ℤ} (k v : ℤ) (ω : Config 1)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b z)) :
    walkCost ω (upperShiftWalk k v p) = walkCost (translate (vtx (k * L) v) ω) p := by
  rw [upperShiftWalk, splice_walkCost_copy, walkCost_map_latticeShift]

private theorem splice_available_start (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (x : ℤ) {K A : ℝ}
    (hs : arrival μ t L pr J ω 0 x + (K : EReal) = (A : EReal)) :
    arrival μ t L pr J ω 0 x = ((A - K : ℝ) : EReal) := by
  by_cases hx : x ∈ pr.grp J
  · simp only [arrival, ite_eq_left hx, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hs ⊢
    linarith only [hs]
  · simp only [arrival, ite_eq_right hx, EReal.top_add_coe] at hs
    exact (EReal.coe_ne_top _ hs.symm).elim

/-- Two attained prefixes with a shared edge after alignment give y:lex for arrivals. The
condition on the fields is needed only on the two tails from the shared layer to the cuts. -/
theorem splice_arrival_cross_transport (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pe pf : LayerProblem) (J : Cls) (ω τ : RSample) {ce cf : ℕ}
    (k v : ℤ) (hc : (cf : ℤ) + k = ce) {y z u u' : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 u) (cutSite L ce (y + v)))
    (q : (latticeGraph 1).Walk (cutSite L 0 u') (cutSite L cf z))
    (hp : IsLayeredWalk L 0 ce p) (hq : IsLayeredWalk L 0 cf q)
    {a b a' b' s s' w w' : ℝ}
    (ha' : arrival μ t L pe J (primaryField ω) ce (z + v) = (a' : EReal))
    (hb' : arrival μ t L pf J (primaryField τ) cf y = (b' : EReal))
    (hsa' : secArrival μ t L pe J ω ce (z + v) = (s' : EReal))
    (hsb' : secArrival μ t L pf J τ cf y = (w' : EReal))
    (hpa : arrival μ t L pe J (primaryField ω) 0 u +
      (kernelCost μ t (primaryField ω) p : EReal) = (a : EReal))
    (hqb : arrival μ t L pf J (primaryField τ) 0 u' +
      (kernelCost μ t (primaryField τ) q : EReal) = (b : EReal))
    (hps : (walkCost (secondaryField ω) p : ℝ) = s)
    (hqw : (walkCost (secondaryField τ) q : ℝ) = w)
    {x : Edge 1} (hxp : x ∈ walkEdgeSet p) (hxq : x ∈ walkEdgeSet (upperShiftWalk k v q))
    (hcommon : ∀ x' : Edge 1, (x' ∈ walkEdgeSet p ∨ x' ∈ walkEdgeSet (upperShiftWalk k v q)) →
      layerOf L x ≤ layerOf L x' → layerOf L x' < (ce : ℤ) →
      primaryField ω x' = translate (-(vtx (k * L) v)) (primaryField τ) x' ∧
        secondaryField ω x' = translate (-(vtx (k * L) v)) (secondaryField τ) x') :
    toLex (a' + b', s' + w') ≤ toLex (a + b, s + w) := by
  let A := vtx (k * L) v
  let Q := upperShiftWalk k v q
  let τ₁ := translate (-A) (primaryField τ)
  let τ₂ := translate (-A) (secondaryField τ)
  have hQ := (upper_shiftWalk_layered hL k v q).mpr hq
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hK, hS⟩ :=
    splice_cross_prefix_costs μ t p Q hp hQ hxp hxq (primaryField ω) τ₁ (secondaryField ω) τ₂
      (fun x' hx hge => hcommon x' (hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        hge (hx.elim (fun h => h.2) (fun h => hc ▸ h.2)))
  let P₂ : (latticeGraph 1).Walk (cutSite L 0 u) (cutSite L ce (z + v)) :=
    P₁.copy rfl (congrArg (fun i => cutSite L i (z + v)) hc)
  let Q₂ := upperShiftWalk (-k) (-v) Q₁
  have hstart : cutSite L (0 + k + -k) (u' + v + -v) = cutSite L 0 u' := by
    simp only [add_neg_cancel_right]
  have hend : cutSite L ((ce : ℤ) + -k) (y + v + -v) = cutSite L cf y := by
    rw [← hc, add_neg_cancel_right, add_neg_cancel_right]
  let Q₃ := Q₂.copy hstart hend
  have hLP : IsLayeredWalk L 0 ce P₂ := by
    dsimp only [P₂]
    rw [IsLayeredWalk, Walk.darts_copy]
    simpa only [hc, IsLayeredWalk] using hP₁
  have hLQ : IsLayeredWalk L 0 cf Q₃ := by
    have hh := (upper_shiftWalk_layered hL (-k) (-v) Q₁).mpr hQ₁
    dsimp only [Q₃, Q₂]
    rw [IsLayeredWalk, Walk.darts_copy]
    simpa only [← hc, add_neg_cancel_right, IsLayeredWalk] using hh
  have hkP : kernelCost μ t (primaryField ω) P₂ = kernelCost μ t (primaryField ω) P₁ :=
    splice_kernelCost_copy μ t _ _ _ _
  have hsP : walkCost (secondaryField ω) P₂ = walkCost (secondaryField ω) P₁ :=
    splice_walkCost_copy _ _ _ _
  have hneg : vtx (-k * L) (-v) = -A := by
    ext i <;> simp [A, vtx, neg_mul]
  have hkQ : kernelCost μ t (primaryField τ) Q₃ = kernelCost μ t τ₁ Q₁ := by
    simp only [Q₃, Q₂, splice_kernelCost_copy, upper_kernelCost_shiftWalk, hneg, τ₁]
  have hsQ : walkCost (secondaryField τ) Q₃ = walkCost τ₂ Q₁ := by
    simp only [Q₃, Q₂, splice_walkCost_copy, splice_walkCost_shift, hneg, τ₂]
  have hkOld : kernelCost μ t τ₁ Q = kernelCost μ t (primaryField τ) q := by
    simp only [Q, upper_kernelCost_shiftWalk, τ₁, A, translate_translate, add_neg_cancel,
    translate_zero]
  have hsOld : walkCost τ₂ Q = walkCost (secondaryField τ) q := by
    simp only [Q, splice_walkCost_shift, τ₂, A, translate_translate, add_neg_cancel, translate_zero]
  rw [← hkP, ← hkQ, hkOld] at hK
  rw [← hsP, ← hsQ, hsOld] at hS
  have h₁ := splice_available_start μ t L pe J _ u hpa
  have h₂ := splice_available_start μ t L pf J _ u' hqb
  let x₁ := a - kernelCost μ t (primaryField ω) p + kernelCost μ t (primaryField ω) P₂
  let x₂ := b - kernelCost μ t (primaryField τ) q + kernelCost μ t (primaryField τ) Q₃
  have hh₁ : arrival μ t L pe J (primaryField ω) 0 u +
      (kernelCost μ t (primaryField ω) P₂ : EReal) = (x₁ : EReal) := by rw [h₁, ← EReal.coe_add]
  have hh₂ : arrival μ t L pf J (primaryField τ) 0 u' +
      (kernelCost μ t (primaryField τ) Q₃ : EReal) = (x₂ : EReal) := by rw [h₂, ← EReal.coe_add]
  have hlex := splice_lex_add_le_add
    (splice_arrival_lex_le μ t pe J ω P₂ hLP ha' hsa' hh₁)
    (splice_arrival_lex_le μ t pf J τ Q₃ hLQ hb' hsb' hh₂)
  have hsum : x₁ + x₂ = a + b := by dsimp only [x₁, x₂]; linarith only [hK]
  have hsum' := congrArg (fun x : NNReal => (x : ℝ)) hS
  rw [NNReal.coe_add, NNReal.coe_add, hps, hqw] at hsum'
  simpa only [hsum, hsum'] using hlex


/-- Two attained suffixes with a shared edge after alignment give y:lex for continuations. The
condition on the fields is needed only from the cuts to the shared layer. -/
theorem splice_continuation_cross_transport (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pe pf : LayerProblem) (ω τ : RSample) {ce cf : ℕ} (hce : ce ≤ pe.m) (hcf : cf ≤ pf.m)
    (k v : ℤ) (hc : (cf : ℤ) + k = ce) {y z u u' : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L ce (y + v)) (cutSite L pe.m u))
    (q : (latticeGraph 1).Walk (cutSite L cf z) (cutSite L pf.m u'))
    (hp : IsLayeredWalk L ce pe.m p) (hq : IsLayeredWalk L cf pf.m q)
    {a b a' b' s s' w w' : ℝ}
    (ha' : continuation μ t L pe (primaryField ω) ce (z + v) = (a' : EReal))
    (hb' : continuation μ t L pf (primaryField τ) cf y = (b' : EReal))
    (hsa' : secContinuation μ t L pe ω ce (z + v) = (s' : EReal))
    (hsb' : secContinuation μ t L pf τ cf y = (w' : EReal))
    (hpa : kernelCost μ t (primaryField ω) p - (pe.q - deriv (slopeCost μ) t) * u = a)
    (hqb : kernelCost μ t (primaryField τ) q - (pf.q - deriv (slopeCost μ) t) * u' = b)
    (hps : (walkCost (secondaryField ω) p : ℝ) = s)
    (hqw : (walkCost (secondaryField τ) q : ℝ) = w)
    {x : Edge 1} (hxp : x ∈ walkEdgeSet p) (hxq : x ∈ walkEdgeSet (upperShiftWalk k v q))
    (hcommon : ∀ x' : Edge 1, (x' ∈ walkEdgeSet p ∨ x' ∈ walkEdgeSet (upperShiftWalk k v q)) →
      (ce : ℤ) ≤ layerOf L x' → layerOf L x' ≤ layerOf L x →
      primaryField ω x' = translate (-(vtx (k * L) v)) (primaryField τ) x' ∧
        secondaryField ω x' = translate (-(vtx (k * L) v)) (secondaryField τ) x') :
    toLex (a' + b', s' + w') ≤ toLex (a + b, s + w) := by
  let A := vtx (k * L) v
  let Q := upperShiftWalk k v q
  let τ₁ := translate (-A) (primaryField τ)
  let τ₂ := translate (-A) (secondaryField τ)
  have hQ := (upper_shiftWalk_layered hL k v q).mpr hq
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hK, hS⟩ :=
    splice_cross_suffix_costs μ t p Q hp hQ hxp hxq (primaryField ω) τ₁ (secondaryField ω) τ₂
      (fun x' hx hle => hcommon x' (hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        (hx.elim (fun h => h.2) (fun h => hc ▸ h.2)) hle)
  let P₂ : (latticeGraph 1).Walk (cutSite L ce (z + v)) (cutSite L pe.m u) :=
    P₁.copy (congrArg (fun i => cutSite L i (z + v)) hc) rfl
  let Q₂ := upperShiftWalk (-k) (-v) Q₁
  have hstart : cutSite L ((ce : ℤ) + -k) (y + v + -v) = cutSite L cf y := by
    rw [← hc, add_neg_cancel_right, add_neg_cancel_right]
  have hend : cutSite L ((pf.m : ℤ) + k + -k) (u' + v + -v) = cutSite L pf.m u' := by
    simp only [add_neg_cancel_right]
  let Q₃ := Q₂.copy hstart hend
  have hLP : IsLayeredWalk L ce pe.m P₂ := by
    dsimp only [P₂]
    rw [IsLayeredWalk, Walk.darts_copy]
    simpa only [hc, IsLayeredWalk] using hP₁
  have hLQ : IsLayeredWalk L cf pf.m Q₃ := by
    have hh := (upper_shiftWalk_layered hL (-k) (-v) Q₁).mpr hQ₁
    dsimp only [Q₃, Q₂]
    rw [IsLayeredWalk, Walk.darts_copy]
    simpa only [← hc, add_neg_cancel_right, IsLayeredWalk] using hh
  have hkP : kernelCost μ t (primaryField ω) P₂ = kernelCost μ t (primaryField ω) P₁ :=
    splice_kernelCost_copy μ t _ _ _ _
  have hsP : walkCost (secondaryField ω) P₂ = walkCost (secondaryField ω) P₁ :=
    splice_walkCost_copy _ _ _ _
  have hneg : vtx (-k * L) (-v) = -A := by
    ext i <;> simp [A, vtx, neg_mul]
  have hkQ : kernelCost μ t (primaryField τ) Q₃ = kernelCost μ t τ₁ Q₁ := by
    simp only [Q₃, Q₂, splice_kernelCost_copy, upper_kernelCost_shiftWalk, hneg, τ₁]
  have hsQ : walkCost (secondaryField τ) Q₃ = walkCost τ₂ Q₁ := by
    simp only [Q₃, Q₂, splice_walkCost_copy, splice_walkCost_shift, hneg, τ₂]
  have hkOld : kernelCost μ t τ₁ Q = kernelCost μ t (primaryField τ) q := by
    simp only [Q, upper_kernelCost_shiftWalk, τ₁, A, translate_translate, add_neg_cancel,
    translate_zero]
  have hsOld : walkCost τ₂ Q = walkCost (secondaryField τ) q := by
    simp only [Q, splice_walkCost_shift, τ₂, A, translate_translate, add_neg_cancel, translate_zero]
  rw [← hkP, ← hkQ, hkOld] at hK
  rw [← hsP, ← hsQ, hsOld] at hS
  have hlex := splice_lex_add_le_add
    (splice_continuation_lex_le μ t pe ω hce P₂ hLP ha' hsa')
    (splice_continuation_lex_le μ t pf τ hcf Q₃ hLQ hb' hsb')
  have hsum : (kernelCost μ t (primaryField ω) P₂ - (pe.q - deriv (slopeCost μ) t) * u) +
      (kernelCost μ t (primaryField τ) Q₃ - (pf.q - deriv (slopeCost μ) t) * u') = a + b := by
    linarith only [hK, hpa, hqb]
  have hsum' := congrArg (fun x : NNReal => (x : ℝ)) hS
  rw [NNReal.coe_add, NNReal.coe_add, hps, hqw] at hsum'
  simpa only [hsum, hsum'] using hlex

end FPPCurvature
