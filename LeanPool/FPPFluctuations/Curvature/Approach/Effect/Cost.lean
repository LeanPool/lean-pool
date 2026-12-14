/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Cost comparisons for a decrease of the weights in the approach problem. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

theorem approach_reducedCost_mono (μ : PtNorm 1) (t p : ℝ) {ω ω' : Config 1}
    (hle : ω' ≤ ω) {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :
    reducedCost μ t p ω' π ≤ reducedCost μ t p ω π := by
  apply sub_le_sub_right
  exact_mod_cast (show walkCost ω' π ≤ walkCost ω π by
    induction π with
    | nil => exact le_rfl
    | cons h q ih =>
      rw [walkCost_cons, walkCost_cons]
      exact add_le_add (hle _) ih)

theorem approach_reducedCost_eq (μ : PtNorm 1) (t p : ℝ) {ω ω' : Config 1}
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (heq : ∀ e ∈ walkEdgeSet π, ω' e = ω e) :
    reducedCost μ t p ω' π = reducedCost μ t p ω π := by
  rw [reducedCost, reducedCost, walkCost_congr ω' π heq]

section Prices

variable {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i j : ℤ} {f g : ℤ → EReal}
  {ω ω' : Config 1} {a b : ℤ}

theorem approach_layeredValue_le (π : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b))
    (hπ : IsLayeredWalk L i j π) :
    layeredValue μ t L i j f g ω ≤ pricedCost μ t L i j f g ω π :=
  iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le π (iInf_le _ hπ)))

theorem approach_le_layeredValue {U : EReal}
    (hU : ∀ a b (π : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b)),
      IsLayeredWalk L i j π → U ≤ pricedCost μ t L i j f g ω π) :
    U ≤ layeredValue μ t L i j f g ω :=
  le_iInf fun a => le_iInf fun b => le_iInf fun π => le_iInf (hU a b π)

theorem approach_pricedCost_mono (hle : ω' ≤ ω)
    (π : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b)) :
    pricedCost μ t L i j f g ω' π ≤ pricedCost μ t L i j f g ω π := by
  unfold pricedCost
  gcongr
  exact approach_reducedCost_mono μ t _ hle π

theorem approach_layeredValue_mono (hle : ω' ≤ ω) :
    layeredValue μ t L i j f g ω' ≤ layeredValue μ t L i j f g ω :=
  approach_le_layeredValue fun _ _ π hπ =>
    (approach_layeredValue_le π hπ).trans (approach_pricedCost_mono hle π)

theorem approach_price_ne_bot_left
    (π : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b))
    (hπ : IsLayeredWalk L i j π) (hU : layeredValue μ t L i j f g ω ≠ ⊥) :
    f a ≠ ⊥ := by
  intro ha
  apply hU
  have hv := approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g) (ω := ω) π hπ
  rwa [pricedCost, ha, EReal.bot_add, EReal.bot_add, le_bot_iff] at hv

theorem approach_price_ne_bot_right
    (π : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b))
    (hπ : IsLayeredWalk L i j π) (hU : layeredValue μ t L i j f g ω ≠ ⊥) :
    g b ≠ ⊥ := by
  intro hb
  apply hU
  have hv := approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g) (ω := ω) π hπ
  rwa [pricedCost, hb, EReal.add_bot, le_bot_iff] at hv

theorem approach_prices_finite
    (π : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b))
    (ha : f a ≠ ⊥) (hb : g b ≠ ⊥) (hc : pricedCost μ t L i j f g ω π ≠ ⊤) :
    f a ≠ ⊤ ∧ g b ≠ ⊤ := by
  constructor
  · intro ht
    apply hc
    rw [pricedCost, ht, EReal.top_add_coe, EReal.top_add_of_ne_bot hb]
  · intro ht
    apply hc
    rw [pricedCost, ht, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨ha, EReal.coe_ne_bot _⟩)]

end Prices

end FPPCurvature
