/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks

/-! The minimum over option walks factors into the two end arrays and the middle layer. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- (CG-OPTIONS) An option minimum is the infimum of priced option walks with the prescribed
heights when the continuation is above `⊥` (pl:3482–3494, G1aF3). -/
theorem optionMin_eq_iInf_optionValue (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (J : Cls) (ω aux : Config 1) (i : ℕ) (hi : i < pr.m) (κ : OptionKind) (y w : ℤ)
    (hH : continuation μ t L pr ω (i + 1) (w - boolShift d κ.dispNext) ≠ ⊥) :
    optionMin μ t L d pr J ω aux i κ y w =
      ⨅ (W : OptionWalk L d pr.m i κ) (_ : W.y₁ = y ∧ W.y₂ = w), optionValue μ t L d pr J ω aux W :=
      by
  let y' := y - boolShift d κ.dispCut
  let w' := w - boolShift d κ.dispNext
  let ξ := κ.field L t d i ω aux
  let f (a : (x : ℤ) × OptionsLayerWalk L 0 i x y) :=
    arrival μ t L pr J ω 0 a.1 + (kernelCost μ t ω a.2.val : EReal)
  let g (b : OptionsLayerWalk L i (i + 1) y' w) := (kernelCost μ t ξ b.val : EReal)
  let h (c : (z : ℤ) × OptionsLayerWalk L (i + 1) pr.m w' z) :=
    (kernelCost μ t ω c.2.val : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * c.1) : ℝ) : EReal)
  have hf : (⨅ a, f a) = arrival μ t L pr J ω i y := by
    rw [arrival_eq_iInf_layeredWalk, iInf_sigma]
    exact iInf_congr fun x => options_walk_iInf
      (fun p => arrival μ t L pr J ω 0 x + (kernelCost μ t ω p : EReal))
  have hg : (⨅ b, g b) = layerKernel μ t L i ξ y' w :=
    (options_layerKernel_eq μ t L i ξ y' w).symm
  have hh : (⨅ c, h c) = continuation μ t L pr ω (i + 1) w' := by
    rw [continuation_eq_iInf_layeredWalk μ t L pr ω (i + 1) (by omega), iInf_sigma]
    exact iInf_congr fun z => options_walk_iInf
      (fun p => (kernelCost μ t ω p : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * z) : ℝ) :
      EReal))
  have hf' : (⨅ a, f a) ≠ ⊥ := hf ▸ options_arrival_ne_bot μ t L pr J ω i y
  have hg' : (⨅ b, g b) ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot
      (EReal.coe_ne_bot (-kernelPrice μ t (cutSite L (i + 1) w - cutSite L i y'))) ?_
    refine le_iInf fun b => ?_
    dsimp only [g]
    rw [kernelCost, EReal.coe_le_coe_iff]
    simpa only [zero_sub] using
      sub_le_sub_right (NNReal.coe_nonneg (walkCost ξ b.val))
        (kernelPrice μ t (cutSite L (i + 1) w - cutSite L i y'))
  have hh' : (⨅ c, h c) ≠ ⊥ := hh ▸ hH
  let k (bc : _ × _) := g bc.1 + h bc.2
  have hk : (⨅ bc, k bc) = (⨅ b, g b) + (⨅ c, h c) := by
    rw [options_add_iInf_of_ne_bot g h hg' hh', iInf_prod]
  change arrival μ t L pr J ω i y + layerKernel μ t L i ξ y' w +
    continuation μ t L pr ω (i + 1) w' = _
  rw [← hf, ← hg, ← hh, add_assoc, ← hk,
    options_add_iInf_of_ne_bot f k hf' (hk ▸ EReal.add_ne_bot_iff.mpr ⟨hg', hh'⟩)]
  apply le_antisymm
  · refine le_iInf₂ fun W hW => ?_
    obtain ⟨x, y₁, w₂, z, p, q, r, hp, hq, hr⟩ := W
    change y₁ = y ∧ w₂ = w at hW
    obtain ⟨rfl, rfl⟩ := hW
    have H := iInf₂_le (f := fun a bc => f a + k bc) ⟨x, ⟨p, hp⟩⟩ (⟨q, hq⟩, ⟨z, ⟨r, hr⟩⟩)
    simpa only [f, k, g, h, optionValue, add_assoc] using H
  · refine le_iInf₂ fun ⟨x, p⟩ ⟨q, ⟨z, r⟩⟩ => ?_
    let W : OptionWalk L d pr.m i κ :=
      ⟨x, y, w, z, p.val, q.val, r.val, p.property, q.property, r.property⟩
    have H := iInf₂_le (f := fun W (_ : W.y₁ = y ∧ W.y₂ = w) => optionValue μ t L d pr J ω aux W)
      W ⟨rfl, rfl⟩
    simpa only [W, f, k, g, h, optionValue, add_assoc] using H

end FPPCurvature
