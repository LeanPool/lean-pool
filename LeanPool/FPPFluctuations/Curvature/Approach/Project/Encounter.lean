/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Clip
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Costs
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Exterior prices and constituent walks from the encounter witness. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Each layer problem has a full encounter witness, with the transition height computed
from its two constituent walks. -/
theorem project_encounter_walk_exists {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i₀ i₁ i h : ℤ}
    {f g : Fin 2 → ℤ → EReal} {Pstar Rstar : ℝ} {ω : Config 1}
    (hL : 1 ≤ L) (hi₀ : i₀ ≤ i) (hi₁ : i ≤ i₁)
    (hEnc : IsEncounter μ t L i₀ i₁ f g Pstar Rstar i h ω) (J : Fin 2) :
    ∃ (a b : ℤ) (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)),
      IsEncounterWalk μ t L i₀ i₁ (f J) (g J) Pstar Rstar i h ω p := by
  obtain ⟨a, b, y, p, q, hE, _⟩ := hEnc
  obtain ⟨hp, hq, ht, hb, hs, hh, hk⟩ := hE J
  refine ⟨a J, b J, (p J).append (q J), hp.append hi₀ hi₁ hq, ht, hb, hs, ?_, hk⟩
  rwa [walkCutHeight_eq_of_append hL _ _ hp hq]

section

variable {μ : PtNorm 1} {t : ℝ} {L ρ T : ℕ} {κ y i₀ i₁ i h a b : ℤ} {ω : Config 1}
  {Creg Pstar Rstar : ℝ} {f g : ℤ → EReal}

local notation "xl" => (κ - 2 * T * ρ : ℤ)
local notation "xr" => (κ + 2 * T * ρ : ℤ)
local notation "z" => cutSite L κ y
local notation "Q" => scaleR μ (ρ * L : ℕ) t
local notation "W" => scaleW μ (ρ * L : ℕ) t
local notation "rc" => (fun ω' => @reducedCost μ t (deriv (slopeCost μ) t) ω')
local notation "V" => layeredValue μ t L i₀ i₁ f g ω

/-- Splitting an encounter witness at the collar gives the collar offsets and exterior
price estimate needed for the renewal splice. -/
theorem project_encounter_collar (hL : 1 ≤ L)
    (h₀ : i₀ ≤ xl) (h₁ : xr ≤ i₁) (hm : 0 ≤ (T : ℤ) * ρ)
    (hV : V ≠ ⊤ ∧ V ≠ ⊥) (hSlack : Pstar * scaleR μ L t ≤ Q)
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (hEnc : IsEncounterWalk μ t L i₀ i₁ f g Pstar Rstar i h ω p)
    (hCtl : WalkControlled μ t ω ((κ - 30 * T * ρ) * L) ((κ + 30 * T * ρ) * L)
      z (Creg * W) (Creg * Q) p) :
    ∃ (x x' : ℤ) (p₁ : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L xl x))
      (p₂ : (latticeGraph 1).Walk (cutSite L xl x) (cutSite L xr x'))
      (p₃ : (latticeGraph 1).Walk (cutSite L xr x') (cutSite L i₁ b)),
      p = p₁.append (p₂.append p₃) ∧ IsLayeredWalk L i₀ xl p₁ ∧ IsLayeredWalk L xr i₁ p₃ ∧
      |lineOffset t 0 (cutSite L xl x - z)| ≤ Creg * W ∧
      |lineOffset t 0 (cutSite L xr x' - z)| ≤ Creg * W ∧
      (f a ≠ ⊤ ∧ f a ≠ ⊥) ∧ (g b ≠ ⊤ ∧ g b ≠ ⊥) ∧
      (f a).toReal + rc ω p₁ + (rc ω p₃ + (g b).toReal) - (V).toReal ≤ (Creg + 1) * Q := by
  have hord : xl ≤ xr := by linarith only [hm]
  obtain ⟨x, x', p₁, p₂, p₃, he, hp₁, hp₂, hp₃⟩ := project_clip_layers hL h₀ hord h₁ p hEnc.1
  have hL₀ : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
  have hl : (κ - 30 * T * ρ) * L ≤ xl * L :=
    mul_le_mul_of_nonneg_right (by linarith only [hm]) hL₀
  have hr : xr * L ≤ (κ + 30 * T * ρ) * L :=
    mul_le_mul_of_nonneg_right (by linarith only [hm]) hL₀
  have hmid z' hz' := renew_support_columns hL p₂ hp₂
    ⟨le_rfl, mul_le_mul_of_nonneg_right hord hL₀⟩ z' hz'
  have hsub : p₂.IsSubwalk p := ⟨p₁, p₃, he.trans (Walk.append_assoc ..)⟩
  have hW z' hz' := hCtl.1 z' (hsub.support_subset hz') (hl.trans (hmid z' hz').1)
    ((hmid z' hz').2.trans hr)
  have hc := (abs_le.mp (project_controlled_subwalk_cost hCtl hsub (fun w hw =>
    ⟨hl.trans (hmid w hw).1, (hmid w hw).2.trans hr⟩))).1
  have hf := approach_price_ne_bot_left p hEnc.1 hV.2
  have hg := approach_price_ne_bot_right p hEnc.1 hV.2
  have htop := approach_prices_finite p hf hg hEnc.2.1
  refine ⟨x, x', p₁, p₂, p₃, he, hp₁, hp₃, hW _ p₂.start_mem_support, hW _ p₂.end_mem_support,
    ⟨htop.1, hf⟩, ⟨htop.2, hg⟩, ?_⟩
  have hs := hEnc.2.2.2.1
  rw [renew_pricedCost_real _ ⟨htop.1, hf⟩ ⟨htop.2, hg⟩, ← EReal.coe_toReal hV.1 hV.2,
    ← EReal.coe_add, EReal.coe_le_coe_iff, he, reducedCost_append, reducedCost_append] at hs
  nlinarith only [hs, hc, hSlack]

end

end FPPCurvature
