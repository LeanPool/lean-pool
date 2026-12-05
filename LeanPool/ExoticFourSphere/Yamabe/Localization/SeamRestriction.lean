/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.SeamRestrictionConditions
public import LeanPool.ExoticFourSphere.Yamabe.Localization.SeamMatchingInput
public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Compatibility
public import LeanPool.ExoticFourSphere.Yamabe.Localization.ExteriorConditions
import LeanPool.ExoticFourSphere.Yamabe.Localization.BoundaryGaugeLift
import LeanPool.ExoticFourSphere.Yamabe.Localization.RestrictClosedSolutions
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Basic

/-!
# Localization: Seam Restriction
-/

namespace ExoticFourSphere

public section
noncomputable section


namespace Yamabe.Localization.Seam.SeamRestriction

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar Gauge
open scoped Yamabe.NormedInstances

theorem produce (L : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ s : CountTransfer, s.Compatible → RestrictionData s L δ → OrbitDistanceControl s
      → RestrictionEstimates s ρ := by
  obtain ⟨δ,hδ,H⟩ := gaugedTrace L hρ
  refine ⟨_, hδ, ?_⟩
  intro s hs hi hcl p t e B v u fr _ _ ht he hm hf x hsm hsol hmark
  obtain ⟨hd,hc,hA,hB⟩ := hi ht he hm hf _ hsm hsol
  have hreb := H p t ht _ _ ⟨closed_sight hs hf hsm hsol hd, hmark, hA, hB⟩
  have hr := hf.glueReady hs
  have hw := collar_width hs p
  obtain ⟨g,hg,hfine⟩ := lift_gaugedTrace hr.glue.tube (s.glue p).tube_side hw
    hr.bundle.whole x hreb
  obtain ⟨hneg,hpos⟩ := split_size hr.glue hr.bundle (by rw [hw]; norm_num) hfine
  rw [hs.left_collar p] at hneg
  rw [hs.right_collar p] at hpos
  exact ⟨g, hg, coulomb hr.whole hfine,
    ⟨lt_of_eq_of_lt (split_clamp hr.glue hr.bundle _ (hcl.invariant e he) x g) hc,
      hneg⟩, hpos⟩

end Yamabe.Localization.Seam.SeamRestriction

end
end
end ExoticFourSphere

namespace ExoticFourSphere

public section

namespace Yamabe.Localization.Seam

/-- Closed energy and holonomy estimates suffice to capture marked solutions. -/
theorem produce_capture (L : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ s : CountTransfer, s.Compatible → RestrictionData s L δ → OrbitDistanceControl s
      → RestrictionEstimates s ρ :=
  SeamRestriction.produce L hρ

end Yamabe.Localization.Seam

end

end ExoticFourSphere
