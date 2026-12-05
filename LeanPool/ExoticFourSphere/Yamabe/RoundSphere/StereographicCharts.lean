/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Stereographic
import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.InverseStereo

/-!
# Round Sphere: Stereographic Charts
-/

namespace ExoticFourSphere

public section

namespace Yamabe.RoundSphere.DiffeomorphicSphere

open Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]

theorem punctured (h : DiffeomorphicSphere X) (x : X) : ∃ s : StereographicCharts X, s.pole = x
  := by
  obtain ⟨e, he, he'⟩ := h
  refine ⟨(InverseChart.stereo (-e x)).pull e he he', ?_⟩
  change e.symm (- -e x) = _
  rw [neg_neg, e.symm_apply_apply]

theorem stereo (h : DiffeomorphicSphere X) : Nonempty (StereographicCharts X) := by
  obtain ⟨e, he, he'⟩ := h
  obtain ⟨p⟩ : Nonempty S4 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  exact ⟨(InverseChart.stereo p).pull e he he'⟩

end Yamabe.RoundSphere.DiffeomorphicSphere

end

end ExoticFourSphere
