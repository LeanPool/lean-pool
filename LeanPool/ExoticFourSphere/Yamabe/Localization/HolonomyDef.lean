/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.ParallelTransport
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeGroupLie

/-!
# Effective gauge holonomy
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Holonomy
open Manifolds Monopole
open Set

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gauge transport in a globally split frame. Path is taken from 0 to 1,
composition later-on-left. -/
abbrev holonomy (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) (γ : ℝ → X) : GaugeGroup :=
  (1 : Bundle X GaugeGroup).parallelTransport A γ

end Yamabe.Localization.Holonomy

end

end

end ExoticFourSphere
