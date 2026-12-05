/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Localization.HolonomyDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeCoverSmooth

/-!
# Lifted gauge holonomy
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

/-- Gauge transport in the universal cover. As with `hol`, in a globally
split frame; the choice of frame matters even up to conjugacy because
a winding change of frame can contribute a deck translation. -/
abbrev liftedHolonomy (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) (γ : ℝ → X)
  : UniversalGaugeCover :=
  (1 : Bundle X UniversalGaugeCover).parallelTransport A γ

end Yamabe.Localization.Holonomy

end

end

end ExoticFourSphere
