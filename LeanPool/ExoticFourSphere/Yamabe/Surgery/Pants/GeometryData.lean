/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Pants.SurfaceModel
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Alternating.Forms
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Metric

/-!
# Geometry of the pair of pants: definitions

`metric` is the smooth hyperbolic reference metric. Unlike the metrics used for calibration,
it has no small collars: in cuff coordinates it has a fixed waist size `Klein.C`.
The metric volume form `area` (positive on the front side regarded in the Klein model)
is used as a fixed symplectic form throughout calibration.
-/

namespace ExoticFourSphere

public section
noncomputable section

open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

namespace Yamabe.Surgery.Pants

/-- Both panels pull the pants metric back to the Klein metric. -/
@[expose] def PanelMetric (g : Riemannian Pants) : Prop :=
  ∀ (b : Bool) x, x ∈ W → ∀ u v,
    g (panel b x) (diff (panel b) x u) (diff (panel b) x v) = Klein.g x u v

/-- Both panels pull the area form back to the prescribed oriented panel form. -/
@[expose] def PanelArea (ω : Pants → Alternating (ℝ × ℝ) ℝ 2) : Prop :=
  ∀ (b : Bool) x, x ∈ W → ∀ u v,
    ω (panel b x) ![diff (panel b) x u, diff (panel b) x v] =
      (if b then -1 else 1 : ℝ) * Klein.area x u v

/-- The reference hyperbolic metric. -/
def metric : Riemannian Pants := Classical.epsilon PanelMetric

/-- The reference hyperbolic area form. -/
def area : Pants → Alternating (ℝ × ℝ) ℝ 2 := Classical.epsilon PanelArea

theorem panelMetric_of_exists : (∃ g, PanelMetric g) → PanelMetric metric :=
  Classical.epsilon_spec

theorem panelArea_of_exists : (∃ ω, PanelArea ω) → PanelArea area :=
  Classical.epsilon_spec

end Yamabe.Surgery.Pants

end

end

end ExoticFourSphere
