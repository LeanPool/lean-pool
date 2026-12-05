/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Collar domain conventions

We allow both signs of the momentum. Angle measured in turns.
-/

namespace ExoticFourSphere

namespace Yamabe.Surgery.ProductGeometry

/-- Cuff collar cylinder (momentum, angle). -/
public abbrev Cyl := ℝ × AddCircle (1 : ℝ)

/-- Normal cylinder times a transverse type, for seam collars. -/
public abbrev Collar (X : Type*) := Cyl × X

end Yamabe.Surgery.ProductGeometry

end ExoticFourSphere
