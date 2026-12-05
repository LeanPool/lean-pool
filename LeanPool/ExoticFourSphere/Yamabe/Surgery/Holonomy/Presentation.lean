/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Holonomy.PresentationData
import LeanPool.ExoticFourSphere.Yamabe.Surgery.FrameHolonomy.Descent

/-!
# Holonomy: Presentation
-/

namespace ExoticFourSphere

namespace Yamabe.Surgery.Holonomy

open DiscreteConnection

public theorem exists_pathRelations {G : Type} [Group G] {A : blockManifold → blockManifold → G}
    {S : Set blockManifold}
    (hS : ExteriorFacts S) (hA : Flat A S) :
    Nonempty (PathRelations A S) :=
  Yamabe.Surgery.FrameHolonomy.exists_pathRelations_aux hS hA

end Yamabe.Surgery.Holonomy

end ExoticFourSphere
