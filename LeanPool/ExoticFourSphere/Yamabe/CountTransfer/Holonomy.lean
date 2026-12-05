/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Sectors
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Marking.Marker
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Operator

namespace OAI

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.CountTransfer
open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

open Yamabe.TorusCap.Marking

/-- At either slope every target solution's core holonomies are in the
window giving discrete, locally constant lifted holonomy labels. -/
def HolonomyBound (s : CountTransfer) : Prop :=
  ∀ p B v, s.Mark p B v → ∀ c, B.SmoothConfig ⊤ c → (s.equation p).operator B c = 0 →
    Label.holonomyPair (restriction (s.glue p).right B v c) ∈ Label.window p

end Yamabe.CountTransfer

end

end

end OAI
