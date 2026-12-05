/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.BlockAssembly

/-!
# Positive-inclusion hypotheses for the exterior

These suffice for all hexagon-frame bookkeeping. In particular we don't
need to characterize the corner points remaining in the exterior.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.Holonomy

/-- Data for exterior facts consisting of `inside`. -/
structure ExteriorFacts (S : Set blockManifold) : Prop where
  /-- Includes block interiors. -/
  inside (z : BlockPoint) (hz : z ∈ interior BlockPoint.core) : blockMap z ∈ S
  /-- Includes all open faces, except on arc seams.
      For seam 9 (first-factor cuff), only require bases away from edge 0.
      For seam 0 use the other side instead (`snd`). -/
  fst (e : Seam) (he : e ≠ ⟨false,0⟩) (a : UnitAddCircle) (x : Pants)
    (hx : x ∈ interior Pants.core)
    (hedge : e = ⟨true,0⟩ → x ∉ Pants.edge 0) :
    blockMap (BlockPoint.firstMap e ((0,a),x)) ∈ S
  /-- Face 3 (second-factor cuff), away from edge 0. -/
  snd (a : UnitAddCircle) (x : Pants)
    (hx : x ∈ interior Pants.core) (hedge : x ∉ Pants.edge 0) :
    blockMap (BlockPoint.secondMap ⟨false,0⟩ ((0,a),x)) ∈ S

end Yamabe.Surgery.Holonomy

end

end

end ExoticFourSphere
