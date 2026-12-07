/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MoserLatticeColorings.Ring
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_both_colorings_are_geometric :
    LeanPool.MoserLatticeColorings.MoserRing.IsGeometricColoring (κ := ZMod 2 × ZMod 2)
        (⇑LeanPool.MoserLatticeColorings.MoserRing.coloring :
          LeanPool.MoserLatticeColorings.MoserRing → ZMod 2 × ZMod 2) ∧
      LeanPool.MoserLatticeColorings.MoserRing.IsGeometricColoring (κ := ZMod 2 × ZMod 2)
        (⇑LeanPool.MoserLatticeColorings.MoserRing.coloringTwo :
          LeanPool.MoserLatticeColorings.MoserRing → ZMod 2 × ZMod 2) :=
  _root_.LeanPool.MoserLatticeColorings.MoserRing.both_colorings_are_geometric
