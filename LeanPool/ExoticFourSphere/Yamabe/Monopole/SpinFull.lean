/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinAxes
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinInfinitesimal
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.FrameConnection

/-! The solder representation of SO(4) is full. -/

namespace ExoticFourSphere

public section
namespace Yamabe.Monopole.SO4
open Manifolds

theorem full : OrthogonalAction.FullLieAction SO4 E4 where
  inj := injective_gl_dLie
  surj := surj_gl_dLie

end Yamabe.Monopole.SO4

end

end ExoticFourSphere
