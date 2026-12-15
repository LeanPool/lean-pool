/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothGroupHom.CoveringHom
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGauge

/-!
# Monopole: Spin Cover
-/

namespace ExoticFourSphere

public section
namespace Yamabe.Monopole

namespace Spin4

theorem rot_isCover : rot.IsCover :=
  ⟨surjective_rot, pick, sa_pick, eventually_pick_rot, .of_forall rot_pick⟩

end Spin4

theorem SpinGaugeGroup.proj_isCover : SpinGaugeGroup.proj.IsCover :=
  .of_smoothCover SpinGaugeGroup.proj_smoothCover

end Yamabe.Monopole

end

end ExoticFourSphere
