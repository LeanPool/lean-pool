/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeCoverGroup
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeGroupLie

/-!
# Monopole: Gauge Cover Smooth
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Monopole

open Manifolds

theorem GaugeGroup.proj_isCover : GaugeGroup.proj.IsCover :=
  .of_cover ⟨GaugeGroup.proj0_surjective, GaugeGroup.proj0_cover⟩

theorem AdjointGaugeGroup.proj_isCover : AdjointGaugeGroup.proj.IsCover :=
  .of_cover ⟨AdjointGaugeGroup.proj0_surjective, AdjointGaugeGroup.proj0_cover⟩

namespace UniversalGaugeCover

/-- To gauge group defined by `GaugeGroup.proj.comp toLift`. -/
def toGaugeGroup : UniversalGaugeCover →G GaugeGroup := GaugeGroup.proj.comp toLift

theorem toGau_apply (g : UniversalGaugeCover) : toGaugeGroup g = GaugeGroup.proj (toLift g) := rfl

theorem toGau_apply₀ (g : UniversalGaugeCover) : toGaugeGroup g = toGau0 g := rfl

theorem cover : toGaugeGroup.IsCover :=
  .of_cover cover0

@[simp] theorem dLie_toGau : toGaugeGroup.dLie = ContinuousLinearMap.id ℝ GaugeAlgebra := by
  rw [toGaugeGroup, SmoothGroupHom.dLie_comp, GaugeGroup.dLie_proj, dLie_toLift]
  rfl

theorem toGau_exp (x : GaugeAlgebra) : toGaugeGroup
    (Lie.exp UniversalGaugeCover x) = Lie.exp GaugeGroup x := by
  rw [SmoothGroupHom.map_exp, dLie_toGau]
  rfl

end UniversalGaugeCover

end Yamabe.Monopole

end

end ExoticFourSphere
