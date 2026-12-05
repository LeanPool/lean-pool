/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusOrientation
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusBasic
import LeanPool.ExoticFourSphere.Yamabe.Fredholm.LinearSign

/-! Continuity of standard torus orientations. -/

namespace ExoticFourSphere

public section

open Set Filter Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

theorem regular_circleOrientation : circleOrientation.Regular := by
  intro x _
  unfold Orientation.RegularWithin
  rw [nhdsWithin_univ]
  filter_upwards [eventually_diff_coord_circle x] with y hy
  rw [hy, LinearOrientation.cmap_id]
  rfl

theorem regular_torusOrientation (n : ℕ) : (torusOrientation n).Regular := by
  intro x _
  unfold Orientation.RegularWithin
  rw [nhdsWithin_univ]
  filter_upwards [eventually_diff_coord_torus x] with y hy
  rw [hy, LinearOrientation.cmap_id]
  rfl

theorem regular_threeTorusOrientation : threeTorusOrientation.Regular :=
  regular_torusOrientation 3

theorem pos_coe_circle : Orientation.real.PreservesOrientation circleOrientation
    (fun x => (x : UnitAddCircle)) := by
  intro x _
  change LinearOrientation.Pos _ _ (diff _ _)
  rw [diff_coe_circle]
  exact LinearOrientation.pos_id _

theorem pos_torusQuotient (n : ℕ) :
    (Orientation.const (LinearOrientation.standard n)).PreservesOrientation (torusOrientation n)
      torusQuotient := by
  intro x _
  change LinearOrientation.Pos _ _ (diff _ _)
  rw [diff_torusQuotient]
  exact LinearOrientation.pos_id _

end Yamabe.Manifolds

end

end ExoticFourSphere
