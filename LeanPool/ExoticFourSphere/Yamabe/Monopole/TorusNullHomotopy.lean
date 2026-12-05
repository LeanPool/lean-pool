/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeCoverTopology
public import Mathlib.Topology.Instances.AddCircle.Real
import LeanPool.ExoticFourSphere.Yamabe.Clutching.TorusLift
import LeanPool.ExoticFourSphere.Yamabe.Monopole.QuaternionSphereMaps

/-!
# Monopole: Torus Null Homotopy
-/

namespace ExoticFourSphere

public section
namespace Yamabe.Monopole.UniversalGaugeCover

open scoped unitInterval

lemma torus_null (g : UnitAddCircle × UnitAddCircle → UniversalGaugeCover) (cg : Continuous g) :
    ∃ h : I × (UnitAddCircle × UnitAddCircle) → UniversalGaugeCover, Continuous h ∧
      (∀ x, h (0,x) = g x) ∧ ∀ x, h (1,x) = 1 := by
  let g' (i : Fin 3) : C(UnitAddCircle × UnitAddCircle, Sp1) :=
    ⟨_, (continuous_pr i).comp cg⟩
  let H (i) := (Sp1.torus_null (g' i)).some
  refine ⟨fun z => mk (fun i => H i z) ((1 - (z.1 : ℝ)) * last (g z.2)),
    continuous_mk (continuous_pi (fun i => (H i).continuous)) (by fun_prop), ?_, ?_⟩
  · intro x
    apply ext
    · intro i
      exact (H i).map_zero_left x
    · simp
  · intro x
    apply ext
    · intro i
      exact (H i).map_one_left x
    · simp

lemma null_iff {f : UnitAddCircle × UnitAddCircle → GaugeGroup} (cf : Continuous f) :
    (∃ h : I × (UnitAddCircle × UnitAddCircle) → GaugeGroup, Continuous h ∧
      (∀ x, h (0,x) = f x) ∧ ∀ x, h (1,x) = 1) ↔
    wind (fun t => f ((t : ℝ), 0)) = 1 ∧ wind (fun t => f (0, (t : ℝ))) = 1 :=
  Clutching.TorusLift.null_iff cover0 torus_null cf

end Yamabe.Monopole.UniversalGaugeCover

end

end ExoticFourSphere
