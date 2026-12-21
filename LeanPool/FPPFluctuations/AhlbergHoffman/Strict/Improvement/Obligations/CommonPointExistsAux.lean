/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PlanarCrossing
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.ContinuousInterpolation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-! # Continuous road coordinates and transverse crossing -/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.CommonPointExistsAux

open Set

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem continuous_walk (p : ParametrizedWalk) : Continuous (walkPoint p) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  exact (Roads.continuous_interpolateSequence (fun k => toPlane (p.val.1 k) i))

theorem coord_continuous (g : RoadGeometry f) (i : Fin 2) :
    Continuous (fun x => abCoord g x i) := by
  fin_cases i
  · change Continuous (fun x => (g.frame x 0 - (g.s : ℝ) * g.frame x 1) / _)
    fun_prop
  · change Continuous (fun x => (g.frame x 1 - (g.s : ℝ) * g.frame x 0) / _)
    fun_prop

theorem coord_sub (g : RoadGeometry f) (x y : Plane) (i : Fin 2) :
    abCoord g (x - y) i = abCoord g x i - abCoord g y i := by
  fin_cases i <;> simp [abCoord] <;> ring

theorem coord_smul (g : RoadGeometry f) (c : ℝ) (x : Plane) (i : Fin 2) :
    abCoord g (c • x) i = c * abCoord g x i := by
  fin_cases i <;> simp [abCoord] <;> ring

theorem coord_A (g : RoadGeometry f) : abCoord g (directionA g) = ![1, 0] := by
  have hd := (one_sub_sq_pos g).ne'
  ext i
  fin_cases i <;> simp [abCoord, frame_directionA, ← pow_two, hd]

theorem coord_B (g : RoadGeometry f) : abCoord g (directionB g) = ![0, 1] := by
  have hd := (one_sub_sq_pos g).ne'
  ext i
  fin_cases i <;> simp [abCoord, frame_directionB, ← pow_two, hd]

theorem coord_injective (g : RoadGeometry f) : Function.Injective (abCoord g) := by
  intro x y h
  apply g.frame.injective
  ext i
  fin_cases i
  · change g.frame x 0 = g.frame y 0
    rw [frame_apply_zero, frame_apply_zero, h]
  · change g.frame x 1 = g.frame y 1
    rw [frame_apply_one, frame_apply_one, h]

end AhlbergHoffman.Strict.Improvement.CommonPointExistsAux
