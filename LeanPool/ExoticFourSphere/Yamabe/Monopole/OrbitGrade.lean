/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitDefs
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeAlgebra
import Mathlib.Tactic.FinCases

/-! Grading and an infinitesimal stabilizer. -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Monopole.CalibratedOrbit

local notation "A" => GaugeAlgebra.basis (Sum.inl (0,0))
local notation "B" => GaugeAlgebra.basis (Sum.inl (1,0))
local notation "C" => GaugeAlgebra.basis (Sum.inl (2,0))
local notation "D" => GaugeAlgebra.basis (Sum.inr ())

/-- The Lie algebra grading assigned to each calibrated orbit. -/
def grade : CalibratedOrbit → GaugeAlgebra
  | regularOrbit => A + B + C
  | plus => B - D
  | minus => B + D

/-- The selected stabilizer Lie algebra vector at each calibrated orbit. -/
def stab : CalibratedOrbit → GaugeAlgebra
  | regularOrbit => 0
  | plus => A + C - D
  | minus => A + C + D

theorem grade_reg_node (k : Fin 3) :
    GaugeAlgebra.node (some k) regularOrbit.grade = GaugeAlgebra.basis (Sum.inl (k,0)) := by
  fin_cases k <;> simp [grade, GaugeAlgebra.node_basis]

theorem norm_grade_reg_node (k : Fin 3) :
    ‖GaugeAlgebra.node (some k) regularOrbit.grade‖ = 1 := by
  rw [grade_reg_node]; exact GaugeAlgebra.basis.orthonormal.norm_eq_one _

theorem grade_reg_node_none :
    GaugeAlgebra.node none regularOrbit.grade = 0 := by simp [grade, GaugeAlgebra.node_basis]

theorem grade_B (i : CalibratedOrbit) :
    GaugeAlgebra.node (some 1) i.grade = B := by cases i <;> simp [grade, GaugeAlgebra.node_basis]

end Yamabe.Monopole.CalibratedOrbit
end
end

end ExoticFourSphere
