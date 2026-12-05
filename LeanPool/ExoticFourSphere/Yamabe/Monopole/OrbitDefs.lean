/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.DeriveFintype

/-!
The three calibrated orbits are represented by a regular spinor and two singular spinors.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Monopole

/-- The calibrated orbit with `regularOrbit`. -/
inductive CalibratedOrbit
  | regularOrbit | plus | minus
  deriving DecidableEq

instance : Fintype CalibratedOrbit :=
  ⟨{.regularOrbit, .plus, .minus}, by intro t; cases t <;> simp⟩

namespace CalibratedOrbit

/-- Reverse the singular sign label and fix the regular orbit. -/
def rev : CalibratedOrbit → CalibratedOrbit
  | .regularOrbit => .regularOrbit
  | .plus => .minus
  | .minus => .plus

@[simp] theorem rev_rev (i : CalibratedOrbit) : i.rev.rev = i := by cases i <;> rfl

/-- Kappa defined by `Real.sqrt 2 / 4`. -/
def kappa : ℂ := Real.sqrt 2 / 4

/-- Sigma defined by `Real.sqrt (1 - Real.sqrt 2 / 2)`. -/
def sigma : ℝ := Real.sqrt (1 - Real.sqrt 2 / 2)

/-- Tau defined by `Real.sqrt ((Real.sqrt 2 - 1)/2)`. -/
def tau : ℝ := Real.sqrt ((Real.sqrt 2 - 1)/2)

/-- The weight coordinates of the regular reference spinor. -/
def regular : Weight → ℂ
  | .inl (a,b,c) =>
      if a = 0 ∧ b = 1 ∧ c = 0 then kappa else if a = 0 ∧ b = 0 ∧ c = 1 then kappa else 0
  | .inr (a,b,d) =>
      if a = 0 ∧ b = 1 then (if d = 0 then kappa else -kappa)
      else if a = 1 ∧ b = 0 then 1/2 else 0

/-- The weight coordinates of a singular reference spinor for the selected sign. -/
def singular (k : Fin 2) : Weight → ℂ
  | .inl (a,b,c) => if a + c = 1 ∧ b = 0 then sigma else 0
  | .inr (a,b,d) =>
      if d = k then (if a = 0 ∧ b = 0 then tau else 0) else (if a = 1 ∧ b = 1 then tau else 0)

/-- The reference spinor coordinates associated with an orbit label. -/
def coord : CalibratedOrbit → Weight → ℂ
  | .regularOrbit => regular
  | .plus => singular 0
  | .minus => singular 1

/-- The value of `Spinor.mk i.coord`. -/
def v (i : CalibratedOrbit) : Spinor := Spinor.mk i.coord

@[simp] theorem v_apply (i : CalibratedOrbit) (w : Weight) : i.v w = i.coord w :=
  Spinor.mk_apply _ _

end CalibratedOrbit
end Yamabe.Monopole
end
end

end ExoticFourSphere
