/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Maneuver
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.UI
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Mac.Ignition

/-! # Flat maps from clocks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Igneous.HighSeas
open NSA Growth ScaleSeq Crystal.Deck Arena.Pt

/-- A pair of clocks is temperate when both components are at most `1` in the comparison `≼`. -/
def Temperate (c : Clocks) : Prop := ifst c ≼ 1 ∧ isnd c ≼ 1
/-- The coordinatewise midpoint of two clock pairs. -/
@[internal] def halfway (c d : Clocks) : Clocks :=
  ipair ((ifst c + ifst d)/2) ((isnd c + isnd d)/2)
/-- The squared Euclidean separation of two clock pairs. -/
@[internal] def separation (c d : Clocks) : ℝˢ :=
  (ifst c-ifst d)^2+(isnd c-isnd d)^2

variable {A : Arena topS} {V : A.Obj}

/-- The map `T` from clocks to points is flat when it has the listed distance, defect, UI and anti
properties on temperate clocks. -/
structure Flat (T : Clocks → V.Pt) : Prop where
  distance {c d} : Temperate c → Temperate d →
    ((T c).d (T d)).val^2 =ₐ[2] separation c d
  defect {c d} : Temperate c → Temperate d →
    let m := halfway c d
    2*(((T c).d (T m)).val^2 + ((T m).d (T d)).val^2) - ((T c).d (T d)).val^2 ≺ (U^1834)⁻¹
  ui {c d} : Temperate c → Temperate d → (T c).UI (T d)
  anti (x : ℝ) :
    (T (ipair 0 0)).tail (T (ipair (-1) 1)) (topS.ofReal x)
      =ₐ[2] topS.ofReal (Normal.tail (Real.sqrt 2) x)

end Igneous.HighSeas
end OAI.NumberTheory.RankCircuits
