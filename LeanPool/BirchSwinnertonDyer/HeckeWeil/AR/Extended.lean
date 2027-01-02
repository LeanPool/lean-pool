/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.GeometryDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Extended calls, gaps and distances -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Shifted lattice with compatible extended directed gap. -/
class ELat (X : Type*) extends Lattice X where
  /-- The extended directed gap between two elements, zero exactly when `x ≤ y`. -/
  eGap : X → X → ℝ≥0∞
  /-- The shift of an element by a real amount. -/
  move : X → ℝ → X
  /-- The nonnegative mass constant of the extended lattice. -/
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  eGap_zero {x y} : eGap x y = 0 ↔ x ≤ y
  eGap_chain {x y z} : x ≤ y → y ≤ z → eGap z x = eGap z y + eGap y x
  eGap_inf (x y) : eGap x (x ⊓ y) = eGap x y
  eGap_sup (x y) : eGap (x ⊔ y) y = eGap x y
  move_zero (x) : move x 0 = x
  move_move (x s t) : move (move x s) t = move x (s + t)
  monotone_move (x) : Monotone (move x)
  eGap_move (x y s) : eGap (move x s) (move y s) = eGap x y
  eGap_move_self (x) {s} : 0 ≤ s → eGap (move x s) x = ENNReal.ofReal (mass * s)
export ELat (eGap move)

namespace ELat

variable {X : Type*} [ELat X]

/-- The extended gap from `y` to `x` moved by `s`. -/
def eCall (x y : X) (s : ℝ) : ℝ≥0∞ := eGap y (move x s)

/-- The symmetrized extended gap `eGap x y + eGap y x`. -/
def eD1 (x y : X) : ℝ≥0∞ := eGap x y + eGap y x

/-- Twice the integral over `s > 0` of `eCall x y s + eCall y x s`, the squared extended distance.
-/
def eDsq (x y : X) : ℝ≥0∞ :=
  2 * ∫⁻ s in Ioi 0, eCall x y s + eCall y x s

/-- The extended distance, the square root of `eDsq x y`. -/
def eD (x y : X) : ℝ≥0∞ := eDsq x y ^ (2⁻¹ : ℝ)

/-- Sequential completeness of the quadratic metric. -/
class Full (X : Type*) [ELat X] : Prop where
  complete (u : ℕ → X)
    (h : Tendsto (fun p : ℕ × ℕ => eD (u p.1) (u p.2)) atTop (𝓝 0)) :
    ∃ x, Tendsto (fun n => eD (u n) x) atTop (𝓝 0)

/-- Stronger but elementary condition. -/
def Full1 (X : Type*) [ELat X] : Prop :=
  ∀ u : ℕ → X, Tendsto (fun p : ℕ × ℕ => eD1 (u p.1) (u p.2)) atTop (𝓝 0) →
    ∃ x, Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0)

/-- Finite-distance component. -/
@[ext] structure Part (o : X) where
  /-- The underlying element, at finite distance from the base point `o`. -/
  val : X
  near : eD val o < ⊤
instance (o : X) : CoeOut (Part o) X := ⟨Part.val⟩

end OAI.NumberTheory.HeckeWeil.AR.ELat
