/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.GeometryDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Flag structures -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Filter Set
open scoped Topology

/-- Centered tail rank. -/
def tailLen {L : Type*} [RankLat L] (f : ℝ → L) (t : ℝ) : ℝ :=
  len (f t) - if t ≤ 0 then total L else 0

/-- Decreasing left continuous family with integrable second moment. -/
structure IsFil {L : Type*} [RankLat L] (f : ℝ → L) : Prop where
  anti : Antitone f
  left (t : ℝ) : ContinuousWithinAt f (Iic t) t
  tail : Integrable (fun t => (1 + |t|) * tailLen f t) volume

universe u

/-- Presentation as filtrations (with integrable second moment) on a rank lattice,
respecting length, order, zero, shifts and dilations. `ind` provides indicator flags,
i.e., scores 1 on the object and 0 otherwise. -/
class Flags (X : Type u) extends BTCone X where
  /-- The type of objects of the rank lattice in which cuts take values. -/
  Obj : Type u
  [rankLat : RankLat Obj]
  /-- The cut of an element `x` at a real level, as an object. -/
  cut : X → ℝ → Obj
  /-- The indicator element of an object, scoring 1 on it and 0 otherwise. -/
  ind : Obj → X
  isFil_cut (x : X) : IsFil (cut x)
  exists_cut (f : ℝ → Obj) : IsFil f → ∃ x, cut x = f
  le_iff_cut {x y : X} : x ≤ y ↔ ∀ t, cut x t ≤ cut y t
  len_eq_cut (x : X) : len x = ∫ t, tailLen (cut x) t
  cut_zero (t : ℝ) : cut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift (x : X) (s t : ℝ) : cut (shift x s) t = cut x (t - s)
  cut_dil {s : ℝ} (h : 0 < s) (x : X) (t : ℝ) : cut (dil s x) t = cut x (t / s)
  cut_ind (U : Obj) (t : ℝ) :
    cut (ind U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

attribute [implicit_reducible] Flags.Obj Flags.rankLat
attribute [instance] Flags.rankLat
export Flags (Obj cut ind isFil_cut exists_cut le_iff_cut len_eq_cut
  cut_zero cut_shift cut_dil cut_ind)

/-- Unique filtration with given levels, if any (0 otherwise). -/
def assemble (X : Type*) [Flags X] (f : ℝ → Obj X) : X := by
  classical
  exact if h : IsFil f then (exists_cut f h).choose else 0

end OAI.NumberTheory.HeckeWeil.AR
