/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Effective.Params
public import LeanPool.ABCConjecture.Transport.ExpansionSchedule
import LeanPool.ABCConjecture.Effective.Bounds
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Scl
import LeanPool.ABCConjecture.Assembly.Setup

/-! # Box Scales -/

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC.Transport

/-- Grid and size conditions for the logarithmic scales of a fold plan. -/
structure ScaleConditions (p : Params) (start hub far pad : ℝ) : Prop where
  grid_hub : ∃ j, hub = Expansion.level p.s start j
  grid_far : ∃ j, far = Expansion.level p.s hub j
  grid_pad : ∃ j, pad = Expansion.level p.s hub j
  bounds :
    start = 512 * (p.s : ℝ) ^ 196 ∧
    (p.s : ℝ) ^ 214 ≤ hub ∧ hub ≤ 2 * (p.s : ℝ) ^ 214 ∧
    10 * p.H / p.k ≤ far ∧ far ≤ 2 * (10 * p.H / p.k) ∧
    p.X ^ 100 ≤ pad ∧ pad ≤ 2 * p.X ^ 100

/-- Scales on the geometric grid. We work with *log* sizes as in
`ABC.Transport.Box`. -/
structure Plan (p : Params) where
  /-- Logarithmic size of the starting box on the geometric grid. -/
  start : ℝ
  /-- Logarithmic size of the intermediate box reached from the starting box. -/
  hub : ℝ
  /-- Logarithmic size for the far transports associated with the target height. -/
  far : ℝ
  /-- Logarithmic size of the auxiliary padding box. -/
  pad : ℝ
  scaleConditions : ScaleConditions p start hub far pad

namespace Plan

variable {p : Params} (r : Plan p)

theorem grid_hub : ∃ j, r.hub = Expansion.level p.s r.start j :=
  r.scaleConditions.grid_hub

theorem grid_far : ∃ j, r.far = Expansion.level p.s r.hub j :=
  r.scaleConditions.grid_far

theorem grid_pad : ∃ j, r.pad = Expansion.level p.s r.hub j :=
  r.scaleConditions.grid_pad

theorem bounds :
    r.start = 512 * (p.s : ℝ) ^ 196 ∧
    (p.s : ℝ) ^ 214 ≤ r.hub ∧ r.hub ≤ 2 * (p.s : ℝ) ^ 214 ∧
    10 * p.H / p.k ≤ r.far ∧ r.far ≤ 2 * (10 * p.H / p.k) ∧
    p.X ^ 100 ≤ r.pad ∧ r.pad ≤ 2 * p.X ^ 100 :=
  r.scaleConditions.bounds

end Plan

/-- Put the scales on the grid. -/
theorem plan (p : Params) : Nonempty (Plan p) := by
  obtain ⟨B, gB, Blo, Bhi⟩ := ABC.Assembly.exists_grid_scale
    (u := 512 * (p.s : ℝ) ^ 196) (x := (p.s : ℝ) ^ 214)
    p.one_le_s (by have := p.s_pos; positivity) (by scl only [p.s_lo])
  have hB : 0 < B := (pow_pos p.s_pos _).trans_le Blo
  obtain ⟨F, gF, Flo, Fhi⟩ := ABC.Assembly.exists_grid_scale (x := 10 * p.H / p.k)
    p.one_le_s hB (by scl only [p.bounds, Bhi])
  obtain ⟨L, gL, Llo, Lhi⟩ := ABC.Assembly.exists_grid_scale (x := p.X ^ 100)
    p.one_le_s hB (by scl only [p.bounds, Bhi])
  exact ⟨⟨_, B, F, L, ⟨gB, gF, gL, rfl, Blo, Bhi, Flo, Fhi, Llo, Lhi⟩⟩⟩

end OAI.NumberTheory.ABC.Effective.Fold
