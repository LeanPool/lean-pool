/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RTrop

/-! # Observations and vanishing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

open Growth

/-- Observation precision: a scale and a unit for measuring loss.
Nonnegative costs matter insofar as, after division by the unit,
they are not tiny at this scale. -/
structure Obs (G : Scale) where
  /-- The scale of the observation, at most `G`. -/
  q : Scale
  le : q ≤ G
  /-- The positive unit of the observation, equal to `1` by default. -/
  unit : G.R := 1
  pos : 0 < unit := by exact zero_lt_one

attribute [trop_trigger Obs.unit] Obs.pos

variable {G : Scale}

@[trop_trigger Scale.v] theorem Obs.q_mod (s : Obs G) : G.Mod s.q.v := s.le

/-- Finest observation precision; no further strictification. -/
instance : Top (Obs G) := ⟨{ q := G, le := le_rfl }⟩

@[simp] theorem Obs.top_q : (⊤ : Obs G).q = G := rfl
@[simp] theorem Obs.top_unit : (⊤ : Obs G).unit = 1 := rfl

/-- `x` vanishes at the observation `s` when its value is almost less than the unit of `s` at the
scale of `s`. -/
@[trop_unfold] def Obs.Vanish (s : Obs G) (x : G.R) :=
  x.val ≺ₐ[s.q.v] s.unit.val

theorem Obs.vanish_iff (s : Obs G) (x : G.R) :
    s.Vanish x ↔ s.q.Tiny (x / s.unit).val := by rtrop

@[simp] theorem vanish_top {x : G.R} : (⊤ : Obs G).Vanish x ↔ x = 0 := by
  rw [Obs.vanish_iff, Obs.top_q, Obs.top_unit, div_one]
  rtrop

/-- Pull arity hypothesis up to the finest scale. -/
theorem Obs.small (s : Obs G) (I : NSA.Obj) [s.q.Small I] : G.Small I :=
  .of_mod (fin := s.q.small_hFinite I) (by rtrop [s.q.small_mod I])

end OAI.NumberTheory.RankCircuits.HX
