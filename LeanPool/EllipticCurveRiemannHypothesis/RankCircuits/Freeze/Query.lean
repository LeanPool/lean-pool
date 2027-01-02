/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Thin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Sample

/-! # Directions, queries and tests on sensor dials -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Harp
open scoped Surf

variable {E : Env}

/-- A grid key. -/
abbrev SensorDial (E : Env) := Sensor E ⟶ᵢ GridM E

/-- The directions: internal integer-valued functions on the pixels. -/
abbrev Dir (E : Env) := Pixel E ⟶ᵢ ℤˢ

/-- The sensor dial reading the pixel `i` component of its argument. -/
@[internal] def pixel (i : Pixel E) : SensorDial E :=
  ★(fun p => p (.inl i))

/-- The internal sensor dial of a direction `v`, assembled from `Keys.sense`. -/
@[internal] def aim (v : Dir E) : SensorDial E :=
  ★[j := job E](Keys.sense j v)

/-- The direction that is `1` at the pixel `i` and `0` elsewhere. -/
@[internal] def spike (i : Pixel E) : Dir E :=
  ★(Pi.single i 1)

theorem aim_spike (i : Pixel E) : aim (spike i) = pixel i := by
  standardize; funext; simp [Keys.sense,Pi.single_apply,ite_smul,Keys.pad]

/-- The wave obtained by reading the pick `t` after the sensor dial `x`. -/
@[internal] def query (x : SensorDial E) (t : Pick E) : Wave E :=
  ★(Spectral.Test.read t ∘ x)

/-- The wave querying the pick `t` through `c • aim v`. -/
@[internal] def test (c : ℕˢ) (v : Dir E) (t : Pick E) : Wave E :=
  query (c • aim v) t

theorem query_apply (x : SensorDial E) (t : Pick E) (p) :
    query x t p = pickRead t (x p) := by standardize; rfl

theorem test_eq_listen (c : ℕˢ) (v : Dir E) (t : Pick E) :
    test c v t = listen c v (pickRead t) := by standardize; rfl

theorem test_spike (c : ℕˢ) (i : Pixel E) (t : Pick E) :
    test c (spike i) t = query (c • pixel i) t := by rw [test,aim_spike]

theorem query_watch (x : SensorDial E) {t : Pick E} (h : Blue t) : Watch 0 (query x t) := by
  have b : (depthN E : ℝˢ)^100 ≤ watchN := by trop
  refine ⟨le_rfl, fun p => ?_⟩
  rw [query_apply,mul_zero]
  standardize with h b
  exact Job.ward_of_twoWay _ ((h _).mono b)

theorem test_watch (c : ℕˢ) (v : Dir E) {t : Pick E} (h : Blue t) :
    Watch 0 (test c v t) := query_watch _ h

theorem query_buoy (x : SensorDial E) {t : Pick E} (h : Blue t) : Buoy (query x t) :=
  .watch (query_watch _ h) (by trop)

/-- The test at `c` of the spike at `i` using the basic pick of `s`. -/
@[internal] def pin (c : ℕˢ) (i : Pixel E) (s : Hy Bool) :=
  test c (spike i) (basicPick E s)

theorem pin_buoy (c : ℕˢ) (i : Pixel E) (s) : Buoy (pin c i s) :=
  query_buoy _ (basic_blue ..)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
