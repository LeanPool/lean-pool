/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Locally finite signed Radon measures

A signed Radon
measure of possibly infinite total variation is recorded by its Jordan pair `LocalSigned X`: two
locally finite, mutually singular measures; no infinite masses are subtracted. It lives in its
own file because the later height-differentiation results also use it.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Radon

/-- A locally finite signed Radon measure on a locally compact second-countable metric Borel space,
recorded by its Jordan pair: two locally finite, mutually singular positive measures
(spec `LocalSigned`). -/
structure LocalSigned (X : Type*) [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] where
  /-- The positive Jordan part. -/
  pos : Measure X
  /-- The negative Jordan part. -/
  neg : Measure X
  /-- The positive part is locally finite. -/
  pos_lf : IsLocallyFiniteMeasure pos
  /-- The negative part is locally finite. -/
  neg_lf : IsLocallyFiniteMeasure neg
  /-- The two parts are mutually singular. -/
  singular : pos ⟂ₘ neg

end PLaplace.Radon

end
