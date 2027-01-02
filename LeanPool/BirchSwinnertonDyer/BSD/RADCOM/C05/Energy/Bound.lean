/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.Bundles

/-!
# Quantitative growth hypothesis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L V : Type*} [RankLat L] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [One V] [LE V]

/-- Degree laws with a growth bound. -/
structure EBound (d : Deg L V) (c : ℝ) : Prop extends d.EBase where
  nonneg : 0 ≤ c
  bound : ∀ x : F L, d.FinReg x → d.fd x ≤ (c * size x) • (1 : V)

end OAI.NumberTheory.BSD.RADCOM.Deg
