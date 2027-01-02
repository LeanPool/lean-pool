/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Call
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CallLaw
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Strike

/-! # Consequences of `StrikeAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Set
open scoped ENNReal unitInterval

universe u

variable {X : Type*} [WBT X] [LawTheory X] {x y : X}

lemma displ_unique {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun t => t) μ) (h : ∀ s, call x y s = strike μ s) :
    displ x y = μ :=
  strike_ext (displ_int ..) hμ (fun s => (displ_call ..).trans (h s))

end OAI.NumberTheory.HeckeWeil.AR
