/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetErrorWeight
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Airy sheet errors asymptotically small -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL.Draft

/-- The measurability and asymptotic smallness condition for the Airy sheet coupling errors. -/
def AirySheetErrorsAsymptoticallySmall {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (o : ℕ → Ω → C(ℝ × ℝ, ℝ)) : Prop :=
  (∀ n, Measurable (o n)) ∧
  ∀ (K : Set (ℝ × ℝ)) (hK : IsCompact K), ∃ (a : ℝ) (ha : 1 < a),
    (∀ᶠ n : ℕ in atTop,
      Integrable (fun w => airySheetErrorWeight K hK a ha (o n w)) μ) ∧
    Tendsto (fun n => ∫ w, airySheetErrorWeight K hK a ha (o n w) ∂μ) atTop (𝓝 1)

end PathLaws.DL.Draft

end
