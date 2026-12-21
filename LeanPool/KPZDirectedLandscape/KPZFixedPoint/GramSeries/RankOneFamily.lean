/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Rank-one parameter integrals and their analytic domain. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- A measure-indexed family of left and right functions defining rank-one kernels. -/
structure RankOneFamily (X Θ : Type*) [MeasurableSpace Θ] where
  /-- The measure over the rank-one factors. -/
  law : Measure Θ
  /-- The first-variable function of each rank-one kernel. -/
  left : Θ → X → ℝ
  /-- The second-variable function of each rank-one kernel. -/
  right : Θ → X → ℝ

/-- The kernel formed by integrating the product of the two factors. -/
noncomputable def rankOneKernel {X Θ : Type*} [MeasurableSpace Θ]
    (f : RankOneFamily X Θ) (x y : X) : ℝ :=
  ∫ θ, f.left θ x * f.right θ y ∂f.law

/-- The integrated product of the two factor `L²` norms. -/
noncomputable def rankOneMass {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (μ : Measure X) (f : RankOneFamily X Θ) : ℝ :=
  ∫ θ, Real.sqrt (∫ x, (f.left θ x) ^ 2 ∂μ) *
    Real.sqrt (∫ y, (f.right θ y) ^ 2 ∂μ) ∂f.law

/-- Measurability and integrability conditions for a rank-one Fredholm representation. -/
structure RankOneIntegrable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (μ : Measure X) (f : RankOneFamily X Θ) : Prop where
  sigmaFinite_law : SigmaFinite f.law
  measurable_left : StronglyMeasurable (Function.uncurry f.left)
  measurable_right : StronglyMeasurable (Function.uncurry f.right)
  square_left : ∀ᵐ θ ∂f.law, Integrable (fun x => (f.left θ x) ^ 2) μ
  square_right : ∀ᵐ θ ∂f.law, Integrable (fun y => (f.right θ y) ^ 2) μ
  eval_integrable : ∀ x y, Integrable (fun θ => f.left θ x * f.right θ y) f.law
  mass_integrable : Integrable (fun θ => Real.sqrt (∫ x, (f.left θ x) ^ 2 ∂μ) *
    Real.sqrt (∫ y, (f.right θ y) ^ 2 ∂μ)) f.law

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- The product of the `L²` norms of the factors at one index. -/
noncomputable def rankOneWeight (μ : Measure X) (f : RankOneFamily X Θ) (θ : Θ) : ℝ :=
  Real.sqrt (∫ x, (f.left θ x) ^ 2 ∂μ) * Real.sqrt (∫ y, (f.right θ y) ^ 2 ∂μ)

theorem rankOneWeight_nonneg (μ : Measure X) (f : RankOneFamily X Θ) (θ : Θ) :
    0 ≤ rankOneWeight μ f θ :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem rankOneMass_nonneg (μ : Measure X) (f : RankOneFamily X Θ) :
    0 ≤ rankOneMass μ f :=
  integral_nonneg (rankOneWeight_nonneg μ f)

theorem rankOneKernel_stronglyMeasurable {μ : Measure X} {f : RankOneFamily X Θ}
    (hf : RankOneIntegrable μ f) : StronglyMeasurable (Function.uncurry (rankOneKernel f)) := by
  let := hf.sigmaFinite_law
  have hl : Measurable (fun p : (X × X) × Θ => (p.2, p.1.1)) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hr : Measurable (fun p : (X × X) × Θ => (p.2, p.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  exact ((hf.measurable_left.comp_measurable hl).mul
    (hf.measurable_right.comp_measurable hr)).integral_prod_right'

end KPZDirectedLandscape.KPZFixedPoint

end
