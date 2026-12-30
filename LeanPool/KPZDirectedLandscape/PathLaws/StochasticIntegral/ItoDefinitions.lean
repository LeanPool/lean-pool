/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12Function
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionGradient
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionGenerator
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionProductGradient
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionProductGenerator
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12Function
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionEval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionGradient
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionGenerator
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionProductGradient
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionProductGenerator
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.IsLocalBrownianIntegral

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Stopped
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.QuadraticSums
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteHorizon
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Process.Stopping

/-! # Ito definitions -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

example {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : C12Function ι T) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.gradient u x = fderiv ℝ (F.toFun (u.val : ℝ)) x := rfl

example {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F : C12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.generator a u x = F.timeDeriv (u.val : ℝ) x + (1 / 2 : ℝ) *
      ∑ i, ∑ j, a i j * (fderiv ℝ (fderiv ℝ (F.toFun (u.val : ℝ))) x
        (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) := rfl

example {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : C12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.productGradient G u x =
      F.toFun (u.val : ℝ) x • G.gradient u x + G.toFun (u.val : ℝ) x • F.gradient u x := rfl

example {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F G : C12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.productGenerator G a u x = F.toFun (u.val : ℝ) x * G.generator a u x +
      G.toFun (u.val : ℝ) x * F.generator a u x +
      ∑ i, ∑ j, a i j * F.gradient u x (EuclideanSpace.single i 1) *
        G.gradient u x (EuclideanSpace.single j 1) := rfl

example {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : ComplexC12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.eval u x = (F.re.toFun (u.val : ℝ) x : ℂ) +
      Complex.I * (F.im.toFun (u.val : ℝ) x : ℂ) := rfl

example {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : ComplexC12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.gradient u x = Complex.ofRealCLM.comp (F.re.gradient u x) +
      Complex.I • (Complex.ofRealCLM.comp (F.im.gradient u x)) := rfl

example {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F : ComplexC12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.generator a u x = (F.re.generator a u x : ℂ) +
      Complex.I * (F.im.generator a u x : ℂ) := rfl

example {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : ComplexC12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.productGradient G u x = F.eval u x • G.gradient u x +
      G.eval u x • F.gradient u x := rfl

example {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F G : ComplexC12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    F.productGenerator G a u x = F.eval u x * G.generator a u x +
      G.eval u x * F.generator a u x +
      ∑ i, ∑ j, (a i j : ℂ) * F.gradient u x (EuclideanSpace.single i 1) *
        G.gradient u x (EuclideanSpace.single j 1) := rfl

example
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (H I : Set.Iic T → Ω → ℝ) :
    IsLocalBrownianIntegral hB i H I ↔
      (∀ u : Set.Iic T, Measurable[ℱ u.val] (I u)) ∧
      (∀ᵐ ω ∂P, Continuous (fun u : Set.Iic T => I u ω)) ∧
      ∃ ρ : ℕ → Ω → Set.Iic T,
        (∀ n, IsStoppingTime ℱ (fun ω => ((ρ n ω).val : WithTop ℝ≥0))) ∧
        (∀ ω, Monotone (fun n => ρ n ω)) ∧
        (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = ⟨T, le_rfl⟩) ∧
        ∀ n, ∃ (f : elementaryIntegralDomain ℱ T P) (J : Set.Iic T → Ω → ℝ),
          (∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
            f.val z = if z.1 ≤ (ρ n z.2).val then H ⟨z.1, hz⟩ z.2 else 0) ∧
          IsContinuousBrownianIntegral hB i f J ∧
          ∀ᵐ ω ∂P, ∀ u : Set.Iic T, J u ω = I (min u (ρ n ω)) ω := Iff.rfl

end PathLaws

end
