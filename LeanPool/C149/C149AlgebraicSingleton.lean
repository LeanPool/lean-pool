/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RealPolynomialMatrixEncoding
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Topology.Algebra.Polynomial

/-! Algebraicity of a scalar value once a quantifier-free sign description is available, proved
by polynomial sign stability. The subsequent profile modules supply the needed elimination step.
-/

@[expose] public section


noncomputable section
open Filter Polynomial
open scoped Topology

namespace C149.AlgebraicSingleton

/-- Finite Boolean combinations of signs of univariate polynomials. -/
inductive SignFormula (K : Type*) [Semiring K] where
  | truth : SignFormula K
  | eqZero : K[X] → SignFormula K
  | nonneg : K[X] → SignFormula K
  | positive : K[X] → SignFormula K
  | neg : SignFormula K → SignFormula K
  | conj : SignFormula K → SignFormula K → SignFormula K
  | disj : SignFormula K → SignFormula K → SignFormula K

variable {K : Type*} [Field K] [Algebra K ℝ]

/-- Satisfaction of a sign formula at a real value. -/
def SignFormula.Holds (x : ℝ) : SignFormula K → Prop
  | .truth => True
  | .eqZero p => aeval x p=0
  | .nonneg p => 0≤aeval x p
  | .positive p => 0<aeval x p
  | .neg p => ¬p.Holds x
  | .conj p q => p.Holds x ∧ q.Holds x
  | .disj p q => p.Holds x ∨ q.Holds x

theorem polynomial_signs_locally_stable (x : ℝ) (hx : ¬IsAlgebraic K x) (p : K[X]) :
    ∀ᶠ y in 𝓝 x,
      (aeval y p=0 ↔ aeval x p=0) ∧
      (0≤aeval y p ↔ 0≤aeval x p) ∧
      (0<aeval y p ↔ 0<aeval x p) := by
  by_cases hp : p=0
  · simp [hp]
  have hn : aeval x p≠0 := fun h => hx ⟨p,hp,h⟩
  have hc : Continuous (fun y : ℝ => aeval y p) := by
    simpa only [Polynomial.aeval_def] using p.continuous_eval₂ (algebraMap K ℝ)
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have he := hc.continuousAt.eventually_lt continuousAt_const hneg
    filter_upwards [he] with y hy
    simp only [hy.ne, hneg.ne, not_le.mpr hy, not_le.mpr hneg,
      not_lt.mpr hy.le, not_lt.mpr hneg.le]
    simp
  · have he := continuousAt_const.eventually_lt hc.continuousAt hpos
    filter_upwards [he] with y hy
    simp only [hy.ne', hpos.ne', hy.le, hpos.le, hy, hpos]
    simp

theorem SignFormula.locally_stable (f : SignFormula K) (x : ℝ)
    (hx : ¬IsAlgebraic K x) : ∀ᶠ y in 𝓝 x, f.Holds y ↔ f.Holds x := by
  induction f with
  | truth => exact Filter.Eventually.of_forall (fun _ => Iff.rfl)
  | eqZero p => exact (polynomial_signs_locally_stable x hx p).mono (fun _ h => h.1)
  | nonneg p => exact (polynomial_signs_locally_stable x hx p).mono (fun _ h => h.2.1)
  | positive p => exact (polynomial_signs_locally_stable x hx p).mono (fun _ h => h.2.2)
  | neg f ih => exact ih.mono (fun _ h => not_congr h)
  | conj f g ihf ihg =>
    filter_upwards [ihf, ihg] with y hf hg
    exact and_congr hf hg
  | disj f g ihf ihg =>
    filter_upwards [ihf, ihg] with y hf hg
    exact or_congr hf hg

/-- Any point isolated by a finite Boolean combination of polynomial signs
is algebraic over the coefficient field. This requires actual QF syntax. -/
theorem isAlgebraic_of_unique_signFormula (f : SignFormula K) (x : ℝ)
    (hx : f.Holds x) (hunique : ∀ y, f.Holds y → y = x) : IsAlgebraic K x := by
  by_contra htrans
  have he : ∀ᶠ y in 𝓝 x, y=x :=
    (f.locally_stable x htrans).mono (fun y h => hunique y (h.mpr hx))
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp he
  have hy : x+eps/2=x := hball (by
    change dist (x + eps / 2) x < eps
    rw [Real.dist_eq]
    have hp : 0≤eps/2 := by positivity
    rw [show x+eps/2-x=eps/2 by ring, abs_of_nonneg hp]
    linarith)
  linarith

/-- In particular, an algebraic coefficient field gives algebraic values
over Q, with no rationality assumption on the individual coefficients. -/
theorem isAlgebraic_rat_of_unique_signFormula
    [Algebra ℚ K] [IsScalarTower ℚ K ℝ] [Algebra.IsAlgebraic ℚ K]
    (f : SignFormula K) (x : ℝ) (hx : f.Holds x)
    (hunique : ∀ y, f.Holds y → y = x) : IsAlgebraic ℚ x :=
  (isAlgebraic_of_unique_signFormula f x hx hunique).restrictScalars ℚ

end C149.AlgebraicSingleton
