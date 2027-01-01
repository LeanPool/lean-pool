/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Controlled

/-! # Energy bounds for comparison without a conservation assumption -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)

variable [MeasurableSpace X] {μ : Measure X}
open Curvature Curvature.Calculus
variable {Z : DiffusionSymbol I X} {u : ℝ → X → ℝ} {a b t R N c : ℝ}

/-- Uniform L¹ bounds on closed positive-time windows. -/
def FiniteSize (μ : Measure X) (v : ℝ → X → ℝ) :=
  ∀ a t : ℝ, 0 < a → a < t → ∃ B, ∀ r ∈ Icc a t,
    Integrable (v r) μ ∧ (∫ x, v r x ∂μ) ≤ B

/-- Finite space-time energies for the two symbols and the time derivative of the heat
solution. -/
def HeatEnergy (Z : DiffusionSymbol I X) (μ : Measure X) (u : ℝ → X → ℝ) :=
  FiniteSize μ (fun r => A.pair (u r) (u r)) ∧
  FiniteSize μ (fun r => Z.pair (u r) (u r)) ∧
  FiniteSize μ (fun r x => (timeD u r x)^2)

omit [MetricSpace X] in
theorem FiniteSize.add {v w : ℝ → X → ℝ} (j : FiniteSize μ v) (k : FiniteSize μ w) :
    FiniteSize μ (fun t x => v t x + w t x) := by
  intro a t i h
  obtain ⟨B,e⟩ := j a t i h
  obtain ⟨C,d⟩ := k a t i h
  refine ⟨B+C,fun r hr => ⟨(e r hr).1.add (d r hr).1,?_⟩⟩
  rw [integral_add (e r hr).1 (d r hr).1]
  exact add_le_add (e r hr).2 (d r hr).2

omit [IsManifold I ∞ X] in
theorem loss_nonneg (b R : ℝ) (n : 0 < N) (i : 0 ≤ t) : 0 ≤ loss b N R t := by
  have E : loss b N R t = (N/2)*t*((b+R*t/2)^2 + (R*t)^2/12) := by unfold loss;ring
  rw [E]
  positivity

omit [IsManifold I ∞ X] in
theorem square_bound {m x y z u v w D : ℝ} (h : 0 ≤ D)
    (i : m ≤ u * x + v * y + w * z)
    (a : u ^ 2 ≤ D) (b : v ^ 2 ≤ D) (c : w ^ 2 ≤ D) :
    (max m 0)^2 ≤ 3*D*(x^2 + y^2 + z^2) := by
  rcases le_total m 0 with j|j
  · rw [max_eq_right j,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_left j]
  apply (pow_le_pow_left₀ j i 2).trans
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg x),
    mul_le_mul_of_nonneg_right b (sq_nonneg y),mul_le_mul_of_nonneg_right c (sq_nonneg z),
    sq_nonneg (u*x-v*y),sq_nonneg (u*x-w*z),sq_nonneg (v*y-w*z)]
omit [MeasurableSpace X] in
theorem log_square (d : CMDiff ∞ f) (j : ∀ x, 0 < f x) {M : ℝ}
    (i : |A.pair (log ∘ f) (log ∘ f) x| ≤ M) :
    (f x * A.pair (log ∘ f) (log ∘ f) x)^2 ≤ M * A.pair f f x := by
  have E : f x ^ 2 * A.pair (log ∘ f) (log ∘ f) x = A.pair f f x := by
    rw [A.log_energy d j,mul_div_cancel₀ _ (pow_ne_zero _ (j x).ne')]
  rw [mul_pow,sq (A.pair _ _ _),← mul_assoc,E,mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans i) (A.pair_nonneg _ _)

theorem window_coefficients (a t b R c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Icc a t, ((r-a)^2)^2 ≤ D ∧
      (c*(r-a)^3)^2 ≤ D ∧ (-timeWeight b R (r-a))^2 ≤ D := by
  let G := fun r => ((r-a)^2)^2 + (c*(r-a)^3)^2 + (-timeWeight b R (r-a))^2
  have H : Continuous G := by unfold G timeWeight; fun_prop
  obtain ⟨B,h⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a t) H.continuousOn
  refine ⟨|B|,abs_nonneg _,fun r hr => ?_⟩
  have z := (le_abs_self (G r)).trans ((h r hr).trans (le_abs_self _))
  unfold G at z
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans
    ((le_add_of_nonneg_right (sq_nonneg _)).trans z),
    (le_add_of_nonneg_left (sq_nonneg _)).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans z),
    (le_add_of_nonneg_left (by positivity)).trans z⟩

end DiffusionSymbol
end
end LiYau
