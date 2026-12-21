/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BochnerBound
public import LeanPool.LiYau.Symbol.BE

/-! # A finite-dimensional curvature bound from compactness and full rank -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
local notation "Y" => horizontal
namespace Bochner

variable [CompactSpace X]
theorem trace_bound (V : ι → Field I X) (a : ∀ i, CMDiff ∞ (A i)) :
    ∃ B : ℝ, ∀ f : X → ℝ, ∀ x, laplace V A f x ^ 2 ≤
      2 * (Fintype.card ι + 1 : ℝ) * (hessian V f x + B * horizontalPair V f f x) := by
  choose M h using fun i =>
    isCompact_univ.exists_bound_of_continuousOn (a i).continuous.continuousOn
  refine ⟨∑ i, M i ^ 2,fun f x => ?_⟩
  let L := fun i => Y (V i) (Y (V i) f) x - A i x * Y (V i) f x
  have t := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) L
  simp only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at t
  have v (i) : L i ^ 2 ≤ 2 * (horizontalPair V (Y (V i) f) (Y (V i) f) x +
      M i ^ 2 * horizontalPair V f f x) := by
    have k : A i x ^ 2 ≤ M i ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i x trivial) _
    have w := mul_le_mul k (component V i f x) (sq_nonneg _) (sq_nonneg _)
    unfold L
    nlinarith [component V i (Y (V i) f) x,
      sq_nonneg (Y (V i) (Y (V i) f) x + A i x * Y (V i) f x)]
  have m := Finset.sum_le_sum (s := Finset.univ) (fun i _ => v i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul] at m
  refine t.trans ?_
  rw [mul_assoc, mul_left_comm 2]
  exact mul_le_mul (by linarith) m (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end Bochner

open Bochner
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s

variable [Nontrivial E] [CompactSpace X]

theorem SmoothDensity.full_cd (b : ∀ x, FullRank V x)
    (a : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i)) :
    ∃ R : ℝ, (squares V).BakryEmery s (-R) (4 * (Fintype.card ι + 1 : ℝ)) := by
  obtain ⟨R,h⟩ := bochner_bound s b (fun i => (a i).1)
  obtain ⟨B,t⟩ := trace_bound V (fun i => (a i).1)
  refine ⟨R+B/2,?_⟩
  intro f c x
  have d : CMDiff ∞ (horizontalPair V f f) :=
    ContMDiff.sum fun i _ => (smooth (V i) c).mul (smooth (V i) c)
  rw [squares_operator s c a,squares_pair,squares_operator s d a,squares_pair]
  have z : laplace V A f x ^ 2 / (4 * (Fintype.card ι + 1 : ℝ)) ≤
      (hessian V f x + B * horizontalPair V f f x)/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [t f x]
  linarith [h f c x]

end
end LiYau.VectorForm
