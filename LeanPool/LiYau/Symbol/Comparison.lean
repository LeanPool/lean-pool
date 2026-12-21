/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Deficit

/-! # Bounded heat subsolution comparison under stochastic completeness -/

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
variable [BorelSpace X] [μ.Regular] [CompleteSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
namespace Comparison
variable {w v : X → ℝ} {M B : ℝ} {u : ℝ → X → ℝ} {a t r : ℝ} {J : Set ℝ}
include s
open Curvature
variable [I.Boundaryless] (d : A.SubunitDistance)
include d
variable {A} {p : ℝ → X → X → ℝ} (K : (A.dirichlet s).Kernel p) (q : SmoothKernel I p)
include K q

/-- The proof uses the L² comparison theorem after adding the heat
evolution of a compact cutoff. Conservation of mass removes the cutoff. -/
theorem bounded (mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
    (c : Smooth I (Ioi 0) u) (j : 0 < a) (i : a ≤ t)
    (z : ∀ x, u a x ≤ 0) (l' : ∀ r ∈ Icc a t, ∀ x, timeD u r x ≤ A.operator s (u r) x)
    (m : 0 ≤ M) (b : ∀ r ∈ Icc a t, ∀ x, u r x ≤ M) (x : X) :
    u t x ≤ 0 := by
  have := s.full
  let := (A.dirichlet s).intrinsic_proper (A.isClosure s).dominant
    ((A.isClosure s).intrinsic s d)
  choose χ h k _ v r using fun n =>
    bump I (isCompact_compactCovering X n) isOpen_univ (subset_univ _)
  have V (n) (y) : |χ n y| ≤ 1 := by rw [abs_of_nonneg (v n y).1]; exact (v n y).2
  have ht := j.trans_le i
  have l : Tendsto (fun n => evolve μ p (χ n) t x) atTop (𝓝 1) := by
    rw [← mass t ht x]
    have C : Continuous (p t x) := (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
    apply tendsto_integral_of_dominated_convergence (p t x)
      (fun n => (C.mul (h n).continuous).aestronglyMeasurable) (K.integrable ht x) _
    · filter_upwards with y
      obtain ⟨n,hn⟩ := mem_iUnion.mp (show y ∈ ⋃ n, compactCovering X n by
        rw [iUnion_compactCovering]; trivial)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [Pi.mul_apply,show χ m y = 1 from (r _ _
        (compactCovering_subset _ hm hn)).self_of_nhds,mul_one]
    intro n
    filter_upwards with y
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (K.pos _ ht x y)]
    exact mul_le_of_le_one_right (K.pos _ ht x y).le (V n y)
  have y : u t x + M*1 + (-M) ≤ 0 := le_of_tendsto'
    (((l.const_mul M).const_add (u t x)).add_const (-M))
    (fun n => deficit s d K q c j i z l' m b (h n) (k n) (V n) x)
  linarith

end Comparison
end DiffusionSymbol
end
end LiYau
