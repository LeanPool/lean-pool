/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Linear

/-! # The weak maximum principle by a smooth nondecreasing test -/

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
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s

theorem no_cap (c : CMDiff ∞ f) {r : ℝ} (j : r < f x) {K : Set X} (k : IsCompact K)
    (b : ∀ y, r < f y → y ∈ K ∧ 0 < A.operator s f y) : False := by
  have := s.locallyFinite
  have := s.full
  let T := fun a => Real.smoothTransition (a-r)
  have d : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp (contDiff_id.sub (contDiff_const
    (c:=r)))
  have m : Monotone T := fun _ _ h => Real.smoothTransition.monotone (sub_le_sub h le_rfl)
  let g := T ∘ f
  have e : CMDiff ∞ g := d.contMDiff.comp c
  have l (y) (h : ¬r < f y) : g y = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))
  have a : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact k fun y hy =>
    (b y (by_contra fun h => hy (l y h))).1
  have z : 0 ≤ ∫ y, A.pair f g y ∂μ := by
    apply integral_nonneg
    intro y
    change 0 ≤ VectorForm.horizontal (A.grad c) (T ∘ f) y
    rw [VectorForm.chain _ c d]
    exact mul_nonneg (A.pair_nonneg f y) m.deriv_nonneg
  have C : Continuous (A.operator s f * g) := (A.op_smooth s c).continuous.mul e.continuous
  have p : 0 < ∫ y, A.operator s f y * g y ∂μ := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x:=x) C
      (C.integrable_of_hasCompactSupport a.mul_left)
    · intro y
      by_cases q : r < f y
      · exact mul_nonneg (b y q).2.le (Real.smoothTransition.nonneg _)
      simp [l y q]
    exact (mul_pos (b x j).2 (Real.smoothTransition.pos_of_pos (sub_pos.mpr j))).ne'
  rw [A.op_parts s c e a] at z
  exact not_lt_of_ge (neg_nonneg.mp z) p

end DiffusionSymbol
end
end LiYau
