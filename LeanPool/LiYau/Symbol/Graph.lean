/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Tests

/-! # The graph inner product before separation and completion -/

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
variable {A} [BorelSpace X] [IsFiniteMeasureOnCompacts μ]
namespace Test
variable (u v : A.Test μ)

/-- The graph inner product on test functions, combining L² and symbol energy. -/
@[instance_reducible]
def graph : PreInnerProductSpace.Core ℝ (A.Test μ) where
  inner a b := inner ℝ (value a) (value b) + ∫ x, A.pair a.val b.val x ∂μ
  conj_inner_symm a b := by
    simp only [RCLike.conj_to_real,real_inner_comm (value b),A.pair_comm b.val]
  re_inner_nonneg a := by
    change 0 ≤ inner ℝ (value a) (value a) + _
    exact add_nonneg real_inner_self_nonneg (integral_nonneg (A.pair_nonneg _))
  add_left a b c := by
    rw [map_add,inner_add_left,add_add_add_comm (inner ℝ (value a) (value c))
      (∫ x, A.pair a.val c.val x ∂μ),← integral_add (a.integrable c) (b.integrable c)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [A.pair_comm _ c.val,A.pair_comm a.val c.val,A.pair_comm b.val c.val]
    exact component_add (fun _ : Unit => A.grad c.smooth) a.smooth b.smooth (some ()) x
  smul_left a b r := by
    rw [map_smul,real_inner_smul_left,RCLike.conj_to_real,mul_add,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [A.pair_comm _ b.val,A.pair_comm a.val b.val]
    exact component_smul (fun _ : Unit => A.grad b.smooth) a.smooth r (some ()) x

instance : SeminormedAddCommGroup (A.Test μ) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ graph

instance : InnerProductSpace ℝ (A.Test μ) := InnerProductSpace.ofCore graph

theorem inner_eq : inner ℝ u v = inner ℝ (value u) (value v) +
    ∫ x, A.pair u.val v.val x ∂μ := rfl

theorem contract : ‖value u‖ ≤ ‖u‖ := by
  have b := inner_eq u u
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at b
  exact le_of_sq_le_sq (b.symm ▸ le_add_of_nonneg_right
    (integral_nonneg (μ:=μ) (A.pair_nonneg u.val))) (norm_nonneg _)

end Test
end DiffusionSymbol
end
end LiYau
