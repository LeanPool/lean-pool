/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Space

/-! # Product estimates on the test space without differentiating a square root -/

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


omit [MeasurableSpace X] in
theorem pair_product (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    A.pair (f*g) (f*g) x ≤
      2 * f x ^ 2 * A.pair g g x + 2 * g x ^ 2 * A.pair f f x := by
  have b := A.nonneg x (f x • mvfderiv I g x - g x • mvfderiv I f x)
  unfold pair
  rw [mvfderiv_mul ((c x).mdifferentiableAt (by simp)) ((d x).mdifferentiableAt (by simp))]
  have plus (v : TangentSpace I x) :
      (f x • mvfderiv I g x + g x • mvfderiv I f x) v =
        f x * mvfderiv I g x v + g x * mvfderiv I f x v := rfl
  have minus (v : TangentSpace I x) :
      (f x • mvfderiv I g x - g x • mvfderiv I f x) v =
        f x * mvfderiv I g x v - g x * mvfderiv I f x v := rfl
  simp only [map_add,map_sub,map_smul,plus,minus,smul_eq_mul] at b ⊢
  linarith

variable {A}
namespace Test
variable (u v : A.Test μ)

/-- Multiply a test function by the fixed smooth compactly supported multiplier. -/
def product : A.Test μ →ₗ[ℝ] A.Test μ where
  toFun w := (⟨u.val*w.val,u.smooth.mul w.smooth,u.compact.mul_right⟩ : ↥(A.tests μ))
  map_add' a b := by
    apply Subtype.ext (p:=fun f => f ∈ A.tests μ)
    exact mul_add u.val a.val b.val
  map_smul' r a := by
    apply Subtype.ext (p:=fun f => f ∈ A.tests μ)
    exact mul_smul_comm r u.val a.val

theorem product_val : (u.product v).val = u.val*v.val := rfl

variable [BorelSpace X] [IsFiniteMeasureOnCompacts μ]

theorem norm_sq : ‖u‖^2 = ∫ x, u.val x ^ 2 + A.pair u.val u.val x ∂μ := by
  rw [← real_inner_self_eq_norm_sq,u.inner_eq,VectorForm.pairing u.value_ae,
    integral_add _ (u.integrable u)]
  · congr 1
    apply integral_congr_ae
    filter_upwards [u.value_ae] with x hx
    rw [hx,sq]
  · simp_rw [sq]
    exact (u.smooth.continuous.mul u.smooth.continuous).integrable_of_hasCompactSupport
      u.compact.mul_right

end Test
end DiffusionSymbol
end
end LiYau
