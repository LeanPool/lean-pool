/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Divergence

/-! # The product rule for the density divergence operator -/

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
local notation "Y" => VectorForm.horizontal

theorem op_product (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    A.operator s (f*g) x = f x * A.operator s g x + g x * A.operator s f x +
      2 * A.pair f g x := by
  have := s.locallyFinite
  let Z := fun (f g : X → ℝ) => (-A.operator s f)*g - A.pair f g
  have C {u v : X → ℝ} (a : CMDiff ∞ u) (b : CMDiff ∞ v) : CMDiff ∞ (Z u v) :=
    ((A.op_smooth s a).neg.mul b).sub (VectorForm.smooth (A.grad a) b)
  have e : A.operator s (f*g) x = -(Z g f + Z f g) x := by
    apply A.op_local s isOpen_univ (mem_univ x) (c.mul d) ((C d c).add (C c d))
    intro b a k _
    have r (y) : A.pair (f*g) b y = f y * Y (A.grad d) b y + g y * Y (A.grad c) b y := by
      rw [A.pair_comm]
      change Y (A.grad a) (f*g) y = f y * A.pair g b y + g y * A.pair f b y
      rw [VectorForm.horizontal_mul _ c d,A.pair_comm g b,A.pair_comm f b]
      rfl
    simp_rw [r,Pi.add_apply,add_mul]
    rw [integral_add,integral_add,weighted_parts (A.op_adjoint s d) c a k,
      weighted_parts (A.op_adjoint s c) d a k]
    · rfl
    · exact ((C d c).continuous.mul a.continuous).integrable_of_hasCompactSupport k.mul_left
    · exact ((C c d).continuous.mul a.continuous).integrable_of_hasCompactSupport k.mul_left
    · exact Continuous.integrable_of_hasCompactSupport
        (c.continuous.mul (VectorForm.horizontal_continuous _ a)) (VectorForm.compact _ k).mul_left
    · exact Continuous.integrable_of_hasCompactSupport
        (d.continuous.mul (VectorForm.horizontal_continuous _ a)) (VectorForm.compact _ k).mul_left
  rw [e]
  simp only [Z,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,A.pair_comm g f]
  ring

end DiffusionSymbol
end
end LiYau
