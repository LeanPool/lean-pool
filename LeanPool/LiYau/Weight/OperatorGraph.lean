/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Adjoint
public import LeanPool.LiYau.Weight.Form
public import LeanPool.LiYau.Form.HeatEquation

/-! # Identification of generator graphs under a bounded change of speed -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)


open ContinuousLinearMap

theorem operator_iff (f : Lp ℝ 2 μ) (g : Lp ℝ 2 w.vol) :
    (w.form H).HasOperator (w.forward f) g ↔ D.HasOperator f (adjoint w.forward g) := by
  constructor
  · rintro ⟨u,e,k⟩
    refine ⟨w.equiv H u,w.transport.injective e,fun v => ?_⟩
    rw [adjoint_inner_left]
    exact k ((w.equiv H).symm v)
  rintro ⟨u,e,k⟩
  refine ⟨(w.equiv H).symm u,congrArg w.forward e,fun v => ?_⟩
  have t := k (w.equiv H v)
  rw [adjoint_inner_left] at t
  exact t

theorem operator_transfer (f g : Lp ℝ 2 μ) :
    (w.form H).HasOperator (w.forward f) (adjoint w.backward g) ↔ D.HasOperator f g := by
  rw [w.operator_iff,w.cancel]

theorem domain_iff (f : Lp ℝ 2 μ) :
    (∃ g, (w.form H).HasOperator (w.forward f) g) ↔ ∃ g, D.HasOperator f g :=
  ⟨fun ⟨g,e⟩ => ⟨_,(w.operator_iff H f g).mp e⟩,
    fun ⟨g,e⟩ => ⟨_,(w.operator_transfer H f g).mpr e⟩⟩

theorem generator [CompleteSpace F] (f g : Lp ℝ 2 μ) :
    HasDerivWithinAt (fun t => (w.dirichlet H).heat t (w.forward f))
        (-(adjoint w.backward g)) (Ici 0) 0 ↔
      HasDerivWithinAt (fun t => H.heat t f) (-g) (Ici 0) 0 := by
  rw [(w.dirichlet H).generator_iff,H.generator_iff,w.operator_transfer]

end Weight
end
end LiYau
