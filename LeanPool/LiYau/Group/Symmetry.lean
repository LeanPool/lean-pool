/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.LeftForm

/-! # Left invariance of the form is equivalent to left invariance of the kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

omit [SecondCountableTopology X]
namespace Kernel
variable (K : h.Kernel p) [μ.IsOpenPosMeasure]
include K

theorem row_shift (H : LeftForm D) (z : X) (ht : 0 < t) (x : X) :
    leftL2 z (K.row t (z*x)) = K.row t x := by
  apply ext_inner_left ℝ
  intro v
  let w := leftL2 z⁻¹ v
  have e : leftL2 z w = v := leftL2_inverse z v
  have q : (fun x => inner ℝ w (K.row t (z*x))) =ᵐ[μ] (fun x => inner ℝ v (K.row t x)) := by
    have i := K.heat_version ht v
    rw [← e,← H.heat (h:=h) z ht.le,e] at i
    filter_upwards [i,leftL2_rep z (h.heat t w),
      (measurePreserving_mul_left μ z).quasiMeasurePreserving.ae (K.heat_version ht w)]
      with y h₁ h₂ h₃
    exact h₃.symm.trans (h₂.symm.trans h₁)
  have u := Measure.eq_of_ae_eq q
    (continuous_const.inner ((K.row_continuous ht).comp (continuous_const.mul continuous_id)))
    (continuous_const.inner (K.row_continuous ht))
  exact (congrArg (fun a => inner ℝ a (leftL2 z (K.row t (z*x)))) e.symm).trans
    ((LinearIsometry.inner_map_map (leftL2 z) _ _).trans (congrFun u x))

theorem left_iff : LeftKernel p ↔ LeftForm D := by
  refine ⟨fun L z u => ⟨K.translate L z u,K.j_translate L z u,K.translate_energy L z u u⟩,?_⟩
  intro H t ht z x y
  have e : (fun y => p t (z*x) (z*y)) =ᵐ[μ] p t x := by
    have i := K.row_ae ht x
    rw [← K.row_shift H z ht] at i
    filter_upwards [i,leftL2_rep z (K.row t (z*x)),
      (measurePreserving_mul_left μ z).quasiMeasurePreserving.ae (K.row_ae ht (z*x))]
      with w hw he ha
    exact ha.symm.trans (he.symm.trans hw)
  exact congrFun (Measure.eq_of_ae_eq e
    ((K.spatial t ht).comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
    ((K.spatial t ht).comp (continuous_const.prodMk continuous_id))) y

end Kernel
end
end LiYau.FormData.IsDirichlet
