/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Gamma

/-! # Continuity of translations of the positive-time heat flow in form norm -/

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

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L

omit [SecondCountableTopology X] K L [SigmaFinite μ] in
theorem leftL2_continuous (v : Lp ℝ 2 μ) :
    Continuous (fun z : X => leftL2 z v) := by
  let f : C(X × X,X) := ⟨fun q => q.1*q.2,by fun_prop⟩
  exact (continuous_const (y:=v)).compMeasurePreservingLp f.curry.continuous
    (measurePreserving_mul_left μ) (by norm_num)

omit [SecondCountableTopology X] [SigmaFinite μ] in
theorem translate_heat_continuous (v : Lp ℝ 2 μ) (ht : 0 < t) :
    Continuous (fun z : X => K.translate L z (h.heatLift v t)) := by
  refine ((h.heatLift_continuous ht).comp (leftL2_continuous v)).congr ?_
  intro z
  apply h.injective
  simp only [Function.comp_apply,h.j_heatLift _ ht,K.j_translate,K.left_heat L ht]

omit [SecondCountableTopology X] [SigmaFinite μ] [LocallyCompactSpace X] [μ.Regular] in
theorem translate_row_continuous (ht : 0 < t) :
    Continuous (fun z : X => K.translate L z (K.formRow 0 t 1)) := by
  refine ((K.formRow_continuous 0 ht).comp continuous_inv).congr ?_
  intro z
  apply h.injective
  apply Lp.ext
  filter_upwards [K.row_rep h ht z⁻¹,K.translate_rep L z (K.row_rep h ht 1)] with x hx hy
  exact hx.trans (by rw [hy,← L t ht z z⁻¹ x,mul_inv_cancel])

end Kernel
end
end LiYau.FormData.IsDirichlet
