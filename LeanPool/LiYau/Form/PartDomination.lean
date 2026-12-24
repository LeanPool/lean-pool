/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartComparison

/-! # Domination of the open-set semigroup by the ambient flow -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]


variable {s t : ℝ} (o : IsOpen U) (v : Lp ℝ 2 μ)

theorem part_dominated (hv : ∀ᵐ x ∂μ, 0 ≤ v x) (ht : 0 ≤ t) :
    ∀ᵐ x ∂subMeasure μ U, h.partHeat o t (cutL2 o.measurableSet v) x ≤ h.heat t v x.val := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (subMeasure μ U) := cutL2 o.measurableSet
  let u := fun s => h.partHeat o s (L v)
  let w := fun s => L (h.heat s v)
  have c : Continuous (h.partExcess o v) :=
    (Lp.continuous_posPart.comp ((h.partHeat_continuous o (L v)).sub
      (L.continuous.comp (h.heat_continuous v)))).norm.pow 2
  have a : AntitoneOn (h.partExcess o v) (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv (h.partExcess o v))
      (convex_Icc 0 t) c.continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨_,_,e⟩ := h.partExcess_deriv o v hv hs.1
      exact e.differentiableAt.hasDerivAt.hasDerivWithinAt
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨_,r,e⟩ := h.partExcess_deriv o v hv hs.1
    rwa [e.deriv]
  have z : h.partExcess o v 0 = 0 := by
    have e : Lp.posPart (0 : Lp ℝ 2 (subMeasure μ U)) = 0 :=
      LipschitzWith.compLp_zero _ _
    rw [partExcess,h.partHeat_zero,h.heat_zero,sub_self,e,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have l := a (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  rw [z] at l
  change ‖Lp.posPart (u t - w t)‖^2 ≤ 0 at l
  have e : Lp.posPart (u t - w t) = 0 := norm_eq_zero.mp (by nlinarith)
  have j := Lp.coeFn_posPart (u t - w t)
  rw [e] at j
  filter_upwards [j,Lp.coeFn_zero ℝ 2 (subMeasure μ U),Lp.coeFn_sub (u t) (w t),
    cutL2_ae o.measurableSet (h.heat t v)] with x hx hy hz hi
  rw [hy,hz,Pi.sub_apply] at hx
  have i : w t x = h.heat t v x.val := hi
  exact (sub_nonpos.mp ((le_max_left _ _).trans hx.ge)).trans_eq i

end IsDirichlet
end
end LiYau.FormData
