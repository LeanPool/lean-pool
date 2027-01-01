/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeasureQuad
public import LeanPool.LiYau.Group.Orbit
public import LeanPool.LiYau.Form.GraphLimit

/-! # Covariance of the core energy measures before constructing densities -/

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

variable [LocallyCompactSpace X] [μ.Regular]
namespace LeftForm
variable (Z : LeftForm D) (h : D.IsDirichlet)
open scoped CompactlySupported

omit [SecondCountableTopology X] in
include h in
theorem shift_continuous (a : F) : Continuous (fun z : X => Z.shift z a) := by
  apply continuous_iff_seqContinuous.mpr
  intro v z i
  apply h.graph_limit _ (tendsto_const_nhds (x:=Z.shift z a))
  · intro n
    exact ((Z (v n) a).choose_spec.2.trans (Z z a).choose_spec.2.symm).le
  simp only [Function.comp_apply,Z.j_shift]
  exact ((Kernel.leftL2_continuous (D.j a)).tendsto z).comp i

/-- Pull a core function back by left translation. -/
def shiftCore (z : X) (u : D.coreSpace) : D.coreSpace :=
  ⟨⟨⟨fun y => u.val (z*y),u.val.continuous.comp (continuous_const.mul continuous_id)⟩,
      u.val.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z)⟩,
    Z.shift z (h.coreLift u),Z.shift_rep z (h.coreLift_ae u)⟩

omit [CompleteSpace F] [SecondCountableTopology X] [LocallyCompactSpace X] [μ.Regular] in
theorem lift_shift (z : X) (u : D.coreSpace) :
    h.coreLift (Z.shiftCore h z u) = Z.shift z (h.coreLift u) :=
  h.rep_unique (h.coreLift_ae _) (Z.shift_rep _ (h.coreLift_ae _))

omit [CompleteSpace F] [SecondCountableTopology X] [LocallyCompactSpace X] [μ.Regular] in
include h in
theorem shift_energy (z : X) (a b : F) :
    D.energy (Z.shift z a) (Z.shift z b) = D.energy a b :=
  Z.energy (h:=h) z (Z.j_shift _ _) (Z.j_shift _ _)

theorem measure_shift (z : X) (u : D.coreSpace) :
    h.coreMeasure (Z.shiftCore h z⁻¹ u) = (h.coreMeasure u).map (z * ·) := by
  apply h.core_ext
  intro k
  have i : (∫ x, k.val x ∂(h.coreMeasure u).map (z * ·)) =
      ∫ x, (Z.shiftCore h z k).val x ∂h.coreMeasure u :=
    integral_map (show Measurable (z * ·) by fun_prop).aemeasurable
      k.val.continuous.aestronglyMeasurable
  have j : k = Z.shiftCore h z⁻¹ (Z.shiftCore h z k) := by
    apply Subtype.ext
    ext x
    change k.val x = k.val (z*(z⁻¹*x))
    rw [mul_inv_cancel_left]
  have l (a b : D.coreSpace) :
      h.coreProd (Z.shiftCore h z⁻¹ a) (Z.shiftCore h z⁻¹ b) =
        Z.shiftCore h z⁻¹ (h.coreProd a b) := by
    apply Subtype.ext
    ext x
    rfl
  rw [i]
  conv_lhs => rw [j]
  simp only [h.coreMeasure_test,l,Z.lift_shift,Z.shift_energy (h:=h)]

end LeftForm
end
end LiYau.FormData.IsDirichlet
