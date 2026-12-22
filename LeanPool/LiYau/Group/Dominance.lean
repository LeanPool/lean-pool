/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.CoreMeasure

/-! # Haar measure is energy dominant for every left-invariant Dirichlet form -/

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
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
include Z

theorem energyDominant : h.EnergyDominant := by
  intro u
  apply Measure.AbsolutelyContinuous.mk
  intro S i j
  have a : ∀ᵐ z ∂μ, ∀ᵐ x ∂h.coreMeasure u, z*x ∉ S := by
    apply (Measure.ae_ae_comm (μ:=μ) (ν:=h.coreMeasure u) (p:=fun z x => z*x ∉ S)
      (i.compl.preimage (measurable_fst.mul measurable_snd))).mpr
    exact Eventually.of_forall fun x => (quasiMeasurePreserving_mul_right μ x).ae
      (show ∀ᵐ y ∂μ, y ∉ S from ae_iff.mpr (by simpa))
  have b : ∀ᵐ z ∂μ, (h.coreMeasure u).real S ≤
      2 * ‖h.coreLift u - Z.shift z⁻¹ (h.coreLift u)‖^2 := by
    filter_upwards [a] with z hz
    have e : h.coreMeasure (Z.shiftCore h z⁻¹ u) S = 0 := by
      rw [Z.measure_shift,Measure.map_apply (show Measurable (z * ·) by fun_prop) i]
      simpa using! ae_iff.mp hz
    simpa only [Z.lift_shift] using h.coreMeasure_small u _ S e
  have c : Continuous (fun z : X => 2 * ‖h.coreLift u - Z.shift z⁻¹ (h.coreLift u)‖^2) :=
    continuous_const.mul ((continuous_const.sub
      ((Z.shift_continuous (h:=h) (h.coreLift u)).comp continuous_inv)).norm.pow 2)
  have t : (h.coreMeasure u).real S ≤ 2 * ‖h.coreLift u - Z.shift (1:X)⁻¹ (h.coreLift u)‖^2 :=
    closure_minimal Subset.rfl (isClosed_le continuous_const c) (Measure.dense_of_ae b 1)
  have r : Z.shift 1 (h.coreLift u) = h.coreLift u := by
    apply h.injective
    rw [Z.j_shift]
    apply Lp.ext
    simpa using leftL2_rep (μ:=μ) 1 (D.j (h.coreLift u))
  rw [inv_one,r,sub_self,norm_zero] at t
  have k : (h.coreMeasure u S).toReal = 0 :=
    le_antisymm (by simpa [Measure.real] using t) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp k |>.resolve_right (measure_ne_top _ _)

end LeftForm
end
end LiYau.FormData.IsDirichlet
