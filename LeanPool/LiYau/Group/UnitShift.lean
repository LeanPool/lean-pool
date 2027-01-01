/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Dominance
public import LeanPool.LiYau.Form.UnitCutoff

/-! # Left translations preserve the local unit gradient constraint -/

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
variable [SigmaFinite μ] (d : h.EnergyDominant)

include d in
theorem gamma_core_shift (z : X) (u : D.coreSpace) :
    h.gammaCore (Z.shiftCore h z⁻¹ u) =ᵐ[μ] fun x => h.gammaCore u (z⁻¹*x) := by
  let a := Z.shiftCore h z⁻¹ u
  let g := fun x => h.gammaCore u (z⁻¹*x)
  have i := h.gammaCore_integrable a
  have j : Integrable g μ := (h.gammaCore_integrable u).comp_mul_left _
  have e (k : D.coreSpace) : (∫ x, (h.gammaCore a x - g x) * k.val x ∂μ) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub (test_integrable i k) (test_integrable j k),sub_eq_zero,
      h.gammaCore_test d,← h.coreMeasure_test,show h.coreMeasure a = _ from Z.measure_shift h z u]
    erw [integral_map (show Measurable (z * ·) by fun_prop).aemeasurable
      k.val.continuous.aestronglyMeasurable,← integral_mul_left_eq_self (μ:=μ)
        (fun x => g x * k.val x) z]
    simp only [g,inv_mul_cancel_left]
    exact (h.coreMeasure_test u (Z.shiftCore h z k)).trans (h.gammaCore_test d u _).symm
  filter_upwards [h.core_detect (i.sub j) e] with x hx
  exact sub_eq_zero.mp hx

theorem unit_shift (z : X) (u : D.coreSpace) {U V : Set X}
    (o : IsOpen V) (oU : IsOpen U) (i : MapsTo (z⁻¹ * ·) U V) (k : h.coreLift u ∈ h.unitOn d V) :
    Z.shift z⁻¹ (h.coreLift u) ∈ h.unitOn d U := by
  have a : ∀ᵐ x ∂μ, x ∈ V → h.formGamma d (h.coreLift u) x ≤ 1 :=
    (ae_restrict_iff' o.measurableSet).mp k
  rw [← Z.lift_shift]
  change ∀ᵐ x ∂μ.restrict U, _
  have r := (measurePreserving_mul_left μ z⁻¹).quasiMeasurePreserving
  have b : ∀ᵐ x ∂μ, x ∈ U → h.formGamma d (h.coreLift (Z.shiftCore h z⁻¹ u)) x ≤ 1 := by
    filter_upwards [h.formGamma_core d (Z.shiftCore h z⁻¹ u),Z.gamma_core_shift h d z u,
      r.ae (h.formGamma_core d u),r.ae a] with x hx hy hz he hi
    rw [hx,hy,← hz]
    exact he (i hi)
  exact (ae_restrict_iff' oU.measurableSet).mpr b

end LeftForm
end
end LiYau.FormData.IsDirichlet
