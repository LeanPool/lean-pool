/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Grid Window -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the grid-window estimates. -/
local instance gridHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance gridHaarInvariant : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private theorem fixedCell_gridEndo_preserves {d Q : ℕ} (hQ : 0 < Q) :
    MeasurePreserving (fun z : UnitAddTorus (Fin d) => (Q : ℤ) • z) volume volume := by
  let φ : UnitAddTorus (Fin d) →+ UnitAddTorus (Fin d) :=
    { toFun := fun z => (Q : ℤ) • z
      map_zero' := zsmul_zero _
      map_add' := fun a b => zsmul_add a b _ }
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have surj : Surjective φ := by
    intro z
    let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))
    let y := (e z).val
    refine ⟨fun i => ((y i / (Q : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    have hy : (fun i => (y i : UnitAddCircle)) = z := e.symm_apply_apply z
    funext i
    change (Q : ℤ) • ((y i / (Q : ℝ) : ℝ) : UnitAddCircle) = z i
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_div_cancel₀ _ hQr.ne', ← congrFun hy i]
  exact AddMonoidHom.measurePreserving (f := φ) (continuous_zsmul (Q : ℤ)) surj rfl

/-- The unit-period quotient coordinates, used on the actual scaled small cell. -/
def fixedCellGridCoordinate {d : ℕ} (x : PhysicalSpace d) : UnitAddTorus (Fin d) :=
  fun i => (x.ofLp i : UnitAddCircle)

private theorem fixedCell_gridCoordinate_unit {d : ℕ} :
    quotientAtPhysical (d := d) (by norm_num : 0 < (1 : ℝ)) = fixedCellGridCoordinate := by
  funext x i
  change (((1 : ℝ) * x.ofLp i : ℝ) : UnitAddCircle) = x.ofLp i
  rw [one_mul]

private theorem fixedCell_gridQuotient {d Q : ℕ} (hQ : 0 < (Q : ℝ))
    (x : PhysicalSpace d) :
    quotientAtPhysical hQ x = (Q : ℤ) • fixedCellGridCoordinate x := by
  funext i
  change (((Q : ℝ) * x.ofLp i : ℝ) : UnitAddCircle) =
    (Q : ℤ) • (x.ofLp i : UnitAddCircle)
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]

private theorem fixedCell_gridCell_subset {d Q : ℕ} (hQ : 0 < (Q : ℝ))
    (hQ1 : (1 : ℝ) ≤ Q) :
    centralSpatialCell (d := d) hQ ⊆ centralSpatialCell (by norm_num : 0 < (1 : ℝ)) := by
  intro x hx
  change ∀ i, (1 : ℝ) * x.ofLp i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
  intro i
  have h := (show (Q : ℝ)⁻¹ ≤ 1 from inv_le_one_of_one_le₀ hQ1)
  have hi : x.ofLp i ∈ Ioc (-((Q : ℝ)⁻¹ / 2)) ((Q : ℝ)⁻¹ / 2) := by
    have hx'' : x ∈ centralSpatialCell (inv_pos.mpr (inv_pos.mpr hQ)) := by
      simpa only [inv_inv] using hx
    exact (centralSpatialCell_inv_iff (inv_pos.mpr hQ) x).mp hx'' i
  change -(1 / 2 : ℝ) < (1 : ℝ) * x.ofLp i ∧ (1 : ℝ) * x.ofLp i ≤ -(1 / 2 : ℝ) + 1
  exact ⟨by linarith only [hi.1, h], by linarith only [hi.2, h]⟩

/-- On the actual centered cube of side 1/Q, a Q-grid pullback accounts
for precisely Q^(-d) of the normalized, full Haar integral. -/
theorem fixedCell_grid_one_period {d Q : ℕ} (hQ : 0 < (Q : ℝ))
    (b : UnitAddTorus (Fin d) → ℝ) (hb : Continuous b) :
    (∫ x in centralSpatialCell hQ,
      b ((Q : ℤ) • fixedCellGridCoordinate x)) =
        ((Q : ℝ)^d)⁻¹ * ∫ z, b z := by
  have hp := quotientAtPhysical_preserves (d := d) hQ
  -- State the normalization through composition; use its checked exact mass.
  have hf := hb.aestronglyMeasurable
    (μ := (volume : Measure (UnitAddTorus (Fin d))))
  have eq := (quotientAtPhysical_preserves (d := d) hQ).map_eq
  have hcomp :
      (∫ x, b (quotientAtPhysical hQ x)
        ∂(normalizationMass (Q : ℝ) d •
          (volume : Measure (PhysicalSpace d)).restrict (centralSpatialCell hQ))) =
        ∫ z, b z := by
    symm
    rw [← eq, integral_map hp.measurable.aemeasurable (by rw [eq]; exact hf)]
  rw [integral_smul_measure, normalizationMass, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at hcomp
  simp_rw [← fixedCell_gridQuotient (Q:=Q) hQ]
  apply (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hQ.ne')).2
  exact hcomp

/-- Uniform weighted leakage on the actual closed torus exterior. The
hypotheses are only the two pointwise bounds for a chosen window, not a mass
bound or a restriction on any particular trial-vector coefficients. The
output is cross-multiplied, so no zero denominator is introduced. -/
theorem fixedCell_grid_exterior_weighted_window {d Q : ℕ}
    (hQ : 0 < Q) {L : ℝ} (hL : 0 < L) (H : Set (PhysicalSpace d))
    (g : UnitAddTorus (Fin d) → ℂ) (hg : Continuous g)
    (w : UnitAddTorus (Fin d) → ℝ) (hw : Continuous w)
    (rho sigma : ℝ) (sigma0 : 0 ≤ sigma)
    (upper : ∀ z ∈ (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ, |w z| ≤ rho)
    (lower : ∀ x ∈ centralSpatialCell (d := d) (show 0 < (Q : ℝ) by exact_mod_cast hQ),
      sigma ≤ |w (fixedCellGridCoordinate x)|) :
    sigma^2 * (∫ z in (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ,
      ‖(w z : ℂ) * g ((Q : ℤ) • z)‖^2) ≤
      ((Q : ℝ)^d * rho^2) * ∫ z, ‖(w z : ℂ) * g ((Q : ℤ) • z)‖^2 := by
  let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
  let q := fixedCellGridCoordinate (d := d)
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q from hQ)
  let B := centralSpatialCell (d := d) hQr
  let C := centralSpatialCell (d := d) (by norm_num : 0 < (1 : ℝ))
  let b := fun z => ‖g z‖^2
  let v := fun z : UnitAddTorus (Fin d) => b ((Q : ℤ) • z)
  let u := fun z : UnitAddTorus (Fin d) => ‖(w z : ℂ) * g ((Q : ℤ) • z)‖^2
  change sigma^2 * (∫ z in E, u z) ≤ ((Q : ℝ)^d * rho^2) * ∫ z, u z
  have uform (z) : u z = |w z|^2 * v z := by
    simp only [u, v, b, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have bCont : Continuous b := hg.norm.pow 2
  have vCont : Continuous v := bCont.comp (continuous_zsmul _)
  have uCont : Continuous u :=
    ((Complex.continuous_ofReal.comp hw).mul (hg.comp (continuous_zsmul _))).norm.pow 2
  have bI : Integrable b volume := bCont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have vI : Integrable v volume := vCont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have uI : Integrable u volume := uCont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hE : MeasurableSet E := isOpen_interior.isClosed_compl.measurableSet
  have wholeV : (∫ z, v z) = ∫ z, b z := by
    let hp := fixedCell_gridEndo_preserves (d := d) hQ
    change (∫ z, b ((Q : ℤ) • z)) = ∫ z, b z
    symm
    conv_lhs => rw [← hp.map_eq]
    exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact
      bI.aestronglyMeasurable)
  have upperInt : (∫ z in E, u z) ≤ rho^2 * ∫ z, b z := by
    calc
      (∫ z in E, u z) ≤ ∫ z in E, rho^2 * v z := by
        refine setIntegral_mono_on uI.integrableOn (vI.const_mul _).integrableOn hE ?_
        intro z hz
        rw [uform]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (upper z hz) _)
          (sq_nonneg _)
      _ = rho^2 * ∫ z in E, v z := integral_const_mul _ _
      _ ≤ rho^2 * ∫ z, b z := by
        rw [← wholeV]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral vI (ae_of_all _ fun _ => sq_nonneg _)) (sq_nonneg _)
  have hp₀ := quotientAtPhysical_preserves (d := d) (by norm_num : 0 < (1 : ℝ))
  have map1 : MeasurePreserving q ((volume : Measure (PhysicalSpace d)).restrict C) volume := by
    rw [fixedCell_gridCoordinate_unit] at hp₀
    simpa only [q, C, normalizationMass, one_pow, ENNReal.ofReal_one, one_smul] using hp₀
  have uqI : IntegrableOn (u ∘ q) C volume := map1.integrable_comp_of_integrable uI
  have vqI : IntegrableOn (v ∘ q) C volume := map1.integrable_comp_of_integrable vI
  have BsubC : B ⊆ C := fixedCell_gridCell_subset hQr hQ1
  have Bmeas : MeasurableSet B :=
    (unitSpatialCube_measurable d).preimage (scaledCoords hQr).measurable
  have wholeU : (∫ x in C, u (q x)) = ∫ z, u z := by
    symm
    conv_lhs => rw [← map1.map_eq]
    exact integral_map map1.measurable.aemeasurable
      (by rw [map1.map_eq]; exact uI.aestronglyMeasurable)
  have per := fixedCell_grid_one_period hQr b bCont
  have loBasic : sigma^2 * (∫ x in B, v (q x)) ≤ ∫ z, u z := by
    rw [← integral_const_mul]
    calc
      (∫ x in B, sigma^2 * v (q x)) ≤ ∫ x in B, u (q x) := by
        refine setIntegral_mono_on
          ((vqI.mono_set BsubC).const_mul _) (uqI.mono_set BsubC) Bmeas ?_
        intro x hx
        rw [uform]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sigma0 (lower x hx) _)
          (sq_nonneg _)
      _ ≤ ∫ x in C, u (q x) :=
        setIntegral_mono_set uqI (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hx =>
          BsubC hx)
      _ = ∫ z, u z := wholeU
  have loInt : sigma^2 * (∫ z, b z) ≤ (Q : ℝ)^d * ∫ z, u z := by
    have h := mul_le_mul_of_nonneg_left loBasic (pow_nonneg hQr.le d)
    change (Q : ℝ)^d * (sigma^2 * (∫ x in B, b ((Q : ℤ) • q x))) ≤ _ at h
    rw [per] at h
    convert h using 1
    field_simp [hQr.ne']
  calc
    sigma^2 * (∫ z in E, u z) ≤ sigma^2 * (rho^2 * ∫ z, b z) :=
      mul_le_mul_of_nonneg_left upperInt (sq_nonneg _)
    _ = rho^2 * (sigma^2 * ∫ z, b z) := by ring
    _ ≤ rho^2 * ((Q : ℝ)^d * ∫ z, u z) :=
      mul_le_mul_of_nonneg_left loInt (sq_nonneg _)
    _ = ((Q : ℝ)^d * rho^2) * ∫ z, u z := by ring

end C181Broader
