/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Signed iterated integrals over families of measures

Split an iterated real integral into the integrals of its positive and negative
parts, assuming the corresponding nonnegative integrals are measurable.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}

/-- Splitting an iterated integral into positive and negative parts: if `F` is measurable,
`ω ↦ ∫⁻ g(ω, ·) dM(ω)` is a.e.-measurable for every measurable `g ≥ 0`, and
`∫⁻ ω, ∫⁻ |F(ω, ·)| dM(ω) dP < ∞`, then `F(ω, ·)` is `M(ω)`-integrable for a.e. `ω`,
`ω ↦ ∫ F(ω, ·) dM(ω)` is integrable, and its integral is
`(∫⁻ ∫⁻ F⁺).toReal - (∫⁻ ∫⁻ F⁻).toReal`. -/
theorem integral_integral_eq_toReal_sub {M : Ω → Measure Y} {F : Ω × Y → ℝ}
    (hF : Measurable F)
    (hM : ∀ g : Ω × Y → ℝ≥0∞, Measurable g → AEMeasurable (fun ω => ∫⁻ y, g (ω, y) ∂M ω) P)
    (hfin : ∫⁻ ω, ∫⁻ y, ‖F (ω, y)‖ₑ ∂M ω ∂P ≠ ∞) :
    (∀ᵐ ω ∂P, Integrable (fun y => F (ω, y)) (M ω)) ∧
      Integrable (fun ω => ∫ y, F (ω, y) ∂M ω) P ∧
      ∫ ω, ∫ y, F (ω, y) ∂M ω ∂P =
        (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (F (ω, y)) ∂M ω ∂P).toReal -
          (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (-F (ω, y)) ∂M ω ∂P).toReal := by
  have hpos_le : ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (F (ω, y)) ∂M ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono fun ω => lintegral_mono fun y =>
      Real.ofReal_le_eNorm _)
  have hneg_le : ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (-F (ω, y)) ∂M ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono fun ω => lintegral_mono fun y =>
      (Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _))
  have hmpos : AEMeasurable (fun ω => ∫⁻ y, ENNReal.ofReal (F (ω, y)) ∂M ω) P :=
    hM (fun p => ENNReal.ofReal (F p)) (ENNReal.measurable_ofReal.comp hF)
  have hmneg : AEMeasurable (fun ω => ∫⁻ y, ENNReal.ofReal (-F (ω, y)) ∂M ω) P :=
    hM (fun p => ENNReal.ofReal (-F p)) (ENNReal.measurable_ofReal.comp hF.neg)
  have hint : ∀ᵐ ω ∂P, Integrable (fun y => F (ω, y)) (M ω) := by
    filter_upwards [ae_lt_top' (hM _ hF.eNorm) hfin] with ω hω
    exact ⟨(hF.comp measurable_prodMk_left).aestronglyMeasurable, hω⟩
  have heq : (fun ω => ∫ y, F (ω, y) ∂M ω) =ᵐ[P] fun ω =>
      (∫⁻ y, ENNReal.ofReal (F (ω, y)) ∂M ω).toReal -
        (∫⁻ y, ENNReal.ofReal (-F (ω, y)) ∂M ω).toReal := by
    filter_upwards [hint] with ω hω
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
  have hipos := integrable_toReal_of_lintegral_ne_top hmpos hpos_le
  have hineg := integrable_toReal_of_lintegral_ne_top hmneg hneg_le
  refine ⟨hint, (hipos.sub hineg).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hipos hineg, integral_toReal hmpos
    (ae_lt_top' hmpos hpos_le), integral_toReal hmneg (ae_lt_top' hmneg hneg_le)]

end ProbabilityTheory.MarkedPointProcess
