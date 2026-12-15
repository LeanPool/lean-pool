/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ThresholdSubstitution
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Threshold energy, its Jacobian, and the positive half-line change of variables. -/

@[expose] public section


open MeasureTheory Set Filter

namespace C149

/-- The threshold energy at positive logarithmic scale. -/
noncomputable def thresholdEnergy (L : ℝ) : ℝ := L - 3 * Real.log L
/-- The derivative of the threshold energy. -/
noncomputable def thresholdJacobian (L : ℝ) : ℝ := 1 - 3 / L

private theorem thresholdEnergy_hasDerivAt {L : ℝ} (hL : 0 < L) :
    HasDerivAt thresholdEnergy (thresholdJacobian L) L := by
  have hfun : (id - fun y : ℝ => 3 * Real.log y) = thresholdEnergy := by
    funext y
    simp [thresholdEnergy, Pi.sub_apply]
  rw [← hfun]
  simpa [thresholdJacobian, div_eq_mul_inv] using
    (hasDerivAt_id L).sub ((Real.hasDerivAt_log hL.ne').const_mul 3)

private theorem thresholdEnergy_tendsto_atTop : Tendsto thresholdEnergy atTop atTop := by
  have hsmall := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 6 by norm_num)
  have hlower : ∀ᶠ L : ℝ in atTop, L / 2 ≤ thresholdEnergy L := by
    filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with L hsmallL hL
    have hLpos : 0 ≤ L := by linarith
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
    simp only [Real.norm_eq_abs, abs_of_nonneg hLpos,
      abs_of_nonneg hlog, id_eq] at hsmallL
    dsimp [thresholdEnergy]
    nlinarith
  exact tendsto_atTop_mono' atTop hlower
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))

private theorem thresholdEnergy_continuousOn {L0 : ℝ} (hL0 : 6 ≤ L0) :
    ContinuousOn thresholdEnergy (Ici L0) := by
    have hlog : ContinuousOn Real.log (Ici L0) :=
      Real.continuousOn_log.mono (fun x hx => ne_of_gt (by
        have hx' : L0 ≤ x := hx
        linarith : 0 < x))
    have hfun : (id - fun y : ℝ => 3 * Real.log y) = thresholdEnergy := by
      funext y
      simp [thresholdEnergy, Pi.sub_apply]
    rw [← hfun]
    exact continuousOn_id.sub (hlog.const_mul 3)

private theorem thresholdEnergy_strictMonoOn {L0 : ℝ} (hL0 : 6 ≤ L0) :
    StrictMonoOn thresholdEnergy (Ici L0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici L0) (thresholdEnergy_continuousOn hL0)
  intro L hL
  rw [interior_Ici] at hL
  have hLL0 : L0 < L := hL
  have hLpos : 0 < L := by linarith
  rw [(thresholdEnergy_hasDerivAt hLpos).deriv]
  dsimp [thresholdJacobian]
  apply sub_pos.mpr
  exact (div_lt_iff₀ hLpos).2 (by linarith)

private theorem threshold_weight_pointwise {L : ℝ} (hL : 3 < L)
    (hE : 0 < thresholdEnergy L) (hlog : 1 ≤ Real.log L) :
    1 + 1 / L ≤ thresholdJacobian L * (1 + 4 / thresholdEnergy L) := by
  have hLpos : 0 < L := by linarith
  have hgap : 0 < L - 3 := by linarith
  have hEgap : thresholdEnergy L ≤ L - 3 := by
    dsimp [thresholdEnergy]
    nlinarith
  have hrec : (L - 3)⁻¹ ≤ (thresholdEnergy L)⁻¹ :=
    (inv_le_inv₀ hgap hE).2 hEgap
  have hjac : 0 ≤ thresholdJacobian L := by
    dsimp [thresholdJacobian]
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hLpos).2 (by linarith)
  have hid : 1 + 1 / L = thresholdJacobian L * (1 + 4 / (L - 3)) := by
    dsimp [thresholdJacobian]
    field_simp
    ring
  rw [hid]
  apply mul_le_mul_of_nonneg_left _ hjac
  simp only [div_eq_mul_inv]
  nlinarith

/-- DRE24 (5.3), for measurable finite-mass threshold profiles. -/
theorem threshold_change_of_variables_bound
    (f : ℝ → ℝ) (L0 X : ℝ) (hL0 : 6 ≤ L0)
    (hE0 : 0 < thresholdEnergy L0)
    (hfmeas : Measurable f)
    (hf : IntegrableOn f (Ici (thresholdEnergy L0)))
    (h01 : ∀ E ∈ Ici (thresholdEnergy L0), 0 ≤ f E ∧ f E ≤ 1)
    (hMass : (∫ E in Ici (thresholdEnergy L0), f E) ≤ X) :
    (∫ L in Ici L0, (1 + 1 / L) * f (thresholdEnergy L)) ≤
      X + 4 * (∫ E in Ici (thresholdEnergy L0), f E / E) := by
  have hfw : IntegrableOn (fun E => f E / E) (Ici (thresholdEnergy L0)) := by
    have hm : AEStronglyMeasurable (fun E => f E / E)
        (volume.restrict (Ici (thresholdEnergy L0))) :=
      (hfmeas.div measurable_id).aestronglyMeasurable
    apply (hf.mul_const (thresholdEnergy L0)⁻¹).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
    have hEf : 0 ≤ f E := (h01 E hE).1
    have hElo : thresholdEnergy L0 ≤ E := hE
    have hEpos : 0 < E := lt_of_lt_of_le hE0 hElo
    have hinv : E⁻¹ ≤ (thresholdEnergy L0)⁻¹ :=
      (inv_le_inv₀ hEpos hE0).2 hElo
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hEf, abs_of_pos hEpos,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hEf
  let g : ℝ → ℝ := fun E => f E + 4 * (f E / E)
  have hg : IntegrableOn g (Ici (thresholdEnergy L0)) :=
    hf.add (hfw.const_mul 4)
  have hmono := thresholdEnergy_strictMonoOn hL0
  have hmonoIoi : MonotoneOn thresholdEnergy (Ioi L0) :=
    hmono.monotoneOn.mono Ioi_subset_Ici_self
  have hderivIoi : ∀ L ∈ Ioi L0,
      HasDerivWithinAt thresholdEnergy (thresholdJacobian L) (Ioi L0) L := by
    intro L hL
    have hLL0 : L0 < L := hL
    exact (thresholdEnergy_hasDerivAt (by linarith : 0 < L)).hasDerivWithinAt
  have hImage : thresholdEnergy '' Ioi L0 = Ioi (thresholdEnergy L0) :=
    (thresholdEnergy_continuousOn hL0).image_Ioi_of_strictMonoOn hmono
      thresholdEnergy_tendsto_atTop
  have hcompIoi : IntegrableOn
      (fun L => g (thresholdEnergy L) * thresholdJacobian L) (Ioi L0) := by
    have hi := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi hderivIoi hmonoIoi g).1
      (by rw [hImage]; exact hg.mono_set Ioi_subset_Ici_self)
    simpa only [smul_eq_mul, mul_comm] using hi
  have hcomp : IntegrableOn
      (fun L => g (thresholdEnergy L) * thresholdJacobian L) (Ici L0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hcompIoi
  have hpoint : ∀ L ∈ Ici L0,
      (1 + 1 / L) * f (thresholdEnergy L) ≤
        g (thresholdEnergy L) * thresholdJacobian L := by
    intro L hL
    have hLL0 : L0 ≤ L := hL
    have hL3 : 3 < L := by linarith
    have hLpos : 0 < L := by linarith
    have hEpos : 0 < thresholdEnergy L :=
      lt_of_lt_of_le hE0 (hmono.monotoneOn (mem_Ici.mpr le_rfl) hL hLL0)
    have hlog : 1 ≤ Real.log L :=
      (Real.le_log_iff_exp_le hLpos).2
        ((le_of_lt Real.exp_one_lt_three).trans (by linarith))
    have hFe : 0 ≤ f (thresholdEnergy L) :=
      (h01 (thresholdEnergy L) (mem_Ici.mpr
        (hmono.monotoneOn (mem_Ici.mpr le_rfl) hL hLL0))).1
    have hw := threshold_weight_pointwise hL3 hEpos hlog
    calc
      (1 + 1 / L) * f (thresholdEnergy L) ≤
          (thresholdJacobian L * (1 + 4 / thresholdEnergy L)) *
            f (thresholdEnergy L) := mul_le_mul_of_nonneg_right hw hFe
      _ = g (thresholdEnergy L) * thresholdJacobian L := by
        dsimp [g]
        simp only [div_eq_mul_inv]
        ring
  have hupper : (∫ L in Ici L0, (1 + 1 / L) * f (thresholdEnergy L)) ≤
      ∫ L in Ici L0, g (thresholdEnergy L) * thresholdJacobian L :=
    by
      have hmeasE : Measurable thresholdEnergy := by
        change Measurable (fun L : ℝ => L - 3 * Real.log L)
        fun_prop
      have hmeasLeft : Measurable (fun L => (1 + 1 / L) * f (thresholdEnergy L)) := by
        fun_prop
      have hleft : IntegrableOn (fun L => (1 + 1 / L) * f (thresholdEnergy L))
          (Ici L0) := by
        apply hcomp.mono' hmeasLeft.aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
        have hLL0 : L0 ≤ L := hL
        have hLpos : 0 < L := by linarith
        have hEord : thresholdEnergy L0 ≤ thresholdEnergy L :=
          hmono.monotoneOn (mem_Ici.mpr le_rfl) hL hLL0
        have hfpos : 0 ≤ f (thresholdEnergy L) :=
          (h01 _ (mem_Ici.mpr hEord)).1
        have hleftnonneg : 0 ≤ (1 + 1 / L) * f (thresholdEnergy L) :=
          mul_nonneg (by positivity) hfpos
        simpa only [Real.norm_eq_abs, abs_of_nonneg hleftnonneg] using hpoint L hL
      exact setIntegral_mono_on hleft hcomp measurableSet_Ici hpoint
  have hsub : (∫ L in Ici L0, g (thresholdEnergy L) * thresholdJacobian L) =
      ∫ E in Ici (thresholdEnergy L0), g E := by
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    apply integral_comp_mul_deriv_Ioi_nonneg
    · exact thresholdEnergy_continuousOn hL0
    · exact thresholdEnergy_tendsto_atTop
    · intro L hL
      have hLL0 : L0 < L := hL
      exact thresholdEnergy_hasDerivAt (by linarith : 0 < L)
    · intro L hL
      have hLL0 : L0 < L := hL
      dsimp [thresholdJacobian]
      apply sub_nonneg.mpr
      exact (div_le_iff₀ (by linarith : 0 < L)).2 (by linarith)
    · exact hg.mono_set Ioi_subset_Ici_self
    · exact hcomp.mono_set Ioi_subset_Ici_self
  have hgeval : (∫ E in Ici (thresholdEnergy L0), g E) =
      (∫ E in Ici (thresholdEnergy L0), f E) +
        4 * (∫ E in Ici (thresholdEnergy L0), f E / E) := by
    dsimp [g]
    rw [integral_add hf (hfw.const_mul 4), integral_const_mul]
  calc
    (∫ L in Ici L0, (1 + 1 / L) * f (thresholdEnergy L)) ≤
        ∫ L in Ici L0, g (thresholdEnergy L) * thresholdJacobian L := hupper
    _ = ∫ E in Ici (thresholdEnergy L0), g E := hsub
    _ = (∫ E in Ici (thresholdEnergy L0), f E) +
          4 * (∫ E in Ici (thresholdEnergy L0), f E / E) := hgeval
    _ ≤ X + 4 * (∫ E in Ici (thresholdEnergy L0), f E / E) := by linarith

/-- The Section 5 weighted profile bound after the decreasing-weight rearrangement. -/
theorem threshold_change_of_variables_log_bound
    (f : ℝ → ℝ) (L0 X : ℝ) (hL0 : 6 ≤ L0)
    (hE0 : 0 < thresholdEnergy L0) (hX : 0 ≤ X)
    (hfmeas : Measurable f)
    (hf : IntegrableOn f (Ici (thresholdEnergy L0)))
    (h01 : ∀ E ∈ Ici (thresholdEnergy L0), 0 ≤ f E ∧ f E ≤ 1)
    (hMass : (∫ E in Ici (thresholdEnergy L0), f E) ≤ X) :
    (∫ L in Ici L0, (1 + 1 / L) * f (thresholdEnergy L)) ≤
      X + 4 * Real.log (1 + X / thresholdEnergy L0) := by
  have hchange := threshold_change_of_variables_bound f L0 X hL0 hE0 hfmeas hf h01 hMass
  have hweight := log_weight_le_log_mass f (thresholdEnergy L0) X hE0 hX hf h01 hMass
  linarith

end C149
