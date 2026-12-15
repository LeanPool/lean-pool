/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProfilePointwise
public import LeanPool.C149.C149.ProfileDensity
public import LeanPool.C149.C149.CQUmegakiLoss
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The integrated profile bound, including the reciprocal and exponential error tails. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace C149.ProfileSection5

theorem reciprocal_error_integral (L0 : ℝ) (hL0 : 0 < L0) :
    (∫ L in Ici L0, (1/L^3 + 1/L^2 : ℝ)) =
      1/L0 + 1/(2*L0^2) := by
  rw [integral_Ici_eq_integral_Ioi]
  have h3 : IntegrableOn (fun L : ℝ => L ^ (-3 : ℝ)) (Ioi L0) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hL0
  have h2 : IntegrableOn (fun L : ℝ => L ^ (-2 : ℝ)) (Ioi L0) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hL0
  have heq : (∫ L in Ioi L0, (1/L^3 + 1/L^2 : ℝ)) =
      (∫ L in Ioi L0, L ^ (-3 : ℝ)) + (∫ L in Ioi L0, L ^ (-2 : ℝ)) := by
    have hp : ∀ L ∈ Ioi L0, (1/L^3 + 1/L^2 : ℝ) =
        L ^ (-3 : ℝ) + L ^ (-2 : ℝ) := by
      intro L hL
      have hLp : 0 < L := lt_trans hL0 hL
      rw [Real.rpow_neg (le_of_lt hLp), Real.rpow_neg (le_of_lt hLp)]
      norm_num [Real.rpow_natCast, one_div]
    rw [setIntegral_congr_fun measurableSet_Ioi hp]
    exact integral_add h3 h2
  rw [heq, integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hL0,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hL0]
  norm_num [Real.rpow_neg, div_eq_mul_inv, add_comm]
  rw [Real.rpow_neg (le_of_lt hL0)]
  norm_num

end C149.ProfileSection5

namespace C149.ProfileSection5

theorem exponential_error_integral (L0 : ℝ) (hL0 : 0 ≤ L0) :
    (∫ L in Ici L0, Real.exp (-L) * (L^3+L^2)) =
      Real.exp (-L0) * (L0^3+4*L0^2+8*L0+8) := by
  let g : ℝ → ℝ := fun L => -Real.exp (-L) * (L^3+4*L^2+8*L+8)
  let f : ℝ → ℝ := fun L => Real.exp (-L) * (L^3+L^2)
  have hd : ∀ L ∈ Ici L0, HasDerivAt g (f L) L := by
    intro L hL
    have he : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-L)) L := by
      convert ((Real.hasDerivAt_exp (-L)).comp L (hasDerivAt_neg L)).neg using 1 <;>
        (try { funext x; rfl })
      simp
    have hp : HasDerivAt (fun x : ℝ => x^3+4*x^2+8*x+8)
        (3*L^2+8*L+8) L := by
      convert (((hasDerivAt_id L).pow 3).add
        (((hasDerivAt_id L).pow 2).const_mul 4) |>.add
        (((hasDerivAt_id L).const_mul 8).add (hasDerivAt_const L 8))) using 1 <;>
        (try { ext x; simp; ring })
      simp only [id_eq]
      ring
    convert he.mul hp using 1
    ring
  have ht : Tendsto g atTop (𝓝 0) := by
    have h3 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have ha := (h3.add (h2.const_mul 4)).add ((h1.const_mul 8).add (h0.const_mul 8))
    convert ha.neg using 1 <;> (try { funext L; simp [g]; ring })
    simp
  have hpos : ∀ L ∈ Ioi L0, 0 ≤ f L := by
    intro L hL
    dsimp [f]
    have hLp : 0 ≤ L := le_trans hL0 hL.le
    positivity
  have hInt : IntegrableOn f (Ioi L0) :=
    integrableOn_Ioi_deriv_of_nonneg' hd hpos ht
  have hVal := integral_Ioi_of_hasDerivAt_of_tendsto' hd hInt ht
  rw [integral_Ici_eq_integral_Ioi]
  change (∫ L in Ioi L0, f L) = _
  rw [hVal]
  simp [g]


theorem reciprocal_error_integrable (L0 : ℝ) (hL0 : 0 < L0) :
    IntegrableOn (fun L : ℝ => 1/L^3 + 1/L^2) (Ici L0) := by
  have h3 : IntegrableOn (fun L : ℝ => L ^ (-3 : ℝ)) (Ioi L0) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hL0
  have h2 : IntegrableOn (fun L : ℝ => L ^ (-2 : ℝ)) (Ioi L0) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hL0
  have h : IntegrableOn (fun L : ℝ => L ^ (-3 : ℝ) + L ^ (-2 : ℝ))
      (Ioi L0) := h3.add h2
  have h' : IntegrableOn (fun L : ℝ => 1/L^3 + 1/L^2) (Ioi L0) := by
    apply h.congr_fun _ measurableSet_Ioi
    intro L hL
    have hLp : 0 < L := lt_trans hL0 hL
    simp [Real.rpow_neg (le_of_lt hLp), one_div]
  exact h'.congr_set_ae Ioi_ae_eq_Ici.symm

theorem exponential_error_integrable (L0 : ℝ) (hL0 : 0 ≤ L0) :
    IntegrableOn (fun L : ℝ => Real.exp (-L)*(L^3+L^2)) (Ici L0) := by
  have hset : Ioi L0 ⊆ Ioi (0 : ℝ) :=
    fun L hL => lt_of_le_of_lt hL0 hL
  have h3base : IntegrableOn
      (fun L : ℝ => L ^ (3 : ℝ) * Real.exp (-L ^ (1 : ℝ))) (Ioi L0) :=
    (integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1:ℝ)<3)
      (by norm_num : (0:ℝ)<1)).mono_set hset
  have h2base : IntegrableOn
      (fun L : ℝ => L ^ (2 : ℝ) * Real.exp (-L ^ (1 : ℝ))) (Ioi L0) :=
    (integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1:ℝ)<2)
      (by norm_num : (0:ℝ)<1)).mono_set hset
  have hbase := h3base.add h2base
  have h : IntegrableOn (fun L : ℝ => Real.exp (-L)*(L^3+L^2)) (Ioi L0) := by
    apply hbase.congr_fun _ measurableSet_Ioi
    intro L hL
    have hLp : 0 < L := lt_of_le_of_lt hL0 hL
    simp
    ring
  exact h.congr_set_ae Ioi_ae_eq_Ici.symm

end C149.ProfileSection5

namespace C149.ProfileSection5

/-- Integration step of source DRE24 Section 5. The two error integrals are
exactly the source's C_* terms, and no spectral meaning is hidden in this
analytic lemma. -/
theorem integrate_pointwise_profile
    (u v : ℝ → ℝ) (L0 X E0 b Bstar κ : ℝ)
    (hL0 : 0 < L0) (_hE0 : 0 < E0)
    (hb : 0 ≤ b) (_hB : 0 ≤ Bstar) (_hκ : 0 ≤ κ)
    (hu : IntegrableOn u (Ici (0 : ℝ)))
    (hv : IntegrableOn v (Ici L0))
    (hexp : IntegrableOn (fun L : ℝ => Real.exp (-L)*(L^3+L^2)) (Ici L0))
    (hrec : IntegrableOn (fun L : ℝ => 1/L^3+1/L^2) (Ici L0))
    (hu01 : ∀ L ∈ Ico 0 L0, u L ≤ 1)
    (hpoint : ∀ L ∈ Ici L0,
      u L ≤ b*v L + Bstar*(Real.exp (-L)*(L^3+L^2)) + κ*(1/L^3+1/L^2))
    (hvbound : (∫ L in Ici L0, v L) ≤ X+4*Real.log (1+X/E0)) :
    (∫ L in Ici (0 : ℝ), u L) ≤
      b*X+4*b*Real.log (1+X/E0)+L0+
      Bstar*Real.exp (-L0)*(L0^3+4*L0^2+8*L0+8)+
      κ*(1/L0+1/(2*L0^2)) := by
  have hUinit : IntegrableOn u (Ico 0 L0) :=
    hu.mono_set (Ico_subset_Ici_self)
  have hUtail : IntegrableOn u (Ici L0) :=
    hu.mono_set (Ici_subset_Ici.mpr hL0.le)
  have hInit : (∫ L in Ico 0 L0, u L) ≤ L0 := by
    have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico 0 L0) := by
      exact integrableOn_const measure_Ico_lt_top.ne
    have h := setIntegral_mono_on hUinit hOne measurableSet_Ico hu01
    simpa [setIntegral_const, Real.volume_Ico, hL0.le] using h
  have hTailSum : IntegrableOn
      (fun L => b*v L + Bstar*(Real.exp (-L)*(L^3+L^2)) + κ*(1/L^3+1/L^2))
      (Ici L0) := by
    have hi : IntegrableOn
        (fun L => b*v L + (Bstar*(Real.exp (-L)*(L^3+L^2)) + κ*(1/L^3+1/L^2)))
        (Ici L0) := (hv.const_mul b).add ((hexp.const_mul Bstar).add (hrec.const_mul κ))
    exact hi.congr_fun (fun L _ => by dsimp; ring) measurableSet_Ici
  have hTail := setIntegral_mono_on hUtail hTailSum measurableSet_Ici hpoint
  have hTailVal : (∫ L in Ici L0, u L) ≤
      b*(∫ L in Ici L0, v L)+
      Bstar*(∫ L in Ici L0, Real.exp (-L)*(L^3+L^2))+
      κ*(∫ L in Ici L0, 1/L^3+1/L^2) := by
    calc
      _ ≤ ∫ L in Ici L0,
          (b*v L + Bstar*(Real.exp (-L)*(L^3+L^2)) + κ*(1/L^3+1/L^2)) := hTail
      _ = _ := by
        have hassoc : (∫ L in Ici L0,
            b*v L + Bstar*(Real.exp (-L)*(L^3+L^2)) + κ*(1/L^3+1/L^2)) =
            ∫ L in Ici L0,
              b*v L + (Bstar*(Real.exp (-L)*(L^3+L^2)) + κ*(1/L^3+1/L^2)) := by
          apply setIntegral_congr_fun measurableSet_Ici
          intro L _
          ring
        rw [hassoc]
        have h1 := integral_add (hv.const_mul b) ((hexp.const_mul Bstar).add (hrec.const_mul κ))
        have h2 := integral_add (hexp.const_mul Bstar) (hrec.const_mul κ)
        simpa only [Pi.add_apply, integral_const_mul, add_assoc] using h1.trans
          (congrArg (fun z : ℝ => (∫ L in Ici L0, b*v L) + z) h2)
  have hExpVal := exponential_error_integral L0 hL0.le
  have hRecVal := reciprocal_error_integral L0 hL0
  have hUnion : Ico 0 L0 ∪ Ici L0 = Ici (0 : ℝ) :=
    Ico_union_Ici_eq_Ici hL0.le
  have hSplit : (∫ L in Ici (0 : ℝ), u L) =
      (∫ L in Ico 0 L0, u L) + (∫ L in Ici L0, u L) := by
    rw [← hUnion]
    have hd : Disjoint (Ico 0 L0) (Ici L0) := by
      rw [Set.disjoint_left]
      intro L hI hJ
      exact (not_lt_of_ge hJ) hI.2
    exact setIntegral_union hd measurableSet_Ici hUinit hUtail
  rw [hSplit]
  have hlead := mul_le_mul_of_nonneg_left hvbound hb
  rw [hExpVal, hRecVal] at hTailVal
  nlinarith [hInit, hTailVal, hlead]

end C149.ProfileSection5


namespace C149.ProfileSection5

theorem threshold_energy_monotone (L0 L : ℝ) (hL0 : 6 ≤ L0) (hL : L0 ≤ L) :
    C149.thresholdEnergy L0 ≤ C149.thresholdEnergy L := by
  have h0 : 0 < L0 := by linarith
  have h1 : 0 < L := lt_of_lt_of_le h0 hL
  have hlog : Real.log L - Real.log L0 ≤ L / L0 - 1 := by
    rw [← Real.log_div (ne_of_gt h1) (ne_of_gt h0)]
    exact Real.log_le_sub_one_of_pos (div_pos h1 h0)
  have hratio : 3 * (L / L0 - 1) ≤ L - L0 := by
    have hnonneg : 0 ≤ L-L0 := sub_nonneg.mpr hL
    have heq : L / L0 - 1 = (L-L0)/L0 := by
      field_simp [ne_of_gt h0]
    rw [heq]
    calc
      3 * ((L-L0)/L0) = (3*(L-L0))/L0 := by ring
      _ ≤ L-L0 := (div_le_iff₀ h0).2 (by
        nlinarith [mul_nonneg hnonneg (show 0 ≤ L0-3 by linarith)])
  dsimp [C149.thresholdEnergy]
  linarith

theorem threshold_epsilon_control (L0 L m : ℝ)
    (hL0 : 6 ≤ L0) (hL : L0 ≤ L)
    (hcut : Real.exp (-L0) * L0 ^ 3 < m / 2) :
    Real.exp (-L) * L ^ 3 < m / 2 := by
  have h0 : 0 < L0 := by linarith
  have h1 : 0 < L := lt_of_lt_of_le h0 hL
  have he := threshold_energy_monotone L0 L hL0 hL
  have hexp : Real.exp (-C149.thresholdEnergy L) ≤
      Real.exp (-C149.thresholdEnergy L0) :=
    Real.exp_le_exp.mpr (neg_le_neg he)
  rw [C149.BlockProfileJoin.threshold_exp_energy L h1,
    C149.BlockProfileJoin.threshold_exp_energy L0 h0] at hexp
  exact lt_of_le_of_lt hexp hcut

end C149.ProfileSection5

namespace C149.ProfileSection5

private theorem thresholdEnergy_hasDerivAt {L : ℝ} (hL : 0 < L) :
    HasDerivAt C149.thresholdEnergy (C149.thresholdJacobian L) L := by
  have hfun : (id - fun y : ℝ => 3 * Real.log y) = C149.thresholdEnergy := by
    funext y
    simp [C149.thresholdEnergy, Pi.sub_apply]
  rw [← hfun]
  simpa [C149.thresholdJacobian, div_eq_mul_inv] using
    (hasDerivAt_id L).sub ((Real.hasDerivAt_log hL.ne').const_mul 3)

private theorem thresholdEnergy_tendsto_atTop : Tendsto C149.thresholdEnergy atTop atTop := by
  have hsmall := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 6 by norm_num)
  have hlower : ∀ᶠ L : ℝ in atTop, L / 2 ≤ C149.thresholdEnergy L := by
    filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with L hsmallL hL
    have hLpos : 0 ≤ L := by linarith
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
    simp only [Real.norm_eq_abs, abs_of_nonneg hLpos,
      abs_of_nonneg hlog, id_eq] at hsmallL
    dsimp [C149.thresholdEnergy]
    nlinarith
  exact tendsto_atTop_mono' atTop hlower
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))

private theorem thresholdEnergy_continuousOn {L0 : ℝ} (hL0 : 6 ≤ L0) :
    ContinuousOn C149.thresholdEnergy (Ici L0) := by
    have hlog : ContinuousOn Real.log (Ici L0) :=
      Real.continuousOn_log.mono (fun x hx => ne_of_gt (by
        have hx' : L0 ≤ x := hx
        linarith : 0 < x))
    have hfun : (id - fun y : ℝ => 3 * Real.log y) = C149.thresholdEnergy := by
      funext y
      simp [C149.thresholdEnergy, Pi.sub_apply]
    rw [← hfun]
    exact continuousOn_id.sub (hlog.const_mul 3)

private theorem thresholdEnergy_strictMonoOn {L0 : ℝ} (hL0 : 6 ≤ L0) :
    StrictMonoOn C149.thresholdEnergy (Ici L0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici L0) (thresholdEnergy_continuousOn hL0)
  intro L hL
  rw [interior_Ici] at hL
  have hLL0 : L0 < L := hL
  have hLpos : 0 < L := by linarith
  rw [(thresholdEnergy_hasDerivAt hLpos).deriv]
  dsimp [C149.thresholdJacobian]
  apply sub_pos.mpr
  exact (div_lt_iff₀ hLpos).2 (by linarith)

private theorem threshold_weight_pointwise {L : ℝ} (hL : 3 < L)
    (hE : 0 < C149.thresholdEnergy L) (hlog : 1 ≤ Real.log L) :
    1 + 1 / L ≤ C149.thresholdJacobian L * (1 + 4 / C149.thresholdEnergy L) := by
  have hLpos : 0 < L := by linarith
  have hgap : 0 < L - 3 := by linarith
  have hEgap : C149.thresholdEnergy L ≤ L - 3 := by
    dsimp [C149.thresholdEnergy]
    nlinarith
  have hrec : (L - 3)⁻¹ ≤ (C149.thresholdEnergy L)⁻¹ :=
    (inv_le_inv₀ hgap hE).2 hEgap
  have hjac : 0 ≤ C149.thresholdJacobian L := by
    dsimp [C149.thresholdJacobian]
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hLpos).2 (by linarith)
  have hid : 1 + 1 / L = C149.thresholdJacobian L * (1 + 4 / (L - 3)) := by
    dsimp [C149.thresholdJacobian]
    field_simp
    ring
  rw [hid]
  apply mul_le_mul_of_nonneg_left _ hjac
  simp only [div_eq_mul_inv]
  nlinarith


end C149.ProfileSection5


namespace C149.ProfileSection5

theorem moving_weight_integrable
    (f : ℝ → ℝ) (L0 : ℝ) (hL0 : 6 ≤ L0)
    (hE0 : 0 < C149.thresholdEnergy L0)
    (hfmeas : Measurable f)
    (hf : IntegrableOn f (Ici (C149.thresholdEnergy L0)))
    (h01 : ∀ E ∈ Ici (C149.thresholdEnergy L0), 0 ≤ f E ∧ f E ≤ 1) :
    IntegrableOn (fun L => (1 + 1 / L) * f (C149.thresholdEnergy L)) (Ici L0) := by
  have hfw : IntegrableOn (fun E => f E / E) (Ici (C149.thresholdEnergy L0)) := by
    have hm : AEStronglyMeasurable (fun E => f E / E)
        (volume.restrict (Ici (C149.thresholdEnergy L0))) :=
      (hfmeas.div measurable_id).aestronglyMeasurable
    apply (hf.mul_const (C149.thresholdEnergy L0)⁻¹).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
    have hEf : 0 ≤ f E := (h01 E hE).1
    have hElo : C149.thresholdEnergy L0 ≤ E := hE
    have hEpos : 0 < E := lt_of_lt_of_le hE0 hElo
    have hinv : E⁻¹ ≤ (C149.thresholdEnergy L0)⁻¹ :=
      (inv_le_inv₀ hEpos hE0).2 hElo
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hEf, abs_of_pos hEpos,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hEf
  let g : ℝ → ℝ := fun E => f E + 4 * (f E / E)
  have hg : IntegrableOn g (Ici (C149.thresholdEnergy L0)) :=
    hf.add (hfw.const_mul 4)
  have hmono := thresholdEnergy_strictMonoOn hL0
  have hmonoIoi : MonotoneOn C149.thresholdEnergy (Ioi L0) :=
    hmono.monotoneOn.mono Ioi_subset_Ici_self
  have hderivIoi : ∀ L ∈ Ioi L0,
      HasDerivWithinAt C149.thresholdEnergy (C149.thresholdJacobian L) (Ioi L0) L := by
    intro L hL
    have hLL0 : L0 < L := hL
    exact (thresholdEnergy_hasDerivAt (by linarith : 0 < L)).hasDerivWithinAt
  have hImage : C149.thresholdEnergy '' Ioi L0 = Ioi (C149.thresholdEnergy L0) :=
    (thresholdEnergy_continuousOn hL0).image_Ioi_of_strictMonoOn hmono
      thresholdEnergy_tendsto_atTop
  have hcompIoi : IntegrableOn
      (fun L => g (C149.thresholdEnergy L) * C149.thresholdJacobian L) (Ioi L0) := by
    have hi := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi hderivIoi hmonoIoi g).1
      (by rw [hImage]; exact hg.mono_set Ioi_subset_Ici_self)
    simpa only [smul_eq_mul, mul_comm] using hi
  have hcomp : IntegrableOn
      (fun L => g (C149.thresholdEnergy L) * C149.thresholdJacobian L) (Ici L0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hcompIoi
  have hpoint : ∀ L ∈ Ici L0,
      (1 + 1 / L) * f (C149.thresholdEnergy L) ≤
        g (C149.thresholdEnergy L) * C149.thresholdJacobian L := by
    intro L hL
    have hLL0 : L0 ≤ L := hL
    have hL3 : 3 < L := by linarith
    have hLpos : 0 < L := by linarith
    have hEpos : 0 < C149.thresholdEnergy L :=
      lt_of_lt_of_le hE0 (hmono.monotoneOn (mem_Ici.mpr le_rfl) hL hLL0)
    have hlog : 1 ≤ Real.log L :=
      (Real.le_log_iff_exp_le hLpos).2
        ((le_of_lt Real.exp_one_lt_three).trans (by linarith))
    have hFe : 0 ≤ f (C149.thresholdEnergy L) :=
      (h01 (C149.thresholdEnergy L) (mem_Ici.mpr
        (hmono.monotoneOn (mem_Ici.mpr le_rfl) hL hLL0))).1
    have hw := threshold_weight_pointwise hL3 hEpos hlog
    calc
      (1 + 1 / L) * f (C149.thresholdEnergy L) ≤
          (C149.thresholdJacobian L * (1 + 4 / C149.thresholdEnergy L)) *
            f (C149.thresholdEnergy L) := mul_le_mul_of_nonneg_right hw hFe
      _ = g (C149.thresholdEnergy L) * C149.thresholdJacobian L := by
        dsimp [g]
        simp only [div_eq_mul_inv]
        ring
  have hmeasE : Measurable C149.thresholdEnergy := by
    change Measurable (fun L : ℝ => L - 3 * Real.log L)
    fun_prop
  have hmeasLeft : Measurable (fun L => (1 + 1 / L) * f (C149.thresholdEnergy L)) := by
    fun_prop
  apply hcomp.mono' hmeasLeft.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
  have hLL0 : L0 ≤ L := hL
  have hLpos : 0 < L := by linarith
  have hEord : C149.thresholdEnergy L0 ≤ C149.thresholdEnergy L :=
    hmono.monotoneOn (mem_Ici.mpr le_rfl) hL hLL0
  have hfpos : 0 ≤ f (C149.thresholdEnergy L) :=
    (h01 _ (mem_Ici.mpr hEord)).1
  have hleftnonneg : 0 ≤ (1 + 1 / L) * f (C149.thresholdEnergy L) :=
    mul_nonneg (by positivity) hfpos
  simpa only [Real.norm_eq_abs, abs_of_nonneg hleftnonneg] using hpoint L hL

end C149.ProfileSection5

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.ProfileSection5

/-- Physical binary-CQ specialization of DRE24 (5.5) for faithful finite
references. All spectral profiles and cross entropies are literal matrices. -/
theorem physical_integrated_profile_5_5
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    (c m M L0 : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) (hL0 : 10 ≤ L0)
    (hE0 : 0 < C149.thresholdEnergy L0)
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hSTr : C003B.PositiveTrace.rTr (C149.PhysicalHS.reference A B) = 1)
    (hCTr : C003B.PositiveTrace.rTr (C149.PhysicalHS.reference C₀ C₁) = 1)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ))
    (hcut : Real.exp (-L0) * L0 ^ 3 < m / 2) :
    let r := (M-m)/(M+m)
    let b := (1-c^2)/(1-c^2*r^2)
    let Bstar := 8*c^2/((1-c^2)*(M+m))
    let E0 := C149.thresholdEnergy L0
    let S := C149.PhysicalHS.reference A B
    let C := C149.PhysicalHS.reference C₀ C₁
    let Z := C149.PhysicalHS.cqVectors (k:=k) c
    let T := Z*S*Zᴴ
    let R := Z*C*Zᴴ
    C149.ProfileIntegral.matrixCrossEntropy T R ≤
      b*C149.ProfileIntegral.matrixCrossEntropy S C+
      4*b*Real.log (1+C149.ProfileIntegral.matrixCrossEntropy S C/E0)+
      (L0+Bstar*Real.exp (-L0)*(L0^3+4*L0^2+8*L0+8)+
        (1-c)⁻¹*(1/L0+1/(2*L0^2))) := by
  intro r b Bstar E0 S C Z T R
  let hS : S.PosDef := C149.PhysicalHS.reference_posDef hA hB
  let hC : C.PosSemidef := C149.PhysicalHS.reference_posSemidef hC₀ hC₁
  let hT : T.PosDef := C149.PhysicalHS.cqOutput_posDef hS hc.le hc1
  let hR : R.PosSemidef := hC.mul_mul_conjTranspose_same Z
  have hTTr : C003B.PositiveTrace.rTr T = 1 := by
    change C003B.PositiveTrace.rTr (Z*S*Zᴴ) = 1
    unfold C003B.PositiveTrace.rTr
    rw [C149.PhysicalHS.cq_pinched_trace A B hc.le hc1]
    exact hSTr
  have hRTr : C003B.PositiveTrace.rTr R = 1 := by
    change C003B.PositiveTrace.rTr (Z*C*Zᴴ) = 1
    unfold C003B.PositiveTrace.rTr
    rw [C149.PhysicalHS.cq_pinched_trace C₀ C₁ hc.le hc1]
    exact hCTr
  let u : ℝ → ℝ := C149.ProfileIntegral.matrixLowProfile hT.isHermitian R
  let v : ℝ → ℝ := fun L => (1+1/L)*
    C149.ProfileIntegral.matrixLowProfile hS.isHermitian C (C149.thresholdEnergy L)
  let X : ℝ := C149.ProfileIntegral.matrixCrossEntropy S C
  have hu : IntegrableOn u (Ici (0:ℝ)) :=
    C149.ProfileIntegral.matrixLowProfile_integrableOn hT R hTTr
  have hv : IntegrableOn v (Ici L0) := by
    have hAll := C149.ProfileIntegral.matrixLowProfile_integrableOn hS C hSTr
    have hTail : IntegrableOn
        (C149.ProfileIntegral.matrixLowProfile hS.isHermitian C)
        (Ici (C149.thresholdEnergy L0)) :=
      hAll.mono_set (Ici_subset_Ici.mpr hE0.le)
    exact moving_weight_integrable
      (C149.ProfileIntegral.matrixLowProfile hS.isHermitian C) L0
      (by linarith) hE0
      (C149.ProfileIntegral.matrixLowProfile_measurable hS.isHermitian C)
      hTail (fun E _ =>
        C149.ProfileIntegral.matrixLowProfile_zero_one hS.isHermitian hC hCTr E)
  have hu01 : ∀ L ∈ Ico 0 L0, u L ≤ 1 := by
    intro L _
    exact (C149.ProfileIntegral.matrixLowProfile_zero_one hT.isHermitian hR hRTr L).2
  have hsum : 0 < M+m := by linarith
  have ha : 0 < 1-c^2 := by nlinarith
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hmM) hsum.le
  have hr1 : r < 1 := by
    dsimp [r]
    apply (div_lt_iff₀ hsum).2
    linarith
  have hden : 0 < 1-c^2*r^2 := by
    nlinarith [sq_nonneg c, sq_nonneg r]
  have hb : 0 ≤ b := div_nonneg ha.le hden.le
  have hBcoef : 0 ≤ Bstar := by dsimp [Bstar]; positivity
  have hκ : 0 ≤ (1-c)⁻¹ := by positivity
  have hpoint : ∀ L ∈ Ici L0,
      u L ≤ b*v L + Bstar*(Real.exp (-L)*(L^3+L^2))+
        (1-c)⁻¹*(1/L^3+1/L^2) := by
    intro L hL
    have hLL0 : L0 ≤ L := hL
    have hL6 : 6 ≤ L := by linarith
    have hLp : 0 < L := by linarith
    have hε := threshold_epsilon_control L0 L m (by linarith) hLL0 hcut
    have hpt := C149.BlockProfileJoin.physical_profile_pointwise_5_2
      c m M L hc hc1 hm hmM hL6 hε
      A B C₀ C₁ hA.posSemidef hB.posSemidef hC₀ hC₁ hCTr hlo hhi
    have hpt' : u L ≤ b*v L + Bstar*(1+1/L)*Real.exp (-L)*L^3+
        (1-c)⁻¹*(1/L^3+1/L^2) := by
      convert hpt using 1
      ring
    have herr : Bstar*(1+1/L)*Real.exp (-L)*L^3 =
        Bstar*(Real.exp (-L)*(L^3+L^2)) := by
      field_simp [ne_of_gt hLp]
    rw [herr] at hpt'
    exact hpt'
  have hvbound : (∫ L in Ici L0, v L) ≤
      X+4*Real.log (1+X/E0) :=
    C149.ProfileIntegral.matrixLowProfile_weighted_tail_bound
      hS hC hSTr hCTr L0 (by linarith) hE0
  have hInt := integrate_pointwise_profile u v L0 X E0 b Bstar (1-c)⁻¹
    (by linarith) hE0 hb hBcoef hκ hu hv
    (exponential_error_integrable L0 (by linarith))
    (reciprocal_error_integrable L0 (by linarith)) hu01 hpoint hvbound
  have hout := C149.ProfileIntegral.densityLowProfile_integral_eq_crossEntropy hT R hTTr
  change (∫ L in Ici (0:ℝ), u L) =
    C149.ProfileIntegral.matrixCrossEntropy T R at hout
  rw [hout] at hInt
  dsimp [X, E0] at hInt
  convert hInt using 1
  ring

end C149.ProfileSection5
