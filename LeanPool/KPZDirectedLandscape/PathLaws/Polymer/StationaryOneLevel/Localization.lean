/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOneLevel.LocalizationAux

/-! # Localization -/

@[expose] public section

/-!
Integration and localization providers for pinned ZH-E6 §7.4 and §7.9–10.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- Polynomial endpoint factors and the spatial insertion are integrable
before normalization; pinned ZH-E6 §7.3, (5a). -/
theorem physical_insertions_integrable {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) (a : Icc (-(A : ℝ)) A)
    (ℓ : Tilt β) (q : ℝ) (hq : 0 ≤ q) :
    IntegrableOn (fun t => t ^ q * smoothWeight M.val ε (fun _ => 1) a ℓ t *
      (1 + |velocity M.val ε a t|)) (Ioi 0) := by
  obtain ⟨C, _, ht⟩ := weighted_spatial_tail_provider hφ ε (Icc (-(A : ℝ)) A) isCompact_Icc ℓ
  let δ := (β.val - ℓ.val) / 2
  let K := C * (1 + envelope M) * Real.exp (C * envelope M + C * envelope M ^ 4)
  have hδ : 0 < δ := half_pos (sub_pos.mpr ℓ.property.2)
  have hi (s : ℝ) (hs : -1 < s) :
      IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-δ * t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) hs zero_lt_one hδ
  have hsum := ((hi q (by linarith only [hq])).add
    (hi (q + 3 / 4) (by linarith only [hq]))).const_mul K
  have hc : Continuous (fun t => t ^ q * smoothWeight M.val ε (fun _ => 1) a ℓ t *
      (1 + |velocity M.val ε a t|)) :=
    ((Real.continuous_rpow_const hq).mul
      (continuous_smoothWeight hφ M.val ε _ continuous_const a ℓ)).mul
        (continuous_const.add (continuous_velocity hφ M.val ε a).abs)
  apply hsum.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htpos
  have ht0 : 0 ≤ t := htpos.le
  have hw : 0 ≤ smoothWeight M.val ε (fun _ => 1) a ℓ t := by
    exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg ht0 q) hw) (by positivity))]
  have hb : smoothWeight M.val ε (fun _ => 1) a ℓ t * (1 + |velocity M.val ε a t|) ≤
      K * (1 + t ^ (3 / 4 : ℝ)) * Real.exp (-δ * t) := by
    rw [show -δ * t = -(β.val - ℓ.val) * t / 2 by dsimp only [δ]; ring]
    simpa only [smoothWeight, one_mul, velocity, K] using
      ht M a a.property t ht0
  calc
    _ = t ^ q * (smoothWeight M.val ε (fun _ => 1) a ℓ t * (1 + |velocity M.val ε a t|)) := by ring
    _ ≤ t ^ q * (K * (1 + t ^ (3 / 4 : ℝ)) * Real.exp (-δ * t)) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0 q)
    _ = K * (t ^ q * Real.exp (-δ * t) + t ^ (q + 3 / 4 : ℝ) * Real.exp (-δ * t)) := by
      rw [Real.rpow_add htpos]
      ring

/-- All integral guards are produced before Jensen; pinned ZH-E6 §7.3–4, (5a). -/
theorem smooth_cutoff_domain_of_polynomial_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (hφ : is_mollifier φ) (M : PolynomialModel β φ) (ε : PositiveReal)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_terminal_cutoff A χ) :
    smooth_cutoff_domain M.val ε A χ := by
  intro a ℓ
  have hci : Continuous χ := hχ.1.continuous
  have hc := continuous_smoothWeight hφ M.val ε χ hci a ℓ
  have hu := continuous_smoothWeight hφ M.val ε (fun _ => 1) continuous_const a ℓ
  have hv := continuous_velocity hφ M.val ε a
  have hw (t : ℝ) : 0 ≤ smoothWeight M.val ε χ a ℓ t :=
    mul_nonneg (hχ.2.1 _).1 (Real.exp_nonneg _)
  have hwu (t : ℝ) : 0 ≤ smoothWeight M.val ε (fun _ => 1) a ℓ t :=
    mul_nonneg zero_le_one (Real.exp_nonneg _)
  have hle (t : ℝ) : smoothWeight M.val ε χ a ℓ t ≤ smoothWeight M.val ε (fun _ => 1) a ℓ t :=
    mul_le_mul_of_nonneg_right (hχ.2.1 _).2 (Real.exp_nonneg _)
  have hraw := physical_insertions_integrable hφ M ε A a ℓ 0 le_rfl
  simp only [Real.rpow_zero, one_mul] at hraw
  have hui : IntegrableOn (smoothWeight M.val ε (fun _ => 1) a ℓ) (Ioi 0) := by
    apply hraw.mono' hu.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hwu t)]
      exact le_mul_of_one_le_right (hwu t) (le_add_of_nonneg_right (abs_nonneg _))
  -- The range bound transfers the pathwise tail bound to every admissible cutoff.
  have hwi : IntegrableOn (smoothWeight M.val ε χ a ℓ) (Ioi 0) :=
    hui.mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hw t)]; exact hle t)
  have hti : IntegrableOn (fun t => t * smoothWeight M.val ε χ a ℓ t) (Ioi 0) := by
    have hraw1 := physical_insertions_integrable hφ M ε A a ℓ 1 zero_le_one
    simp only [Real.rpow_one] at hraw1
    apply hraw1.mono' (continuous_id.mul hc).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Real.norm_eq_abs, Pi.mul_apply, id_eq, abs_of_nonneg (mul_nonneg ht.le (hw t))]
    exact (mul_le_mul_of_nonneg_left (hle t) ht.le).trans
      (le_mul_of_one_le_right (mul_nonneg ht.le (hwu t))
        (le_add_of_nonneg_right (abs_nonneg _)))
  have hvi : IntegrableOn (fun t => |velocity M.val ε a t| * smoothWeight M.val ε χ a ℓ t) (Ioi 0)
    := by
    apply hraw.mono' (hv.abs.mul hc).aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hw t))]
      calc
        _ ≤ |velocity M.val ε a t| * smoothWeight M.val ε (fun _ => 1) a ℓ t :=
          mul_le_mul_of_nonneg_left (hle t) (abs_nonneg _)
        _ ≤ _ := by nlinarith only [hwu t]
  -- Compact support controls the deterministic cutoff derivative; the uncut case is zero.
  have hdi : IntegrableOn (fun t => deriv χ (a + t) *
      smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t) (Ioi 0) := by
    have hz := physical_insertions_integrable hφ M ε A a (zeroTilt β) 0 le_rfl
    simp only [Real.rpow_zero, one_mul] at hz
    have huc := continuous_smoothWeight hφ M.val ε (fun _ => 1) continuous_const a (zeroTilt β)
    have hz0 : IntegrableOn (smoothWeight M.val ε (fun _ => 1) a (zeroTilt β)) (Ioi 0) := by
      apply hz.mono' huc.aestronglyMeasurable
      exact Eventually.of_forall fun t => by
        have hp : 0 ≤ smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t := by
          exact mul_nonneg zero_le_one (Real.exp_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hp]
        exact le_mul_of_one_le_right hp (le_add_of_nonneg_right (abs_nonneg _))
    rcases hχ.2.2.1 with hcomp | hconst
    · obtain ⟨D, hD⟩ := (hχ.1.continuous_deriv (by simp)).bounded_above_of_compact_support
      hcomp.deriv
      exact hz0.bdd_mul ((hχ.1.continuous_deriv (by simp)).comp
        (continuous_const.add continuous_id)).aestronglyMeasurable (Eventually.of_forall fun t => hD
          _)
    · subst χ
      simp only [deriv_const, zero_mul]
      exact integrableOn_zero
  -- The plateau gives a positive integrand on an interval of positive measure.
  have hpos : 0 < ∫ t in Ioi 0, smoothWeight M.val ε χ a ℓ t := by
    apply (integral_pos_iff_support_of_nonneg hw hwi).mpr
    have hs : Ioo (0 : ℝ) 1 ⊆ Function.support (smoothWeight M.val ε χ a ℓ) := by
      intro t ht
      change smoothWeight M.val ε χ a ℓ t ≠ 0
      have hp := hχ.2.2.2 a a.property t ht
      change χ (a + t) * Real.exp _ ≠ 0
      rw [hp, one_mul]
      exact (Real.exp_pos _).ne'
    have hmeasure : (volume.restrict (Ioi (0 : ℝ))) (Ioo 0 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
        Real.volume_Ioo]
      norm_num
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hmeasure) (measure_mono hs)
  exact ⟨hwi, hti, hvi, hdi, hpos⟩

/-- The constant cutoff on its proved integral domain;
pinned ZH-E6 §7.4, the case `L = ∞` of (6)–(9). -/
noncomputable def uncutSmoothCutoff {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) : SmoothCutoff M.val ε A :=
  ⟨fun _ => 1, ⟨⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, Or.inr rfl,
    fun _ _ _ _ => rfl⟩, smooth_cutoff_domain_of_polynomial_provider hφ M ε A _
      ⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, Or.inr rfl, fun _ _ _ _ => rfl⟩⟩⟩

/-- Removing the cutoff gives the original physical partition function with
the printed reference normalization; pinned ZH-E6 (6), (14), (35). -/
theorem smoothZ_uncut {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) (a : Icc (-(A : ℝ)) A) :
    smoothZ (uncutSmoothCutoff hφ M ε A) a (zeroTilt β) = Z M.val ⟨ε.val, ε.property.le⟩ a 0 := by
  let e : ℝ≥0 := ⟨ε.val, ε.property.le⟩
  have hr (t : ℝ) : 0 ≤ β.val * Real.exp (-β.val * t) := mul_nonneg β.property.le (Real.exp_nonneg
    _)
  change (∫ t in Ioi 0, smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t) =
    normalization β 0 * ∫ t, weight β (environment M.val e) a 0 fullCutoff (zeroTilt β) t ∂reference
      β 0
  simp only [normalization, Fin.val_zero, tsub_zero, pow_one, weight, zeroTilt, zero_mul,
    zero_add, fullCutoff, ENNReal.ofReal_lt_top, ↓reduceIte, mul_one, reference]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hr _), smul_eq_mul]
  have he (t : ℝ) : β.val * Real.exp (-β.val * t) *
      Real.exp (β.val * hamiltonian (environment M.val e) a 0 t) =
      β.val * smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [smoothWeight, one_mul, zeroTilt, zero_mul, zero_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, inv_mul_cancel_left₀ β.property.ne']
  rfl

/-- The uncut density is the existing endpoint density, including its factor
`β⁻¹`; pinned ZH-E6 (14), (35). -/
theorem smoothDensity_uncut {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) (a : Icc (-(A : ℝ)) A) (t : ℝ) :
    smoothDensity (uncutSmoothCutoff hφ M ε A) a t =
      density M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β) t := by
  have hZ := smoothZ_uncut hφ M ε A a
  unfold smoothDensity
  rw [hZ]
  simp only [uncutSmoothCutoff, one_mul, density, normalization, Fin.val_zero,
    tsub_zero, pow_one, weight, zeroTilt, zero_mul, zero_add, fullCutoff,
    ENNReal.ofReal_lt_top, ↓reduceIte, mul_one]
  change Real.exp _ / (β.val * Z M.val ⟨ε.val, ε.property.le⟩ a 0) =
    β.val⁻¹ * Real.exp _ / Z M.val ⟨ε.val, ε.property.le⟩ a 0
  ring

/-- The uncut endpoint measure is the existing Gibbs law;
pinned ZH-E6 §7.10, (35). -/
theorem smoothQ_uncut {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) (a : Icc (-(A : ℝ)) A) :
    smoothQ (uncutSmoothCutoff hφ M ε A) a = Q M.val ⟨ε.val, ε.property.le⟩ a 0 := by
  unfold smoothQ Q truncatedQ
  simp_rw [smoothDensity_uncut]

/-- Dominated convergence removes the absolute terminal cutoff from any
absolutely integrable insertion; pinned ZH-E6 §7.10, (35). -/
theorem tendsto_smoothWeight_integral {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (cut : (M : PolynomialModel β φ) → CutoffScale A → SmoothCutoff M.val ε A)
    (hcut : ∀ M L, (cut M L).val = scaledCutoff χ L) (M : PolynomialModel β φ)
    (a : Icc (-(A : ℝ)) A) (g : ℝ → ℝ) (hg : Continuous g)
    (hi : IntegrableOn (fun t => smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t * g t) (Ioi 0))
      :
    Tendsto (fun L => ∫ t in Ioi 0, smoothWeight M.val ε (cut M L).val a (zeroTilt β) t * g t)
      (Filter.comap Subtype.val atTop)
      (𝓝 (∫ t in Ioi 0, smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t * g t)) := by
  have he (L : CutoffScale A) (t : ℝ) : smoothWeight M.val ε (cut M L).val a (zeroTilt β) t =
      scaledCutoff χ L (a + t) * smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t := by
    simp only [smoothWeight, hcut, one_mul]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t * g t‖)
  · exact Eventually.of_forall fun L => ((continuous_smoothWeight hφ M.val ε _
      (cut M L).property.1.1.continuous a (zeroTilt β)).mul hg).aestronglyMeasurable
  · exact Eventually.of_forall fun L => Eventually.of_forall fun t => by
      rw [he, mul_assoc, norm_mul, Real.norm_eq_abs]
      change |χ ((a + t) / L.val)| * _ ≤ _
      rw [abs_of_nonneg (hχ.2.2.1 _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ.2.2.1 _).2
  · exact hi.norm
  · exact Eventually.of_forall fun t => by
      simp_rw [he, mul_assoc]
      simpa only [one_mul] using
        (((scaled_cutoff_properties_provider A χ hχ).2.2.1 (a + t)).mul_const
          (smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t * g t))

/-- Removal of the smooth cutoff in partition functions, free energies, and
spatial insertions, all at fixed positive scale; pinned ZH-E6 §7.10, (35). -/
theorem smooth_cutoff_convergence_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (cut : (M : PolynomialModel β φ) → CutoffScale A → SmoothCutoff M.val ε A)
    (hcut : ∀ M L, (cut M L).val = scaledCutoff χ L) (M : PolynomialModel β φ)
    (a : Icc (-(A : ℝ)) A) :
    Integrable (velocity M.val ε a) (Q M.val ⟨ε.val, ε.property.le⟩ a 0) ∧
    Tendsto (fun L => smoothZ (cut M L) a (zeroTilt β)) (Filter.comap Subtype.val atTop)
      (𝓝 (Z M.val ⟨ε.val, ε.property.le⟩ a 0)) ∧
    Tendsto (fun L => smoothF (cut M L) a) (Filter.comap Subtype.val atTop)
      (𝓝 (F M.val ⟨ε.val, ε.property.le⟩ a 0)) ∧
    Tendsto (fun L => ∫ t, velocity M.val ε a t ∂smoothQ (cut M L) a)
      (Filter.comap Subtype.val atTop)
      (𝓝 (∫ t, velocity M.val ε a t ∂Q M.val ⟨ε.val, ε.property.le⟩ a 0)) := by
  let u := uncutSmoothCutoff hφ M ε A
  have hprob := smoothQ_probability_provider u a
  have hi : Integrable (velocity M.val ε a) (Q M.val ⟨ε.val, ε.property.le⟩ a 0) :=
    smoothQ_uncut hφ M ε A a ▸ hprob.2.2.2.2.2
  have hZi := (u.property.2 a (zeroTilt β)).1
  change IntegrableOn (smoothWeight M.val ε (fun _ => 1) a (zeroTilt β)) (Ioi 0) at hZi
  have hz : Tendsto (fun L => smoothZ (cut M L) a (zeroTilt β)) (Filter.comap Subtype.val atTop)
      (𝓝 (Z M.val ⟨ε.val, ε.property.le⟩ a 0)) := by
    have h := tendsto_smoothWeight_integral hφ ε A χ hχ cut hcut M a (fun _ => 1)
      continuous_const (by simpa only [mul_one] using hZi)
    rw [← smoothZ_uncut hφ M ε A a]
    simpa only [smoothZ, uncutSmoothCutoff, mul_one] using h
  have hZpos := (partition_pos_provider M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β)).2
  refine ⟨hi, hz, ?_, ?_⟩
  · exact (hz.log hZpos.ne').const_mul β.val⁻¹
  · have hnum := tendsto_smoothWeight_integral hφ ε A χ hχ cut hcut M a (velocity M.val ε a)
      (continuous_velocity hφ M.val ε a) ((integrable_smoothQ_iff u a _).mp hprob.2.2.2.2.2)
    have h := hnum.div hz hZpos.ne'
    rw [← smoothQ_uncut hφ M ε A a]
    have he (L : CutoffScale A) := (integral_smoothQ (cut M L) a (velocity M.val ε a)
      (smoothQ_probability_provider (cut M L) a).2.2.2.2.2).2
    simp_rw [he, (integral_smoothQ (uncutSmoothCutoff hφ M ε A) a _ hprob.2.2.2.2.2).2]
    rw [smoothZ_uncut]
    exact h

/-- The probability-mixture bound gives full `L¹` total variation, including
the case of retained mass one; pinned ZH-E6 §7.10, (36). -/
theorem smooth_tv_convergence_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (cut : (M : PolynomialModel β φ) → CutoffScale A → SmoothCutoff M.val ε A)
    (hcut : ∀ M L, (cut M L).val = scaledCutoff χ L) (M : PolynomialModel β φ)
    (a : Icc (-(A : ℝ)) A) :
    (∀ L, Integrable (fun t => |smoothDensity (cut M L) a t -
      density M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β) t|) (reference β 0) ∧
      (∫ t, |smoothDensity (cut M L) a t - density M.val ⟨ε.val, ε.property.le⟩ a 0
        fullCutoff (zeroTilt β) t| ∂reference β 0) ≤
      2 * (1 - smoothZ (cut M L) a (zeroTilt β) / Z M.val ⟨ε.val, ε.property.le⟩ a 0)) ∧
    Tendsto (fun L => ∫ t, |smoothDensity (cut M L) a t - density M.val ⟨ε.val, ε.property.le⟩ a 0
      fullCutoff (zeroTilt β) t| ∂reference β 0) (Filter.comap Subtype.val atTop) (𝓝 0) := by
  have hp : is_probability_density (reference β 0)
      (density M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β)) := by
    have he : smoothDensity (uncutSmoothCutoff hφ M ε A) a =
        density M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β) :=
      funext (smoothDensity_uncut hφ M ε A a)
    rw [← he]
    exact smoothDensity_probability (uncutSmoothCutoff hφ M ε A) a
  have hZ : Z M.val ⟨ε.val, ε.property.le⟩ a 0 ≠ 0 :=
    (partition_pos_provider M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β)).2.ne'
  -- The retained density has mass c = Z_L / Z, with no division by 1 - c.
  have hbound (L : CutoffScale A) := density_cutoff_tv (reference β 0)
    (density M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β))
    (smoothDensity (cut M L) a) (fun t => scaledCutoff χ L (a + t)) hp
    (smoothDensity_probability (cut M L) a) (fun t => hχ.2.2.1 _)
    (smoothZ (cut M L) a (zeroTilt β) / Z M.val ⟨ε.val, ε.property.le⟩ a 0)
    (by
      intro t
      rw [← smoothDensity_uncut hφ M ε A a t]
      simp only [smoothDensity, hcut]
      rw [smoothZ_uncut]
      simp only [uncutSmoothCutoff, one_mul]
      have hL : smoothZ (cut M L) a (zeroTilt β) ≠ 0 :=
        ((cut M L).property.2 a (zeroTilt β)).2.2.2.2.ne'
      field_simp [hZ, hL, β.property.ne'])
  refine ⟨hbound, ?_⟩
  -- The mixture bound tends to zero as the retained mass tends to one.
  have hz := (smooth_cutoff_convergence_provider hφ ε A χ hχ cut hcut M a).2.1
  have ht : Tendsto (fun L => 2 * (1 - smoothZ (cut M L) a (zeroTilt β) /
      Z M.val ⟨ε.val, ε.property.le⟩ a 0)) (Filter.comap Subtype.val atTop) (𝓝 0) := by
    simpa only [div_self hZ, sub_self, mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hz.div_const (Z M.val ⟨ε.val, ε.property.le⟩ a 0))).const_mul 2
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun L => (hbound L).2) ht

/-- Differentiating includes the derivative of the deterministic absolute cutoff;
pinned ZH-E6 §7.9–10, (26)–(27). -/
theorem smooth_spatial_derivative_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) (χ : SmoothCutoff M.val ε A)
    (a : Icc (-(A : ℝ)) A) : Integrable (velocity M.val ε a) (smoothQ χ a) ∧
    has_smooth_free_energy_derivative M.val ε χ.val a
      ((∫ t, velocity M.val ε a t ∂smoothQ χ a) + smoothRemainder χ a) := by
  let W (u t : ℝ) := smoothWeight M.val ε χ.val u (zeroTilt β) t
  let E (u t : ℝ) := smoothWeight M.val ε (fun _ => 1) u (zeroTilt β) t
  let v (u t : ℝ) := velocity M.val ε u t
  let dW (u t : ℝ) := deriv χ.val (u + t) * E u t + β.val * W u t * v u t
  let z (u : ℝ) := ∫ t in Ioi 0, W u t
  have hderiv (u t : ℝ) : HasDerivAt (fun x => W x t) (dW u t) u :=
    smoothWeight_hasDerivAt hφ M.val ε χ.val χ.property.1.1 u t
  -- Both possible terminal cutoffs have a bounded deterministic derivative.
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ r, |deriv χ.val r| ≤ D := by
    rcases χ.property.1.2.2.1 with hcomp | hconst
    · simpa only [Real.norm_eq_abs] using
        (χ.property.1.1.continuous_deriv (by simp)).bounded_above_of_compact_support hcomp.deriv
    · refine ⟨0, fun r => ?_⟩
      rw [hconst, deriv_const, abs_zero]
  have hD0 : 0 ≤ D := (abs_nonneg (deriv χ.val 0)).trans (hD 0)
  obtain ⟨C, _, htail⟩ := weighted_spatial_tail_provider hφ ε
    (Icc (a.val - 1) (a.val + 1)) isCompact_Icc (zeroTilt β)
  let K := C * (1 + envelope M) * Real.exp (C * envelope M + C * envelope M ^ 4)
  let b (t : ℝ) := K * ((1 + t ^ (3 / 4 : ℝ)) * Real.exp (-β.val * t / 2))
  have hb : IntegrableOn b (Ioi 0) := by
    have hi (q : ℝ) (hq : -1 < q) := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (b := β.val / 2) hq zero_lt_one (half_pos β.property)
    have h := ((hi 0 (by norm_num)).add (hi (3 / 4) (by norm_num))).const_mul K
    change Integrable b (volume.restrict (Ioi 0))
    convert h using 1
    funext t
    simp only [Real.rpow_one, Real.rpow_zero, one_mul, b, Pi.add_apply]
    rw [show -(β.val / 2) * t = -β.val * t / 2 by ring]
    ring
  have hE (u t : ℝ) : 0 ≤ E u t := mul_nonneg zero_le_one (Real.exp_nonneg _)
  have hW (u t : ℝ) : 0 ≤ W u t :=
    mul_nonneg (χ.property.1.2.1 _).1 (Real.exp_nonneg _)
  have hWE (u t : ℝ) : W u t ≤ E u t :=
    mul_le_mul_of_nonneg_right (χ.property.1.2.1 _).2 (Real.exp_nonneg _)
  have htail' (u t : ℝ) (hu : u ∈ Icc (a.val - 1) (a.val + 1)) (ht : 0 ≤ t) :
      E u t * (1 + |v u t|) ≤ b t := by
    simpa only [E, v, velocity, b, K, smoothWeight, one_mul, zeroTilt, zero_mul, zero_add, sub_zero,
      mul_assoc]
      using htail M u hu t ht
  have hdom (u t : ℝ) (hu : u ∈ Icc (a.val - 1) (a.val + 1)) (ht : 0 ≤ t) :
      ‖dW u t‖ ≤ (D + β.val) * b t := by
    have habs : |dW u t| ≤ |deriv χ.val (u + t)| * E u t + β.val * W u t * |v u t| := by
      apply (abs_add_le _ _).trans_eq
      rw [abs_mul, abs_of_nonneg (hE u t), abs_mul, abs_mul, abs_of_pos β.property,
        abs_of_nonneg (hW u t)]
    have h1 := mul_le_mul_of_nonneg_right (hD (u + t)) (hE u t)
    have h2 := mul_le_mul_of_nonneg_right (hWE u t) (mul_nonneg β.property.le (abs_nonneg (v u t)))
    calc
      ‖dW u t‖ = |dW u t| := Real.norm_eq_abs _
      _ ≤ |deriv χ.val (u + t)| * E u t + β.val * W u t * |v u t| := habs
      _ ≤ (D + β.val) * (E u t * (1 + |v u t|)) := by
        nlinarith only [h1, h2, mul_nonneg hD0 (mul_nonneg (hE u t) (abs_nonneg (v u t))),
          mul_nonneg β.property.le (hE u t)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (htail' u t hu ht) (add_nonneg hD0 β.property.le)
  have hwc (u : ℝ) : Continuous (W u) :=
    continuous_smoothWeight hφ M.val ε χ.val χ.property.1.1.continuous u (zeroTilt β)
  have hec (u : ℝ) : Continuous (E u) :=
    continuous_smoothWeight hφ M.val ε _ continuous_const u (zeroTilt β)
  have hdc (u : ℝ) : Continuous (dW u) :=
    (((χ.property.1.1.continuous_deriv (by simp)).comp (continuous_const.add continuous_id)).mul
      (hec u)).add ((continuous_const.mul (hwc u)).mul (continuous_velocity hφ M.val ε u))
  have hzi (u : ℝ) (hu : u ∈ Ioo (a.val - 1) (a.val + 1)) : IntegrableOn (W u) (Ioi 0) := by
    apply hb.mono' (hwc u).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hW u t)]
    exact (hWE u t).trans ((le_mul_of_one_le_right (hE u t)
      (le_add_of_nonneg_right (abs_nonneg _))).trans (htail' u t ⟨hu.1.le, hu.2.le⟩ ht.le))
  have ha : a.val ∈ Ioo (a.val - 1) (a.val + 1) := by constructor <;> linarith
  have hzderiv : HasDerivAt z (∫ t in Ioi 0, dW a t) a := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds ha)
      (Eventually.of_forall fun u => (hwc u).aestronglyMeasurable) (hzi a ha)
      (hdc a).aestronglyMeasurable _ (hb.const_mul (D + β.val)) _).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
      exact hdom u t ⟨hu.1.le, hu.2.le⟩ ht.le
    · exact Eventually.of_forall fun t u _ => hderiv u t
  have hzpos : 0 < z a := (χ.property.2 a (zeroTilt β)).2.2.2.2
  have hi := (smoothQ_probability_provider χ a).2.2.2.2.2
  refine ⟨hi, fun u => β.val⁻¹ * Real.log (z u), ?_, ?_⟩
  · -- Divide the differentiated integral by βZ, retaining both summands.
    convert (hzderiv.log hzpos.ne').const_mul β.val⁻¹ using 1
    have hvi := (integrable_smoothQ_iff χ a _).mp hi
    have hri := (χ.property.2 a (zeroTilt β)).2.2.2.1
    change (∫ t, velocity M.val ε a t ∂smoothQ χ a) + smoothRemainder χ a =
      β.val⁻¹ * ((∫ t in Ioi 0, dW a t) / z a)
    rw [(integral_smoothQ χ a _ hi).2]
    dsimp only [dW, E, W, v, z]
    simp_rw [mul_assoc β.val]
    rw [integral_add hri (hvi.const_mul β.val), integral_const_mul]
    change _ / smoothZ χ a (zeroTilt β) + (β.val * smoothZ χ a (zeroTilt β))⁻¹ * _ = _
    change _ + _ = β.val⁻¹ * ((_ + β.val * _) / smoothZ χ a (zeroTilt β))
    have hZne : smoothZ χ a (zeroTilt β) ≠ 0 := hzpos.ne'
    field_simp [β.property.ne', hZne]
    ring
  · -- Positivity and integrability hold on a common neighborhood of a.
    have hp : ∀ᶠ u in 𝓝 a.val, 0 < z u := hzderiv.continuousAt.eventually (lt_mem_nhds hzpos)
    filter_upwards [hp, isOpen_Ioo.mem_nhds ha] with u hu hus
    exact ⟨hzi u hus, hu, rfl⟩

/-- The product-measure total-variation inequality in the full `L¹` convention;
pinned ZH-E6 §7.10, (37). -/
theorem product_density_tv_provider {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (p₀ p₁ : X → ℝ) (q₀ q₁ : Y → ℝ)
    (hp₀ : is_probability_density μ p₀) (hp₁ : is_probability_density μ p₁)
    (hq₀ : is_probability_density ν q₀) (hq₁ : is_probability_density ν q₁) :
    Integrable (fun x => |p₁ x - p₀ x|) μ ∧ Integrable (fun y => |q₁ y - q₀ y|) ν ∧
    Integrable (fun z : X × Y => |p₁ z.1 * q₁ z.2 - p₀ z.1 * q₀ z.2|) (μ.prod ν) ∧
    (∫ z : X × Y, |p₁ z.1 * q₁ z.2 - p₀ z.1 * q₀ z.2| ∂μ.prod ν) ≤
      (∫ x, |p₁ x - p₀ x| ∂μ) + ∫ y, |q₁ y - q₀ y| ∂ν := by
  -- Split the product difference into the change of each factor.
  have hp : Integrable (fun x => |p₁ x - p₀ x|) μ := (hp₁.2.1.sub hp₀.2.1).abs
  have hq : Integrable (fun y => |q₁ y - q₀ y|) ν := (hq₁.2.1.sub hq₀.2.1).abs
  have hd := ((hp₁.2.1.mul_prod hq₁.2.1).sub (hp₀.2.1.mul_prod hq₀.2.1)).abs
  have hb := (hp.mul_prod hq₁.2.1).add (hp₀.2.1.mul_prod hq)
  refine ⟨hp, hq, hd, ?_⟩
  calc
    _ ≤ ∫ z : X × Y, |p₁ z.1 - p₀ z.1| * q₁ z.2 +
        p₀ z.1 * |q₁ z.2 - q₀ z.2| ∂μ.prod ν := by
      apply integral_mono hd hb
      intro z
      change |p₁ z.1 * q₁ z.2 - p₀ z.1 * q₀ z.2| ≤
        |p₁ z.1 - p₀ z.1| * q₁ z.2 + p₀ z.1 * |q₁ z.2 - q₀ z.2|
      calc
        _ = |(p₁ z.1 - p₀ z.1) * q₁ z.2 + p₀ z.1 * (q₁ z.2 - q₀ z.2)| := by
          congr 1
          ring
        _ ≤ |(p₁ z.1 - p₀ z.1) * q₁ z.2| + |p₀ z.1 * (q₁ z.2 - q₀ z.2)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (hq₁.1 _), abs_of_nonneg (hp₀.1 _)]
    -- Each unchanged factor has integral one.
    _ = _ := by
      rw [integral_add (hp.mul_prod hq₁.2.1) (hp₀.2.1.mul_prod hq),
        integral_prod_mul (fun x => |p₁ x - p₀ x|) q₁,
        integral_prod_mul p₀ (fun y => |q₁ y - q₀ y|), hq₁.2.2, hp₀.2.2, mul_one, one_mul]

/-- Bounded pairing kernels pass through product TV convergence, with explicit
absolute integrability; pinned ZH-E6 §7.10, (37). -/
theorem bounded_pairing_tv_provider {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (p₀ p₁ : X → ℝ) (q₀ q₁ : Y → ℝ)
    (hp₀ : is_probability_density μ p₀) (hp₁ : is_probability_density μ p₁)
    (hq₀ : is_probability_density ν q₀) (hq₁ : is_probability_density ν q₁)
    (b : X × Y → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ z, |b z| ≤ B) :
    Integrable (fun x => |p₁ x - p₀ x|) μ ∧ Integrable (fun y => |q₁ y - q₀ y|) ν ∧
    Integrable (fun z : X × Y => b z * (p₁ z.1 * q₁ z.2)) (μ.prod ν) ∧
    Integrable (fun z : X × Y => b z * (p₀ z.1 * q₀ z.2)) (μ.prod ν) ∧
    |(∫ z : X × Y, b z * (p₁ z.1 * q₁ z.2) ∂μ.prod ν) -
      (∫ z : X × Y, b z * (p₀ z.1 * q₀ z.2) ∂μ.prod ν)| ≤
      B * ((∫ x, |p₁ x - p₀ x| ∂μ) + ∫ y, |q₁ y - q₀ y| ∂ν) := by
  obtain ⟨hp, hq, hd, ht⟩ := product_density_tv_provider μ ν p₀ p₁ q₀ q₁ hp₀ hp₁ hq₀ hq₁
  -- Normalization ensures that both spaces have a point, hence the bound is nonnegative.
  have hX : Nonempty X := by
    by_contra hx
    have : IsEmpty X := not_nonempty_iff.mp hx
    simpa only [integral_of_isEmpty, zero_ne_one] using hp₀.2.2
  have hY : Nonempty Y := by
    by_contra hy
    have : IsEmpty Y := not_nonempty_iff.mp hy
    simpa only [integral_of_isEmpty, zero_ne_one] using hq₀.2.2
  have hBn : 0 ≤ B := (abs_nonneg (b (hX.some, hY.some))).trans (hB _)
  have hi (p : X → ℝ) (q : Y → ℝ) (hp : Integrable p μ) (hq : Integrable q ν) :
      Integrable (fun z : X × Y => b z * (p z.1 * q z.2)) (μ.prod ν) :=
    (hp.mul_prod hq).bdd_mul hb.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB z)
  have hi₁ := hi p₁ q₁ hp₁.2.1 hq₁.2.1
  have hi₀ := hi p₀ q₀ hp₀.2.1 hq₀.2.1
  refine ⟨hp, hq, hi₁, hi₀, ?_⟩
  -- Bound the signed pairing difference by B times the full L¹ distance.
  rw [← integral_sub hi₁ hi₀]
  calc
    _ ≤ ∫ z : X × Y, |b z * (p₁ z.1 * q₁ z.2) - b z * (p₀ z.1 * q₀ z.2)| ∂μ.prod ν :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z : X × Y, B * |p₁ z.1 * q₁ z.2 - p₀ z.1 * q₀ z.2| ∂μ.prod ν := by
      apply integral_mono (hi₁.sub hi₀).abs (hd.const_mul B)
      intro z
      change |b z * (p₁ z.1 * q₁ z.2) - b z * (p₀ z.1 * q₀ z.2)| ≤
        B * |p₁ z.1 * q₁ z.2 - p₀ z.1 * q₀ z.2|
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)
    _ = B * ∫ z : X × Y, |p₁ z.1 * q₁ z.2 - p₀ z.1 * q₀ z.2| ∂μ.prod ν := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hBn

/-- Expected differentiation with the integrable `PJ` or compact-maximum
dominator provided by the proof; pinned ZH-E6 §7.10, (28), (39), and its FTC step. -/
theorem expected_derivative_of_domination_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f Df : ℝ → Ω → ℝ) (T G : Ω → ℝ) (l r a : ℝ) (ha : a ∈ Ioo l r)
    (hf : ∀ x ∈ Ioo l r, Integrable (fun s => T s * f x s) P)
    (hm : ∀ x ∈ Ioo l r, AEMeasurable (fun s => T s * Df x s) P)
    (hd : ∀ᵐ s ∂P, ∀ x ∈ Ioo l r, HasDerivAt (fun u => f u s) (Df x s) x)
    (hG : Integrable G P) (hb : ∀ᵐ s ∂P, ∀ x ∈ Ioo l r, |T s * Df x s| ≤ G s) :
    Integrable (fun s => T s * Df a s) P ∧
    HasDerivAt (fun x => ∫ s, T s * f x s ∂P) (∫ s, T s * Df a s ∂P) a := by
  -- The fixed test factor differentiates by the scalar product rule.
  have hdiff : ∀ᵐ s ∂P, ∀ x ∈ Ioo l r,
      HasDerivAt (fun u => T s * f u s) (T s * Df x s) x :=
    hd.mono fun s hs x hx => (hs x hx).const_mul (T s)
  have hbound : ∀ᵐ s ∂P, ∀ x ∈ Ioo l r, ‖T s * Df x s‖ ≤ G s := by
    simpa only [Real.norm_eq_abs] using hb
  -- An open interval supplies the common neighborhood for dominated differentiation.
  have hmeas : ∀ᶠ x in 𝓝 a, AEStronglyMeasurable (fun s => T s * f x s) P := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact (hf x hx).aestronglyMeasurable
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ha) hmeas
    (hf a ha) (hm a ha).aestronglyMeasurable hbound hG hdiff

end PathLaws.StationaryOneLevel
