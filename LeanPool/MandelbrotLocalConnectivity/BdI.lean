/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhD
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.Calculus.WeylLocal
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.NeumannSeries.PrincipalSolution

/-! # Gluing across a compact set, from a linear bound for the difference

`glue`: `K` compact, `α` holomorphic off `K`, `ω` bounded with bounded support, `ω = 0` on `K`,
and `|Cω - α| ≤ A dist(z, K)` near `K`. Then `α` extends to an entire function.
The extension is `f = Cω` on `K`. It is continuous, and `∂Barf = 0` in the sense of distributions:
a test function `u` is `χu + (1-χ)u` with a smooth `χ`, `0` near `K` and `1` at distance `≥ 3ε`,
`|∇χ| ≤ L/ε` (`cut`).
The first part gives `0`, as `f` is holomorphic off `K`; in the second part, `∂Bar(Cω) = ω` and
the bound for `Cω - f` give `O(area(dist < 3ε) - area K) → 0`. Then Weyl's lemma. No derivative of
`Cω - α` near `K` is used.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Convolution ENNReal NNReal

noncomputable section
namespace MLC.Ly
open NoWanderingDomains

/-! ## 1. Cutoff functions -/

lemma trans_lip : ∃ L : ℝ≥0, LipschitzWith L Real.smoothTransition :=
  by
  have h1 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have h2 : Continuous (deriv Real.smoothTransition) := h1.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn h2.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine
    ⟨C.toNNReal,
      lipschitzWith_of_nnNorm_deriv_le (h1.differentiable one_ne_zero) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC0]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact hC x hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => Real.smoothTransition x :=
      by
      rcases not_and_or.1 hx with h | h
      · filter_upwards [Iio_mem_nhds (not_le.1 h)] with t ht
        rw [Real.smoothTransition.zero_of_nonpos (le_of_lt ht),
          Real.smoothTransition.zero_of_nonpos (not_le.1 h).le]
      · filter_upwards [Ioi_mem_nhds (not_le.1 h)] with t ht
        rw [Real.smoothTransition.one_of_one_le (le_of_lt ht),
          Real.smoothTransition.one_of_one_le (not_le.1 h).le]
    rw [this.deriv_eq, deriv_const, norm_zero]; exact hC0

/-- smooth cutoff functions near `K` with gradient `O(1/ε)` -/
lemma cut : ∃ L : ℝ, 0 ≤ L ∧ ∀ (K : Set ℂ) (ε : ℝ), 0 < ε → ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ
    z ∈ Icc (0 : ℝ) 1) ∧ (∀ z, infDist z K ≤ ε / 2 → χ z = 0) ∧ (∀ z, 5 * ε / 2 ≤ infDist z K → χ
    z = 1) ∧
    ∀ z, ‖fderiv ℝ χ z‖ ≤ L / ε := by
  obtain ⟨L, hL⟩ := trans_lip
  refine ⟨L, L.val_nonneg, fun K ε hε => ?_⟩
  let b : ContDiffBump (0 : ℂ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set d : ℂ → ℝ := fun z => infDist z K with hd
  have hdL : LipschitzWith 1 d := lipschitz_infDist_pt K
  have hdc := hdL.continuous
  set m : ℂ → ℝ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] d with hm
  have hms : ContDiff ℝ ∞ m := b.hasCompactSupport_normed.contDiff_convolution_left _
      b.contDiff_normed hdc.locallyIntegrable
  have hmd : ∀ z, |m z - d z| ≤ ε / 2 := fun z => by
    have := b.dist_normed_convolution_le (μ := volume) (x₀ := z) (ε := ε / 2)
        hdc.aestronglyMeasurable fun x hx => by
      have h1 := hdL.dist_le_mul x z
      rw [NNReal.coe_one, one_mul] at h1
      exact h1.trans (mem_ball.1 hx).le
    rwa [Real.dist_eq] at this
  have hint : ∀ z, Integrable (fun t => b.normed volume t • d (z - t)) volume := fun z =>
    ((b.contDiff_normed (n := 0)).continuous.smul (hdc.comp (continuous_const.sub
        continuous_id))).integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
  have hmL : LipschitzWith 1 m := LipschitzWith.of_dist_le_mul fun z z' => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    change ‖(∫ t, b.normed volume t • d (z - t)) - ∫ t, b.normed volume t • d (z' - t)‖ ≤ _
    rw [← integral_sub (hint z) (hint z')]
    refine (norm_integral_le_of_norm_le ((b.integrable_normed (μ := volume)).mul_const (dist z
        z')) (.of_forall fun t => ?_)).trans (le_of_eq ?_)
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (b.nonneg_normed t)]
      have h1 := hdL.dist_le_mul (z - t) (z' - t)
      rw [NNReal.coe_one, one_mul, dist_sub_right, dist_eq_norm] at h1
      exact mul_le_mul_of_nonneg_left h1 (b.nonneg_normed t)
    · rw [integral_mul_const, b.integral_normed, one_mul]
  refine ⟨fun z => Real.smoothTransition (m z / ε - 1), Real.smoothTransition.contDiff.comp
      ((hms.div_const ε).sub contDiff_const), fun z => ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩,
    fun z hz => Real.smoothTransition.zero_of_nonpos ?_, fun z hz =>
        Real.smoothTransition.one_of_one_le ?_, fun z => ?_⟩
  · have := (abs_le.1 (hmd z)).2
    rw [sub_nonpos, div_le_one hε]; simp only [hd] at this; linarith
  · have := (abs_le.1 (hmd z)).1
    rw [le_sub_iff_add_le, le_div_iff₀ hε]; simp only [hd] at this; linarith
  · have h1 : LipschitzWith (L * (ε⁻¹).toNNReal) fun z => Real.smoothTransition (m z / ε - 1) :=
      LipschitzWith.of_dist_le_mul fun z z' => by
      refine (hL.dist_le_mul _ _).trans ?_
      have h2 := hmL.dist_le_mul z z'
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h2
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), mul_assoc, Real.dist_eq, show m z /
          ε - 1 - (m z' / ε - 1) = ε⁻¹ * (m z - m z') by ring, abs_mul, abs_of_pos (inv_pos.2 hε)]
      gcongr
    have h2 := norm_fderiv_le_of_lipschitz ℝ h1 (x₀ := z)
    rwa [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), ← div_eq_mul_inv] at h2

/-! ## 2. Integration by parts -/

/-- `2 ∂Baru` -/
def Dz (u : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ u z 1 : ℝ) + Complex.I * (fderiv ℝ u z Complex.I : ℝ)

lemma Dz_cont {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) : Continuous (Dz u) := by
  have h := hu.continuous_fderiv (by simp)
  unfold Dz
  exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add (continuous_const.mul
      (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)))

lemma Dz_norm (u : ℂ → ℝ) (z : ℂ) : ‖Dz u z‖ ≤ 2 * ‖fderiv ℝ u z‖ := by
  have h1 := (fderiv ℝ u z).le_opNorm 1
  have h2 := (fderiv ℝ u z).le_opNorm Complex.I
  rw [norm_one, mul_one] at h1
  rw [Complex.norm_I, mul_one] at h2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]; linarith

lemma integ {Ω : Set ℂ} {m : ℂ → ℝ} (hm : Continuous m) (hc : HasCompactSupport m)
    (hs : tsupport m ⊆ Ω) {h : ℂ → ℂ} (hh : LocallyIntegrableOn h Ω) :
    Integrable (fun z => m z • h z) volume :=
  by
  have hon : IntegrableOn (fun z => m z • h z) (tsupport m) volume :=
    (hh.integrableOn_compact_subset hs hc).continuousOn_smul hm.continuousOn hc
  exact
    (integrableOn_iff_integrable_of_support_subset fun z hz =>
          subset_tsupport m fun h0 => hz (by simp only [h0, zero_smul])).1
      hon

lemma by_parts {Ω : Set ℂ} {gx gy h : ℂ → ℂ} (H : HasWeakGradient gx gy h Ω) (h0 :
    LocallyIntegrableOn h Ω) (h1 : LocallyIntegrableOn gx Ω) (h2 : LocallyIntegrableOn gy Ω)
    {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    Integrable (fun z => Dz u z * h z) ∧ ∫ z, Dz u z * h z = - ∫ z, u z • (gx z + Complex.I * gy
        z) := by
  have hf := hu.continuous_fderiv (by simp)
  have a : ∀ v : ℂ, Integrable (fun z => (fderiv ℝ u z v) • h z) := fun v =>
    integ (hf.clm_apply continuous_const) (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ
        v).trans hs) h0
  have e : (fun z => Dz u z * h z) = fun z => (fderiv ℝ u z 1) • h z + Complex.I * ((fderiv ℝ u z
      Complex.I) • h z) := by
    funext z; simp only [Dz, Complex.real_smul]; ring
  have e' : (fun z => u z • (gx z + Complex.I * gy z)) = fun z => u z • gx z + Complex.I * (u z •
      gy z) := by
    funext z; simp only [Complex.real_smul]; ring
  refine ⟨by rw [e]; exact (a 1).add ((a Complex.I).const_mul _), ?_⟩
  rw [e, e', integral_add (a 1) ((a Complex.I).const_mul _), integral_add (integ hu.continuous hc
      hs h1) ((integ hu.continuous hc hs h2).const_mul _), integral_const_mul, integral_const_mul,
      H.1 u hu hc hs, H.2 u hu hc hs]
  ring

lemma by_parts_hol {Ω : Set ℂ} (hΩ : IsOpen Ω) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ω) {u : ℂ →
    ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) : ∫ z, Dz u z * h z
    = 0 := by
  have hC : ContDiffOn ℝ 1 h Ω := (hh.contDiffOn hΩ).restrict_scalars ℝ
  have hl : ∀ v : ℂ, LocallyIntegrableOn (fun z => fderiv ℝ h z v) Ω := fun v =>
      ((hC.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn hΩ.measurableSet
  rw [(by_parts ⟨HasWeakDirDeriv.of_contDiffOn hΩ hC, HasWeakDirDeriv.of_contDiffOn hΩ hC⟩
      (hh.continuousOn.locallyIntegrableOn hΩ.measurableSet) (hl 1) (hl Complex.I) hu hc hs).2]
  rw [neg_eq_zero]
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ Ω
  · have h1 : fderiv ℝ h z = (fderiv ℂ h z).restrictScalars ℝ := (hh.differentiableAt (hΩ.mem_nhds
      hz)).fderiv_restrictScalars ℝ
    have h2 : fderiv ℂ h z Complex.I = Complex.I * fderiv ℂ h z 1 := by
      have := (fderiv ℂ h z).map_smul Complex.I 1
      rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
    simp only [h1, ContinuousLinearMap.coe_restrictScalars', h2, Pi.zero_apply]
    rw [← mul_assoc, Complex.I_mul_I]; simp
  · simp only [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), zero_smul, Pi.zero_apply]

section
variable {ν : ℂ → ℂ} {C R : ℝ}

lemma om_mem (h1 : Measurable ν) (h2 : ∀ z, ‖ν z‖ ≤ C) (h3 : ∀ z, R < ‖z‖ → ν z = 0) :
    MemLp ν 4 volume :=
  let ⟨_, _, h⟩ := Dh.lp_bd (p := 4) R;
  (h ν C h1 h2 h3).1

lemma cau_cont (h1 : Measurable ν) (h2 : ∀ z, ‖ν z‖ ≤ C) (h3 : ∀ z, R < ‖z‖ → ν z = 0) :
    Continuous (cauchyTransform ν) :=
  continuous_cauchyTransform_of_memLp_of_support (by norm_num) (by norm_num)
    (om_mem h1 h2 h3) h3

/-- `∂Bar(Cν) = ν` -/
lemma by_parts_cau (h1 : Measurable ν) (h2 : ∀ z, ‖ν z‖ ≤ C) (h3 : ∀ z, R < ‖z‖ → ν z = 0) {u : ℂ
    → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ z, Dz u z * cauchyTransform ν z = - ∫ z, u z • (2 * ν z) := by
  have hm := om_mem h1 h2 h3
  have l1 : LocallyIntegrable ν := hm.locallyIntegrable (by norm_num)
  have l2 : LocallyIntegrable (beurling ν) := (memLp_beurling_of_memLp (by norm_num) (by norm_num)
      hm).locallyIntegrable (by norm_num)
  have l3 : LocallyIntegrable fun z => Complex.I * (beurling ν z - ν z) := (l2.sub l1).smul
      Complex.I
  rw [(by_parts (hasWeakGradient_cauchyTransform (by norm_num) (by norm_num) hm h3) ((cau_cont h1
      h2 h3).locallyIntegrable.locallyIntegrableOn _) ((l2.add l1).locallyIntegrableOn _)
      (l3.locallyIntegrableOn _) hu hc (subset_univ _)).2]
  congr 2; funext z
  rw [← mul_assoc, Complex.I_mul_I]; ring_nf

/-! ## 3. The gluing -/

/-- the area near a compact set tends to its area -/
lemma near_area {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    Tendsto (fun ε : ℝ => volume.real ({z | infDist z K ≤ 3 * ε} \ K)) (𝓝[>] 0) (𝓝 0) :=
  by
  have h1 := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure ℂ)) hK
  have h2 :
    Tendsto (fun ε : ℝ => volume.real (cthickening (3 * ε) K) - volume.real K) (𝓝 0)
      (𝓝 0) :=
    by
    have h3 : Tendsto (fun ε : ℝ => 3 * ε) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (3 : ℝ)).tendsto 0
    have h4 :=
      ((ENNReal.tendsto_toReal hK.measure_lt_top.ne).comp (h1.comp h3)).sub_const
        (volume.real K)
    simpa [Measure.real] using h4
  refine
    squeeze_zero (fun _ => measureReal_nonneg) (fun ε => ?_)
      (h2.mono_left nhdsWithin_le_nhds)
  have hf : volume (cthickening (3 * ε) K) ≠ ⊤ := (hK.cthickening).measure_lt_top.ne
  rw [← measureReal_sdiff (self_subset_cthickening K) hK.measurableSet hf]
  refine
    measureReal_mono (sdiff_subset_sdiff_left fun z hz => ?_)
      (measure_ne_top_of_subset sdiff_subset hf)
  obtain ⟨y, hy, hyz⟩ := hK.exists_infDist_eq_dist hne z
  exact mem_cthickening_of_dist_le z y _ K hy (hyz ▸ hz)

variable {K : Set ℂ} {α : ℂ → ℂ} {A δ : ℝ}

/-- **Gluing.** A function that is holomorphic off `K` and differs near `K` from the Cauchy
transform of `ν`, `ν = 0` on `K`, by at most `A dist(z, K)`, extends to an entire function. -/
theorem glue (hK : IsCompact K) (hne : K.Nonempty) (h1 : Measurable ν) (h2 : ∀ z, ‖ν z‖ ≤ C)
    (h3 : ∀ z, R < ‖z‖ → ν z = 0) (h4 : ∀ z ∈ K, ν z = 0) (ha : DifferentiableOn ℂ α Kᶜ)
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hv : ∀ z ∉ K, infDist z K < δ → ‖cauchyTransform ν z - α z‖ ≤ A * infDist z K) : ∃ F : ℂ → ℂ,
        Differentiable ℂ F ∧ ∀ z ∉ K, F z = α z := by
  classical
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (h2 0)
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hc := cau_cont h1 h2 h3
  set P := cauchyTransform ν with hP
  set F : ℂ → ℂ := fun z => if z ∈ K then P z else α z with hF
  have F1 : ∀ z ∈ K, F z = P z := fun z hz => ite_eq_left hz
  have F2 : ∀ z ∉ K, F z = α z := fun z hz => ite_eq_right hz
  have Fv : ∀ z, infDist z K < δ → ‖P z - F z‖ ≤ A * infDist z K := fun z hz => by
    by_cases h : z ∈ K
    · rw [F1 z h, sub_self, norm_zero]; exact mul_nonneg hA infDist_nonneg
    · rw [F2 z h]; exact hv z h hz
  have hFd : DifferentiableOn ℂ F Kᶜ := ha.congr F2
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => by
    by_cases h : z ∈ K
    · have e0 : infDist z K = 0 := infDist_zero_of_mem h
      have t1 : Tendsto (fun w => infDist w K) (𝓝 z) (𝓝 0) := e0 ▸ (continuous_infDist_pt
          K).tendsto z
      have t2 : Tendsto (fun w => P w - F w) (𝓝 z) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun w => A * infDist w K) ?_ (by simpa using t1.const_mul A)
        filter_upwards [t1.eventually_lt_const hδ] with w hw using Fv w hw
      have t3 := (hc.tendsto z).sub t2
      simp only [sub_sub_cancel, sub_zero] at t3
      rwa [ContinuousAt, F1 z h]
    · exact (hFd.differentiableAt (hKo.mem_nhds h)).continuousAt
  obtain ⟨L, hL0, hcut⟩ := cut
  -- real test functions
  have key : ∀ u : ℂ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → ∫ z, Dz u z * F z = 0 := fun u hu
      huc => by
    obtain ⟨U₁, hU₁⟩ := hu.continuous.bounded_above_of_compact_support huc
    obtain ⟨U₂, hU₂⟩ := (hu.continuous_fderiv (by simp)).bounded_above_of_compact_support
        (huc.fderiv ℝ)
    have hU₁0 : 0 ≤ U₁ := (norm_nonneg _).trans (hU₁ 0)
    have hU₂0 : 0 ≤ U₂ := (norm_nonneg _).trans (hU₂ 0)
    set c := U₁ * (2 * C) + 2 * (U₂ + L * U₁) * (A * 3) with hcdef
    have hest : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 3 * ε < δ → ‖∫ z, Dz u z * F z‖ ≤ c * volume.real ({z |
        infDist z K ≤ 3 * ε} \ K) := fun ε hε hε1 hεδ => by
      obtain ⟨χ, x1, x2, x3, x4, x5⟩ := hcut K ε hε
      have dχ : ∀ z, DifferentiableAt ℝ χ z := fun z => x1.differentiable (by simp) z
      have du : ∀ z, DifferentiableAt ℝ u z := fun z => hu.differentiable (by simp) z
      set u₁ : ℂ → ℝ := fun z => χ z * u z with hu₁
      set u₂ : ℂ → ℝ := fun z => (1 - χ z) * u z with hu₂
      have s1 : ContDiff ℝ ∞ u₁ := x1.mul hu
      have s2 : ContDiff ℝ ∞ u₂ := (contDiff_const.sub x1).mul hu
      have c1 : HasCompactSupport u₁ := huc.mul_left
      have c2 : HasCompactSupport u₂ := huc.mul_left
      have hsum : ∀ z, Dz u z = Dz u₁ z + Dz u₂ z := fun z => by
        have e : u = u₁ + u₂ := by funext z; simp only [hu₁, hu₂, Pi.add_apply]; ring
        have e' : fderiv ℝ u z = fderiv ℝ u₁ z + fderiv ℝ u₂ z := by
          conv_lhs => rw [e]
          exact fderiv_add (s1.differentiable (by simp) z) (s2.differentiable (by simp) z)
        simp only [Dz, e', add_apply]; push_cast; ring
      have int : ∀ {w : ℂ → ℝ} {h : ℂ → ℂ}, ContDiff ℝ ∞ w → HasCompactSupport w → Continuous h →
          Integrable (fun z => Dz w z * h z) volume := fun {w h} hw hwc hh => by
        refine ((Dz_cont hw).mul hh).integrable_of_hasCompactSupport (HasCompactSupport.mul_right
            (hwc.mono' fun z hz => ?_))
        by_contra h0
        have : fderiv ℝ w z = 0 := image_eq_zero_of_notMem_tsupport fun h1 => h0
            (tsupport_fderiv_subset ℝ h1)
        exact hz (by simp [Dz, this])
      have z1 : ∫ z, Dz u₁ z * F z = 0 := by
        refine by_parts_hol hKo hFd s1 c1 fun z hz hzK => ?_
        have : u₁ =ᶠ[𝓝 z] 0 := by
          have hzsmall : infDist z K < ε / 2 := by
            rw [infDist_zero_of_mem hzK]
            positivity
          have : ∀ᶠ w in 𝓝 z, infDist w K < ε / 2 :=
            (continuous_infDist_pt K).continuousAt.eventually_lt_const hzsmall
          filter_upwards [this] with w hw
          simp only [hu₁, x3 w hw.le, zero_mul, Pi.zero_apply]
        exact (notMem_tsupport_iff_eventuallyEq.2 this) hz
      have z2 : ∫ z, Dz u₂ z * F z = - (∫ z, u₂ z • (2 * ν z)) - ∫ z, Dz u₂ z * (P z - F z) := by
        have q : ∫ z, Dz u₂ z * P z = - ∫ z, u₂ z • (2 * ν z) := by_parts_cau h1 h2 h3 s2 c2
        rw [← q, ← integral_sub (int s2 c2 hc) (int s2 c2 (h := fun z => P z - F z) (hc.sub hFc))]
        congr 1; funext z; ring
      have z3 : ∫ z, Dz u z * F z = - ∫ z, (u₂ z • (2 * ν z) + Dz u₂ z * (P z - F z)) := by
        have i1 : Integrable (fun z => u₂ z • (2 * ν z)) volume :=
          integ s2.continuous c2 (subset_univ _) (((om_mem h1 h2 h3).locallyIntegrable (by
              norm_num) |>.smul (2 : ℂ)).locallyIntegrableOn _)
        rw [integral_add i1 (int s2 c2 (h := fun z => P z - F z) (hc.sub hFc))]
        have : (fun z => Dz u z * F z) = fun z => Dz u₁ z * F z + Dz u₂ z * F z := by
          funext z
          rw [hsum, add_mul]
        rw [this, integral_add (int s1 c1 hFc) (int s2 c2 hFc), z1, z2]; ring
      set S := {z | infDist z K ≤ 3 * ε} \ K with hS
      have hSm : MeasurableSet S := ((isClosed_le (continuous_infDist_pt K)
          continuous_const).measurableSet).diff hK.measurableSet
      have hSf : volume S ≠ ⊤ := by
        refine measure_ne_top_of_subset (s := cthickening (3 * ε) K) (fun z hz => ?_)
            (hK.cthickening.measure_lt_top (μ := volume)).ne
        obtain ⟨y, hy, hyz⟩ := hK.exists_infDist_eq_dist hne z
        exact mem_cthickening_of_dist_le z y _ K hy (hyz ▸ hz.1)
      rw [z3, norm_neg]
      refine (norm_integral_le_of_norm_le (g := S.indicator fun _ => c) ((integrable_indicator_iff
          hSm).2 (integrableOn_const hSf)) (.of_forall fun z => ?_)).trans (le_of_eq ?_)
      · by_cases hz : z ∈ S
        swap
        · rw [indicator_of_notMem hz]
          by_cases hzK : z ∈ K
          · rw [h4 z hzK, F1 z hzK]; simp
          · have hz3 : 3 * ε < infDist z K := by
              by_contra h; exact hz ⟨not_lt.1 h, hzK⟩
            have : u₂ =ᶠ[𝓝 z] fun _ => 0 := by
              filter_upwards [(continuous_infDist_pt K).continuousAt.eventually_const_lt hz3] with
                  w hw
              simp only [hu₂, x4 w (by linarith), sub_self, zero_mul]
            have h5 : fderiv ℝ u₂ z = 0 := by rw [this.fderiv_eq]; simp
            rw [this.self_of_nhds]; simp [Dz, h5]
        · rw [indicator_of_mem hz]
          have b1 : ‖u₂ z‖ ≤ U₁ := by
            rw [hu₂]; simp only [norm_mul]
            have : ‖1 - χ z‖ ≤ 1 := by
              rw [Real.norm_of_nonneg (by linarith [(x2 z).2])]
              linarith [(x2 z).1]
            nlinarith [hU₁ z, norm_nonneg (u z)]
          have b2 : ‖fderiv ℝ u₂ z‖ ≤ U₂ + L * U₁ / ε := by
            have e : fderiv ℝ u₂ z = (1 - χ z) • fderiv ℝ u z + u z • (- fderiv ℝ χ z) := by
              exact (((dχ z).hasFDerivAt.const_sub 1).mul (du z).hasFDerivAt).fderiv
            rw [e]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]
              have : ‖1 - χ z‖ ≤ 1 := by
                rw [Real.norm_of_nonneg (by linarith [(x2 z).2])]
                linarith [(x2 z).1]
              nlinarith [hU₂ z, norm_nonneg (fderiv ℝ u z)]
            · rw [norm_smul, norm_neg]
              calc ‖u z‖ * ‖fderiv ℝ χ z‖ ≤ U₁ * (L / ε) := mul_le_mul (hU₁ z) (x5 z) (norm_nonneg
                  _) hU₁0
                _ = L * U₁ / ε := by ring
          have b3 : ‖P z - F z‖ ≤ A * (3 * ε) := (Fv z (lt_of_le_of_lt hz.1 hεδ)).trans
              (mul_le_mul_of_nonneg_left hz.1 hA)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_mul (2 : ℂ), Complex.norm_ofNat]
            exact mul_le_mul b1 (mul_le_mul_of_nonneg_left (h2 z) two_pos.le) (by positivity) hU₁0
          · rw [norm_mul]
            calc ‖Dz u₂ z‖ * ‖P z - F z‖ ≤ (2 * (U₂ + L * U₁ / ε)) * (A * (3 * ε)) :=
                  mul_le_mul ((Dz_norm _ _).trans (by linarith)) b3 (norm_nonneg _) (by positivity)
              _ = 2 * (U₂ * ε + L * U₁) * (A * 3) := by field_simp
              _ ≤ _ := by
                have : U₂ * ε ≤ U₂ := mul_le_of_le_one_right hU₂0 hε1
                gcongr
      · rw [integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
    have hlim := (near_area hK hne).const_mul c
    rw [mul_zero] at hlim
    refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
    have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min 1 (δ / 3) := nhdsWithin_le_nhds (Iio_mem_nhds (by
        positivity))
    filter_upwards [self_mem_nhdsWithin, e1] with ε h5 h6
    exact hest ε h5 (h6.le.trans (min_le_left _ _)) (by
      have := h6.trans_le (min_le_right _ _)
      linarith)
  refine ⟨F, differentiableOn_univ.1 (weyl_lemma_on_of_test isOpen_univ hFc.continuousOn fun φ hφ
      hφc _ => ?_), F2⟩
  have r1 : ContDiff ℝ ∞ fun z => (φ z).re := Complex.reCLM.contDiff.comp hφ
  have r2 : ContDiff ℝ ∞ fun z => (φ z).im := Complex.imCLM.contDiff.comp hφ
  have k1 : HasCompactSupport fun z => (φ z).re := hφc.comp_left (g := Complex.re) rfl
  have k2 : HasCompactSupport fun z => (φ z).im := hφc.comp_left (g := Complex.im) rfl
  have e : ∀ z, dzbar φ z * F z = (1 / 2 : ℂ) * (Dz (fun z => (φ z).re) z * F z) + (1 / 2 : ℂ) *
      (Complex.I * (Dz (fun z => (φ z).im) z * F z)) := fun z => by
    have hd : DifferentiableAt ℝ φ z := hφ.differentiable (by simp) z
    have q1 : fderiv ℝ (fun z => (φ z).re) z = Complex.reCLM.comp (fderiv ℝ φ z) :=
        (Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    have q2 : fderiv ℝ (fun z => (φ z).im) z = Complex.imCLM.comp (fderiv ℝ φ z) :=
        (Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    simp only [dzbar, Dz, q1, q2, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply]
    have a1 := Complex.re_add_im (fderiv ℝ φ z 1)
    have a2 := Complex.re_add_im (fderiv ℝ φ z Complex.I)
    linear_combination (-(1 / 2 : ℂ) * F z) * a1 - ((1 / 2 : ℂ) * Complex.I * F z) * a2
  have j : ∀ {w : ℂ → ℝ}, ContDiff ℝ ∞ w → HasCompactSupport w → Integrable (fun z => Dz w z * F
      z) volume := fun {w} hw hwc => by
    refine ((Dz_cont hw).mul hFc).integrable_of_hasCompactSupport (HasCompactSupport.mul_right
        (hwc.mono' fun z hz => ?_))
    by_contra h0
    have : fderiv ℝ w z = 0 := image_eq_zero_of_notMem_tsupport fun h1 => h0
        (tsupport_fderiv_subset ℝ h1)
    exact hz (by simp [Dz, this])
  simp only [e]
  rw [integral_add ((j r1 k1).const_mul _) (((j r2 k2).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, key _ r1 k1, key _ r2 k2]; simp

end
end MLC.Ly
