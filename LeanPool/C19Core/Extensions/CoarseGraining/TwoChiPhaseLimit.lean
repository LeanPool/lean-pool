/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.TwoChiWave
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! LeanPool C19Core coarse-graining module. -/


@[expose] public section
namespace C19Core.CoarseGraining
open Filter Set Complex
open scoped Topology
noncomputable section

/-- Exported C19Core declaration: centeredPhaseAngle. -/
def centeredPhaseAngle (h K : ℝ) : ℝ := 2*Real.arcsin (h*Real.sqrt K/2)

/-- Exported C19Core declaration: harmonicPhaseStep_eq_exp. -/
theorem harmonicPhaseStep_eq_exp (h K : ℝ) (hh : 0 ≤ h) (hK : 0 ≤ K)
     (hband : h ^ 2 * K ≤ 4) :
    harmonicPhaseStep h K = Complex.exp ((centeredPhaseAngle h K : ℝ)*Complex.I) := by
  let y := h*Real.sqrt K/2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy2 : y^2 = h^2*K/4 := by dsimp [y]; rw [div_pow, mul_pow, Real.sq_sqrt hK]; ring
  have hy₁ : y ≤ 1 := by
    by_contra! he
    nlinarith only [hy2, hband, mul_pos (sub_pos.mpr he) (show 0 < y+1 by linarith)]
  have hs := Real.sin_arcsin (show -1 ≤ y by linarith) hy₁
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    change 1-h^2*K/2 = Real.cos (2*Real.arcsin y)
    rw [Real.cos_two_mul_eq_one_sub, hs, hy2]
    ring
  · rw [Complex.exp_ofReal_mul_I_im]
    change h*Real.sqrt (centeredPhaseRateSq h K) = Real.sin (2*Real.arcsin y)
    rw [Real.sin_two_mul, hs, Real.cos_arcsin, hy2, centeredPhaseRateSq, Real.sqrt_mul hK]
    dsimp [y]
    ring

/-- Exported C19Core declaration: relative_phase_powers_eq_exp. -/
theorem relative_phase_powers_eq_exp (h A B : ℝ) (n : ℕ) (hh : 0 ≤ h)
     (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : h ^ 2 * A ≤ 4) (hB' : h ^ 2 * B ≤ 4) :
    relativePhaseStep h A B ^ n =
      Complex.exp ((((n:ℝ)*(centeredPhaseAngle h B-centeredPhaseAngle h A):ℝ):ℂ)*Complex.I) := by
  unfold relativePhaseStep
  rw [harmonicPhaseStep_eq_exp h A hh hA hA', harmonicPhaseStep_eq_exp h B hh hB hB']
  rw [show star (Complex.exp ((centeredPhaseAngle h A:ℂ)*Complex.I)) =
      Complex.exp (-((centeredPhaseAngle h A:ℂ)*Complex.I)) by simp [← Complex.exp_conj, mul_neg],
    ← Complex.exp_add, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- Exported C19Core declaration: measured_reference_chord. -/
theorem measured_reference_chord (h K : ℝ) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hk : 0 ≤ centeredPhaseRateSq h K) :
    ‖harmonicPhaseStep h K-1‖ = h*Real.sqrt K := by
  have he := Real.sq_sqrt hK
  have hrate : 0 ≤ centeredPhaseRateSq h ((Real.sqrt K)^2) := by rwa [he]
  simpa only [he] using slow_chi_clock_chord h (Real.sqrt K) hh (Real.sqrt_nonneg K) hrate

/-- Exported C19Core declaration: doubledRulerRate. -/
def doubledRulerRate (x : ℝ) : ℝ := 48*x*(2-x)

/-- Exported C19Core declaration: measuredSlowTick. -/
def measuredSlowTick (h K x : ℝ) : ℝ := doubledRulerRate x*(h*Real.sqrt K)

/-- Exported C19Core declaration: doubled_ruler_rate. -/
theorem doubled_ruler_rate (θ : ℝ) :
    axisStencilRate (2*θ) = doubledRulerRate (1-Real.cos θ) := by
  unfold axisStencilRate doubledRulerRate
  rw [Real.cos_two_mul]
  ring

/-- Exported C19Core declaration: doubled_ruler_from_chord. -/
theorem doubled_ruler_from_chord (θ : ℝ) :
    axisStencilRate (2*θ) = 12*‖Complex.exp (((2*θ : ℝ):ℂ)*Complex.I)-1‖^2 := by
  let z := Complex.exp (((2*θ : ℝ):ℂ)*Complex.I)
  have hz : normSq z = 1 := by
    rw [normSq_eq_norm_sq, show ‖z‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_pow]
  have he : normSq (z-1) = 2*(1-z.re) := by
    simp only [normSq_apply, Complex.sub_re, Complex.sub_im, one_re, one_im, sub_zero] at hz ⊢
    nlinarith only [hz]
  change axisStencilRate (2*θ) = 12*‖z-1‖^2
  rw [← normSq_eq_norm_sq, he, show z.re = Real.cos (2*θ) from Complex.exp_ofReal_mul_I_re _]
  unfold axisStencilRate
  ring

/-- Exported C19Core declaration: relativeClockRate. -/
def relativeClockRate (h K base load : ℝ) : ℝ :=
  load/(2*Real.sqrt base*Real.sqrt (1-h^2*base/4)*Real.sqrt K)

/-- Exported C19Core declaration: phaseAngle_deriv. -/
private theorem phaseAngle_deriv {h A : ℝ} (hh : 0 ≤ h) (hA : 0 < A)
    (hB : h ^ 2 * A < 4) :
    HasDerivAt (centeredPhaseAngle h)
      (h/(2*Real.sqrt A*Real.sqrt (1-h^2*A/4))) A := by
  let u := h*Real.sqrt A/2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have he : u^2 = h^2*A/4 := by
    dsimp [u]
    rw [div_pow, mul_pow, Real.sq_sqrt hA.le]
    ring
  have hu₁ : u ≠ 1 := by intro h; rw [h] at he; nlinarith
  have hu₀ : u ≠ -1 := by linarith
  have h₁ := ((Real.hasDerivAt_sqrt hA.ne').const_mul h).div_const 2
  have h₂ := ((Real.hasDerivAt_arcsin hu₀ hu₁).comp A h₁).const_mul 2
  rw [he] at h₂
  convert h₂ using 1
  · funext x
    unfold centeredPhaseAngle
    simp only [Function.comp_apply]
  · have hsA : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
    have hs1pos : 0 < 1 - h ^ 2 * A / 4 := by nlinarith
    have hs1 : Real.sqrt (1 - h ^ 2 * A / 4) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hs1pos)
    field_simp [hsA, hs1]

/-- Both rates have the same unperturbed carrier. Differentiating their
phase difference cancels the common load. The denominator is χ ticks
multiplied by the squared spatial ruler chord, not the χ beat itself. -/
theorem measured_relative_rate_limit {h K base : ℝ} {a b ref : ℝ → ℝ} {a' b' : ℝ}
     (hh : 0 < h) (hK : 0 < K) (hbase : 0 < base) (hband : h ^ 2 * base < 4)
    (ha : a 0 = base) (hb : b 0 = base) (hr : ref 0 = K)
    (hda : HasDerivAt a a' 0) (hdb : HasDerivAt b b' 0) (hdr : ContinuousAt ref 0) :
    Tendsto (fun x =>
      (centeredPhaseAngle h (b x)-centeredPhaseAngle h (a x))/measuredSlowTick h (ref x) x)
      (𝓝[≠] (0:ℝ)) (𝓝 (relativeClockRate h K base ((b'-a')/96))) := by
  have ha₁ := (ha ▸ phaseAngle_deriv hh.le hbase hband).comp 0 hda
  have hb₁ := (hb ▸ phaseAngle_deriv hh.le hbase hband).comp 0 hdb
  have hd := hb₁.sub ha₁
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have he : centeredPhaseAngle h (b 0)-centeredPhaseAngle h (a 0) = 0 := by rw [ha, hb, sub_self]
  have hs' : Tendsto (fun x => (centeredPhaseAngle h (b x)-centeredPhaseAngle h (a x))/x)
      (𝓝[≠] (0:ℝ))
      (𝓝 (h/(2*Real.sqrt base*Real.sqrt (1-h^2*base/4))*b' -
        h/(2*Real.sqrt base*Real.sqrt (1-h^2*base/4))*a')) := by
    rw [ha, hb] at hs
    convert hs using 1
    funext x
    change _ = slope (fun t => centeredPhaseAngle h (b t)-centeredPhaseAngle h (a t)) 0 x
    rw [slope_def_field, he, sub_zero, sub_zero]
  have hc : Tendsto (fun x : ℝ => 48*(2-x)*(h*Real.sqrt (ref x))) (𝓝[≠] (0:ℝ))
      (𝓝 (96*(h*Real.sqrt K))) := by
    have hh' : ContinuousAt (fun x : ℝ => 48*(2-x)*(h*Real.sqrt (ref x))) 0 := by fun_prop
    have hcc := hh'.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    norm_num [hr] at hcc
    exact hcc
  have hn : 96*(h*Real.sqrt K) ≠ 0 := by positivity
  have hq := hs'.div hc hn
  convert hq using 1
  · funext x
    change (centeredPhaseAngle h (b x)-centeredPhaseAngle h (a x)) /
        (48*x*(2-x)*(h*Real.sqrt (ref x))) =
      ((centeredPhaseAngle h (b x)-centeredPhaseAngle h (a x))/x) /
        (48*(2-x)*(h*Real.sqrt (ref x)))
    rw [div_div]
    congr 1
    ring
  · unfold relativeClockRate
    have h₁ := Real.sqrt_pos.mpr hbase
    have h₂ := Real.sqrt_pos.mpr (show 0 < 1-h^2*base/4 by linarith)
    have h₃ := Real.sqrt_pos.mpr hK
    field_simp

/-- Integrate the certified phase rate over a fixed measured time. -/
theorem relative_phase_at_measured_time {h ω T : ℝ} {a b ref x : ℕ → ℝ} {steps : ℕ → ℕ}
    (hh : 0 ≤ h)
     (hstable : ∀ᶠ j in atTop, 0 ≤ a j ∧ 0 ≤ b j ∧ h ^ 2 * a j ≤ 4 ∧ h ^ 2 * b j ≤ 4)
    (hrate : Tendsto (fun j =>
       (centeredPhaseAngle h (b j) - centeredPhaseAngle h (a j)) /
         measuredSlowTick h (ref j) (x j))
      atTop (𝓝 ω))
    (htick : ∀ᶠ j in atTop, measuredSlowTick h (ref j) (x j) ≠ 0)
     (htime : Tendsto (fun j => (steps j : ℝ) * measuredSlowTick h (ref j) (x j))
       atTop (𝓝 T)) :
    Tendsto (fun j => relativePhaseStep h (a j) (b j) ^ steps j) atTop
      (𝓝 (Complex.exp (((T*ω : ℝ) : ℂ)*Complex.I))) := by
  have ht := htime.mul hrate
  have hcont : Continuous (fun v : ℝ => Complex.exp ((v:ℂ)*Complex.I)) := by fun_prop
  refine ((hcont.tendsto (T*ω)).comp ht).congr' ?_
  filter_upwards [hstable, htick] with j hj hn
  simp only [Function.comp_apply]
  rw [relative_phase_powers_eq_exp h (a j) (b j) (steps j) hh hj.1 hj.2.1 hj.2.2.1 hj.2.2.2]
  congr 3
  field_simp

/-- Exported C19Core declaration: refinedReference. -/
def refinedReference (p s x : ℝ) : ℝ := twoChiReferenceRate p s (24*x)

/-- Exported C19Core declaration: reference_deriv. -/
private theorem reference_deriv (p s : ℝ) :
    HasDerivAt (refinedReference p s) 24 0 := by
  have hv := ((hasDerivAt_id (0:ℝ)).const_mul 24).const_add (p+calibrationWell s)
  change HasDerivAt (refinedReference p s) (24*1) 0 at hv
  simpa only [mul_one] using hv

/-- Exported C19Core declaration: ruler_deriv. -/
private theorem ruler_deriv : HasDerivAt doubledRulerRate 96 0 := by
  have hd := hasDerivAt_id (0:ℝ)
  have hv := (hd.const_mul 48).mul (hd.const_sub 2)
  change HasDerivAt doubledRulerRate (48*1*(2-0)+(48*0)*(-1)) 0 at hv
  norm_num at hv
  exact hv

/-- Exported C19Core declaration: twoChi_beat_limit. -/
theorem twoChi_beat_limit (h p s : ℝ) (hh : 0 < h)
     (hk : 0 < p + calibrationWell s) (hb : h ^ 2 * (p + calibrationWell s) < 4) :
    Tendsto (fun x =>
      (centeredPhaseAngle h (twoChiProbeRate p s (24*x) (doubledRulerRate x)) -
        centeredPhaseAngle h (refinedReference p s x)) /
          measuredSlowTick h (refinedReference p s x) x)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (relativeClockRate h (p + calibrationWell s) (p + calibrationWell s) (p / 19 ^ 2))) := by
  have hd := reference_deriv p s
  have hf : HasDerivAt (fun x => twoChiProbeRate p s (24*x) (doubledRulerRate x))
      (24+p*96/19^2) 0 := hd.add ((ruler_deriv.const_mul p).div_const (19^2))
  have hr : refinedReference p s 0 = p + calibrationWell s := by
    simp [refinedReference, twoChiReferenceRate]
  have hp : twoChiProbeRate p s (24*0) (doubledRulerRate 0) = p+calibrationWell s := by
    simp [twoChiProbeRate, twoChiReferenceRate, doubledRulerRate]
  have he : (24+p*96/19^2-24)/96 = p/19^2 := by ring
  simpa only [he] using measured_relative_rate_limit hh hk hk hb
    hr hp hr hd hf hd.continuousAt

/-- Exported C19Core declaration: twoChi_psi_shift_limit. -/
theorem twoChi_psi_shift_limit (h p s b b' : ℝ) (hh : 0 < h)
     (hk : 0 < p + calibrationWell s) (ha : 0 < p + s) (hb : h ^ 2 * (p + s) < 4) :
    Tendsto (fun x =>
      (centeredPhaseAngle h (twoChiPsiRate p s b' (doubledRulerRate x)) -
        centeredPhaseAngle h (twoChiPsiRate p s b (doubledRulerRate x)))/
           measuredSlowTick h (refinedReference p s x) x)
       (𝓝[≠] (0 : ℝ))
       (𝓝 (relativeClockRate h (p + calibrationWell s) (p + s) ((b' - b) / 19 ^ 2))) := by
  have hd (v : ℝ) : HasDerivAt (fun x => twoChiPsiRate p s v (doubledRulerRate x)) (v*96/19^2) 0 :=
    ((ruler_deriv.const_mul v).div_const (19^2)).const_add (p+s)
  have hzero (v : ℝ) : twoChiPsiRate p s v (doubledRulerRate 0) = p+s := by
    simp [twoChiPsiRate, doubledRulerRate]
  have hr : refinedReference p s 0 = p + calibrationWell s := by
    simp [refinedReference, twoChiReferenceRate]
  have he : (b'*96/19^2-b*96/19^2)/96 = (b'-b)/19^2 := by ring
  simpa only [he] using measured_relative_rate_limit hh hk ha hb
    (hzero b) (hzero b') hr (hd b) (hd b') (reference_deriv p s).continuousAt

/-- Exported C19Core declaration: twoChi_psi_response_positive. -/
 theorem twoChi_psi_response_positive (h p s b b' : ℝ) (hK : 0 < p + calibrationWell s)
     (hA : 0 < p + s) (hB : h ^ 2 * (p + s) < 4) (hbb : b < b') :
     0 < relativeClockRate h (p + calibrationWell s) (p + s) ((b' - b) / 19 ^ 2) := by
  unfold relativeClockRate
  have h₁ : 0 < 1-h^2*(p+s)/4 := by linarith
  positivity

/-- Exported C19Core declaration: chiRate_simplify. -/
private theorem chiRate_simplify (h K p : ℝ) (hk : 0 ≤ K) :
    relativeClockRate h K K (p/19^2) = p/(722*K*Real.sqrt (1-h^2*K/4)) := by
  unfold relativeClockRate
  rw [div_div, show (19:ℝ)^2*(2*Real.sqrt K*Real.sqrt (1-h^2*K/4)*Real.sqrt K) =
    722*(Real.sqrt K)^2*Real.sqrt (1-h^2*K/4) by ring, Real.sq_sqrt hk]

/-- A live increase in Ψ population changes the limiting χ beat even
after dividing by the rate of the native χ reference. -/
theorem twoChi_chi_response_witness :
    relativeClockRate (1/64) (6+calibrationWell 256) (6+calibrationWell 256) (6/19^2) <
      relativeClockRate (1/64) (4+calibrationWell 256) (4+calibrationWell 256) (4/19^2) := by
  let K₄ := 4+calibrationWell 256
  let K₆ := 6+calibrationWell 256
  have h₄ : 0 < K₄ := by norm_num [K₄, calibrationWell]
  have h₆ : 0 < K₆ := by norm_num [K₆, calibrationWell]
  have hu : K₄ < 7/4 := by norm_num [K₄, calibrationWell]
  have hl : 187/50 < K₆ := by norm_num [K₆, calibrationWell]
  let z₄ := 1-(1/64:ℝ)^2*K₄/4
  let z₆ := 1-(1/64:ℝ)^2*K₆/4
  have hz₄ : 0 < z₄ := by norm_num [z₄, K₄, calibrationWell]
  have hz₄' : z₄ ≤ 1 := by norm_num [z₄, K₄, calibrationWell]
  have hz₆ : (99/100:ℝ)^2 < z₆ := by norm_num [z₆, K₆, calibrationWell]
  have hs₄ : Real.sqrt z₄ ≤ 1 := by simpa using Real.sqrt_le_sqrt hz₄'
  have hs₆ : 99/100 < Real.sqrt z₆ := by
    simpa only [Real.sqrt_sq (by norm_num : 0 ≤ (99/100:ℝ))] using
      Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (99/100:ℝ)^2) hz₆
  have hd₄ : 0 < 722*K₄*Real.sqrt z₄ := by positivity
  have hd₆ : 0 < 722*K₆*Real.sqrt z₆ := by positivity
  have hlo : (3/1000:ℝ) < 4/(722*K₄*Real.sqrt z₄) := by
    rw [lt_div_iff₀ hd₄]
    nlinarith [mul_le_mul_of_nonneg_left hs₄ h₄.le]
  have hhi : 6/(722*K₆*Real.sqrt z₆) < (3/1000:ℝ) := by
    rw [div_lt_iff₀ hd₆]
    nlinarith [mul_lt_mul_of_pos_left hs₆ h₆]
  change relativeClockRate (1/64) K₆ K₆ (6/19^2) <
    relativeClockRate (1/64) K₄ K₄ (4/19^2)
  rw [chiRate_simplify _ _ _ h₆.le, chiRate_simplify _ _ _ h₄.le]
  exact hhi.trans hlo

/-- Exported C19Core declaration: periodicRulerRefinement. -/
def periodicRulerRefinement (j : ℕ) : ℝ := 1-Real.cos (axisAngle (j+3))

/-- Exported C19Core declaration: periodic_ruler_refines. -/
theorem periodic_ruler_refines : Tendsto periodicRulerRefinement atTop (𝓝[≠] (0:ℝ)) := by
  have hn : Tendsto (fun j : ℕ => (j:ℝ)+3) atTop atTop :=
    tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun j : ℕ => axisAngle (j+3)) atTop (𝓝 0) := by
    simpa [axisAngle] using (tendsto_const_nhds (x := 2*Real.pi)).div_atTop hn
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ?_⟩
  · have hc := (Real.continuous_cos.tendsto 0).comp ht
    unfold periodicRulerRefinement
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).sub hc
  · intro j
    have hn' : (0:ℝ) < (j:ℝ)+3 := by positivity
    have h0 : 0 < axisAngle (j+3) := by
      unfold axisAngle
      push_cast
      positivity
    have hπ : axisAngle (j+3) ≤ Real.pi := by
      unfold axisAngle
      push_cast
      rw [div_le_iff₀ hn']
      nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg j) Real.pi_pos.le]
    have hpos := axisStencilRate_pos _ h0.ne' (by rwa [abs_of_pos h0])
    change periodicRulerRefinement j ≠ 0
    unfold periodicRulerRefinement
    unfold axisStencilRate at hpos
    linarith

/-- Exported C19Core declaration: periodic_ruler_rates. -/
theorem periodic_ruler_rates (j : ℕ) :
    axisStencilRate (axisAngle (j+3)) = 24*periodicRulerRefinement j ∧
      axisStencilRate (2*axisAngle (j+3)) = doubledRulerRate (periodicRulerRefinement j) :=
  ⟨rfl, doubled_ruler_rate _⟩

/-- Exported C19Core declaration: sample_fixed_measured_time. -/
theorem sample_fixed_measured_time (h p s T : ℝ) (hh : 0 < h)
    (hK : 0 < p + calibrationWell s) (hT : 0 ≤ T) :
    ∃ steps : ℕ → ℕ,
      Tendsto (fun j => (steps j : ℝ)*measuredSlowTick h
        (refinedReference p s (periodicRulerRefinement j)) (periodicRulerRefinement j))
        atTop (𝓝 T) := by
  let x := periodicRulerRefinement
  let tick := fun j => measuredSlowTick h (refinedReference p s (x j)) (x j)
  have hx := periodic_ruler_refines.mono_right nhdsWithin_le_nhds
  have hKlim : Tendsto (refinedReference p s ∘ x) atTop (𝓝 (p+calibrationWell s)) := by
    have hlim := (reference_deriv p s).continuousAt.tendsto.comp hx
    simpa [refinedReference, twoChiReferenceRate] using hlim
  have hxlt : ∀ᶠ j in atTop, x j < 2 := hx.eventually (gt_mem_nhds (by norm_num))
  have hn : ∀ᶠ j in atTop, x j ≠ 0 := (tendsto_nhdsWithin_iff.mp periodic_ruler_refines).2
  have hp : ∀ᶠ j in atTop, 0 < tick j := by
    filter_upwards [hn, hxlt, hKlim.eventually (lt_mem_nhds hK)] with j hj hj' hk
    have hxx : 0 < x j := lt_of_le_of_ne
      (sub_nonneg.mpr (Real.cos_le_one _)) (Ne.symm hj)
    have hpos : 0 < 2-x j := by linarith
    have hk' : 0 < refinedReference p s (x j) := hk
    dsimp [tick, measuredSlowTick, doubledRulerRate]
    positivity
  have hlim : Tendsto tick atTop (𝓝 0) := by
    have hcont : Continuous (fun z : ℝ => measuredSlowTick h (refinedReference p s z) z) := by
      unfold measuredSlowTick refinedReference twoChiReferenceRate doubledRulerRate
      fun_prop
    simpa only [tick, x, Function.comp_def, measuredSlowTick, doubledRulerRate, mul_zero, zero_mul]
      using (hcont.tendsto 0).comp hx
  refine ⟨fun j => ⌈T/tick j⌉₊, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun j => T+tick j) atTop (𝓝 T) by simpa using tendsto_const_nhds.add hlim)
  · filter_upwards [hp] with j hj
    exact (div_le_iff₀ hj).mp (Nat.le_ceil _)
  · filter_upwards [hp] with j hj
    have hceil := Nat.ceil_lt_add_one (div_nonneg hT hj.le)
    have h := mul_lt_mul_of_pos_right hceil hj
    rw [add_mul, div_mul_cancel₀ _ hj.ne', one_mul] at h
    exact h.le

/-- The two observables converge over fixed elapsed measured time
on the physical phase chart. The time index may round to any native
step whose measured reading tends to the chosen elapsed reading. -/
theorem periodic_twoChi_slow_phases (h p s b b' T : ℝ) (steps : ℕ → ℕ)
    (hh : 0 < h) (hk : 0 < p + calibrationWell s) (ha : 0 < p + s)
    (hχ : h ^ 2 * (p + calibrationWell s) < 4) (hψ : h ^ 2 * (p + s) < 4)
    (ht : Tendsto (fun j => (steps j : ℝ) *
      measuredSlowTick h (refinedReference p s (periodicRulerRefinement j))
        (periodicRulerRefinement j))
      atTop (𝓝 T)) :
    let x := periodicRulerRefinement
    let R := refinedReference p s ∘ x
    let C := fun j => twoChiProbeRate p s (24*x j) (doubledRulerRate (x j))
    let A := fun v j => twoChiPsiRate p s v (doubledRulerRate (x j))
    Tendsto (fun j => relativePhaseStep h (R j) (C j) ^ steps j) atTop
      (𝓝 (Complex.exp (((T*relativeClockRate h (p+calibrationWell s) (p+calibrationWell s)
        (p/19^2):ℝ):ℂ)*Complex.I))) ∧
    Tendsto (fun j => relativePhaseStep h (A b j) (A b' j) ^ steps j) atTop
      (𝓝 (Complex.exp (((T*relativeClockRate h (p+calibrationWell s) (p+s)
        ((b'-b)/19^2):ℝ):ℂ)*Complex.I))) := by
  let x := periodicRulerRefinement
  have hx := periodic_ruler_refines.mono_right nhdsWithin_le_nhds
  have hne : ∀ᶠ j in atTop, x j ≠ 0 := (tendsto_nhdsWithin_iff.mp periodic_ruler_refines).2
  have hlt : ∀ᶠ j in atTop, x j < 2 := hx.eventually (gt_mem_nhds (by norm_num))
  have hR : Tendsto (refinedReference p s ∘ x) atTop (𝓝 (p+calibrationWell s)) := by
    have hr := (reference_deriv p s).continuousAt.tendsto.comp hx
    simpa [refinedReference, twoChiReferenceRate] using hr
  have hRp : ∀ᶠ j in atTop, 0 < refinedReference p s (x j) := hR.eventually (lt_mem_nhds hk)
  have htick : ∀ᶠ j in atTop, measuredSlowTick h (refinedReference p s (x j)) (x j) ≠ 0 := by
    filter_upwards [hne, hlt, hRp] with j hj₁ hj₂ hj₃
    unfold measuredSlowTick doubledRulerRate
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hj₁) (by linarith))
      (mul_ne_zero hh.ne' (Real.sqrt_pos.mpr hj₃).ne')
  have stable {f : ℝ → ℝ} {K : ℝ} (hf : ContinuousAt f 0)
      (h0 : f 0 = K) (hK : 0 < K) (hhK : h^2*K < 4) :
      ∀ᶠ j in atTop, 0 ≤ f (x j) ∧ h^2*f (x j) ≤ 4 := by
    have hlim := hf.tendsto.comp hx
    rw [h0] at hlim
    have hhi := (tendsto_const_nhds (x := h^2)).mul hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hK), hhi.eventually (gt_mem_nhds hhK)] with j hl hu
    exact ⟨le_of_lt hl, le_of_lt hu⟩
  have hA (v : ℝ) : ∀ᶠ j in atTop, 0 ≤ twoChiPsiRate p s v (doubledRulerRate (x j)) ∧
      h^2*twoChiPsiRate p s v (doubledRulerRate (x j)) ≤ 4 :=
    stable (f := fun t => twoChiPsiRate p s v (doubledRulerRate t))
      (by unfold twoChiPsiRate doubledRulerRate; fun_prop)
      (by simp [twoChiPsiRate, doubledRulerRate]) ha hψ
  have hC : ∀ᶠ j in atTop, 0 ≤ twoChiProbeRate p s (24*x j) (doubledRulerRate (x j)) ∧
      h^2*twoChiProbeRate p s (24*x j) (doubledRulerRate (x j)) ≤ 4 :=
    stable (f := fun t => twoChiProbeRate p s (24*t) (doubledRulerRate t))
      (by unfold twoChiProbeRate twoChiReferenceRate doubledRulerRate; fun_prop)
      (by simp [twoChiProbeRate, twoChiReferenceRate, doubledRulerRate]) hk hχ
  have hR' := stable (reference_deriv p s).continuousAt
    (by simp [refinedReference, twoChiReferenceRate]) hk hχ
  dsimp only
  exact ⟨relative_phase_at_measured_time hh.le
      (by filter_upwards [hR', hC] with j r c; exact ⟨r.1, c.1, r.2, c.2⟩)
      ((twoChi_beat_limit h p s hh hk hχ).comp periodic_ruler_refines) htick ht,
    relative_phase_at_measured_time hh.le
      (by filter_upwards [hA b, hA b'] with j r c; exact ⟨r.1, c.1, r.2, c.2⟩)
      ((twoChi_psi_shift_limit h p s b b' hh hk ha hψ).comp periodic_ruler_refines) htick ht⟩

end
end C19Core.CoarseGraining
