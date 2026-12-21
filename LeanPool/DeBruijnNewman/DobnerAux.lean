/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.GammaFactor

/-!
# Tools for Dobner's main theorem (milestone B4')

* segment integrals and the "differential equation" `f(z) = f(s) exp(∫_s^z f'/f)`;
* bounds for `Γ`: `|Γ(w)| ≤ Γ(Re w)` and `|Γ(1+it)|² = πt / sinh(πt)`;
* bounds for `γξ` on the line `Re z = 2`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric

noncomputable section

namespace DBN

/-! ### Segment integrals -/

/-- `∫_s^z f(ζ) dζ` along the segment `[s, z]`. -/
def segInt (f : ℂ → ℂ) (s z : ℂ) : ℂ := (z - s) * ∫ t in (0 : ℝ)..1, f (s + t * (z - s))

/-- If `f` is holomorphic and zero-free on a convex open set `U ∋ s, z`, then
`f(z) = f(s) · exp(∫_s^z f'/f)`. -/
theorem eq_mul_exp_segInt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hf : DifferentiableOn ℂ f U) (hf0 : ∀ ζ ∈ U, f ζ ≠ 0) {s z : ℂ} (hs : s ∈ U)
    (hz : z ∈ U) : f z = f s * cexp (segInt (logDeriv f) s z) := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = z - s := ⟨_, rfl⟩
  let p : ℝ → ℂ := fun t ↦ s + t * w
  have hp : Continuous p := by fun_prop
  let J : Set ℝ := {t : ℝ | p t ∈ U}
  have hJo : IsOpen J := hU.preimage hp
  have hJc : Convex ℝ J := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have h := hconv ht₁ ht₂ ha hb hab
    change p (a • t₁ + b • t₂) ∈ U
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    convert h using 1
    simp only [p, smul_eq_mul, Complex.real_smul]
    push_cast
    linear_combination (-s) * hab'
  have h0 : (0 : ℝ) ∈ J := by simpa [J, p] using hs
  have h1 : (1 : ℝ) ∈ J := by
    change p 1 ∈ U
    simpa [p, hw] using hz
  have hmaps : MapsTo p J U := fun t ht ↦ ht
  -- continuity of `f'/f`
  have hL : ContinuousOn (logDeriv f) U := by
    have hd : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
    exact hd.div hf.continuousOn hf0
  let g : ℝ → ℂ := fun t ↦ logDeriv f (p t) * w
  have hg : ContinuousOn g J := (hL.comp hp.continuousOn hmaps).mul continuousOn_const
  let Λ : ℝ → ℂ := fun τ ↦ ∫ t in (0 : ℝ)..τ, g t
  have hΛ : ∀ τ ∈ J, HasDerivAt Λ (g τ) τ := by
    intro τ hτ
    have hsub : Set.uIcc 0 τ ⊆ J := hJc.ordConnected.uIcc_subset h0 hτ
    exact intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter hJo τ hτ) (hg.continuousAt (hJo.mem_nhds hτ))
  let φ : ℝ → ℂ := fun τ ↦ f (p τ) * cexp (-Λ τ)
  have hφ : ∀ τ ∈ J, HasDerivAt φ 0 τ := by
    intro τ hτ
    have hpd : HasDerivAt p w τ := by
      have := ((hasDerivAt_id τ).ofReal_comp.mul_const w).const_add s
      simpa [p] using this
    have hfd : HasDerivAt (fun t ↦ f (p t)) (deriv f (p τ) * w) τ :=
      (hf.differentiableAt (hU.mem_nhds hτ)).hasDerivAt.comp τ hpd
    have hed : HasDerivAt (fun t ↦ cexp (-Λ t)) (cexp (-Λ τ) * (-g τ)) τ :=
      (hΛ τ hτ).neg.cexp
    have h := hfd.mul hed
    have hne : f (p τ) ≠ 0 := hf0 _ hτ
    have hval : deriv f (p τ) * w * cexp (-Λ τ) + f (p τ) * (cexp (-Λ τ) * -g τ) = 0 := by
      have e : g τ = deriv f (p τ) / f (p τ) * w := rfl
      rw [e]
      field_simp
      ring
    rw [hval] at h
    exact h
  have hconst : φ 0 = φ 1 :=
    hJo.is_const_of_deriv_eq_zero hJc.isPreconnected
      (fun τ hτ ↦ (hφ τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hφ τ hτ).deriv) h0 h1
  have hΛ1 : Λ 1 = segInt (logDeriv f) s z := by
    simp only [Λ, g, segInt, ← hw]
    rw [intervalIntegral.integral_mul_const]
    ring
  simp only [φ, Λ, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at hconst
  have hp0 : p 0 = s := by simp [p]
  have hp1 : p 1 = z := by simp [p, hw]
  rw [hp0, hp1] at hconst
  have hΛ1' : (∫ t in (0 : ℝ)..1, g t) = segInt (logDeriv f) s z := hΛ1
  rw [hΛ1'] at hconst
  rw [hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- A bound for a segment integral. -/
lemma norm_segInt_le {f : ℂ → ℂ} {s z : ℂ} {C : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f (s + t * (z - s))‖ ≤ C) :
    ‖segInt f s z‖ ≤ ‖z - s‖ * C := by
  unfold segInt
  rw [norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t : ℝ ↦ f (s + t * (z - s))) (C := C)
    (fun t ht ↦ h t (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩))
  simpa using this

lemma segInt_sub_const {f : ℂ → ℂ} {s z c : ℂ}
    (hf : IntervalIntegrable (fun t : ℝ ↦ f (s + t * (z - s))) volume 0 1) :
    segInt (fun ζ ↦ f ζ - c) s z = segInt f s z - c * (z - s) := by
  unfold segInt
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const]
  simp
  ring

/-! ### Bounds for `Γ` -/

/-- `|Γ(w)| ≤ Γ(Re w)` for `Re w > 0`. -/
lemma norm_Gamma_le_Gamma_re {w : ℂ} (hw : 0 < w.re) : ‖Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Gamma_eq_integral hw, Real.Gamma_eq_integral hw, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
  have hx0 : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_cpow_eq_rpow_re_of_pos hx0]
  simp

/-- `|Γ(1+it)|² = πt / sinh(πt)` for `t > 0`. -/
lemma norm_Gamma_one_add_sq {t : ℝ} (ht : 0 < t) :
    ‖Gamma (1 + I * t)‖ ^ 2 = Real.pi * t / Real.sinh (Real.pi * t) := by
  have hit : (I * t : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast ht.ne')
  have hsh : Real.sinh (Real.pi * t) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have h1 : Gamma (1 + I * t) = I * t * Gamma (I * t) := by
    rw [add_comm, Gamma_add_one _ hit]
  have hrefl := Gamma_mul_Gamma_one_sub (I * t)
  have hsin : Complex.sin (Real.pi * (I * t)) = Real.sinh (Real.pi * t) * I := by
    rw [show (Real.pi : ℂ) * (I * t) = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hconj : Gamma (1 - I * t) = (starRingEnd ℂ) (Gamma (1 + I * t)) := by
    rw [← Gamma_conj]
    congr! 1
    simp [Complex.ext_iff]
  have key : Gamma (1 + I * t) * (starRingEnd ℂ) (Gamma (1 + I * t)) =
      ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
    rw [← hconj, h1, mul_assoc, hrefl, hsin]
    have hsh' : (Real.sinh (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast hsh
    push_cast
    field_simp
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at key
  exact_mod_cast key

/-- `|Γ(1+it)| ≥ e^{−πt/2}` for `t ≥ 1`. -/
lemma norm_Gamma_one_add_ge {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-(Real.pi * t) / 2) ≤ ‖Gamma (1 + I * t)‖ := by
  have ht0 : 0 < t := by linarith
  have hx : 0 < Real.pi * t := by positivity
  have hsh : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr hx
  have hsq := norm_Gamma_one_add_sq ht0
  have hle : Real.sinh (Real.pi * t) ≤ Real.exp (Real.pi * t) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(Real.pi * t))]
  have h2 : Real.exp (-(Real.pi * t)) ≤ ‖Gamma (1 + I * t)‖ ^ 2 := by
    rw [hsq, le_div_iff₀ hsh]
    have hpi : 1 ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
    calc Real.exp (-(Real.pi * t)) * Real.sinh (Real.pi * t)
        ≤ Real.exp (-(Real.pi * t)) * (Real.exp (Real.pi * t) / 2) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = 1 / 2 := by rw [mul_div_assoc', ← Real.exp_add]; simp
      _ ≤ Real.pi * t := by linarith
  have h3 : Real.exp (-(Real.pi * t)) = Real.exp (-(Real.pi * t) / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr! 1; push_cast; ring
  rw [h3] at h2
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (norm_nonneg _) two_ne_zero).mp h2

/-! ### `γξ` on the line `Re z = 2` -/

lemma differentiableAt_γξ_of_re_pos {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ γξ z := by
  have hz2 : ∀ m : ℕ, z / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hG : DifferentiableAt ℂ Gammaℝ z := by
    have : Gammaℝ = fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := funext Gammaℝ_def
    rw [this]
    exact differentiableAt_cpow_pi.mul
      ((differentiableAt_Gamma _ (hz2)).comp z (differentiableAt_id.div_const 2))
  have : γξ = fun s ↦ s * (s - 1) / 2 * Gammaℝ s := rfl
  rw [this]
  exact differentiableAt_poly.mul hG

lemma norm_cpow_pi_two_add (v : ℝ) : ‖(Real.pi : ℂ) ^ (-(2 + I * v) / 2)‖ = Real.pi⁻¹ := by
  rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have : (-(2 + I * (v : ℂ)) / 2).re = -1 := by simp
  rw [this, Real.rpow_neg_one]

lemma two_add_div_two (v : ℝ) : (2 + I * v) / 2 = 1 + I * ((v / 2 : ℝ) : ℂ) := by
  push_cast; ring

/-- `|γξ(2+iv)| ≤ (2+|v|)²`. -/
lemma norm_γξ_two_add_le (v : ℝ) : ‖γξ (2 + I * v)‖ ≤ (2 + |v|) ^ 2 := by
  have h1 : ‖(2 + I * (v : ℂ))‖ ≤ 2 + |v| := by
    refine (norm_add_le _ _).trans ?_
    simp
  have h2 : ‖(2 + I * (v : ℂ)) - 1‖ ≤ 2 + |v| := by
    rw [show (2 + I * (v : ℂ)) - 1 = 1 + I * v by ring]
    refine (norm_add_le _ _).trans ?_
    simp
  have h3 : ‖Gamma ((2 + I * v) / 2)‖ ≤ 1 := by
    rw [two_add_div_two]
    have := norm_Gamma_le_Gamma_re (w := 1 + I * ((v / 2 : ℝ) : ℂ)) (by simp)
    simpa using this
  have hpi : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  unfold γξ
  rw [Gammaℝ_def, norm_mul, norm_mul, norm_div, norm_mul, norm_cpow_pi_two_add]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn2]
  have hv : 0 ≤ 2 + |v| := by positivity
  calc ‖2 + I * (v : ℂ)‖ * ‖2 + I * (v : ℂ) - 1‖ / 2 * (Real.pi⁻¹ * ‖Gamma ((2 + I * v) / 2)‖)
      ≤ (2 + |v|) * (2 + |v|) / 2 * (1 * 1) := by
        gcongr
    _ ≤ (2 + |v|) ^ 2 := by nlinarith

/-- `|γξ(2+iy)| ≥ e^{−y}` for `y ≥ 3`. -/
lemma norm_γξ_two_add_ge {y : ℝ} (hy : 3 ≤ y) : Real.exp (-y) ≤ ‖γξ (2 + I * y)‖ := by
  have hy0 : 0 < y := by linarith
  have h1 : y ≤ ‖(2 + I * (y : ℂ))‖ := by
    have := Complex.abs_im_le_norm (2 + I * (y : ℂ))
    simpa [abs_of_pos hy0] using this
  have h2 : y ≤ ‖(2 + I * (y : ℂ)) - 1‖ := by
    have := Complex.abs_im_le_norm ((2 + I * (y : ℂ)) - 1)
    simpa [abs_of_pos hy0] using this
  have h3 : Real.exp (-(Real.pi * (y / 2)) / 2) ≤ ‖Gamma ((2 + I * y) / 2)‖ := by
    rw [two_add_div_two]
    exact norm_Gamma_one_add_ge (by linarith)
  unfold γξ
  rw [Gammaℝ_def, norm_mul, norm_mul, norm_div, norm_mul, norm_cpow_pi_two_add]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn2]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hE : Real.exp (-y) ≤ y * y / 2 * (Real.pi⁻¹ * Real.exp (-(Real.pi * (y / 2)) / 2)) := by
    have he : Real.exp (-y) ≤ Real.exp (-(Real.pi * (y / 2)) / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hc : 1 ≤ y * y / 2 * Real.pi⁻¹ := by
      rw [le_mul_inv_iff₀ Real.pi_pos]; nlinarith
    calc Real.exp (-y) ≤ 1 * Real.exp (-(Real.pi * (y / 2)) / 2) := by linarith
      _ ≤ y * y / 2 * Real.pi⁻¹ * Real.exp (-(Real.pi * (y / 2)) / 2) :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = _ := by ring
  refine hE.trans ?_
  gcongr

/-! ### Bounds for `Lξ` -/

lemma norm_one_div_le {z : ℂ} {Y : ℝ} (hY : 0 < Y) (hz : Y ≤ z.im) : ‖1 / z‖ ≤ 1 / Y := by
  have hn : Y ≤ ‖z‖ := hz.trans (Complex.im_le_norm z)
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le hY hn

/-- `|Lξ(ζ)| ≤ C₀ + (|ζ|/2 + 1) T₁(Y)/2` if `Re ζ/2 ≥ −A` and `Im ζ ≥ 2Y ≥ 2`. -/
lemma norm_Lξ_le {ζ : ℂ} {A Y : ℝ} (hA : 0 ≤ A) (hre : -A ≤ (ζ / 2).re) (hY : 1 ≤ Y)
    (him : 2 * Y ≤ ζ.im) :
    ‖Lξ ζ‖ ≤ 2 + |Real.log Real.pi| / 2 + |Real.eulerMascheroniConstant| / 2 +
      (‖ζ‖ / 2 + 1) * T1 A Y / 2 := by
  have hζ : 0 < ζ.im := by linarith
  rw [Lξ_eq hζ, digamma_eq_dgS (half_mem_slitPlane hζ)]
  have h1 : ‖1 / ζ‖ ≤ 1 := (norm_one_div_le one_pos (by linarith)).trans (by norm_num)
  have h2 : ‖1 / (ζ - 1)‖ ≤ 1 :=
    (norm_one_div_le (z := ζ - 1) one_pos (by simp; linarith)).trans (by norm_num)
  have h3 : ‖dgS (ζ / 2)‖ ≤ ‖ζ / 2 - 1‖ * T1 A Y :=
    norm_dgS_le hA hre hY (by simp [Complex.div_ofNat_im]; linarith)
  have h4 : ‖ζ / 2 - 1‖ ≤ ‖ζ‖ / 2 + 1 := by
    refine (norm_sub_le _ _).trans ?_
    simp
  have hT := T1_nonneg (Y := Y) hA
  have h5 : ‖dgS (ζ / 2)‖ ≤ (‖ζ‖ / 2 + 1) * T1 A Y := h3.trans (by gcongr)
  have hlog : ‖((Real.log Real.pi : ℝ) : ℂ) / 2‖ = |Real.log Real.pi| / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]; simp
  have hγ : ‖(Real.eulerMascheroniConstant : ℂ)‖ = |Real.eulerMascheroniConstant| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  calc ‖1 / ζ + 1 / (ζ - 1) - ((Real.log Real.pi : ℝ) : ℂ) / 2 +
        (-(Real.eulerMascheroniConstant : ℂ) + dgS (ζ / 2)) / 2‖
      ≤ ‖1 / ζ‖ + ‖1 / (ζ - 1)‖ + ‖((Real.log Real.pi : ℝ) : ℂ) / 2‖ +
        (‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖dgS (ζ / 2)‖) / 2 := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
        · rw [norm_div]
          have : ‖(2 : ℂ)‖ = 2 := by simp
          rw [this]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
    _ ≤ _ := by rw [hlog, hγ]; linarith

/-- Difference of the digamma series: `|ψ(ζ') − ψ(σ)| ≤ |ζ'−σ| T₂(Y)`. -/
lemma norm_dgS_sub_le {σ ζ : ℂ} {A Y : ℝ} (hA : 0 ≤ A) (hσr : -A ≤ σ.re) (hζr : -A ≤ ζ.re)
    (hY : 1 ≤ Y) (hσi : Y ≤ σ.im) (hζi : Y ≤ ζ.im) :
    ‖dgS ζ - dgS σ‖ ≤ ‖ζ - σ‖ * T2 A Y := by
  have hsσ := (summable_dgT hA hσr hY hσi).of_norm
  have hsζ := (summable_dgT hA hζr hY hζi).of_norm
  have hσ0 : σ.im ≠ 0 := by linarith
  have hζ0 : ζ.im ≠ 0 := by linarith
  have hterm : ∀ n : ℕ, dgT ζ n - dgT σ n = (ζ - σ) / (((n : ℂ) + σ) * ((n : ℂ) + ζ)) := by
    intro n
    have h1 := natCast_add_ne_zero_of_im hσ0 n
    have h2 := natCast_add_ne_zero_of_im hζ0 n
    unfold dgT
    field_simp
    ring
  have hb : ∀ n : ℕ, ‖dgT ζ n - dgT σ n‖ ≤ ‖ζ - σ‖ * (1 / mj A Y n ^ 2) := by
    intro n
    rw [hterm, norm_div, norm_mul]
    have h1 := mj_le_norm hA hσr hY hσi n
    have h2 := mj_le_norm hA hζr hY hζi n
    have hp := mj_pos (Y := Y) hA n
    rw [div_eq_mul_one_div]
    gcongr
    calc mj A Y n ^ 2 = mj A Y n * mj A Y n := sq _
      _ ≤ ‖(n : ℂ) + σ‖ * ‖(n : ℂ) + ζ‖ := mul_le_mul h1 h2 hp.le (by positivity)
  have hsum : Summable (fun n ↦ ‖ζ - σ‖ * (1 / mj A Y n ^ 2)) :=
    (summable_mj_sq hA).mul_left _
  have hsd : Summable (fun n ↦ ‖dgT ζ n - dgT σ n‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  unfold dgS
  rw [← hsζ.tsum_sub hsσ]
  calc ‖∑' n, (dgT ζ n - dgT σ n)‖ ≤ ∑' n, ‖dgT ζ n - dgT σ n‖ := norm_tsum_le_tsum_norm hsd
    _ ≤ ∑' n, ‖ζ - σ‖ * (1 / mj A Y n ^ 2) := Summable.tsum_le_tsum hb hsd hsum
    _ = ‖ζ - σ‖ * T2 A Y := by rw [tsum_mul_left]; rfl

/-- `|Lξ(ζ) − Lξ(s)| ≤ |ζ − s| (1/(8Y²) + T₂(2Y)/4)` if `Im ζ, Im s ≥ 4Y ≥ 4`. -/
lemma norm_Lξ_sub_le {s ζ : ℂ} {A Y : ℝ} (hA : 0 ≤ A) (hsr : -A ≤ (s / 2).re)
    (hζr : -A ≤ (ζ / 2).re) (hY : 1 ≤ Y) (hsi : 4 * Y ≤ s.im) (hζi : 4 * Y ≤ ζ.im) :
    ‖Lξ ζ - Lξ s‖ ≤ ‖ζ - s‖ * (1 / (8 * Y ^ 2) + T2 A (2 * Y) / 4) := by
  have hs : 0 < s.im := by linarith
  have hζ : 0 < ζ.im := by linarith
  have hY0 : 0 < Y := by linarith
  rw [Lξ_eq hs, Lξ_eq hζ, digamma_eq_dgS (half_mem_slitPlane hs),
    digamma_eq_dgS (half_mem_slitPlane hζ)]
  have hs0 := ne_zero_of_im_pos hs
  have hζ0 := ne_zero_of_im_pos hζ
  have hs1 := sub_one_ne_zero_of_im_pos hs
  have hζ1 := sub_one_ne_zero_of_im_pos hζ
  have e : 1 / ζ + 1 / (ζ - 1) - ((Real.log Real.pi : ℝ) : ℂ) / 2 +
      (-(Real.eulerMascheroniConstant : ℂ) + dgS (ζ / 2)) / 2 -
      (1 / s + 1 / (s - 1) - ((Real.log Real.pi : ℝ) : ℂ) / 2 +
      (-(Real.eulerMascheroniConstant : ℂ) + dgS (s / 2)) / 2) =
      (s - ζ) * (1 / (s * ζ)) + (s - ζ) * (1 / ((s - 1) * (ζ - 1))) +
        (dgS (ζ / 2) - dgS (s / 2)) / 2 := by
    field_simp
    ring
  rw [e]
  have hns : 4 * Y ≤ ‖s‖ := hsi.trans (Complex.im_le_norm s)
  have hnζ : 4 * Y ≤ ‖ζ‖ := hζi.trans (Complex.im_le_norm ζ)
  have hns1 : 4 * Y ≤ ‖s - 1‖ := by
    have := Complex.im_le_norm (s - 1); simp at this; linarith
  have hnζ1 : 4 * Y ≤ ‖ζ - 1‖ := by
    have := Complex.im_le_norm (ζ - 1); simp at this; linarith
  have hprod : ∀ p q : ℂ, 4 * Y ≤ ‖p‖ → 4 * Y ≤ ‖q‖ → ‖1 / (p * q)‖ ≤ 1 / (16 * Y ^ 2) := by
    intro p q hp hq
    rw [norm_div, norm_one, norm_mul]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hd := norm_dgS_sub_le (σ := s / 2) (ζ := ζ / 2) hA hsr hζr (Y := 2 * Y) (by linarith)
    (by simp [Complex.div_ofNat_im]; linarith) (by simp [Complex.div_ofNat_im]; linarith)
  have hd' : ‖ζ / 2 - s / 2‖ = ‖ζ - s‖ / 2 := by
    rw [show ζ / 2 - s / 2 = (ζ - s) / 2 by ring, norm_div]; simp
  rw [hd'] at hd
  have hsz : ‖s - ζ‖ = ‖ζ - s‖ := norm_sub_rev _ _
  calc ‖(s - ζ) * (1 / (s * ζ)) + (s - ζ) * (1 / ((s - 1) * (ζ - 1))) +
        (dgS (ζ / 2) - dgS (s / 2)) / 2‖
      ≤ ‖s - ζ‖ * ‖1 / (s * ζ)‖ + ‖s - ζ‖ * ‖1 / ((s - 1) * (ζ - 1))‖ +
        ‖dgS (ζ / 2) - dgS (s / 2)‖ / 2 := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        · rw [norm_div]; simp
    _ ≤ ‖ζ - s‖ * (1 / (16 * Y ^ 2)) + ‖ζ - s‖ * (1 / (16 * Y ^ 2)) +
        ‖ζ - s‖ / 2 * T2 A (2 * Y) / 2 := by
        rw [hsz]
        gcongr
        · exact hprod s ζ hns hnζ
        · exact hprod (s - 1) (ζ - 1) hns1 hnζ1
    _ = ‖ζ - s‖ * (1 / (8 * Y ^ 2) + T2 A (2 * Y) / 4) := by
        field_simp
        ring

/-- `|e^z − 1| ≤ |z| e^{|z|}`. -/
lemma norm_exp_sub_one_le' (z : ℂ) : ‖cexp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have h := norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at h
  refine h.trans ?_
  have h1 := Real.add_one_le_exp (-‖z‖)
  have h2 : Real.exp (-‖z‖) * Real.exp ‖z‖ = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos ‖z‖, norm_nonneg z]

end DBN
