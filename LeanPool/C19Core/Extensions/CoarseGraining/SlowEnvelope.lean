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

public import LeanPool.C19Core.Extensions.CoarseGraining.OperationalScale

/-! LeanPool C19Core coarse-graining module. -/


@[expose] public section
namespace C19Core.CoarseGraining
open LeanDirac Complex
noncomputable section

/-- Exported C19Core declaration: relativePhaseStep. -/
def relativePhaseStep (h A B : ℝ) : ℂ :=
  harmonicPhaseStep h B * star (harmonicPhaseStep h A)

/-- Exported C19Core declaration: relativePsiPhase. -/
def relativePsiPhase {Site : Type} (q : State Site) (i : Site) : ℂ :=
  q.psi i 2 * star (q.psi i 1)

/-- Removing the common carrier uses two components of the same native orbit. -/
theorem calibration_relative_phase {Site : Type} (u : Site → ℂ) (p q s D h : ℝ)
    (n : ℕ) (i : Site) :
    relativePsiPhase (calibrationHistory u p q s D h n) i =
      relativePhaseStep h (clockRate p q s) (rulerRate p q s D)^n *
        relativePsiPhase (calibrationHistory u p q s D h 0) i := by
  simp [relativePsiPhase, relativePhaseStep, calibrationHistory, stateOfLayer, calibrationLayer,
    clockAmplitude, star_mul, mul_pow, star_pow]
  ring

/-- Exported C19Core declaration: harmonicPhaseStep_norm. -/
theorem harmonicPhaseStep_norm (h K : ℝ) (hk : 0 ≤ centeredPhaseRateSq h K) :
    ‖harmonicPhaseStep h K‖ = 1 := by
  have hs := (harmonicPhaseStep_laws h K hk).1
  rw [normSq_eq_norm_sq] at hs
  nlinarith [norm_nonneg (harmonicPhaseStep h K)]

/-- Exported C19Core declaration: relative_step_chord. -/
theorem relative_step_chord (h A B : ℝ) (hA : 0 ≤ centeredPhaseRateSq h A) :
    ‖relativePhaseStep h A B - 1‖ = ‖harmonicPhaseStep h B - harmonicPhaseStep h A‖ := by
  have hc : harmonicPhaseStep h A * star (harmonicPhaseStep h A) = 1 := by
    simpa [(harmonicPhaseStep_laws h A hA).1] using Complex.mul_conj (harmonicPhaseStep h A)
  unfold relativePhaseStep
  rw [← hc, ← sub_mul, norm_mul, norm_star, harmonicPhaseStep_norm h A hA, mul_one]

/-- Exported C19Core declaration: radial_rate_difference. -/
private theorem radial_rate_difference (h A B : ℝ) (ha : 0 ≤ A) (hab : A ≤ B)
    (hB : h ^ 2 * B ≤ 1) :
    0 ≤ centeredPhaseRateSq h A ∧
    centeredPhaseRateSq h A ≤ centeredPhaseRateSq h B ∧
    centeredPhaseRateSq h B - centeredPhaseRateSq h A ≤ B-A := by
  have hz : 0 ≤ (h^2) := sq_nonneg h
  have haB := (mul_le_mul_of_nonneg_left hab hz).trans hB
  have hfact : 0 ≤ 1-h^2*(A+B)/4 := by nlinarith only [haB,hB]
  have hfact₁ : 1-h^2*(A+B)/4 ≤ 1 := by
    have h : 0 ≤ h^2*(A+B) := mul_nonneg hz (add_nonneg ha (ha.trans hab))
    linarith
  have hd : centeredPhaseRateSq h B - centeredPhaseRateSq h A =
      (B-A)*(1-h^2*(A+B)/4) := by unfold centeredPhaseRateSq; ring
  refine ⟨mul_nonneg ha (by linarith), ?_, ?_⟩
  · apply sub_nonneg.mp
    rw [hd]
    exact mul_nonneg (sub_nonneg.mpr hab) hfact
  · rw [hd]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hab) hfact₁

/-- A nonzero carrier gap converts a squared-rate change to a phase change.
The constant does not involve the size of the periodic array. -/
theorem relative_step_bound (h A B μ : ℝ) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (ha : 0 ≤ A) (hab : A ≤ B) (hB : h ^ 2 * B ≤ 1) (hμ : 0 < μ)
    (hgap : μ ≤ Real.sqrt (centeredPhaseRateSq h A)) :
    ‖relativePhaseStep h A B - 1‖ ≤ h*(B-A)*(1/2+1/μ) := by
  obtain ⟨hA, hAB, hD⟩ := radial_rate_difference h A B ha hab hB
  let a := Real.sqrt (centeredPhaseRateSq h A)
  let b := Real.sqrt (centeredPhaseRateSq h B)
  have hab' : a ≤ b := Real.sqrt_le_sqrt hAB
  have hdas : (b-a)*μ ≤ B-A := by
    have hsum : μ ≤ b+a := by linarith [Real.sqrt_nonneg (centeredPhaseRateSq h B)]
    calc
      _ ≤ (b-a)*(b+a) := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hab')
      _ = centeredPhaseRateSq h B - centeredPhaseRateSq h A := by
        have ha2 := Real.sq_sqrt hA
        have hb2 := Real.sq_sqrt (hA.trans hAB)
        change a^2 = _ at ha2
        change b^2 = _ at hb2
        nlinarith only [ha2,hb2]
      _ ≤ _ := hD
  have hdv := (le_div_iff₀ hμ).mpr hdas
  rw [relative_step_chord h A B hA]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  change |(1-h^2*B/2)-(1-h^2*A/2)| + |h*b-h*a| ≤ _
  rw [show 1-h^2*B/2-(1-h^2*A/2) = -(h^2*(B-A)/2) by ring,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ h^2*(B-A)/2),
    ← mul_sub, abs_of_nonneg (mul_nonneg hh (sub_nonneg.mpr hab'))]
  have hh₂ : h*h ≤ h := by nlinarith
  have hreal := mul_le_mul_of_nonneg_right hh₂
    (show 0 ≤ (B-A)/2 by positivity)
  have him := mul_le_mul_of_nonneg_left hdv hh
  rw [show h^2*(B-A)/2 = h*h*((B-A)/2) by ring]
  exact (add_le_add hreal him).trans_eq (by ring)

/-- Exported C19Core declaration: norm_pow_sub_one. -/
private theorem norm_pow_sub_one (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z^n-1‖ ≤ (n:ℝ)*‖z-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show z^n*z-1 = (z^n-1)*z+(z-1) by ring]
    calc
      _ ≤ ‖(z^n-1)*z‖+‖z-1‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, hz, mul_one, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add_left ih _

/-- The chord travelled by the native χ reference per step is exactly h θ. -/
theorem slow_chi_clock_chord (h θ : ℝ) (hh : 0 ≤ h) (hθ : 0 ≤ θ)
    (hk : 0 ≤ centeredPhaseRateSq h (θ ^ 2)) :
    ‖harmonicPhaseStep h (θ ^ 2) - 1‖ = h * θ := by
  have hu := (harmonicPhaseStep_laws h (θ^2) hk).1
  have hc : normSq (harmonicPhaseStep h (θ^2) - 1) = (h*θ)^2 := by
    simp only [normSq_apply, Complex.sub_re, Complex.sub_im, one_re, one_im, sub_zero,
      harmonicPhaseStep] at hu ⊢
    nlinarith only [hu]
  rw [normSq_eq_norm_sq] at hc
  nlinarith only [hc, norm_nonneg (harmonicPhaseStep h (θ^2)-1), mul_nonneg hh hθ]

/-- On a fixed interval measured by the slow χ phase, the accumulated
area-driven relative Ψ phase change goes to zero with the spatial pitch. -/
theorem envelope_on_chi_clock (h θ p q s μ T : ℝ) (n : ℕ)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hθ : 0 < θ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hμ : 0 < μ) (hgap : μ ≤ Real.sqrt (centeredPhaseRateSq h (clockRate p q s)))
    (hband : h ^ 2 * rulerRate p q s (axisStencilRate θ) ≤ 1)
    (ht : (n : ℝ) * h * θ ≤ T) :
    ‖relativePhaseStep h (clockRate p q s) (rulerRate p q s (axisStencilRate θ))^n-1‖ ≤
      T*θ*(12*s/19^2)*(1/2+1/μ) := by
  let A := clockRate p q s
  let B := rulerRate p q s (axisStencilRate θ)
  let z := relativePhaseStep h A B
  have ha : 0 ≤ A := by unfold A clockRate; positivity
  have hD := axisStencilRate_bounds θ
  have hab : A ≤ B :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg hs hD.1) (by norm_num))
  obtain ⟨hk, hAB, _⟩ := radial_rate_difference h A B ha hab hband
  have hz : ‖z‖ = 1 := by
    unfold z relativePhaseStep
    rw [norm_mul, norm_star, harmonicPhaseStep_norm h A hk,
      harmonicPhaseStep_norm h B (hk.trans hAB), mul_one]
  have hd : B-A ≤ 12*s/19^2*θ^2 := by
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD.2 hs)
      (by norm_num : (0:ℝ) ≤ 19^2)
    unfold B rulerRate A
    linarith only [hm, show s*(12*θ^2)/19^2 = (12*s/19^2)*θ^2 by ring]
  have hc : 0 ≤ 1/2+1/μ := by positivity
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (n:ℝ)*‖z-1‖ := norm_pow_sub_one z hz n
    _ ≤ (n:ℝ)*(h*(B-A)*(1/2+1/μ)) :=
      mul_le_mul_of_nonneg_left (relative_step_bound h A B μ hh hh₁ ha hab hband hμ hgap) hn
    _ ≤ (n:ℝ)*(h*(12*s/19^2*θ^2)*(1/2+1/μ)) := by gcongr
    _ = ((n:ℝ)*h*θ)*θ*(12*s/19^2)*(1/2+1/μ) := by ring
    _ ≤ _ := by gcongr

/-- The χ density sets the drag on area dispersion as well as a lower bound
on the Ψ carrier. Softening χ within this family cannot rescue the beat. -/
theorem envelope_uniform_on_chi_clock (h θ p q s T : ℝ) (n : ℕ)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hθ : 0 < θ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < s) (hs₁ : s ≤ 19 ^ 2)
    (hband : h ^ 2 * rulerRate p q s (axisStencilRate θ) ≤ 1)
    (ht : (n : ℝ) * h * θ ≤ T) :
    ‖relativePhaseStep h (clockRate p q s) (rulerRate p q s (axisStencilRate θ))^n-1‖ ≤
      T*θ*(12/19^2)*(19^2/2+38) := by
  let A := clockRate p q s
  let μ := Real.sqrt s/2
  have hμ : 0 < μ := by unfold μ; positivity
  have hsa : s ≤ A := by unfold A clockRate; linarith
  have hA : 0 ≤ A := hs.le.trans hsa
  have hD := (axisStencilRate_bounds θ).1
  have hab : A ≤ rulerRate p q s (axisStencilRate θ) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg hs.le hD) (by norm_num))
  have hbandA := (mul_le_mul_of_nonneg_left hab (sq_nonneg h)).trans hband
  have hgap2 : s/4 ≤ centeredPhaseRateSq h A := by
    unfold centeredPhaseRateSq
    calc
      _ ≤ A/4 := div_le_div_of_nonneg_right hsa (by norm_num)
      _ ≤ _ :=
        (show A*(1/4) ≤ A*(1-h^2*A/4) from
          mul_le_mul_of_nonneg_left (by linarith) hA).trans_eq' (by ring)
  have hgap : μ ≤ Real.sqrt (centeredPhaseRateSq h A) := by
    have he : μ = Real.sqrt (s/4) := by rw [Real.sqrt_div hs.le]; norm_num [μ]
    rw [he]
    exact Real.sqrt_le_sqrt hgap2
  have hT : 0 ≤ T := (by positivity : 0 ≤ (n:ℝ)*h*θ).trans ht
  have hsqrt := Real.sq_sqrt hs.le
  have hroot : Real.sqrt s ≤ 19 := by
    nlinarith [Real.sqrt_nonneg s, hsqrt]
  have halg : (12*s/19^2)*(1/2+1/μ) = (12/19^2)*(s/2+2*Real.sqrt s) := by
    unfold μ
    field_simp [Real.sqrt_ne_zero'.mpr hs]
    nlinarith only [hsqrt]
  refine (envelope_on_chi_clock h θ p q s μ T n hh hh₁ hθ hp hq hs.le hμ hgap hband ht).trans ?_
  rw [mul_assoc (T*θ), halg, ← mul_assoc]
  gcongr
  linarith

/-- Exported C19Core declaration: measured_envelope_on_chi_clock. -/
theorem measured_envelope_on_chi_clock {Site : Type} (u : Site → ℂ)
    (h θ p q s T : ℝ) (n : ℕ) (i : Site)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hθ : 0 < θ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < s) (hs₁ : s ≤ 19 ^ 2)
    (hband : h ^ 2 * rulerRate p q s (axisStencilRate θ) ≤ 1)
    (ht : (n : ℝ) * h * θ ≤ T) :
    let state := calibrationHistory u p q s (axisStencilRate θ) h
    let z₀ := relativePsiPhase (state 0) i
    ‖relativePsiPhase (state n) i-z₀‖ ≤ (T*θ*(12/19^2)*(19^2/2+38))*‖z₀‖ := by
  dsimp only
  rw [calibration_relative_phase, ← sub_one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (envelope_uniform_on_chi_clock h θ p q s T n hh hh₁ hθ hp hq hs hs₁ hband ht) (norm_nonneg _)

/-- The exact sine part of the demodulated step factors through the difference
of squared rates. This is a genuine Ψ phase observable on the longer clock. -/
theorem relative_step_im_formula (h A B : ℝ) (hh : h ≠ 0) (ha : 0 ≤ A)
    (hab : A ≤ B) (hband : h ^ 2 * B ≤ 1)
    (hcarrier : 0 < centeredPhaseRateSq h A) :
    let a := Real.sqrt (centeredPhaseRateSq h A)
    let b := Real.sqrt (centeredPhaseRateSq h B)
    (relativePhaseStep h A B).im/h =
      (B-A)*((1-h^2*A/2)*(1-h^2*(A+B)/4)/(b+a)+h^2*a/2) := by
  obtain ⟨hA,hAB,_⟩ := radial_rate_difference h A B ha hab hband
  let a := Real.sqrt (centeredPhaseRateSq h A)
  let b := Real.sqrt (centeredPhaseRateSq h B)
  have hs : 0 < b+a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hcarrier)
  have hf : (b-a)*(b+a) = (B-A)*(1-h^2*(A+B)/4) := by
    have ha2 := Real.sq_sqrt hA
    have hb2 := Real.sq_sqrt (hA.trans hAB)
    change a^2 = centeredPhaseRateSq h A at ha2
    change b^2 = centeredPhaseRateSq h B at hb2
    unfold centeredPhaseRateSq at ha2 hb2
    nlinarith only [ha2,hb2]
  have hd : b-a = (B-A)*(1-h^2*(A+B)/4)/(b+a) := (eq_div_iff hs.ne').mpr hf
  change (relativePhaseStep h A B).im/h =
    (B-A)*((1-h^2*A/2)*(1-h^2*(A+B)/4)/(b+a)+h^2*a/2)
  have hi : (relativePhaseStep h A B).im =
      h*((b-a)*(1-h^2*A/2)+(B-A)*h^2*a/2) := by
    simp [relativePhaseStep, harmonicPhaseStep, Complex.mul_im, a, b]
    ring
  rw [hi, mul_div_cancel_left₀ _ hh, hd]
  ring

/-- Exported C19Core declaration: chi_on_area_time. -/
theorem chi_on_area_time (h θ : ℝ) (hh : 0 < h) (hθ : 0 < θ)
    (hk : 0 ≤ centeredPhaseRateSq h (θ ^ 2)) :
    ‖harmonicPhaseStep h (θ ^ 2) - 1‖ / (h * θ ^ 2) = 1 / θ := by
  rw [slow_chi_clock_chord h θ hh.le hθ.le hk]
  field_simp

/-- Exported C19Core declaration: chi_phase_step_in_clock_units. -/
theorem chi_phase_step_in_clock_units (h θ : ℝ) (hθ : 0 ≤ θ) :
    harmonicPhaseStep h (θ^2) = harmonicPhaseStep (h*θ) 1 := by
  have he : centeredPhaseRateSq h (θ^2) = θ^2*(1-(h*θ)^2/4) := by
    unfold centeredPhaseRateSq
    ring
  apply Complex.ext
  · simp [harmonicPhaseStep]
    ring
  · dsimp [harmonicPhaseStep]
    rw [he, Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ]
    simp [centeredPhaseRateSq, mul_assoc]

/-- Exported C19Core declaration: chi_step_vs_exponential. -/
private theorem chi_step_vs_exponential (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ‖harmonicPhaseStep r 1 - Complex.exp ((r:ℂ)*Complex.I)‖ ≤ 2*r^2 := by
  let v := 1-r^2/4
  have hr2 : r^2 ≤ r := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v ≤ 1 := by dsimp [v]; nlinarith
  have hsv : Real.sqrt v ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hv1
  have hvroot : v ≤ Real.sqrt v := by
    nlinarith only [Real.sq_sqrt hv0, mul_nonneg (Real.sqrt_nonneg v)
      (sub_nonneg.mpr hsv)]
  let x := (r:ℂ)*Complex.I
  have hxn : ‖x‖ = r := by simp [x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have hexp : ‖Complex.exp x-(1+x)‖ ≤ r^2 := by
    rw [show Complex.exp x-(1+x) = Complex.exp x-1-x by ring]
    simpa only [hxn] using Complex.norm_exp_sub_one_sub_id_le (hxn.trans_le h1)
  have hlin : ‖harmonicPhaseStep r 1 - (1+x)‖ ≤ r^2 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    change |(1-r^2*1/2)-(1+((r:ℂ)*Complex.I).re)| +
      |r*Real.sqrt (centeredPhaseRateSq r 1)-(0+((r:ℂ)*Complex.I).im)| ≤ _
    simp only [mul_one, Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, zero_add, add_zero, centeredPhaseRateSq, one_mul]
    change |1-r^2/2-1| + |r*Real.sqrt v-r| ≤ _
    rw [show 1-r^2/2-1 = -(r^2/2) by ring, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ r^2/2),
      abs_of_nonpos (by nlinarith [mul_nonneg h0 (sub_nonneg.mpr hsv)])]
    have hc := mul_le_mul_of_nonneg_left hvroot h0
    dsimp only [v] at hc
    have hr3 := mul_le_mul_of_nonneg_left hr2 h0
    change r^2/2 + -(r*Real.sqrt (1-r^2/4)-r) ≤ _
    nlinarith only [hc, hr3, sq_nonneg r]
  change ‖harmonicPhaseStep r 1 - Complex.exp x‖ ≤ _
  rw [show harmonicPhaseStep r 1-Complex.exp x =
    (harmonicPhaseStep r 1-(1+x))-(Complex.exp x-(1+x)) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add hlin hexp).trans_eq (by ring))

/-- Exported C19Core declaration: unit_phase_powers_close. -/
private theorem unit_phase_powers_close (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ (n:ℝ)*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show x^n*x-y^n*y = (x^n-y^n)*x + y^n*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, hx, norm_pow, hy, one_pow, mul_one, one_mul, Nat.cast_succ, add_mul]
    exact add_le_add_left ih _

/-- At fixed accumulated χ time the χ clock itself converges to its unit
phase orbit. Together with the Ψ estimate this certifies the distinct limits. -/
theorem chi_phase_converges_on_clock (h θ T : ℝ) (n : ℕ)
    (hh : 0 ≤ h) (hθ : 0 ≤ θ) (hdt : h * θ ≤ 1)
    (ht : (n : ℝ) * (h * θ) ≤ T) :
    ‖harmonicPhaseStep h (θ^2)^n - Complex.exp (((n:ℝ)*(h*θ):ℝ)*Complex.I)‖ ≤ 2*T*(h*θ) := by
  let r := h*θ
  let x := harmonicPhaseStep r 1
  let y := Complex.exp ((r:ℂ)*Complex.I)
  have hr : 0 ≤ r := by positivity
  have hstable : 0 ≤ centeredPhaseRateSq r 1 := by
    unfold centeredPhaseRateSq
    have hs : r^2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hdt)]
    linarith
  have hy : ‖y‖ = 1 := by simp [y, Complex.norm_exp_ofReal_mul_I]
  rw [chi_phase_step_in_clock_units h θ hθ]
  have hphase : Complex.exp (((n:ℝ)*r:ℝ)*Complex.I) = y^n := by
    unfold y
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  change ‖x^n-Complex.exp (((n:ℝ)*r:ℝ)*Complex.I)‖ ≤ _
  rw [hphase]
  calc
    _ ≤ (n:ℝ)*‖x-y‖ := unit_phase_powers_close x y (harmonicPhaseStep_norm r 1 hstable) hy _
    _ ≤ (n:ℝ)*(2*r^2) :=
      mul_le_mul_of_nonneg_left (chi_step_vs_exponential r hr hdt) (Nat.cast_nonneg _)
    _ = 2*((n:ℝ)*r)*r := by ring
    _ ≤ _ := by gcongr

end
end C19Core.CoarseGraining
