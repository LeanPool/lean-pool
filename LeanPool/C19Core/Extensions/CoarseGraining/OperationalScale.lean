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

public import LeanPool.C19Core.Extensions.CoarseGraining.OperationalOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! LeanPool C19Core coarse-graining module. -/


@[expose] public section
namespace C19Core.CoarseGraining
open BigOperators LeanDirac Complex
noncomputable section

/-- Exported C19Core declaration: phaseDeficit. -/
def phaseDeficit (old now : ℂ) : ℝ := 1-(now * star old).re / normSq old

/-- Exported C19Core declaration: clockAmplitude_succ. -/
theorem clockAmplitude_succ (x h K : ℝ) (n : ℕ) :
    clockAmplitude x h K (n+1) = harmonicPhaseStep h K * clockAmplitude x h K n := by
  simp only [clockAmplitude, pow_succ]
  ring

/-- An occupied temporal phase gives a measurable centered frequency using two samples. -/
theorem phaseDeficit_of_clock (x h K : ℝ) (hx : 0 < x) (hk : 0 ≤ centeredPhaseRateSq h K)
    (n : ℕ) (u : ℂ) (hu : normSq u = 1) :
    phaseDeficit (clockAmplitude x h K n*u) (clockAmplitude x h K (n+1)*u) = h^2*K/2 := by
  let A := clockAmplitude x h K n*u
  have hA : normSq A = x := by
    simp [A, clock_norm x h K n hk, normSq_ofReal, ← sq, Real.sq_sqrt hx.le, hu]
  rw [clockAmplitude_succ, mul_assoc]
  change phaseDeficit A (harmonicPhaseStep h K*A) = _
  unfold phaseDeficit
  have hprod : A * star A = (x : ℂ) := by simpa [hA] using Complex.mul_conj A
  rw [mul_assoc, hprod, hA]
  simp [Complex.mul_re, harmonicPhaseStep]
  field_simp
  ring

/-- Exported C19Core declaration: rulerReading. -/
def rulerReading (clock ruler : ℝ) : ℝ := (ruler-clock)/clock

/-- The signed spatial response in units of the same uniform clock.
Both phase readings are taken from the same two-field history. -/
theorem calibration_phase_readings {Site : Type} (u : Site → ℂ)
    (p q s D h : ℝ) (n : ℕ) (i : Site) (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s)
    (hh : 0 < h) (hu : normSq (u i) = 1)
    (ht₁ : 0 ≤ centeredPhaseRateSq h (clockRate p q s))
    (ht₂ : 0 ≤ centeredPhaseRateSq h (rulerRate p q s D)) :
    let old := calibrationHistory u p q s D h n
    let now := calibrationHistory u p q s D h (n+1)
    rulerReading (phaseDeficit (old.psi i 1) (now.psi i 1))
      (phaseDeficit (old.psi i 2) (now.psi i 2)) =
        s*D/(19^2*clockRate p q s) := by
  change rulerReading (phaseDeficit (clockAmplitude p h _ n) (clockAmplitude p h _ (n+1)))
    (phaseDeficit (clockAmplitude q h _ n*u i) (clockAmplitude q h _ (n+1)*u i)) = _
  have h₁ := phaseDeficit_of_clock p h (clockRate p q s) hp ht₁ n 1 (by simp)
  simp only [mul_one] at h₁
  rw [h₁, phaseDeficit_of_clock _ _ _ hq ht₂ _ _ hu]
  have hK : 0 < clockRate p q s := by unfold clockRate; positivity
  unfold rulerReading rulerRate
  field_simp [hh.ne', hK.ne']
  ring

/-- Exported C19Core declaration: axisStencilRate_bounds. -/
theorem axisStencilRate_bounds (θ : ℝ) :
    0 ≤ axisStencilRate θ ∧ axisStencilRate θ ≤ 12*θ^2 := by
  unfold axisStencilRate
  constructor
  · linarith [Real.cos_le_one θ]
  · linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

/-- Exported C19Core declaration: axisStencilRate_pos. -/
theorem axisStencilRate_pos (θ : ℝ) (hθ : θ ≠ 0) (hπ : |θ| ≤ Real.pi) :
    0 < axisStencilRate θ := by
  have h := Real.cos_le_one_sub_mul_cos_sq hπ
  have hp : 0 < 2/Real.pi^2*θ^2 := by positivity
  unfold axisStencilRate
  linarith

/-- A fixed positive phase calibration imposes a bound on the number of
cubes per ruler wavelength, independently of occupation or the time step. -/
theorem spectral_ruler_resolution_bound (p q s δ : ℝ) (N : ℕ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (hN : 0 < N)
    (hfixed : δ ≤ s * axisStencilRate (axisAngle N) /
      (19 ^ 2 * clockRate p q s)) :
    δ * (N : ℝ) ^ 2 ≤ 48 * Real.pi ^ 2 / 19 ^ 2 := by
  have ht : 0 < (N:ℝ) := by exact_mod_cast hN
  have hK : 0 < clockRate p q s := by unfold clockRate; positivity
  have hfit : s*axisStencilRate (axisAngle N)/(19^2*clockRate p q s) ≤
      axisStencilRate (axisAngle N)/19^2 := by
    rw [div_le_iff₀ (by positivity : 0 < (19:ℝ)^2*clockRate p q s)]
    have hn := (axisStencilRate_bounds (axisAngle N)).1
    have hle : s ≤ clockRate p q s := by unfold clockRate; linarith
    calc
      _ ≤ clockRate p q s * axisStencilRate (axisAngle N) :=
        mul_le_mul_of_nonneg_right hle hn
      _ = _ := by ring
  have hbound := hfixed.trans (hfit.trans
    (div_le_div_of_nonneg_right (axisStencilRate_bounds (axisAngle N)).2
      (by norm_num : 0 ≤ (19 : ℝ) ^ 2)))
  apply (le_div_iff₀ (by norm_num : 0 < (19 : ℝ) ^ 2)).mpr
  have hn := (le_div_iff₀ (by norm_num : 0 < (19 : ℝ) ^ 2)).mp hbound
  unfold axisAngle at hn
  rw [div_pow] at hn
  have hz := mul_le_mul_of_nonneg_right hn (show 0 ≤ (N:ℝ)^2 by positivity)
  calc
    _ ≤ 12*((2*Real.pi)^2/(N:ℝ)^2)*(N:ℝ)^2 := by
      convert hz using 1
      ring
    _ = _ := by field_simp; ring

/-- With any positive clock rate, a finite uniform Ψ frequency in clock units
forces the active spatial correction to vanish at increasing ruler wavelength. -/
theorem clock_rescaling_tradeoff (p q s K θ : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (hK : 0 < K) :
    (s*axisStencilRate θ/19^2)/K ≤ (12*θ^2/19^2)*(clockRate p q s/K) := by
  have hD := (axisStencilRate_bounds θ).2
  have h₁ := mul_le_mul_of_nonneg_left hD hs
  have h₂ := mul_le_mul_of_nonneg_right
    (show s ≤ clockRate p q s by unfold clockRate; linarith) (show 0 ≤ 12*θ^2 by positivity)
  calc
    _ ≤ ((clockRate p q s*(12*θ^2))/19^2)/K :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h₁.trans h₂) (by norm_num)) hK.le
    _ = _ := by ring

/-- Exported C19Core declaration: matchedRulerOccupation. -/
def matchedRulerOccupation (s D : ℝ) : ℝ := -calibrationWell s / (2*(1+D/19^2))

/-- Exported C19Core declaration: matchedClockOccupation. -/
def matchedClockOccupation (s slow : ℝ) : ℝ := -calibrationWell s/2 + slow

/-- The slow χ clock can be prepared with the same exact force. Load shares
come from the χ balance; the slow rate is declared in the initial data. -/
theorem slow_clock_balance (s D slow : ℝ) (hD : 0 ≤ D) :
    calibrationChiRate (matchedClockOccupation s slow) (matchedRulerOccupation s D) s D = slow := by
  have h : 0 < (1+D/19^2 : ℝ) := by positivity
  unfold calibrationChiRate matchedClockOccupation matchedRulerOccupation
  field_simp [h.ne']
  ring

/-- Exported C19Core declaration: matched_occupations_pos. -/
theorem matched_occupations_pos (s D slow : ℝ) (hs : s < 19 ^ 2)
    (hD : 0 ≤ D) (hslow : 0 ≤ slow) :
    0 < matchedClockOccupation s slow ∧ 0 < matchedRulerOccupation s D := by
  have hw : calibrationWell s < 0 := by
    unfold calibrationWell
    have hneg : (s-19^2)^5 < 0 := Odd.pow_neg (by decide) (sub_neg.mpr hs)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hneg) (by positivity)
  unfold matchedClockOccupation matchedRulerOccupation
  have h : 0 < -calibrationWell s := neg_pos.mpr hw
  exact ⟨add_pos_of_pos_of_nonneg (by positivity) hslow, by positivity⟩

/-- Halving the phase pitch preserves a finite carrier-relative area rate
in slow χ units. This estimate applies to the correction itself. -/
theorem slow_clock_area_error (s θ : ℝ) (hs : 0 ≤ s) (hθ : θ ≠ 0) (h₁ : |θ| ≤ 1) :
    |(s*axisStencilRate θ/19^2)/θ^2 - 12*s/19^2| ≤ 5*s/(4*19^2)*θ^2 := by
  have hsq := sq_pos_of_ne_zero hθ
  have he := Real.cos_bound h₁
  rw [← abs_pow, abs_of_nonneg (show 0 ≤ θ^4 by positivity), mul_comm (θ^4)] at he
  have hscale : 0 ≤ 24*s/19^2/θ^2 := by positivity
  rw [show (s*axisStencilRate θ/19^2)/θ^2 - 12*s/19^2 =
    -(24*s/19^2/θ^2*(Real.cos θ-(1-θ^2/2))) by
      unfold axisStencilRate
      field_simp [hθ]
      ring, abs_neg, abs_mul, abs_of_nonneg hscale]
  calc
    _ ≤ 24*s/19^2/θ^2*(5/96 * θ^4) := mul_le_mul_of_nonneg_left he hscale
    _ = _ := by
      field_simp [hθ]
      ring

/-- The same slow clock gives a diverging uniform Ψ rate at fixed nonzero χ occupation. -/
theorem slow_clock_rest_lower_bound (s θ B : ℝ) (hs₁ : s < 19 ^ 2)
    (hθ : θ ≠ 0) (hB : B * θ ^ 2 < s) :
    B < clockRate (matchedClockOccupation s (θ^2))
      (matchedRulerOccupation s (axisStencilRate θ)) s / θ^2 := by
  have hp := matched_occupations_pos s (axisStencilRate θ) (θ^2) hs₁
    (axisStencilRate_bounds θ).1 (sq_nonneg θ)
  apply (lt_div_iff₀ (sq_pos_of_ne_zero hθ)).mpr
  unfold clockRate
  linarith [hp.1, hp.2]

/-- This is a genuine exact periodic family. Its two Ψ occupations are
positive, and the normalized phase of each nonzero component can be read. -/
theorem periodic_matched_calibration (N : ℕ) [NeZero N] (s slow h : ℝ)
    (hs : 0 < s) (hs₁ : s < 19 ^ 2) (hslow : 0 ≤ slow)
    (ht₁ : 0 ≤ centeredPhaseRateSq h
      (clockRate (matchedClockOccupation s slow)
        (matchedRulerOccupation s (axisStencilRate (axisAngle N))) s))
    (ht₂ : 0 ≤ centeredPhaseRateSq h
      (rulerRate (matchedClockOccupation s slow)
        (matchedRulerOccupation s (axisStencilRate (axisAngle N))) s
        (axisStencilRate (axisAngle N))))
    (ht₃ : 0 ≤ centeredPhaseRateSq h slow) :
    let q := calibrationHistory (axisWave N) (matchedClockOccupation s slow)
      (matchedRulerOccupation s (axisStencilRate (axisAngle N))) s (axisStencilRate (axisAngle N)) h
    ∀ n, LeanGauge.advance h (c19Bond (periodicC19Geometry N)) (q n) (q (n+1)) = q (n+2) := by
  dsimp only
  let D := axisStencilRate (axisAngle N)
  have hD : 0 ≤ D := (axisStencilRate_bounds _).1
  have hp := matched_occupations_pos s D slow hs₁ hD hslow
  intro n
  refine calibration_exact (periodicC19Geometry N) (axisWave N) _ _ _ _ _ hp.1.le hp.2.le hs.le
    (axisWave_norm N) (fun i => ?_) ht₁ ht₂ ?_ n
  · simpa [Complex.real_smul] using axisWave_stencil N i
  · change 0 ≤ centeredPhaseRateSq h
      (calibrationChiRate (matchedClockOccupation s slow) (matchedRulerOccupation s D) s D)
    rw [slow_clock_balance s D slow hD]
    exact ht₃

/-- Exported C19Core declaration: area_rate_shifts. -/
theorem area_rate_shifts (p q s D : ℝ) (hq : 0 < q) (hs : 0 < s) (hD : 0 < D) :
    clockRate p q s < rulerRate p q s D ∧
      p+q+calibrationWell s < calibrationChiRate p q s D := by
  exact ⟨lt_add_of_pos_right _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩

/-- Direct handoff from sampled fields to the bound on cubes per ruler cycle. -/
theorem observed_ruler_resolution_bound (N : ℕ) [NeZero N] (p q s h δ : ℝ) (n : ℕ)
    (i : PeriodicCubicSite N) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hh : 0 < h)
    (ht₁ : 0 ≤ centeredPhaseRateSq h (clockRate p q s))
    (ht₂ : 0 ≤ centeredPhaseRateSq h (rulerRate p q s (axisStencilRate (axisAngle N))))
    (hfixed :
      let q := calibrationHistory (axisWave N) p q s (axisStencilRate (axisAngle N)) h
      δ ≤ rulerReading (phaseDeficit ((q n).psi i 1) ((q (n + 1)).psi i 1))
        (phaseDeficit ((q n).psi i 2) ((q (n + 1)).psi i 2))) :
    δ * (N : ℝ) ^ 2 ≤ 48 * Real.pi ^ 2 / 19 ^ 2 := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hr := calibration_phase_readings (axisWave N) p q s (axisStencilRate (axisAngle N)) h n i
    hp hq hs.le hh (axisWave_norm N i) ht₁ ht₂
  exact spectral_ruler_resolution_bound p q s δ N hp.le hq.le hs hpos
    (by simpa only [hr] using hfixed)

/-- Exported C19Core declaration: spatial_ruler_reading. -/
theorem spatial_ruler_reading (N : ℕ) [NeZero N] (p q s h : ℝ) (n : ℕ)
    (i : PeriodicCubicSite N) (hq : 0 < q)
    (ht₂ : 0 ≤ centeredPhaseRateSq h (rulerRate p q s (axisStencilRate (axisAngle N)))) :
    let w := calibrationHistory (axisWave N) p q s (axisStencilRate (axisAngle N)) h n
    phaseDeficit (w.psi i 2) (w.psi (periodicC19Neighbor N i 0) 2) =
      1-Real.cos (axisAngle N) := by
  let b := clockAmplitude q h (rulerRate p q s (axisStencilRate (axisAngle N))) n
  let a := b*axisWave N i
  have hphase : axisWave N (periodicC19Neighbor N i 0) =
      axisWave N i * Complex.exp (Complex.I*(axisAngle N : ℂ)) := by
    simpa [c19Coord] using axisWave_neighbor N i 0
  have hA : normSq a = q := by
    simp [a, b, normSq_mul, axisWave_norm, clock_norm _ _ _ _ ht₂,
      normSq_ofReal, ← sq, Real.sq_sqrt hq.le]
  have hprod : a * star a = (q : ℂ) := by simpa [hA] using Complex.mul_conj a
  change phaseDeficit a (b*axisWave N (periodicC19Neighbor N i 0)) = _
  rw [hphase, ← mul_assoc]
  unfold phaseDeficit
  rw [mul_right_comm]
  change 1-(a * star a * Complex.exp (Complex.I*(axisAngle N : ℂ))).re / normSq a = _
  rw [hprod, hA]
  simp [Complex.mul_re, Complex.exp_re, hq.ne']

/-- The slow-clock test reads its two rates directly from samples of the
same orbit, including the response in χ. -/
theorem observed_slow_clock_rates {Site : Type} (u : Site → ℂ)
    (p q s D h θ : ℝ) (n : ℕ) (i : Site) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hh : 0 < h) (hθ : θ ≠ 0) (hu : normSq (u i) = 1)
    (ht₁ : 0 ≤ centeredPhaseRateSq h (clockRate p q s))
    (ht₂ : 0 ≤ centeredPhaseRateSq h (rulerRate p q s D))
    (ht₃ : 0 ≤ centeredPhaseRateSq h (calibrationChiRate p q s D))
    (hb : calibrationChiRate p q s D = θ ^ 2) :
    let old := calibrationHistory u p q s D h n
    let now := calibrationHistory u p q s D h (n + 1)
    let P := phaseDeficit (old.psi i 1) (now.psi i 1)
    let R := phaseDeficit (old.psi i 2) (now.psi i 2)
    let C := phaseDeficit (old.chi i 0) (now.chi i 0)
    P/C = clockRate p q s/θ^2 ∧ (R-P)/C = (s*D/19^2)/θ^2 := by
  have hP := phaseDeficit_of_clock p h (clockRate p q s) hp ht₁ n 1 (by simp)
  have hR := phaseDeficit_of_clock q h (rulerRate p q s D) hq ht₂ n (u i) hu
  have hC := phaseDeficit_of_clock s h (calibrationChiRate p q s D) hs ht₃ n 1 (by simp)
  simp only [mul_one] at hP hC
  change phaseDeficit (clockAmplitude p h _ n) (clockAmplitude p h _ (n+1)) /
      phaseDeficit (clockAmplitude s h _ n) (clockAmplitude s h _ (n+1)) = _ ∧
    (phaseDeficit (clockAmplitude q h _ n*u i) (clockAmplitude q h _ (n+1)*u i) -
      phaseDeficit (clockAmplitude p h _ n) (clockAmplitude p h _ (n+1))) /
      phaseDeficit (clockAmplitude s h _ n) (clockAmplitude s h _ (n+1)) = _
  rw [hP, hR, hC, hb]
  simp only [rulerRate]
  constructor
  · field_simp [hh.ne', hθ]
  · field_simp [hh.ne', hθ]
    ring

/-- Exported C19Core declaration: positive_calibration_step. -/
theorem positive_calibration_step (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ h > 0, 0 ≤ centeredPhaseRateSq h a ∧ 0 ≤ centeredPhaseRateSq h b ∧
      0 ≤ centeredPhaseRateSq h c := by
  let S := 1+a+b+c
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hp : 0 < S := by linarith
  refine ⟨1/S, by positivity, ?_⟩
  have hs (K : ℝ) (hk : 0 ≤ K) (hkS : K ≤ S) : 0 ≤ centeredPhaseRateSq (1/S) K := by
    have hk2 : K ≤ S^2 := hkS.trans (by nlinarith [mul_nonneg hp.le (show 0 ≤ S-1 by linarith)])
    have hh : (1/S)^2*K ≤ 1 := by
      rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
      exact (div_le_one (sq_pos_of_pos hp)).mpr hk2
    unfold centeredPhaseRateSq
    exact mul_nonneg hk (by linarith)
  exact ⟨hs a ha (by dsimp [S]; linarith), hs b hb (by dsimp [S]; linarith),
    hs c hc (by dsimp [S]; linarith)⟩

/-- A positive timestep and an exact orbit exist for every nondegenerate
periodic side. Both transported area contributions are nonzero. -/
theorem matched_periodic_orbit_exists (N : ℕ) [NeZero N] (hN : 2 ≤ N) (s slow : ℝ)
    (hs : 0 < s) (hs₁ : s < 19 ^ 2) (hslow : 0 ≤ slow) :
    let D := axisStencilRate (axisAngle N)
    let p := matchedClockOccupation s slow
    let q := matchedRulerOccupation s D
    ∃ h > 0,
      (∀ n,
        LeanGauge.advance h (c19Bond (periodicC19Geometry N))
          (calibrationHistory (axisWave N) p q s D h n)
          (calibrationHistory (axisWave N) p q s D h (n+1)) =
        calibrationHistory (axisWave N) p q s D h (n+2)) ∧
      clockRate p q s < rulerRate p q s D ∧
      p+q+calibrationWell s < calibrationChiRate p q s D := by
  let D := axisStencilRate (axisAngle N)
  let p := matchedClockOccupation s slow
  let q := matchedRulerOccupation s D
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hangle : 0 < axisAngle N := by unfold axisAngle; positivity
  have hπ : |axisAngle N| ≤ Real.pi := by
    rw [abs_of_pos hangle, axisAngle, div_le_iff₀ hpos]
    nlinarith only [mul_nonneg (show 0 ≤ (N:ℝ)-2 by linarith) Real.pi_pos.le]
  have hD : 0 < D := axisStencilRate_pos _ hangle.ne' hπ
  have hocc : 0 < p ∧ 0 < q := matched_occupations_pos s D slow hs₁ hD.le hslow
  have ha : 0 ≤ clockRate p q s := add_nonneg (add_nonneg hocc.1.le hocc.2.le) hs.le
  have hb : 0 ≤ rulerRate p q s D := add_nonneg ha (by positivity)
  obtain ⟨h, hh, ht₁, ht₂, ht₃⟩ := positive_calibration_step _ _ _ ha hb hslow
  exact ⟨h, hh, periodic_matched_calibration N s slow h hs hs₁ hslow ht₁ ht₂ ht₃,
    area_rate_shifts p q s D hocc.2 hs hD⟩

end
end C19Core.CoarseGraining
