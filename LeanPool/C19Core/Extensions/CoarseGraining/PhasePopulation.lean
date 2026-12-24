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

public import LeanPool.C19Core.Extensions.CoarseGraining.PhaseModulation

/-! LeanPool C19Core coarse-graining module. -/


@[expose] public section
namespace C19Core.CoarseGraining
open LeanDirac Complex Filter
open scoped Topology
noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: unitPhase. -/
def unitPhase (z : ℂ) : ℂ := z/(‖z‖:ℂ)

/-- Exported C19Core declaration: threeComponentPhases. -/
def threeComponentPhases (q : State Site) (i : Site) : ℂ × ℂ × ℂ :=
  (unitPhase (q.psi i 0), unitPhase (q.chi i 1), unitPhase (q.chi i 2))

/-- Exported C19Core declaration: unit_phase_positive_scale. -/
private theorem unit_phase_positive_scale (r : ℝ) (hr : 0 < r) (z : ℂ) :
    unitPhase ((r:ℂ)*z) = unitPhase z := by
  by_cases hz : z = 0
  · simp [hz, unitPhase]
  unfold unitPhase
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ofReal_mul]
  have h₁ : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have h₂ : (‖z‖:ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp

/-- Exported C19Core declaration: clock_amplitude_unit_phase. -/
private theorem clock_amplitude_unit_phase (r h K : ℝ) (hr : 0 < r)
    (n : ℕ) (v : ℂ) :
    unitPhase (clockAmplitude r h K n*v) = unitPhase (harmonicPhaseStep h K ^ n*v) := by
  unfold clockAmplitude
  rw [show harmonicPhaseStep h K ^ n*(Real.sqrt r : ℂ)*v =
    (Real.sqrt r : ℂ)*(harmonicPhaseStep h K ^ n*v) by ring]
  exact unit_phase_positive_scale _ (Real.sqrt_pos.mpr hr) _

/-- The two occupied χ waves have identical measured phases at every native
sample when the total is held fixed. The split is invisible even to the
individual phase readings, so it is also invisible to the clock and ruler. -/
theorem split_chi_phases_equal (u : Site → ℂ) (p b c b' c' L D h : ℝ)
    (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c')
    (hs : b + c = b' + c') (n : ℕ) (i : Site) :
    (threeComponentPhases (twoChiHistory u p b c L D h n) i).2 =
      (threeComponentPhases (twoChiHistory u p b' c' L D h n) i).2 := by
  simp only [threeComponentPhases, twoChiHistory, stateOfLayer, twoChiLayer]
  change (unitPhase (clockAmplitude b h (twoChiProbeRate p (b + c) L D) n * u i),
       unitPhase (clockAmplitude c h (twoChiReferenceRate p (b + c) L) n * star (u i))) =
     (unitPhase (clockAmplitude b' h (twoChiProbeRate p (b' + c') L D) n * u i),
       unitPhase (clockAmplitude c' h (twoChiReferenceRate p (b' + c') L) n * star (u i)))
  rw [← hs, clock_amplitude_unit_phase _ _ _ hb, clock_amplitude_unit_phase _ _ _ hc,
    clock_amplitude_unit_phase _ _ _ hb', clock_amplitude_unit_phase _ _ _ hc']

/-- Exported C19Core declaration: split_launch_phases_equal. -/
theorem split_launch_phases_equal (u : Site → ℂ) (p b c b' c' L D h : ℝ)
    (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c')
    (hs : b + c = b' + c') (i : Site) :
    threeComponentPhases (twoChiHistory u p b c L D h 0) i =
      threeComponentPhases (twoChiHistory u p b' c' L D h 0) i := by
  apply Prod.ext
  · simp [threeComponentPhases, twoChiHistory, stateOfLayer, twoChiLayer, clockAmplitude]
  · exact split_chi_phases_equal u p b c b' c' L D h hb hc hb' hc' hs 0 i

/-- Exported C19Core declaration: split_populations. -/
theorem split_populations (u : Site → ℂ) (p b c L D h : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : Site) (hu : normSq (u i) = 1) (n : ℕ)
    (hsb : 0 ≤ centeredPhaseRateSq h (twoChiProbeRate p (b + c) L D))
    (hsc : 0 ≤ centeredPhaseRateSq h (twoChiReferenceRate p (b + c) L)) :
    normSq ((twoChiHistory u p b c L D h n).chi i 1) = b ∧
    normSq ((twoChiHistory u p b c L D h n).chi i 2) = c := by
  change normSq (clockAmplitude b h _ n*u i) = b ∧
    normSq (clockAmplitude c h _ n*star (u i)) = c
  have hus : normSq (star (u i)) = 1 := (Complex.normSq_conj (u i)).trans hu
  simp only [normSq_mul, hu, hus, mul_one, clock_norm _ _ _ _ hsb,
    clock_norm _ _ _ _ hsc, normSq_ofReal, ← sq, Real.sq_sqrt hb, Real.sq_sqrt hc, true_and]

/-- Exported C19Core declaration: population_shift_at_fixed_time. -/
theorem population_shift_at_fixed_time (h p b c b' c' T : ℝ) (hh : 0 < h) (hp : 0 ≤ p)
    (hs : b + c = b' + c')
    (hk : 0 < p + calibrationWell (b + c)) (ha : 0 < p + (b + c))
    (hχ : h ^ 2 * (p + calibrationWell (b + c)) < 4)
    (hψ : h ^ 2 * (p + (b + c)) < 4) (hT : 0 ≤ T) :
    ∃ steps : ℕ → ℕ,
      Tendsto (fun j => (steps j : ℝ)*measuredSlowTick h
        (refinedReference p (b+c) (periodicRulerRefinement j)) (periodicRulerRefinement j))
        atTop (𝓝 T) ∧
      Tendsto (fun j => (periodicTwoChi (j+3) p b' c' h (steps j)).psi 0 0 *
          star ((periodicTwoChi (j+3) p b c h (steps j)).psi 0 0))
        atTop (𝓝 ((p:ℂ)*Complex.exp (((T*relativeClockRate h
          (p+calibrationWell (b+c)) (p+(b+c)) ((b'-b)/19^2):ℝ):ℂ)*Complex.I))) := by
  obtain ⟨steps, ht⟩ := sample_fixed_measured_time h p (b+c) T hh hk hT
  refine ⟨steps, ht, ?_⟩
  have he := (periodic_twoChi_slow_phases h p (b+c) b b' T steps hh hk ha hχ hψ ht).2
  refine ((tendsto_const_nhds (x := (p:ℂ))).mul he).congr ?_
  intro j
  have hd := (periodic_ruler_rates j).2
  have hu := axisWave_norm (j+3) (0 : PeriodicCubicSite (j+3))
  unfold periodicTwoChi
  rw [twoChi_measured_psi_shift _ _ _ _ _ _ _ _ _ hp hs, hu, ofReal_one, mul_one, hd]

/-- Exported C19Core declaration: split_witness_band. -/
private theorem split_witness_band (N : ℕ) (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : b + c = 256) :
    let d := axisStencilRate (2*axisAngle N)
    let l := axisStencilRate (axisAngle N)
    0 ≤ centeredPhaseRateSq (1/64) (twoChiPsiRate 4 (b+c) b d) ∧
    0 ≤ centeredPhaseRateSq (1/64) (twoChiProbeRate 4 (b+c) l d) ∧
    0 ≤ centeredPhaseRateSq (1/64) (twoChiReferenceRate 4 (b+c) l) := by
  have hband (θ : ℝ) : 0 ≤ axisStencilRate θ ∧ axisStencilRate θ ≤ 48 := by
    unfold axisStencilRate
    constructor
    · linarith [Real.cos_le_one θ]
    · linarith [Real.neg_one_le_cos θ]
  obtain ⟨hl,hl'⟩ := hband (axisAngle N)
  obtain ⟨hd,hd'⟩ := hband (2*axisAngle N)
  have hbb : b ≤ 256 := by linarith
  have hd₀ := mul_nonneg hb hd
  have hd₁ := mul_le_mul hbb hd' hd (by norm_num : (0:ℝ) ≤ 256)
  have hs' (K : ℝ) (h₀ : 0 ≤ K) (h₁ : K ≤ 300) : 0 ≤ centeredPhaseRateSq (1/64) K := by
    unfold centeredPhaseRateSq
    exact mul_nonneg h₀ (by norm_num; linarith)
  dsimp only
  rw [hs]
  refine ⟨hs' _ ?_ ?_, hs' _ ?_ ?_, hs' _ ?_ ?_⟩
  all_goals
    norm_num [twoChiPsiRate, twoChiProbeRate, twoChiReferenceRate, calibrationWell]
    linarith

/-- The concrete counterexample has the same three phases at launch and
the same two χ phases throughout. Only the split of a fixed total χ
population differs. It changes the measured Ψ phase at finite slow time. -/
theorem three_phase_population_counterexample :
    let h : ℝ := 1/64
    let base := fun (j n : ℕ) => periodicTwoChi (j+3) 4 64 192 h n
    let changed := fun (j n : ℕ) => periodicTwoChi (j+3) 4 128 128 h n
    ∃ T > 0, ∃ steps : ℕ → ℕ,
      (∀ j n, let g := c19Bond (periodicC19Geometry (j+3))
        LeanGauge.advance h g (base j n) (base j (n+1)) = base j (n+2) ∧
        LeanGauge.advance h g (changed j n) (changed j (n+1)) = changed j (n+2)) ∧
      (∀ j i, threeComponentPhases (base j 0) i = threeComponentPhases (changed j 0) i) ∧
      (∀ j n i, (threeComponentPhases (base j n) i).2 =
        (threeComponentPhases (changed j n) i).2 ∧
        normSq ((base j n).chi i 1) = 64 ∧ normSq ((base j n).chi i 2) = 192 ∧
        normSq ((changed j n).chi i 1) = 128 ∧ normSq ((changed j n).chi i 2) = 128) ∧
      Tendsto (fun j => (steps j : ℝ)*measuredSlowTick h
        (refinedReference 4 256 (periodicRulerRefinement j)) (periodicRulerRefinement j))
        atTop (𝓝 T) ∧
      Tendsto (fun j => (changed j (steps j)).psi 0 0 * star ((base j (steps j)).psi 0 0))
        atTop (𝓝 (-4:ℂ)) := by
  let w := relativeClockRate (1/64) (4+calibrationWell (64+192)) (4+(64+192)) ((128-64)/19^2)
  have hw : 0 < w := twoChi_psi_response_positive _ _ _ _ _
    (by norm_num [calibrationWell]) (by norm_num) (by norm_num) (by norm_num)
  let T := Real.pi/w
  have ht : 0 < T := div_pos Real.pi_pos hw
  obtain ⟨steps, htime, hphase⟩ := population_shift_at_fixed_time (1/64) 4 64 192 128 128 T
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [calibrationWell]) (by norm_num)
    (by norm_num [calibrationWell]) (by norm_num) ht.le
  have hπ : T*w = Real.pi := div_mul_cancel₀ Real.pi hw.ne'
  change Tendsto _ atTop (𝓝 ((4:ℂ)*Complex.exp (((T*w:ℝ):ℂ)*Complex.I))) at hphase
  rw [hπ, Complex.exp_pi_mul_I, mul_neg_one] at hphase
  refine ⟨T, ht, steps, ?_, ?_, ?_, ?_, hphase⟩
  · intro j n
    obtain ⟨h₁,h₂,h₃⟩ := split_witness_band (j+3) 64 192 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h₄,h₅,h₆⟩ := split_witness_band (j+3) 128 128 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨periodic_twoChi_exact _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃ n,
      periodic_twoChi_exact _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) h₄ h₅ h₆ n⟩
  · intro j i
    apply split_launch_phases_equal <;> norm_num
  · intro j n i
    obtain ⟨_,h₂,h₃⟩ := split_witness_band (j+3) 64 192 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨_,h₅,h₆⟩ := split_witness_band (j+3) 128 128 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨split_chi_phases_equal _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) n i, ?_⟩
    obtain ⟨hb,hc⟩ := split_populations _ _ _ _ _ _ _ (by norm_num) (by norm_num) i
      (axisWave_norm (j+3) i) n h₂ h₃
    obtain ⟨hb',hc'⟩ := split_populations _ _ _ _ _ _ _ (by norm_num) (by norm_num) i
      (axisWave_norm (j+3) i) n h₅ h₆
    exact ⟨hb,hc,hb',hc'⟩
  · norm_num at htime ⊢
    exact htime

end
end C19Core.CoarseGraining
