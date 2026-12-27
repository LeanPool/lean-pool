/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcBeamEvolution.Attainment

/-!
# Injection evolution: margin crossing and SNR threshold

Candidate only. Claims only what Lean proves.

The injection side of the evolution is carried by two
observables. The margin at declared threshold
coefficient `c` evolves affinely, so recovery at that
cut is attained exactly when one explicit linear
inequality in the step count holds, and the margin
moves in one direction for the whole history. The
signal-to-noise squared of the evolved state has an
exact closed form, and passing the declared recovery
threshold `5`, carried squared as `25`, is exactly a
squared-flux inequality against noise and evolved
total area, with no slack in either direction. The
declared archival grid completeness values are the
initial conditions this evolution has to overcome:
`5 / 6` at radius 2 kpc falling to `1 / 60` at radius
4 kpc and `0` at radius 6 kpc at the stellar-mass
limit, face-on. No survey completeness is proved; the
grid numbers are declared inputs.
-/

namespace LeanPool.AgcBeamEvolution

public section

/-- Evolved signal-to-noise squared in closed form:
evolved flux squared over noise squared times evolved
total area. -/
theorem snrSq_evolve (sigma : Rat) (p : BeamParams)
    (s : BeamState) (t : Nat) :
    snrSq sigma (evolve p s t) =
      (s.flux + (t : Rat) * p.fluxStep) ^ 2
        / (sigma ^ 2
          * (totalArea s
            + (t : Rat) * (p.srcStep + p.beamStep))) := by
  unfold snrSq
  rw [evolve_flux, evolve_totalArea]

theorem snrSq_step (sigma : Rat) (p : BeamParams)
    (s : BeamState) :
    snrSq sigma (stepState p s) =
      (s.flux + p.fluxStep) ^ 2
        / (sigma ^ 2
          * (totalArea s + (p.srcStep + p.beamStep))) := by
  unfold snrSq
  rw [stepState_flux, totalArea_step]

/-- Squared-threshold characterisation at a state:
signal-to-noise squared at least `25` exactly when
flux squared is at least `25` times noise squared
times total area, at nonzero noise and positive area.
The threshold `25` is the declared recovery threshold
`5` squared; no square root is evaluated. -/
theorem snrSq_ge_25_iff {sigma : Rat} {s : BeamState}
    (hsigma : sigma ≠ 0) (harea : 0 < totalArea s) :
    25 ≤ snrSq sigma s ↔
      25 * (sigma ^ 2 * totalArea s) ≤ s.flux ^ 2 := by
  unfold snrSq
  have hden : 0 < sigma ^ 2 * totalArea s := by
    apply Rat.mul_pos _ harea
    rw [pow_two_eq]
    exact sq_pos_of_ne hsigma
  constructor
  · intro h
    have h' : (25 : Rat) / 1
        ≤ s.flux ^ 2 / (sigma ^ 2 * totalArea s) := by
      grind
    have hc := cross_le_of_div_le (by grind) hden h'
    grind
  · intro h
    have h' : (25 : Rat) / 1
        ≤ s.flux ^ 2 / (sigma ^ 2 * totalArea s) := by
      apply div_le_div_of_cross (by grind) hden
      grind
    grind

theorem snrSq_gt_25_iff {sigma : Rat} {s : BeamState}
    (hsigma : sigma ≠ 0) (harea : 0 < totalArea s) :
    25 < snrSq sigma s ↔
      25 * (sigma ^ 2 * totalArea s) < s.flux ^ 2 := by
  unfold snrSq
  have hden : 0 < sigma ^ 2 * totalArea s := by
    apply Rat.mul_pos _ harea
    rw [pow_two_eq]
    exact sq_pos_of_ne hsigma
  constructor
  · intro h
    have h' : (25 : Rat) / 1
        < s.flux ^ 2 / (sigma ^ 2 * totalArea s) := by
      grind
    have hc := cross_lt_of_div_lt (by grind) hden h'
    grind
  · intro h
    have h' : (25 : Rat) / 1
        < s.flux ^ 2 / (sigma ^ 2 * totalArea s) := by
      apply div_lt_div_of_cross_lt (by grind) hden
      grind
    grind

theorem snrSq_lt_25_iff {sigma : Rat} {s : BeamState}
    (hsigma : sigma ≠ 0) (harea : 0 < totalArea s) :
    snrSq sigma s < 25 ↔
      s.flux ^ 2 < 25 * (sigma ^ 2 * totalArea s) := by
  have h := snrSq_ge_25_iff hsigma harea
  constructor <;> intro hh <;> grind

/-- Main declaration: the evolved recovery threshold
is sharp. After `t` steps, signal-to-noise squared at
least `25` if and only if evolved flux squared is at
least `25` times noise squared times evolved total
area, both in closed form; likewise for the strict
threshold. A non-recovery at step `t` therefore
excludes exactly the evolved states above that curve,
and nothing else. -/
theorem snr_threshold_evolve_iff {sigma : Rat}
    {p : BeamParams} {s : BeamState} {t : Nat}
    (hsigma : sigma ≠ 0)
    (harea : 0 < totalArea (evolve p s t)) :
    (25 ≤ snrSq sigma (evolve p s t) ↔
      25 * (sigma ^ 2
          * (totalArea s
            + (t : Rat) * (p.srcStep + p.beamStep)))
        ≤ (s.flux + (t : Rat) * p.fluxStep) ^ 2)
    ∧ (25 < snrSq sigma (evolve p s t) ↔
      25 * (sigma ^ 2
          * (totalArea s
            + (t : Rat) * (p.srcStep + p.beamStep)))
        < (s.flux + (t : Rat) * p.fluxStep) ^ 2) := by
  constructor
  · rw [snrSq_ge_25_iff hsigma harea, evolve_flux,
      evolve_totalArea]
  · rw [snrSq_gt_25_iff hsigma harea, evolve_flux,
      evolve_totalArea]

/-! ## Margin crossing through the evolution -/

/-- Recovery at declared coefficient `c` is attained
at step `t` exactly when the initial margin plus `t`
times the per-step margin drift is nonnegative: one
linear inequality in the step count. -/
theorem margin_recovery_iff {c : Rat} {p : BeamParams}
    {s : BeamState} {t : Nat} :
    0 ≤ margin c (evolve p s t) ↔
      0 ≤ margin c s
        + (t : Rat)
          * (p.fluxStep - c * (p.srcStep + p.beamStep)) := by
  rw [evolve_margin]

theorem margin_recovery_strict_iff {c : Rat}
    {p : BeamParams} {s : BeamState} {t : Nat} :
    0 < margin c (evolve p s t) ↔
      0 < margin c s
        + (t : Rat)
          * (p.fluxStep - c * (p.srcStep + p.beamStep)) := by
  rw [evolve_margin]

/-- If the per-step margin drift is nonnegative and
recovery is attained at some step, it is attained at
every later step: once recovered under a non-shrinking
margin, always recovered. -/
theorem recovery_persists {c : Rat} {p : BeamParams}
    {s : BeamState}
    (hdrift :
      0 ≤ p.fluxStep - c * (p.srcStep + p.beamStep))
    {t t' : Nat} (htt : t ≤ t')
    (h : 0 ≤ margin c (evolve p s t)) :
    0 ≤ margin c (evolve p s t') := by
  have hmono := evolve_margin_mono s hdrift htt
  grind

/-- If the per-step margin drift is nonpositive and
recovery fails at some step, it fails at every later
step: a shrinking margin never recovers on its own. -/
theorem nonrecovery_persists {c : Rat} {p : BeamParams}
    {s : BeamState}
    (hdrift :
      p.fluxStep - c * (p.srcStep + p.beamStep) ≤ 0)
    {t t' : Nat} (htt : t ≤ t')
    (h : margin c (evolve p s t) < 0) :
    margin c (evolve p s t') < 0 := by
  rw [evolve_margin] at h ⊢
  have ht : (t : Rat) ≤ (t' : Rat) := by exact_mod_cast htt
  have h1 := Rat.mul_le_mul_of_nonneg_right ht
    (show (0 : Rat)
      ≤ -(p.fluxStep - c * (p.srcStep + p.beamStep))
      by grind)
  grind

/-- Main declaration: injection margin evolution.
The margin evolves by the exact affine formula, moves
monotonically in the direction of its per-step drift,
attains recovery exactly on the explicit linear
inequality in step count, and recovery or
non-recovery persists in the direction the drift
allows. The drift
`fluxStep - c * (srcStep + beamStep)` is the whole
story: injection must outrun area growth at the
declared coefficient, or recovery is never attained
from a negative start. -/
theorem injection_margin_evolution {c : Rat}
    {p : BeamParams} {s : BeamState} :
    (∀ t : Nat, margin c (evolve p s t)
      = margin c s
        + (t : Rat)
          * (p.fluxStep - c * (p.srcStep + p.beamStep)))
    ∧ (0 ≤ p.fluxStep - c * (p.srcStep + p.beamStep) →
        ∀ {t t' : Nat}, t ≤ t' →
          margin c (evolve p s t)
            ≤ margin c (evolve p s t'))
    ∧ (∀ t : Nat, 0 ≤ margin c (evolve p s t) ↔
        0 ≤ margin c s
          + (t : Rat)
            * (p.fluxStep
              - c * (p.srcStep + p.beamStep)))
    ∧ (p.fluxStep - c * (p.srcStep + p.beamStep) ≤ 0 →
        margin c s < 0 →
        ∀ t : Nat, margin c (evolve p s t) < 0) := by
  refine ⟨fun t => evolve_margin c p s t, ?_,
    fun t => margin_recovery_iff, ?_⟩
  · intro hdrift t t' htt
    exact evolve_margin_mono s hdrift htt
  · intro hdrift h0 t
    have h := nonrecovery_persists hdrift
      (Nat.zero_le t) (s := s) (p := p) (c := c)
    apply h
    change margin c (evolve p s 0) < 0
    exact h0

/-! ## Completeness as an evolving fraction -/

/-- Completeness after `t` steps of declared recovered
increment `d` per step at fixed trials: the affine
formula for the recovered count over trials. Declared
scenario arithmetic only; no sampling model. -/
theorem completeness_evolve_formula (r d n : Rat)
    (t : Nat) :
    completeness (r + (t : Rat) * d) n
      = completeness r n + (t : Rat) * (d / n) := by
  unfold completeness
  grind

theorem completeness_mono_of_nonneg {r d n : Rat}
    (hd : 0 ≤ d) (hn : 0 < n) {t t' : Nat}
    (htt : t ≤ t') :
    completeness (r + (t : Rat) * d) n
      ≤ completeness (r + (t' : Rat) * d) n := by
  unfold completeness
  apply div_le_div_of_cross hn hn
  have ht : (t : Rat) ≤ (t' : Rat) := by exact_mod_cast htt
  have h1 := Rat.mul_le_mul_of_nonneg_right ht hd
  have h2 := Rat.mul_le_mul_of_nonneg_right
    (show r + (t : Rat) * d ≤ r + (t' : Rat) * d by grind)
    (by grind : (0 : Rat) ≤ n)
  grind

/-- The declared grid drop the margin evolution must
overcome, restated as completeness bounds: at the
stellar-mass limit the radius-6 face-on cell recovers
nothing, the radius-4 cell at most `1 / 60`, while the
radius-2 cell recovers `5 / 6`. Declared inputs only. -/
theorem grid_drop_bounds :
    completeness gridRe6M5e7I0 gridTrials = 0
      ∧ completeness gridRe4M5e7I0 gridTrials ≤ 1 / 60
      ∧ completeness gridRe2M5e7I0 gridTrials = 5 / 6
      ∧ completeness gridRe6M1e8I0 gridTrials ≤ 2 / 5 := by
  unfold completeness gridRe6M5e7I0 gridRe4M5e7I0
    gridRe2M5e7I0 gridRe6M1e8I0 gridTrials
  grind

end

end LeanPool.AgcBeamEvolution
