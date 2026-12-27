/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BarrierTunneling.Thickness

/-!
# Barrier tunnelling: resonance and flux balance

Candidate model only. Claims only what Lean proves.

The plain evanescent model suppresses transmission
exponentially in thickness, without exception. Real
barriers have an exception: resonance, where a
quasi-bound state in or behind the barrier lets the
wave through. This module declares the simplest model
of that exception and characterizes it exactly. With
evanescent power factor `x = (q ^ n) ^ 2` and detuning
`d ≥ 0`, resonant transmission is `x / (x + d)` and
resonant reflection is `d / (x + d)`. At exact
resonance `d = 0` transmission is `1` at every
thickness: no thickness suppresses it. For any
`d > 0` suppression resumes and some thickness beats
any target. The crossover is exact: transmission at
least `1 / 2` iff `d ≤ x`, so resonance defeats the
barrier exactly when the detuning is at most the
already-suppressed evanescent factor, which itself
shrinks exponentially in thickness. Resonance must be
tuned exponentially precisely to defeat a thick
barrier; that is the quantitative content here.

Energy flux balance is proved in the same declared
model, and in amplitude form: reflected plus
transmitted flux equals incident flux, with an
absorption term when present. The detuning model is
declared, not derived from a wave equation; `d` is an
input, and what sets `d` in a physical barrier is
outside this project, as fenced in `Basic`.
-/

namespace LeanPool.BarrierTunneling

public section

/-! ## Resonant transmission, first facts -/

theorem resonant_denominator_pos {q : Rat}
    (hq : 0 < q) {d : Rat} (hd : 0 ≤ d) (n : Nat) :
    0 < (q ^ n) ^ 2 + d := by
  have hpos : 0 < (q ^ n) ^ 2 :=
    sq_pos_of_ne (pow_ne_zero_of_ne (by grind) n)
  grind

theorem resonantTransmission_nonneg {q d : Rat}
    (hq : 0 < q) (hd : 0 ≤ d) (n : Nat) :
    0 ≤ resonantTransmission q n d := by
  unfold resonantTransmission
  rw [le_div_iff_of_pos
    (resonant_denominator_pos hq hd n)]
  have hpos : 0 < (q ^ n) ^ 2 :=
    sq_pos_of_ne (pow_ne_zero_of_ne (by grind) n)
  grind

theorem resonantTransmission_le_one {q d : Rat}
    (hq : 0 < q) (hd : 0 ≤ d) (n : Nat) :
    resonantTransmission q n d ≤ 1 := by
  unfold resonantTransmission
  rw [div_le_iff_of_pos
    (resonant_denominator_pos hq hd n)]
  grind

theorem resonantTransmission_pos {q d : Rat}
    (hq : 0 < q) (hd : 0 ≤ d) (n : Nat) :
    0 < resonantTransmission q n d := by
  unfold resonantTransmission
  rw [Rat.lt_div_iff (resonant_denominator_pos hq hd n)]
  have hpos : 0 < (q ^ n) ^ 2 :=
    sq_pos_of_ne (pow_ne_zero_of_ne (by grind) n)
  grind

theorem resonantTransmission_eq_one_iff {q d : Rat}
    (hq : 0 < q) (hd : 0 ≤ d) (n : Nat) :
    resonantTransmission q n d = 1 ↔ d = 0 := by
  unfold resonantTransmission
  have hden := resonant_denominator_pos hq hd n
  constructor
  · intro h
    have h1 : (q ^ n) ^ 2
        = 1 * ((q ^ n) ^ 2 + d) := by
      have h2 : (q ^ n) ^ 2 / ((q ^ n) ^ 2 + d)
          * ((q ^ n) ^ 2 + d) = (q ^ n) ^ 2 := by grind
      grind
    grind
  · intro h
    rw [h]
    grind

theorem resonantTransmission_lt_one {q d : Rat}
    (hq : 0 < q) (hd : 0 < d) (n : Nat) :
    resonantTransmission q n d < 1 := by
  have hle := resonantTransmission_le_one hq
    (show (0 : Rat) ≤ d by grind) n
  have hne : resonantTransmission q n d ≠ 1 := by
    intro h
    have := (resonantTransmission_eq_one_iff hq
      (show (0 : Rat) ≤ d by grind) n).mp h
    grind
  grind

theorem resonantTransmission_anti_detuning
    {q d e : Rat} (hq : 0 < q)
    (hd : 0 ≤ d) (hde : d ≤ e) (n : Nat) :
    resonantTransmission q n e
      ≤ resonantTransmission q n d := by
  unfold resonantTransmission
  have hden_d := resonant_denominator_pos hq hd n
  have hden_e := resonant_denominator_pos hq
    (show (0 : Rat) ≤ e by grind) n
  rw [div_le_iff_of_pos hden_e]
  have heq : (q ^ n) ^ 2 / ((q ^ n) ^ 2 + d)
        * ((q ^ n) ^ 2 + e)
      = ((q ^ n) ^ 2 * ((q ^ n) ^ 2 + e))
        / ((q ^ n) ^ 2 + d) := by grind
  rw [heq, le_div_iff_of_pos hden_d]
  have hpos : 0 < (q ^ n) ^ 2 :=
    sq_pos_of_ne (pow_ne_zero_of_ne (by grind) n)
  have hmul := Rat.mul_le_mul_of_nonneg_left hde
    (show (0 : Rat) ≤ (q ^ n) ^ 2 by grind)
  grind

theorem resonantTransmission_anti_thickness
    {q d : Rat} (hq0 : 0 < q) (hq1 : q < 1)
    (hd : 0 < d) {n m : Nat} (h : n ≤ m) :
    resonantTransmission q m d
      ≤ resonantTransmission q n d := by
  unfold resonantTransmission
  have hden_n := resonant_denominator_pos hq0
    (show (0 : Rat) ≤ d by grind) n
  have hden_m := resonant_denominator_pos hq0
    (show (0 : Rat) ≤ d by grind) m
  rw [div_le_iff_of_pos hden_m]
  have heq : (q ^ n) ^ 2 / ((q ^ n) ^ 2 + d)
        * ((q ^ m) ^ 2 + d)
      = ((q ^ n) ^ 2 * ((q ^ m) ^ 2 + d))
        / ((q ^ n) ^ 2 + d) := by grind
  rw [heq, le_div_iff_of_pos hden_n]
  have hle : transmission q m ≤ transmission q n :=
    (transmission_strict_anti hq0 hq1 n m).2.1 h
  unfold transmission at hle
  have hmul := Rat.mul_le_mul_of_nonneg_left hle
    (show (0 : Rat) ≤ d by grind)
  grind

/-! ## The resonance exception -/

/-- Main: the resonance exception, characterized.
At exact resonance `d = 0`, resonant transmission is
`1` at every thickness, so no thickness suppresses it
below any target under `1`. For any positive detuning
`d > 0`, suppression resumes: some thickness brings
resonant transmission below any positive target, and
every greater thickness keeps it there. The exception
is a single point in detuning, not a regime: any
detuning at all restores exponential suppression,
though the thickness required grows as `d` shrinks,
by the threshold characterization below. -/
theorem resonance_exception {q d eps : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (heps : 0 < eps) :
    (d = 0 → ∀ n : Nat,
        resonantTransmission q n d = 1)
      ∧ (d = 0 → eps < 1 → ∀ n : Nat,
          eps < resonantTransmission q n d)
      ∧ (0 < d → ∃ N : Nat,
          ∀ n : Nat, N ≤ n →
            resonantTransmission q n d ≤ eps) := by
  refine ⟨fun hd n => ?_, fun hd heps1 n => ?_,
    fun hd => ?_⟩
  · exact (resonantTransmission_eq_one_iff hq0
      (by grind) n).mpr hd
  · have h1 : resonantTransmission q n d = 1 :=
      (resonantTransmission_eq_one_iff hq0
        (by grind) n).mpr hd
    grind
  · obtain ⟨N, hN⟩ := transmission_lt_target hq0 hq1
      (show (0 : Rat) < eps * d from
        Rat.mul_pos heps hd)
    refine ⟨N, fun n hn => ?_⟩
    have hle : transmission q n ≤ transmission q N :=
      (transmission_strict_anti hq0 hq1 N n).2.1 hn
    unfold resonantTransmission
    rw [div_le_iff_of_pos
      (resonant_denominator_pos hq0
        (show (0 : Rat) ≤ d by grind) n)]
    have htrans : (q ^ n) ^ 2 ≤ eps * d := by
      unfold transmission at hle hN
      grind
    have hnn : (0 : Rat) ≤ eps * (q ^ n) ^ 2 := by
      apply Rat.mul_nonneg (by grind)
      exact sq_nonneg _
    grind

/-! ## Exact resonance thresholds -/

/-- Main: exact resonance thresholds. Resonant
transmission is at least `1 / 2` iff the detuning is
at most the evanescent factor `(q ^ n) ^ 2`; at most
`eps` (for `0 < eps < 1`) iff
`(1 - eps) * (q ^ n) ^ 2 ≤ eps * d`; and at least
`1 - eps` iff `d ≤ eps / (1 - eps) * (q ^ n) ^ 2`
in cross-multiplied form
`(1 - eps) * d ≤ eps * (q ^ n) ^ 2`. Since the
evanescent factor decays exponentially in thickness,
the detuning window in which resonance defeats the
barrier shrinks exponentially: defeating a barrier
twice as thick needs detuning tuned to the square of
the already small factor. -/
theorem resonance_threshold {q d eps : Rat}
    (hq : 0 < q) (hd : 0 ≤ d)
    (heps0 : 0 < eps) (heps1 : eps < 1) (n : Nat) :
    (1 / 2 ≤ resonantTransmission q n d
        ↔ d ≤ (q ^ n) ^ 2)
      ∧ (resonantTransmission q n d ≤ eps
          ↔ (1 - eps) * (q ^ n) ^ 2 ≤ eps * d)
      ∧ (1 - eps ≤ resonantTransmission q n d
          ↔ (1 - eps) * d ≤ eps * (q ^ n) ^ 2) := by
  have hden := resonant_denominator_pos hq hd n
  have : 0 < eps ∧ eps < 1 := ⟨heps0, heps1⟩
  unfold resonantTransmission
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff_of_pos hden]
    constructor <;> intro h <;> grind
  · rw [div_le_iff_of_pos hden]
    constructor <;> intro h <;> grind
  · rw [le_div_iff_of_pos hden]
    constructor <;> intro h <;> grind

theorem resonance_window_shrinks {q d : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (hd : 0 ≤ d)
    (n : Nat) :
    (1 / 2 ≤ resonantTransmission q (2 * n) d
        ↔ d ≤ (transmission q n) ^ 2)
      ∧ (transmission q n) ^ 2
          ≤ transmission q n := by
  constructor
  · have h := (resonance_threshold hq0 hd
      (show (0 : Rat) < 1 / 2 by grind)
      (by grind) (2 * n)).1
    rw [h]
    have hdouble : (q ^ (2 * n)) ^ 2
        = (transmission q n) ^ 2 := by
      unfold transmission
      have hstep : 2 * n = n + n := by omega
      rw [hstep, pow_add_eq, mul_pow_eq]
      grind
    rw [hdouble]
  · have hle : transmission q n ≤ 1 :=
      (transmission_pow_form hq0 (by grind) n).2.2.2.1
    have hpos : 0 ≤ transmission q n := by
      have := transmission_pos hq0 n
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hle hpos
    grind

/-! ## Energy flux balance -/

theorem resonantReflection_nonneg {q d : Rat}
    (hq : 0 < q) (hd : 0 ≤ d) (n : Nat) :
    0 ≤ resonantReflection q n d := by
  unfold resonantReflection
  rw [le_div_iff_of_pos
    (resonant_denominator_pos hq hd n)]
  grind

theorem resonantReflection_le_one {q d : Rat}
    (hq : 0 < q) (hd : 0 ≤ d) (n : Nat) :
    resonantReflection q n d ≤ 1 := by
  unfold resonantReflection
  rw [div_le_iff_of_pos
    (resonant_denominator_pos hq hd n)]
  have hpos : 0 < (q ^ n) ^ 2 :=
    sq_pos_of_ne (pow_ne_zero_of_ne (by grind) n)
  grind

/-- Main: energy flux balance in the declared
resonant scattering model. Reflection plus
transmission is exactly `1`, so for any incident flux
the reflected and transmitted fluxes sum to the
incident flux exactly; each fraction lies in `[0, 1]`;
and at exact resonance all flux is transmitted, while
in the opposite extreme of zero evanescent factor the
model would reflect all of it, approached as thickness
grows at fixed positive detuning. No flux is created
or lost in the model, at any thickness or detuning. -/
theorem flux_balance_resonant {q d incident : Rat}
    (hq : 0 < q) (hd : 0 ≤ d) (n : Nat) :
    resonantReflection q n d
        + resonantTransmission q n d = 1
      ∧ incident * resonantReflection q n d
          + incident * resonantTransmission q n d
          = incident
      ∧ 0 ≤ resonantReflection q n d
      ∧ resonantReflection q n d ≤ 1
      ∧ 0 ≤ resonantTransmission q n d
      ∧ resonantTransmission q n d ≤ 1 := by
  have hsum : resonantReflection q n d
      + resonantTransmission q n d = 1 := by
    unfold resonantReflection resonantTransmission
    have hden := resonant_denominator_pos hq hd n
    grind
  refine ⟨hsum, by grind,
    resonantReflection_nonneg hq hd n,
    resonantReflection_le_one hq hd n,
    resonantTransmission_nonneg hq hd n,
    resonantTransmission_le_one hq hd n⟩

theorem flux_balance_lossless {incident q : Rat}
    (n : Nat) :
    reflectedFlux incident q n
        + transmittedFlux incident q n = incident := by
  unfold reflectedFlux transmittedFlux
  grind

theorem flux_fractions_lossless {q : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) {incident : Rat}
    (hincident : 0 ≤ incident) (n : Nat) :
    0 ≤ transmittedFlux incident q n
      ∧ transmittedFlux incident q n ≤ incident
      ∧ 0 ≤ reflectedFlux incident q n
      ∧ reflectedFlux incident q n ≤ incident := by
  unfold transmittedFlux reflectedFlux
  have htrans := transmission_pow_form hq0
    (by grind) n
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Rat.mul_nonneg hincident
      (by grind)
  · have h := Rat.mul_le_mul_of_nonneg_left
      htrans.2.2.2.1 hincident
    grind
  · apply Rat.mul_nonneg hincident
    grind
  · have h : incident * (1 - transmission q n)
        ≤ incident * 1 := by
      apply Rat.mul_le_mul_of_nonneg_left _ hincident
      grind
    grind

/-- Main: energy flux balance in amplitude form. If
reflection and transmission amplitudes `r` and `t`
satisfy `r ^ 2 + t ^ 2 = 1`, the reflected and
transmitted fluxes sum to the incident flux exactly.
With an absorption fraction `a ≥ 0` satisfying
`r ^ 2 + t ^ 2 + a = 1`, the three fluxes sum to the
incident flux and the transmitted flux is at most the
incident flux times `1 - a`. For the evanescent model
`t = q ^ n`, the reflected fraction is forced to be
`1 - (q ^ 2) ^ n`: flux balance leaves no freedom in
the reflected share once transmission is fixed. -/
theorem flux_balance_amplitudes
    {incident r t a q : Rat} (n : Nat) :
    (r ^ 2 + t ^ 2 = 1 →
        amplitudeFlux incident r
          + amplitudeFlux incident t = incident)
      ∧ (0 ≤ a → r ^ 2 + t ^ 2 + a = 1 →
          amplitudeFlux incident r
            + amplitudeFlux incident t
            + incident * a = incident)
      ∧ (0 ≤ incident → 0 ≤ a →
          r ^ 2 + t ^ 2 + a = 1 →
          amplitudeFlux incident t
            ≤ incident * (1 - a))
      ∧ (r ^ 2 + (q ^ n) ^ 2 = 1 →
          r ^ 2 = 1 - (q ^ 2) ^ n) := by
  unfold amplitudeFlux
  refine ⟨fun h => by grind, fun _ h => by grind,
    fun hincident ha h => ?_, fun h => ?_⟩
  · have hsq : t ^ 2 ≤ 1 - a := by
      have hr := sq_nonneg r
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hsq
      hincident
    grind
  · have hform : (q ^ n) ^ 2 = (q ^ 2) ^ n :=
      sq_pow_eq q n
    grind

theorem reflected_fraction_forced {q : Rat}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : Nat) :
    1 - transmission q n = 1 - (q ^ 2) ^ n
      ∧ 0 ≤ 1 - transmission q n
      ∧ (0 < n → q < 1 → 0 < 1 - transmission q n) := by
  have hform := transmission_pow_form hq0 hq1 n
  refine ⟨by grind, by grind, fun hn hq1' => ?_⟩
  have hlt := hform.2.2.2.2 hq1' hn
  grind

end

end LeanPool.BarrierTunneling
