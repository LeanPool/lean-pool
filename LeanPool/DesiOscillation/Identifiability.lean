/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiOscillation.ChiSquared

/-!
# Identifiability: what one readout can and cannot separate

Candidate model only; declared amplitudes are chosen-fit inputs
(see `Basic`). This module proves the separation structure of the
two-frequency readout exactly. One epoch never separates the two
amplitudes: the fiber over one deviation value is a full line
`(a1 + t * s2, a2 - t * s1)`, so sector swap, sign flip, and
amplitude/phase rescaling are all invisible to a single readout.
Two epochs separate the amplitudes if and only if the sine-vector
determinant is nonzero, with explicit inverse formulas and error
propagation bounds through the inverse. At a common phase only the
amplitude sum is identified, and at opposite phases only the
difference. Phase itself is treated abstractly: for any periodic
waveform, phase shifts by a period and sampling aliasing at
equally spaced times are exact non-identifiabilities, with no
trigonometry assumed. The practical reading for the DESI fit is
direct: eight points spanning under half a period, with phases
free, sit close to the degenerate directions proved here, which
is why the stated periods move between datasets (`Beat`).
-/

namespace LeanPool.DesiOscillation

public section

/-- Determinant of two sine vectors `(s1, s2)` and `(t1, t2)`. -/
@[expose] def sineDet (s1 s2 t1 t2 : Rat) : Rat := s1 * t2 - s2 * t1

/-- Phase at lookback time `t`: `phase0 - omega * t`, matching the
source fit's convention. Abstract; no sine is evaluated. -/
@[expose] def phaseAt (phase0 omega t : Rat) : Rat :=
  phase0 - omega * t

/-! ## One epoch: the fiber is a line -/

/-- Null direction: shifting amplitudes along `(s2, -s1)` leaves
every one-epoch readout unchanged, for every shift `t`. -/
theorem factor_null_direction (a1 a2 s1 s2 t : Rat) :
    factor (a1 + t * s2) (a2 - t * s1) s1 s2
      = factor a1 a2 s1 s2 := by
  simp [factor]; grind

/-- One epoch cannot separate the amplitudes: distinct amplitude
pairs with the same readout exist whenever the sine vector is
nonzero, and the declared pair is one of infinitely many. -/
theorem one_epoch_cannot_separate {s1 s2 : Rat}
    (hs : s1 ≠ 0 ∨ s2 ≠ 0) :
    ∃ a1 a2, (a1, a2) ≠ (amp1, amp2)
      ∧ factor a1 a2 s1 s2 = factor amp1 amp2 s1 s2 := by
  refine ⟨amp1 + 1 * s2, amp2 - 1 * s1, ?_,
    factor_null_direction amp1 amp2 s1 s2 1⟩
  intro h
  simp at h
  rcases hs with h1 | h2 <;> grind

theorem readout_cannot_order_sectors :
    factor amp1 amp2 1 1 = factor amp2 amp1 1 1 ∧ amp1 ≠ amp2 := by
  constructor
  · exact factor_swap amp1 amp2 1
  · simp [amp1, amp2]; grind

/-- Amplitude/phase trade: rescaling an amplitude by `t` and its
sine value by `1 / t` is invisible. Amplitude and phase are not
separately pinned by readout values alone. -/
theorem amplitude_phase_trade (a1 a2 s1 s2 t : Rat) (ht : t ≠ 0) :
    factor (t * a1) a2 (s1 / t) s2 = factor a1 a2 s1 s2 := by
  simp [factor]; grind

theorem deviation_level_set {a1 a2 s1 s2 c : Rat} (hs1 : s1 ≠ 0) :
    deviation a1 a2 s1 s2 = c ↔ a1 = (c - a2 * s2) / s1 := by
  unfold deviation
  constructor <;> intro h <;> grind

/-! ## Common and opposite phase: sum and difference only -/

theorem deviation_common_phase (a1 a2 s : Rat) :
    deviation a1 a2 s s = (a1 + a2) * s := by
  simp [deviation]; grind

/-- At a common phase, equal readouts for a nonzero sine value are
exactly equal amplitude sums: the sum is identified, the split is
not. -/
theorem common_phase_identifies_sum {a1 a2 b1 b2 s : Rat}
    (hs : s ≠ 0) :
    deviation a1 a2 s s = deviation b1 b2 s s
      ↔ a1 + a2 = b1 + b2 := by
  rw [deviation_common_phase, deviation_common_phase]
  constructor <;> intro h <;> grind

theorem deviation_opposite_phase (a1 a2 s : Rat) :
    deviation a1 a2 s (-s) = (a1 - a2) * s := by
  simp [deviation]; grind

theorem opposite_phase_identifies_diff {a1 a2 b1 b2 s : Rat}
    (hs : s ≠ 0) :
    deviation a1 a2 s (-s) = deviation b1 b2 s (-s)
      ↔ a1 - a2 = b1 - b2 := by
  rw [deviation_opposite_phase, deviation_opposite_phase]
  constructor <;> intro h <;> grind

/-- Declared sum and difference readouts at aligned phases:
sum `429/5000`, difference `-6/625`. Two aligned epochs would
recover both amplitudes from these two numbers alone. -/
theorem declared_sum_diff_readouts :
    deviation amp1 amp2 1 1 = 429 / 5000
      ∧ deviation amp1 amp2 1 (-1) = -6 / 625
      ∧ amp1 = ((429 / 5000 : Rat) + (-6 / 625)) / 2
      ∧ amp2 = ((429 / 5000 : Rat) - (-6 / 625)) / 2 := by
  simp [deviation, amp1, amp2]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-! ## Two epochs: determinant criterion, exact inverse, errors -/

/-- Two epochs determine both amplitudes uniquely iff the sine
determinant is nonzero. Forward: explicit recovery formulas.
Backward: at zero determinant a nonzero null shift preserves
both readouts. This is the exact separation criterion the
eight-point fit must meet epoch pair by epoch pair. -/
theorem two_epoch_unique_iff {s1 s2 t1 t2 : Rat} :
    (∀ a1 a2 b1 b2,
      deviation a1 a2 s1 s2 = deviation b1 b2 s1 s2 →
      deviation a1 a2 t1 t2 = deviation b1 b2 t1 t2 →
      a1 = b1 ∧ a2 = b2)
    ↔ sineDet s1 s2 t1 t2 ≠ 0 := by
  unfold sineDet deviation
  constructor
  · intro huniq hdet
    by_cases hs : s1 = 0 ∧ s2 = 0
    · by_cases ht : t1 = 0 ∧ t2 = 0
      · have h := huniq 1 0 0 0 (by simp [hs.1, hs.2])
          (by simp [ht.1, ht.2])
        grind
      · have h := huniq t2 (-t1) 0 0 (by simp [hs.1, hs.2])
          (by simp; grind)
        grind
    · -- null shift along (s2, -s1) preserves first epoch, and
      -- zero determinant makes it preserve the second
      have h := huniq s2 (-s1) 0 0 (by simp; grind) (by simp; grind)
      grind
  · intro hdet a1 a2 b1 b2 h1 h2
    constructor <;> grind

/-- Explicit recovery: amplitudes from two deviation readouts
through the inverse sine matrix. -/
theorem two_epoch_recovery {s1 s2 t1 t2 a1 a2 : Rat}
    (hdet : sineDet s1 s2 t1 t2 ≠ 0) :
    a1 = (deviation a1 a2 s1 s2 * t2
        - deviation a1 a2 t1 t2 * s2) / sineDet s1 s2 t1 t2
      ∧ a2 = (s1 * deviation a1 a2 t1 t2
        - t1 * deviation a1 a2 s1 s2) / sineDet s1 s2 t1 t2 := by
  have hd : s1 * t2 - s2 * t1 ≠ 0 := hdet
  simp [sineDet, deviation]
  constructor <;> grind

/-- Error propagation: readout errors `e, f` at two epochs move
the recovered first amplitude by at most
`(|t2| * |e| + |s2| * |f|) / |det|`. Near-degenerate epoch pairs
(small determinant) amplify readout error without bound as the
determinant shrinks; the next theorem makes the blow-up exact. -/
theorem recovery_error_bound {s1 s2 t1 t2 e f : Rat}
    (hdet : sineDet s1 s2 t1 t2 ≠ 0) :
    absRat ((e * t2 - f * s2) / sineDet s1 s2 t1 t2)
      ≤ (absRat t2 * absRat e + absRat s2 * absRat f)
        / absRat (sineDet s1 s2 t1 t2) := by
  rw [absRat_div]
  have hnum : absRat (e * t2 - f * s2)
      ≤ absRat t2 * absRat e + absRat s2 * absRat f := by
    have h1 := absRat_sub_le (e * t2) (f * s2)
    rw [absRat_mul, absRat_mul] at h1
    grind
  have hpos : 0 < absRat (sineDet s1 s2 t1 t2) :=
    absRat_pos_iff.mpr hdet
  have hinv : (0:Rat) ≤ (absRat (sineDet s1 s2 t1 t2))⁻¹ := by
    have := Rat.inv_pos.mpr hpos; grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hnum hinv
  grind

/-- Determinant blow-up is real: at sine vectors `(1, 0)` and
`(1, d)`, a readout error `e` in the second epoch moves the
recovered second amplitude by exactly `e / d`. Halving the
determinant doubles the amplitude error; no uniform recovery
bound exists over epoch pairs approaching degeneracy. -/
theorem recovery_blowup_exact (e d : Rat) :
    sineDet 1 0 1 d = d
      ∧ (1 * e - 1 * 0) / sineDet 1 0 1 d = e / d := by
  simp [sineDet]
  constructor <;> grind

theorem sineDet_declared_corners :
    sineDet 1 1 1 (-1) = -2 ∧ sineDet 1 0 0 1 = 1
      ∧ sineDet 1 1 1 1 = 0 := by
  simp [sineDet]
  refine ⟨by grind, by grind, by grind⟩

/-- Proportional sine vectors never separate: scaling one epoch's
sine vector scales its deviation and adds no information. -/
theorem proportional_epochs_degenerate (s1 s2 c : Rat) :
    sineDet s1 s2 (c * s1) (c * s2) = 0
      ∧ ∀ a1 a2, deviation a1 a2 (c * s1) (c * s2)
          = c * deviation a1 a2 s1 s2 := by
  constructor
  · simp [sineDet]; grind
  · intro a1 a2; simp [deviation]; grind

/-! ## Phase: periodicity and aliasing, waveform-abstract -/

theorem phaseAt_span (phase0 omega t span : Rat) :
    phaseAt phase0 omega (t + span) - phaseAt phase0 omega t
      = -(omega * span) := by
  simp [phaseAt]; grind

/-- Declared phase drift across the data span: the first
oscillation advances by `omega1 * dataSpan` (about `1.29` rad)
and the second by `omega2 * dataSpan = 571/200` rad across the
eight points. Neither reaches a full cycle; the second reaches
under half of `2 * pi` for any pi in the standard bracket. -/
theorem declared_phase_drift :
    omega2 * dataSpan = 571 / 200
      ∧ 128 / 100 < omega1 * dataSpan
      ∧ omega1 * dataSpan < 129 / 100 := by
  simp [omega1, omega2, dataSpan]
  refine ⟨by grind, by grind, by grind⟩

/-- Period shift invisibility: for any waveform `w` with period
`per`, shifting phase by `per` leaves every readout unchanged.
Phase is only ever identified modulo the waveform period. -/
theorem periodic_phase_shift_invisible {w : Rat → Rat} {per : Rat}
    (hper : ∀ x, w (x + per) = w x) (a1 a2 x y : Rat) :
    factor a1 a2 (w (x + per)) (w y) = factor a1 a2 (w x) (w y) := by
  rw [hper x]

/-- Sampling aliasing: frequencies differing by one waveform
period per sample spacing give identical phases modulo the
period, hence identical readouts, at every equally spaced sample
time `n * step`. Sparse sampling cannot distinguish aliased
frequencies, exactly. -/
theorem periodic_sub_nat_mul {w : Rat → Rat} {per : Rat}
    (hper : ∀ x, w (x + per) = w x) (x : Rat) :
    ∀ n : Nat, w (x - n * per) = w x
  | 0 => by simp; grind
  | n + 1 => by
      have h := periodic_sub_nat_mul hper x n
      have he : x - ((n + 1 : Nat) : Rat) * per
          = (x - n * per) - per := by
        push_cast
        grind
      have he2 : ∀ y, w (y - per) = w y := by
        intro y
        have hy := hper (y - per)
        have heq : y - per + per = y := by grind
        rw [heq] at hy
        exact hy.symm
      rw [he, he2]
      exact h

theorem aliasing_at_samples {w : Rat → Rat} {per : Rat}
    (hper : ∀ x, w (x + per) = w x)
    (phase0 omega step : Rat) (hstep : step ≠ 0) (n : Nat) :
    w (phaseAt phase0 (omega + per / step) (n * step))
      = w (phaseAt phase0 omega (n * step)) := by
  have he : phaseAt phase0 (omega + per / step) (n * step)
      = phaseAt phase0 omega (n * step) - n * per := by
    simp [phaseAt]
    grind
  rw [he]
  exact periodic_sub_nat_mul hper _ n

/-- Even-waveform sign invisibility: if the waveform is even,
negating frequency and phase together is invisible, so the sign
of a fitted frequency is convention, not measurement. -/
theorem even_waveform_sign_invisible {w : Rat → Rat}
    (heven : ∀ x, w (-x) = w x) (phase0 omega t : Rat) :
    w (phaseAt (-phase0) (-omega) t) = w (phaseAt phase0 omega t) := by
  have he : phaseAt (-phase0) (-omega) t
      = -(phaseAt phase0 omega t) := by
    simp [phaseAt]; grind
  rw [he, heven]

end

end LeanPool.DesiOscillation
