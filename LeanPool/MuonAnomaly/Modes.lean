/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonAnomaly.Falsification

/-!
# Muon anomaly model: two modes, time bins, and identifiability

Candidate model only. Claims only what is proved here.

The source model has two oscillation modes with phase factors
in `[-1, 1]`; no trigonometric function is needed to bound
what the pair can do, and none is used.  The results are
identifiability statements about the proposed time-binned
test: bin-to-bin differences see only the product
`kappa * (eps difference)`, a constant (quasi-static) offset
is invisible to differences at every coupling, and a flat
series therefore bounds a product, never `kappa` alone.  The
local-mode amplitude and timescale are not predicted by the
source model, so the protocol currently has no numeric target;
these theorems state exactly what a prediction would have to
supply and what a null result would then exclude.  Cosmological
drift is treated only through an abstract Lipschitz bound: no
period or phase is asserted.
-/

namespace LeanPool.MuonAnomaly

public section

/-- Two-mode fractional amplitude `a1 * s1 + a2 * s2`, where
`a1, a2` are mode amplitudes and `s1, s2` phase factors. -/
@[expose] def twoModeEps (a1 a2 s1 s2 : Rat) : Rat :=
  a1 * s1 + a2 * s2

/-- Two-mode shift: coupling times HVP times the two-mode
amplitude.  Equal to the sum of the single-mode shifts. -/
@[expose] def twoModeShift (kappa a1 a2 s1 s2 : Rat) : Rat :=
  shift kappa (twoModeEps a1 a2 s1 s2)

theorem twoModeShift_eq_add (kappa a1 a2 s1 s2 : Rat) :
    twoModeShift kappa a1 a2 s1 s2
      = shift kappa (a1 * s1) + shift kappa (a2 * s2) := by
  simp [twoModeShift, twoModeEps, shift]; grind

/-- Amplitude bound: with phase factors in `[-1, 1]` the
two-mode amplitude never exceeds the sum of mode amplitudes
in absolute value.  The declared 2-5% box is a bound on this
sum in the source model, not on each mode separately. -/
theorem twoModeEps_abs_le {a1 a2 s1 s2 : Rat}
    (h1 : absRat s1 ≤ 1) (h2 : absRat s2 ≤ 1) :
    absRat (twoModeEps a1 a2 s1 s2)
      ≤ absRat a1 + absRat a2 := by
  unfold twoModeEps
  have ht := absRat_add_le (a1 * s1) (a2 * s2)
  rw [absRat_mul, absRat_mul] at ht
  have m1 : absRat a1 * absRat s1 ≤ absRat a1 * 1 :=
    Rat.mul_le_mul_of_nonneg_left h1 (absRat_nonneg a1)
  have m2 : absRat a2 * absRat s2 ≤ absRat a2 * 1 :=
    Rat.mul_le_mul_of_nonneg_left h2 (absRat_nonneg a2)
  simp at m1 m2
  have hadd : absRat a1 * absRat s1 + absRat a2 * absRat s2
      ≤ absRat a1 + absRat a2 := by grind
  exact Rat.le_trans ht hadd

/-- The bound is attained at aligned phases, and the negative
bound at anti-aligned phases: the full interval between them
is the model's amplitude range, with no hidden suppression. -/
theorem twoModeEps_attained (a1 a2 : Rat) :
    twoModeEps a1 a2 1 1 = a1 + a2
      ∧ twoModeEps a1 a2 (-1) (-1) = -(a1 + a2) := by
  constructor <;> unfold twoModeEps <;> grind

/-- Cancellation: if the second mode is at least as large as
the first (both nonnegative), phases exist making the total
amplitude exactly zero.  A null offset therefore does not by
itself exclude large individual modes; it excludes their
aligned sum. -/
theorem twoMode_cancellation {a1 a2 : Rat}
    (h1 : 0 ≤ a1) (h2 : a1 ≤ a2) (ha2 : a2 ≠ 0) :
    ∃ s1 s2, absRat s1 ≤ 1 ∧ absRat s2 ≤ 1
      ∧ twoModeEps a1 a2 s1 s2 = 0 := by
  refine ⟨1, -a1 / a2, ?_, ?_, ?_⟩
  · have h1' : absRat (1 : Rat) = 1 :=
      absRat_of_nonneg (by decide)
    rw [h1']; grind
  · have he : -a1 / a2 = -(a1 / a2) := by grind
    rw [he, absRat_neg]
    by_cases hlt : absRat (a1 / a2) ≤ 1
    · exact hlt
    · exfalso
      have hgt : (1 : Rat) < absRat (a1 / a2) := by
        grind [Rat.le_total]
      have hnn : absRat (a1 / a2) = a1 / a2 := by
        apply absRat_of_nonneg
        exact div_nonneg_of_nonneg h1 (by grind [Rat.le_total])
      rw [hnn] at hgt
      have hm := Rat.mul_lt_mul_of_pos_right hgt
        (show (0 : Rat) < a2 by grind [Rat.le_total])
      have hid : a1 / a2 * a2 = a1 := by grind
      rw [hid] at hm
      grind
  · simp [twoModeEps]; grind

/-- Two-mode shift bound at declared amplitudes: if the mode
amplitudes sum to at most 5% and `kappa = 1`, the shift is at
most 346.55 in absolute value, whatever the phases. -/
theorem twoModeShift_kappa_one_bound {a1 a2 s1 s2 : Rat}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hsum : a1 + a2 ≤ epsHi)
    (h1 : absRat s1 ≤ 1) (h2 : absRat s2 ≤ 1) :
    absRat (twoModeShift 1 a1 a2 s1 s2) ≤ 6931 / 20 := by
  have hb := twoModeEps_abs_le (a1 := a1) (a2 := a2) h1 h2
  rw [absRat_of_nonneg ha1, absRat_of_nonneg ha2] at hb
  unfold twoModeShift shift hvp
  rw [absRat_mul, absRat_mul,
    absRat_of_nonneg (show (0 : Rat) ≤ 1 by decide),
    absRat_of_nonneg (show (0 : Rat) ≤ 6931 by decide)]
  have hm := Rat.mul_le_mul_of_nonneg_left
    (show absRat (twoModeEps a1 a2 s1 s2) ≤ 1 / 20 by
      unfold epsHi at hsum; grind)
    (show (0 : Rat) ≤ 6931 by decide)
  grind

/-! ## Time bins -/

/-- Two-bin difference identity: the bin-to-bin shift
difference is exactly `kappa * HVP` times the amplitude
difference.  A flat time series bounds the product
`|kappa * HVP| * |eps1 - eps2|`, never `kappa` alone. -/
theorem two_bin_difference (kappa e1 e2 : Rat) :
    absRat (shift kappa e1 - shift kappa e2)
      = absRat (kappa * hvp) * absRat (e1 - e2) := by
  have he : shift kappa e1 - shift kappa e2
      = (kappa * hvp) * (e1 - e2) := by
    simp [shift]; grind
  rw [he, absRat_mul]

theorem two_bin_flat_bounds_product {kappa e1 e2 bound : Rat}
    (h : absRat (shift kappa e1 - shift kappa e2) ≤ bound) :
    absRat (kappa * hvp) * absRat (e1 - e2) ≤ bound := by
  rwa [two_bin_difference] at h

/-- Conversely, a predicted amplitude difference plus a flat
series below `|kappa * HVP| * |eps1 - eps2|` excludes that
pair.  This is the numeric target the protocol needs: a
predicted local amplitude difference, which the source model
does not yet supply. -/
theorem flat_series_excludes_pair {kappa e1 e2 bound : Rat}
    (hflat : absRat (shift kappa e1 - shift kappa e2) ≤ bound)
    (hpred : bound < absRat (kappa * hvp) * absRat (e1 - e2)) :
    False := by
  have h := two_bin_flat_bounds_product hflat
  grind

/-- Constant amplitude is flat at every coupling: if the
local amplitude does not vary between bins, the series is
exactly flat no matter how large `kappa` is.  Flatness alone
can never bound `kappa` without an amplitude-variation
prediction. -/
theorem constant_eps_flat (kappa e : Rat) :
    shift kappa e - shift kappa e = 0
      ∧ ∀ c : Rat, shift c e - shift c e = 0 := by
  exact ⟨by grind, fun _ => by grind⟩

/-- Static-offset invisibility: adding any constant offset to
both bins leaves their difference unchanged.  Time-binned
differences test only the varying part; the quasi-static
offset must be tested against the absolute residual, where
the overshoot obstruction applies. -/
theorem static_offset_invisible (kappa e1 e2 offset : Rat) :
    (shift kappa e1 + offset) - (shift kappa e2 + offset)
      = shift kappa e1 - shift kappa e2 := by
  grind

/-- Mean of two bins: the average shift is the shift at the
average amplitude.  Averaging bins does not create
information about `kappa` beyond the mean amplitude. -/
theorem two_bin_mean (kappa e1 e2 : Rat) :
    (shift kappa e1 + shift kappa e2) / 2
      = shift kappa ((e1 + e2) / 2) := by
  simp [shift]; grind

/-- Two-bin variance identity: the mean squared deviation of
two bins is the square of half their difference, exactly
`(kappa * HVP * (e1 - e2) / 2)^2`.  Excess-variance searches
bound the same product as difference searches. -/
theorem two_bin_variance (kappa e1 e2 : Rat) :
    ((shift kappa e1 - (shift kappa e1 + shift kappa e2) / 2)
        * (shift kappa e1 - (shift kappa e1 + shift kappa e2) / 2)
      + (shift kappa e2 - (shift kappa e1 + shift kappa e2) / 2)
        * (shift kappa e2 - (shift kappa e1 + shift kappa e2) / 2))
      / 2
    = (kappa * hvp * (e1 - e2) / 2)
      * (kappa * hvp * (e1 - e2) / 2) := by
  simp [shift]; grind

/-- Sum over a list of bins: total shift is `kappa * HVP`
times total amplitude.  No binning scheme escapes the product
structure. -/
theorem bin_sum (kappa : Rat) (es : List Rat) :
    (es.map (shift kappa)).sum
      = kappa * hvp * es.sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp [shift] at ih ⊢
    grind

/-- Range bound over bins: if every bin amplitude lies in
`[eLo, eHi]` and `kappa ≥ 0`, every bin shift lies in the
endpoint interval, so the observed range is at most
`kappa * HVP * (eHi - eLo)`. -/
theorem bin_range_bound {kappa eLo eHi : Rat} {es : List Rat}
    (hk : 0 ≤ kappa)
    (hes : ∀ e ∈ es, eLo ≤ e ∧ e ≤ eHi) :
    ∀ s ∈ es.map (shift kappa),
      shift kappa eLo ≤ s ∧ s ≤ shift kappa eHi := by
  intro s hs
  simp at hs
  rcases hs with ⟨e, he, rfl⟩
  have h := hes e he
  exact ⟨shift_mono_eps hk h.1, shift_mono_eps hk h.2⟩

/-- Drift bound: if the amplitude is Lipschitz with constant
`L` in time (abstractly; no period asserted), shifts at two
times differ by at most `|kappa| * HVP * L * |t1 - t2|`.
Quasi-static cosmological modes have tiny `L` on laboratory
timescales, which is why bins test local modes only. -/
theorem drift_bound {kappa L t1 t2 : Rat} {eps : Rat → Rat}
    (hlip : absRat (eps t1 - eps t2) ≤ L * absRat (t1 - t2)) :
    absRat (shift kappa (eps t1) - shift kappa (eps t2))
      ≤ absRat kappa * hvp * (L * absRat (t1 - t2)) := by
  have h := two_experiment_difference (kappa := kappa)
    (e1 := eps t1) (e2 := eps t2) hlip
  exact h

/-- Capstone obstruction, collected: at instantaneous perturbations `e1`
and `e2` each in the declared box `[1/50, 1/20]` (they may
differ; both hypotheses are explicit below), (i) `kappa = 1`
overshoots the residual at `e1`,
(ii) hitting the residual forces `kappa` into
`[760/6931, 1900/6931]`, (iii) the same `kappa` cannot also
account for the 223 gap, and (iv) a flat time series bounds
only the product `|kappa * HVP| * |eps1 - eps2|`.  A
substantive derivation must land `kappa` in the forced
interval from dynamics and predict a local amplitude
difference; until then the model is a candidate with exact
fences, not a derivation. -/
theorem capstone_kappa_obstruction {kappa e1 e2 : Rat}
    (h1 : epsLo ≤ e1) (h2 : e1 ≤ epsHi)
    (h3 : epsLo ≤ e2) (h4 : e2 ≤ epsHi) :
    residual < shift 1 e1
      ∧ (shift kappa e1 = residual
        → 760 / 6931 ≤ kappa ∧ kappa ≤ 1900 / 6931)
      ∧ ¬ (shift kappa e1 = residual
        ∧ shift kappa e2 = methodGap)
      ∧ absRat (shift kappa e1 - shift kappa e2)
        = absRat (kappa * hvp) * absRat (e1 - e2) := by
  have hover := kappa_one_overshoot h1 h2
  refine ⟨hover.2.2.2.2, fun h => ?_,
    residual_gap_kappa_disjoint h1 h2 h3 h4,
    two_bin_difference kappa e1 e2⟩
  have hf := kappa_forced_by_residual h1 h2 h
  exact ⟨hf.1, hf.2.1⟩

end

end LeanPool.MuonAnomaly
