/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonAnomaly.Intervals

/-!
# Muon anomaly model: falsification thresholds and mass scaling

Candidate model only. Claims only what is proved here.

Every threshold below is an exact rational consequence of the
declared linear model and declared inputs.  In particular the
declared residual box already excludes `kappa = 1` as interval
arithmetic (`38 + 63 = 101 < 138.62`), which is a statement
about the declared numbers, not a statistical exclusion claim
about nature.  The electron control is conditional on the declared
mass-squared scaling law (source paper Sec. 5.4), encoded in
the definition `electronShift s = s / 42754`; the scaling
law is assumed, not derived.  Conditional on it, a
synchronous electron fluctuation at the `10^-11` level would
force a muon shift five orders of magnitude above anything
in the declared box, so the mass-scaling form is falsifiable
independently of `kappa`.
`kappa` itself remains underived and open.
-/

namespace LeanPool.MuonAnomaly

public section

/-- Threshold characterization: at positive amplitude, the
shift is below a target exactly when the coupling is below
the forced coupling for that target.  Falsification bounds
are therefore equivalences, not one-way estimates. -/
theorem shift_lt_target_iff {kappa target eps : Rat}
    (he : 0 < eps) :
    shift kappa eps < target ↔ kappa < kappaFor target eps := by
  constructor
  · intro h
    by_cases hlt : kappa < kappaFor target eps
    · exact hlt
    · exfalso
      have hge : kappaFor target eps ≤ kappa := by
        grind [Rat.le_total]
      have hm := shift_mono_kappa (Rat.le_of_lt he) hge
      rw [shift_kappaFor (by grind [Rat.le_total])] at hm
      grind
  · intro h
    have hm := shift_strictMono_kappa he h
    rw [shift_kappaFor (by grind [Rat.le_total])] at hm
    exact hm

theorem shift_le_target_iff {kappa target eps : Rat}
    (he : 0 < eps) :
    shift kappa eps ≤ target ↔ kappa ≤ kappaFor target eps := by
  constructor
  · intro h
    by_cases hlt : kappa ≤ kappaFor target eps
    · exact hlt
    · exfalso
      have hgt : kappaFor target eps < kappa := by
        grind [Rat.le_total]
      have hm := shift_strictMono_kappa he hgt
      rw [shift_kappaFor (by grind [Rat.le_total])] at hm
      grind
  · intro h
    have hm := shift_mono_kappa (Rat.le_of_lt he) h
    rw [shift_kappaFor (by grind [Rat.le_total])] at hm
    exact hm

/-- Paper falsifier, exact form (source paper Sec. 6.1): if a
future residual is under `10 × 10^-11` while the amplitude is
at least 2% and `kappa ≥ 0`, then `kappa < 500/6931`, in
particular `kappa < 1/10`.  The order-unity estimate would be
dead at the predicted level. -/
theorem kappa_small_of_small_residual {kappa eps : Rat}
    (_hk : 0 ≤ kappa) (he : epsLo ≤ eps)
    (hshift : shift kappa eps < 10) :
    kappa < 500 / 6931 ∧ kappa < 1 / 10 := by
  have heps : (0 : Rat) < eps := by unfold epsLo at he; grind
  have hlt : kappa < kappaFor 10 eps :=
    (shift_lt_target_iff heps).mp hshift
  have hanti : kappaFor 10 eps ≤ kappaFor 10 epsLo :=
    kappaFor_antitone (by grind) epsLo_pos he
  have e1 : kappaFor 10 epsLo = 500 / 6931 := by
    simp [kappaFor, epsLo, hvp]; grind
  refine ⟨by grind, by grind⟩

/-- Threshold table at the low end of the amplitude box: the
coupling ceilings forced by residual ceilings 10, 20, 38 and
101 (the declared box top) are exact.  Even the box top
forces `kappa ≤ 5050/6931 < 3/4` at `eps = 2%`. -/
theorem kappa_ceiling_table :
    kappaFor 10 epsLo = 500 / 6931
      ∧ kappaFor 20 epsLo = 1000 / 6931
      ∧ kappaFor 38 epsLo = 1900 / 6931
      ∧ kappaFor 101 epsLo = 5050 / 6931
      ∧ (5050 / 6931 : Rat) < 3 / 4 := by
  refine ⟨by simp [kappaFor, epsLo, hvp]; grind,
    by simp [kappaFor, epsLo, hvp]; grind,
    by simp [kappaFor, epsLo, hvp]; grind,
    by simp [kappaFor, epsLo, hvp]; grind, by grind⟩

/-- The declared residual box already excludes `kappa = 1` as
interval arithmetic: the box top 101 lies strictly below the
low end 6931/50 of the `kappa = 1` interval, with margin
1881/50.  This is about the declared numbers; converting it
to a statistical statement needs the uncertainty model, which
is not formalized here. -/
theorem declared_box_excludes_kappa_one {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    residual + residualErr < shift 1 eps
      ∧ 6931 / 50 - (residual + residualErr) = 1881 / 50 := by
  have hI := shift_kappa_one_interval h1 h2
  simp [residual, residualErr]
  constructor <;> grind

/-- Precision needed to force `kappa < 1/10` from the box: a
residual ceiling below `6931/500 = 13.862` at amplitude at
least 2% suffices, and the threshold is exact by the
characterization above. -/
theorem precision_for_kappa_tenth {kappa eps r : Rat}
    (_hk : 0 ≤ kappa) (he : epsLo ≤ eps)
    (hshift : shift kappa eps ≤ r) (hr : r < 6931 / 500) :
    kappa < 1 / 10 := by
  have heps : (0 : Rat) < eps := by unfold epsLo at he; grind
  have hbound : shift (1 / 10) epsLo = 6931 / 500 := by
    simp [shift, hvp, epsLo]; grind
  have hmono : shift (1 / 10) epsLo ≤ shift (1 / 10) eps :=
    shift_mono_eps (Rat.le_of_lt (by grind)) he
  have hlt : shift kappa eps < shift (1 / 10) eps := by grind
  by_cases hkk : kappa < 1 / 10
  · exact hkk
  · exfalso
    have hge : (1 : Rat) / 10 ≤ kappa := by
      grind [Rat.le_total]
    have hm := shift_mono_kappa (Rat.le_of_lt heps) hge
    grind

/-- Negative-residual obstruction: with nonnegative coupling
and positive amplitude the shift cannot be negative.  A
future residual significantly below zero kills the positive
offset form outright, for every `kappa ≥ 0`. -/
theorem negative_residual_obstruction {kappa eps r : Rat}
    (hk : 0 ≤ kappa) (he : 0 < eps)
    (hshift : shift kappa eps = r) : 0 ≤ r := by
  rw [← hshift]
  unfold shift hvp
  exact Rat.mul_nonneg (Rat.mul_nonneg hk (by decide))
    (Rat.le_of_lt he)

/-- Significance thresholds: the declared residual exceeds
one, two, or five times an uncertainty exactly when that
uncertainty is below 38, 19, or 38/5 respectively.  The
declared 63 meets none of them. -/
theorem significance_thresholds {err : Rat} (he : 0 < err) :
    (err < residual / err ↔ err * err < residual)
      ∧ residualErr = 63
      ∧ ¬ (1 : Rat) < residual / residualErr := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩,
    by unfold residualErr; grind, ?_⟩
  · have hm := Rat.mul_lt_mul_of_pos_right h he
    have hid : residual / err * err = residual := by grind
    rw [hid] at hm
    exact hm
  · by_cases hlt : err < residual / err
    · exact hlt
    · exfalso
      have hge : residual / err ≤ err := by
        grind [Rat.le_total]
      have hm := Rat.mul_le_mul_of_nonneg_right hge
        (Rat.le_of_lt he)
      have hid : residual / err * err = residual := by grind
      rw [hid] at hm
      grind
  · have h := residual_significance
    grind

/-- Uncertainty ceilings for significance, evaluated: a
one-sigma offset needs uncertainty under 38, two-sigma under
19, five-sigma under 38/5.  Current declared uncertainty 63
is above all three, by exact margins. -/
theorem significance_ceilings :
    residual / 1 = 38 ∧ residual / 2 = 19
      ∧ residual / 5 = 38 / 5
      ∧ 38 < residualErr ∧ 19 < residualErr := by
  refine ⟨by simp [residual]; grind, by simp [residual]; grind,
    by simp [residual], by simp [residualErr]; grind,
    by simp [residualErr]; grind⟩

/-! ## Electron control and mass scaling -/

/-- Declared mass ratio squared lies between 42753 and 42754;
the paper rounds the scaling factor to 42754.  The rounding
is under one part in 42753, far below every other uncertainty
in the model. -/
theorem mass_ratio_sq_bounds :
    42753 < massRatio * massRatio
      ∧ massRatio * massRatio < 42754
      ∧ massFactor - massRatio * massRatio < 1 := by
  simp [massRatio, massFactor]
  refine ⟨by grind, by grind, by grind⟩

/-- Electron shift conditional on the declared mass-squared
scaling law (source paper Sec. 5.4): muon shift divided by
the declared rounded factor 42754.  This definition encodes
the assumption; it does not derive the scaling law, and
every electron theorem below is conditional on it. -/
@[expose] def electronShift (muonShift : Rat) : Rat :=
  muonShift / massFactor

theorem electron_shift_of_residual :
    electronShift residual = 19 / 21377
      ∧ electronShift residual < 1 / 1000 := by
  simp [electronShift, residual, massFactor]
  constructor <;> grind

/-- A muon shift anywhere in the `kappa = 1` interval forces
an electron shift below `1/100 × 10^-11`: the electron
channel is predicted quiet at two orders below the muon
residual scale. -/
theorem electron_shift_small {s : Rat}
    (h1 : 0 ≤ s) (h2 : s ≤ 6931 / 20) :
    0 ≤ electronShift s ∧ electronShift s < 1 / 100 := by
  unfold electronShift massFactor
  constructor
  · exact div_nonneg_of_nonneg h1 (by decide)
  · by_cases hlt : s / 42754 < 1 / 100
    · exact hlt
    · exfalso
      have hge : (1 : Rat) / 100 ≤ s / 42754 := by
        grind [Rat.le_total]
      have hm := Rat.mul_le_mul_of_nonneg_right hge
        (show (0 : Rat) ≤ 42754 by decide)
      have hid : s / 42754 * 42754 = s := by grind
      rw [hid] at hm
      grind

/-- Synchronous-fluctuation obstruction, conditional on the
declared mass-squared scaling encoded in `electronShift`:
if the electron channel fluctuated at or above
`1 × 10^-11` in sync with the muon, that scaling would force
a muon shift of at least `42754 × 10^-11`, over a hundred
times the top of the declared `kappa = 1` interval.  The
mass-scaling form is therefore falsifiable by the electron
control alone, on its own stated assumption. -/
theorem electron_sync_obstruction {s : Rat}
    (he : 1 ≤ electronShift s) :
    42754 ≤ s ∧ 6931 / 20 < s := by
  unfold electronShift massFactor at he
  have hm := Rat.mul_le_mul_of_nonneg_right he
    (show (0 : Rat) ≤ 42754 by decide)
  have hid : s / 42754 * 42754 = s := by grind
  rw [hid] at hm
  constructor <;> grind

/-- Ratio form of the control: muon shift over electron shift
is exactly the declared factor whenever the muon shift is
nonzero, so the two channels cannot drift independently in
this model. -/
theorem muon_electron_ratio {s : Rat} (hs : s ≠ 0) :
    s / electronShift s = massFactor := by
  simp [electronShift, massFactor]
  grind

/-- Electron HVP scale under the same factor: `6931/42754`
lies between 0.16 and 0.17 × 10^-11, matching the paper's
stated electron HVP of about 0.17.  Consistency of declared
inputs, not evidence for the coupling. -/
theorem electron_hvp_scale :
    (16 / 100 : Rat) < hvp / massFactor
      ∧ hvp / massFactor < 17 / 100 := by
  simp [hvp, massFactor]
  constructor <;> grind

/-- Two-experiment comparison: if two measurements sample
amplitudes differing by at most `d`, their shifts differ by at
most `|kappa| * HVP * d`.  A Fermilab/J-PARC difference above
that bound, at a claimed amplitude difference, falsifies the
pair `(kappa, d)` jointly, never `kappa` alone. -/
theorem two_experiment_difference {kappa e1 e2 d : Rat}
    (hd : absRat (e1 - e2) ≤ d) :
    absRat (shift kappa e1 - shift kappa e2)
      ≤ absRat kappa * hvp * d := by
  have he : shift kappa e1 - shift kappa e2
      = (kappa * hvp) * (e1 - e2) := by
    simp [shift]; grind
  rw [he, absRat_mul]
  have hnn : 0 ≤ absRat (kappa * hvp) :=
    absRat_nonneg _
  have hm := Rat.mul_le_mul_of_nonneg_left hd hnn
  have e1' : absRat (kappa * hvp) = absRat kappa * hvp := by
    rw [absRat_mul, absRat_of_nonneg (Rat.le_of_lt hvp_pos)]
  rw [e1'] at hm
  have heq : absRat kappa * hvp * d
      = absRat kappa * hvp * d := by grind
  grind

end

end LeanPool.MuonAnomaly
