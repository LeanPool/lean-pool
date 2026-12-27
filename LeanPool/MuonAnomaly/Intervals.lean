/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonAnomaly.Overshoot

/-!
# Muon anomaly model: interval arithmetic and error propagation

Candidate model only. Claims only what is proved here.

Interval statements here are exact rational arithmetic over
declared boxes, not statistical error bars.  The residual box
`38 ± 63` contains zero, so at the declared uncertainty even
the sign of any offset is undetermined; the width and tolerance
theorems state precisely how much precision a future lattice
result would need before it could exclude `kappa = 1`, force
`kappa` below a threshold, or distinguish the residual from
the method gap.  Error propagation is an exact decomposition
plus the triangle inequality, including the second-order cross
term that linearised treatments drop.  `kappa` remains
underived; nothing here is a measurement.
-/

namespace LeanPool.MuonAnomaly

public section

/-- Closed rational interval membership. -/
@[expose] def InInterval (lo hi x : Rat) : Prop :=
  lo ≤ x ∧ x ≤ hi

/-- Width of an interval. -/
@[expose] def intervalWidth (lo hi : Rat) : Rat := hi - lo

/-- Midpoint of an interval. -/
@[expose] def intervalMid (lo hi : Rat) : Rat := (lo + hi) / 2

/-- Radius (half-width) of an interval. -/
@[expose] def intervalRadius (lo hi : Rat) : Rat := (hi - lo) / 2

theorem inInterval_self {lo hi : Rat} (h : lo ≤ hi) :
    InInterval lo hi lo ∧ InInterval lo hi hi := by
  unfold InInterval
  exact ⟨⟨by grind, h⟩, ⟨h, by grind⟩⟩

theorem intervalMid_add_radius (lo hi : Rat) :
    intervalMid lo hi + intervalRadius lo hi = hi := by
  simp [intervalMid, intervalRadius]; grind

theorem intervalMid_sub_radius (lo hi : Rat) :
    intervalMid lo hi - intervalRadius lo hi = lo := by
  simp [intervalMid, intervalRadius]; grind

theorem width_eq_two_radius (lo hi : Rat) :
    intervalWidth lo hi = 2 * intervalRadius lo hi := by
  simp [intervalWidth, intervalRadius]; grind

/-- Membership in midpoint-radius form: `x` is in `[lo, hi]`
iff it is within the radius of the midpoint.  This is the
form in which a future measurement with a stated uncertainty
would be compared against the forced `kappa` interval. -/
theorem inInterval_iff_mid_radius {lo hi x : Rat} :
    InInterval lo hi x
      ↔ absRat (x - intervalMid lo hi) ≤ intervalRadius lo hi := by
  unfold InInterval intervalMid intervalRadius absRat
  split <;> constructor <;> intro h <;> grind

/-- Exact interval image in `kappa` at fixed positive
amplitude: the shifts attained from a coupling box are
exactly the endpoint interval, no widening and no gaps. -/
theorem shift_interval_exact_fixed_eps {kLo kHi eps t : Rat}
    (he : 0 < eps) :
    (∃ kappa, InInterval kLo kHi kappa ∧ shift kappa eps = t)
      ↔ InInterval (shift kLo eps) (shift kHi eps) t := by
  constructor
  · rintro ⟨kappa, ⟨h1, h2⟩, rfl⟩
    unfold InInterval
    exact ⟨shift_mono_kappa (Rat.le_of_lt he) h1,
      shift_mono_kappa (Rat.le_of_lt he) h2⟩
  · intro ht
    refine ⟨kappaFor t eps, ⟨?_, ?_⟩,
      shift_kappaFor (by grind [Rat.le_total])⟩
    · -- kLo ≤ kappaFor t eps from shift kLo eps ≤ t
      by_cases hlt : kLo ≤ kappaFor t eps
      · exact hlt
      · exfalso
        have hgt : kappaFor t eps < kLo := by
          grind [Rat.le_total]
        have h := shift_strictMono_kappa he hgt
        rw [shift_kappaFor (by grind [Rat.le_total])] at h
        unfold InInterval at ht
        grind
    · by_cases hlt : kappaFor t eps ≤ kHi
      · exact hlt
      · exfalso
        have hgt : kHi < kappaFor t eps := by
          grind [Rat.le_total]
        have h := shift_strictMono_kappa he hgt
        rw [shift_kappaFor (by grind [Rat.le_total])] at h
        unfold InInterval at ht
        grind

/-- Exact interval image in `eps` at fixed positive coupling:
amplitude uncertainty maps to shift uncertainty with no
widening beyond the exact slope `kappa * HVP`. -/
theorem shift_interval_exact_fixed_kappa {kappa eLo eHi t : Rat}
    (hk : 0 < kappa) :
    (∃ eps, InInterval eLo eHi eps ∧ shift kappa eps = t)
      ↔ InInterval (shift kappa eLo) (shift kappa eHi) t := by
  constructor
  · rintro ⟨eps, ⟨h1, h2⟩, rfl⟩
    unfold InInterval
    exact ⟨shift_mono_eps (Rat.le_of_lt hk) h1,
      shift_mono_eps (Rat.le_of_lt hk) h2⟩
  · intro ht
    refine ⟨epsFor t kappa, ⟨?_, ?_⟩,
      shift_epsFor (by grind [Rat.le_total])⟩
    · by_cases hlt : eLo ≤ epsFor t kappa
      · exact hlt
      · exfalso
        have hgt : epsFor t kappa < eLo := by
          grind [Rat.le_total]
        have h := shift_strictMono_eps hk hgt
        rw [shift_epsFor (by grind [Rat.le_total])] at h
        unfold InInterval at ht
        grind
    · by_cases hlt : epsFor t kappa ≤ eHi
      · exact hlt
      · exfalso
        have hgt : eHi < epsFor t kappa := by
          grind [Rat.le_total]
        have h := shift_strictMono_eps hk hgt
        rw [shift_epsFor (by grind [Rat.le_total])] at h
        unfold InInterval at ht
        grind

/-- Two-dimensional box containment: a coupling box times an
amplitude box (both nonnegative) lands inside the endpoint
product interval.  Containment, not equality, is claimed for
the two-dimensional box. -/
theorem shift_box_contained {kLo kHi eLo eHi kappa eps : Rat}
    (hk : InInterval kLo kHi kappa)
    (he : InInterval eLo eHi eps)
    (hk0 : 0 ≤ kLo) (he0 : 0 ≤ eLo) :
    InInterval (shift kLo eLo) (shift kHi eHi)
      (shift kappa eps) := by
  unfold InInterval at hk he ⊢
  have heps : (0 : Rat) ≤ eps := by grind
  have hkap : (0 : Rat) ≤ kappa := by grind
  constructor
  · have h1 := shift_mono_kappa (eps := eps) heps hk.1
    have h2 := shift_mono_eps (kappa := kLo) hk0 he.1
    grind
  · have h1 := shift_mono_kappa (eps := eps) heps hk.2
    have h2 := shift_mono_eps (kappa := kHi)
      (by grind) he.2
    grind

/-- Width of the shift interval at fixed amplitude is the
coupling width times the exact slope `HVP * eps`. -/
theorem shift_width_fixed_eps (kLo kHi eps : Rat) :
    intervalWidth (shift kLo eps) (shift kHi eps)
      = hvp * eps * intervalWidth kLo kHi := by
  simp [intervalWidth, shift]; grind

theorem shift_width_fixed_kappa (kappa eLo eHi : Rat) :
    intervalWidth (shift kappa eLo) (shift kappa eHi)
      = kappa * hvp * intervalWidth eLo eHi := by
  simp [intervalWidth, shift]; grind

/-- Precision budget, if and only if: at fixed positive
amplitude the shift interval has width at most `w` exactly
when the coupling interval has width at most `w / (HVP*eps)`.
There is no cheaper route to shift precision than coupling
precision at this slope. -/
theorem precision_width_iff {kLo kHi eps w : Rat}
    (he : 0 < eps) :
    intervalWidth (shift kLo eps) (shift kHi eps) ≤ w
      ↔ intervalWidth kLo kHi ≤ w / (hvp * eps) := by
  rw [shift_width_fixed_eps]
  constructor
  · intro h
    apply le_of_mul_le_mul_pos (c := hvp * eps)
      (Rat.mul_pos hvp_pos he)
    have hid : w / (hvp * eps) * (hvp * eps) = w := by
      have hne : hvp * eps ≠ 0 := by
        intro hz
        have := Rat.mul_pos hvp_pos he
        grind
      grind
    rw [hid]
    have heq : intervalWidth kLo kHi * (hvp * eps)
        = hvp * eps * intervalWidth kLo kHi := by grind
    rw [heq]; exact h
  · intro h
    have hmul := Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.mul_pos hvp_pos he))
    have hid : w / (hvp * eps) * (hvp * eps) = w := by
      have hne : hvp * eps ≠ 0 := by
        intro hz
        have := Rat.mul_pos hvp_pos he
        grind
      grind
    rw [hid] at hmul
    have heq : intervalWidth kLo kHi * (hvp * eps)
        = hvp * eps * intervalWidth kLo kHi := by grind
    rw [heq] at hmul; exact hmul

/-- Declared residual box: `38 ± 63` is `[-25, 101]`, width
126, and it contains zero.  At declared precision the sign of
any offset is undetermined; a model claiming a positive
offset is neither confirmed nor excluded by this box. -/
theorem residual_box_contains_zero :
    InInterval (residual - residualErr)
        (residual + residualErr) residual
      ∧ InInterval (residual - residualErr)
        (residual + residualErr) 0
      ∧ intervalWidth (residual - residualErr)
        (residual + residualErr) = 126
      ∧ residual - residualErr = -25
      ∧ residual + residualErr = 101 := by
  simp [InInterval, intervalWidth, residual, residualErr]
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩,
    by grind, by grind, by grind⟩

/-- Two-sigma box `38 ± 126 = [-88, 164]`: it contains the
whole low end of the `kappa = 1` interval's neighbourhood
below 164 but excludes the gap value 223, so even at two
sigma the residual box and the method gap are separated. -/
theorem residual_two_sigma_box :
    residual - 2 * residualErr = -88
      ∧ residual + 2 * residualErr = 164
      ∧ residual + 2 * residualErr < methodGap
      ∧ 6931 / 50 < residual + 2 * residualErr := by
  simp [residual, residualErr, methodGap]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Forced-`kappa` interval in midpoint-radius form:
midpoint `1330/6931`, radius `570/6931`.  A future derived
`kappa` must land within this radius of this midpoint (at
amplitudes in the declared box) to hit the residual. -/
theorem forced_kappa_mid_radius :
    intervalMid (760 / 6931) (1900 / 6931) = 1330 / 6931
      ∧ intervalRadius (760 / 6931) (1900 / 6931)
        = 570 / 6931
      ∧ intervalWidth (760 / 6931) (1900 / 6931)
        = 1140 / 6931 := by
  simp [intervalMid, intervalRadius, intervalWidth]
  refine ⟨by grind, by grind, by grind⟩

/-- Exact error decomposition: perturbing both factors moves
the shift by the two linear terms plus the cross term
`dk * HVP * de`.  Dropping the cross term is an approximation,
not an identity, and at 10% errors in both factors it is a
1% shift error. -/
theorem shift_error_decomposition (kappa eps dk de : Rat) :
    shift (kappa + dk) (eps + de) - shift kappa eps
      = dk * hvp * eps + kappa * hvp * de + dk * hvp * de := by
  simp [shift]; grind

/-- Error propagation bound, cross term included:
`|Δshift| ≤ HVP (|eps| |dk| + |kappa| |de| + |dk| |de|)`. -/
theorem error_propagation_bound (kappa eps dk de : Rat) :
    absRat (shift (kappa + dk) (eps + de) - shift kappa eps)
      ≤ hvp * (absRat eps * absRat dk
        + absRat kappa * absRat de
        + absRat dk * absRat de) := by
  rw [shift_error_decomposition]
  have h1 := absRat_add_le (dk * hvp * eps + kappa * hvp * de)
    (dk * hvp * de)
  have h2 := absRat_add_le (dk * hvp * eps) (kappa * hvp * de)
  have e1 : absRat (dk * hvp * eps)
      = hvp * (absRat eps * absRat dk) := by
    rw [absRat_mul, absRat_mul]
    simp [hvp, absRat]
    grind
  have e2 : absRat (kappa * hvp * de)
      = hvp * (absRat kappa * absRat de) := by
    rw [absRat_mul, absRat_mul]
    simp [hvp, absRat]
    grind
  have e3 : absRat (dk * hvp * de)
      = hvp * (absRat dk * absRat de) := by
    rw [absRat_mul, absRat_mul]
    simp [hvp, absRat]
    grind
  rw [e1, e2] at h2
  rw [e3] at h1
  have hdist : hvp * (absRat eps * absRat dk
        + absRat kappa * absRat de
        + absRat dk * absRat de)
      = hvp * (absRat eps * absRat dk)
        + hvp * (absRat kappa * absRat de)
        + hvp * (absRat dk * absRat de) := by grind
  rw [hdist]
  grind

/-- Tolerance obstruction: if a measured target plus its
tolerance still lies below the low end of the `kappa = 1`
interval, no amplitude in the declared box brings the
`kappa = 1` shift within tolerance of the target.  This is
the exact precision at which `kappa = 1` becomes excluded. -/
theorem tolerance_obstruction_kappa_one {target tol eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi)
    (h : target + tol < 6931 / 50) :
    tol < absRat (shift 1 eps - target) := by
  have hI := shift_kappa_one_interval h1 h2
  have hge : tol < shift 1 eps - target := by grind
  by_cases hpos : (0 : Rat) ≤ shift 1 eps - target
  · rw [absRat_of_nonneg hpos]; exact hge
  · rw [absRat_of_neg hpos]
    have hnn := absRat_nonneg (shift 1 eps - target)
    rw [absRat_of_neg hpos] at hnn
    grind

/-- Symmetric tolerance obstruction above the interval: a
target minus tolerance above `6931/20` is unreachable at
`kappa = 1` from the declared box. -/
theorem tolerance_obstruction_above {target tol eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi)
    (h : 6931 / 20 < target - tol) :
    tol < absRat (shift 1 eps - target) := by
  have hI := shift_kappa_one_interval h1 h2
  have hle : shift 1 eps - target < -tol := by grind
  by_cases hpos : (0 : Rat) ≤ shift 1 eps - target
  · rw [absRat_of_nonneg hpos]; grind
  · rw [absRat_of_neg hpos]; grind

/-- Sign undetermined by phase: if the amplitude box straddles
zero (unknown oscillation phase), a positive coupling attains
both signs of shift inside the box.  A sign prediction
requires a phase prediction, which the model does not supply. -/
theorem sign_undetermined_of_phase_box {kappa eLo eHi : Rat}
    (hk : 0 < kappa) (hlo : eLo < 0) (hhi : 0 < eHi) :
    shift kappa eLo < 0 ∧ 0 < shift kappa eHi
      ∧ shift kappa 0 = 0 := by
  exact ⟨shift_neg_of_eps_neg hk hlo, shift_pos hk hhi,
    shift_zero_eps kappa⟩

/-- Nested boxes give nested shift intervals at fixed positive
amplitude: shrinking the coupling box can only shrink the
predicted shift interval, never move it. -/
theorem shift_interval_nested {a b c d eps : Rat}
    (he : 0 ≤ eps) (h1 : a ≤ b) (h2 : c ≤ d) :
    shift a eps ≤ shift b eps ∧ shift c eps ≤ shift d eps := by
  exact ⟨shift_mono_kappa he h1, shift_mono_kappa he h2⟩

/-- Distinguishing the residual from the gap needs tolerance
below half their separation, `185/2`: at tolerance at or
above that, one measurement interval can cover both values
and the two claims cannot be told apart by that measurement. -/
theorem residual_gap_separation :
    methodGap - residual = 185
      ∧ (methodGap - residual) / 2 = 185 / 2
      ∧ intervalMid residual methodGap = 261 / 2 := by
  simp [methodGap, residual, intervalMid]
  refine ⟨by grind, by grind, by grind⟩

end

end LeanPool.MuonAnomaly
