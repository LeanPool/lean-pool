/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DesiProtocol.Basic

/-!
# Unrounded period pinning requirements

Candidate model only. Claims only what is proved here.

A period reported at resolution `h` (one decimal: `h = 1/10`)
does not pin the true period to the reported digits. It pins it
only to the report interval `[r - h/2, r + h/2]`, whose width is
exactly `h`, and both endpoints are consistent with the report.
This module proves what a pre-registered pin must therefore
supply: unrounded values, or intervals narrow enough for the
tolerance the protocol claims. The certification criterion is
exact: a report at resolution `h` certifies the true value within
`eps` of the reported value, for every consistent truth, iff
`h / 2 ≤ eps`. Anything finer claimed from rounded digits alone
is not a pin; it is a guess wearing the report's clothes.

Applied to the declared record: periods reported as `27.8` and
`12.6` Gyr at one decimal cannot certify either period to a
hundredth of a Gyr. The protocol gate for pinning stays
`unknown` until unrounded periods (and phases and amplitudes,
with their own intervals) are published and pinned before
unblinding. This is a statement about reporting resolution, not
about the beat value; beat arithmetic is `DesiOscillation`'s
territory and is not restated here.

Declared periods are chosen-fit inputs, not derived. Sources:
DESI DR2, arXiv:2503.14738 and arXiv:2503.14739; Planck 2018,
arXiv:1807.06209; Joseph Bolle, DESI prediction note,
https://doi.org/10.5281/zenodo.24614099 (CC BY), main paper
https://doi.org/10.5281/zenodo.24525538 (CC BY); this code is
Apache-2.0. Greg D. Partin's C19 work is distinct context; no
C19 result is used here.
-/

namespace LeanPool.DesiProtocol

public section

/-- `x` is consistent with a report of `r` at resolution `h`:
the true value lies in the rounding interval. -/
@[expose] def InReport (r h x : Rat) : Prop :=
  r - h / 2 ≤ x ∧ x ≤ r + h / 2

theorem inReport_center (r h : Rat) (hh : 0 ≤ h) :
    InReport r h r := by
  unfold InReport; constructor <;> linarith

theorem inReport_low_endpoint (r h : Rat) (hh : 0 ≤ h) :
    InReport r h (r - h / 2) := by
  unfold InReport; constructor <;> linarith

theorem inReport_high_endpoint (r h : Rat) (hh : 0 ≤ h) :
    InReport r h (r + h / 2) := by
  unfold InReport; constructor <;> linarith

theorem inReport_width (r h : Rat) :
    (r + h / 2) - (r - h / 2) = h := by ring

/-- Two truths consistent with the same report differ by at most
the resolution. -/
theorem inReport_pair_dist {r h x y : Rat}
    (hx : InReport r h x) (hy : InReport r h y) :
    absRat (x - y) ≤ h := by
  rw [absRat_le_iff]
  unfold InReport at hx hy
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The resolution bound is sharp: the two endpoints are both
consistent and differ by exactly `h`. No narrower interval is
forced by the report alone. -/
theorem inReport_sharp (r h : Rat) (hh : 0 ≤ h) :
    InReport r h (r - h / 2) ∧ InReport r h (r + h / 2)
      ∧ (r + h / 2) - (r - h / 2) = h :=
  ⟨inReport_low_endpoint r h hh, inReport_high_endpoint r h hh,
    inReport_width r h⟩

/-- At positive resolution a report never identifies a unique
truth: two distinct values are always consistent with it. -/
theorem inReport_not_unique {r h : Rat} (hh : 0 < h) :
    ∃ x y : Rat, InReport r h x ∧ InReport r h y ∧ x ≠ y := by
  refine ⟨r - h / 2, r + h / 2, inReport_low_endpoint r h (le_of_lt hh),
    inReport_high_endpoint r h (le_of_lt hh), ?_⟩
  intro hxy; linarith

theorem inReport_dist_center {r h x : Rat} (hx : InReport r h x) :
    absRat (x - r) ≤ h / 2 := by
  rw [absRat_le_iff]
  unfold InReport at hx
  constructor <;> linarith [hx.1, hx.2]

/-- MAIN. Exact certification criterion: a report at resolution
`h` certifies every consistent truth within `eps` of the
reported value iff `h / 2 ≤ eps`. Finer certification from
rounded digits alone is impossible, and this bound is attained
at the endpoints. -/
theorem report_certifies_iff {r h eps : Rat} (hh : 0 ≤ h) :
    (∀ x : Rat, InReport r h x → absRat (x - r) ≤ eps)
      ↔ h / 2 ≤ eps := by
  constructor
  · intro hcert
    have h1 := hcert (r + h / 2) (inReport_high_endpoint r h hh)
    have h2 : absRat (r + h / 2 - r) = absRat (h / 2) := by
      congr 1; ring
    rw [h2] at h1
    have h3 := le_absRat (h / 2)
    linarith
  · intro hle x hx
    have := inReport_dist_center hx
    linarith

/-- Resolution requirement restated as a digit requirement: to
certify within `eps`, the reporting resolution must satisfy
`h ≤ 2 * eps`. -/
theorem report_resolution_required {r h eps : Rat} (hh : 0 ≤ h)
    (hcert : ∀ x : Rat, InReport r h x → absRat (x - r) ≤ eps) :
    h ≤ 2 * eps := by
  have := (report_certifies_iff hh).mp hcert; linarith

theorem report_resolution_sufficient {r h eps : Rat} (hh : 0 ≤ h)
    (hle : h ≤ 2 * eps) (x : Rat) (hx : InReport r h x) :
    absRat (x - r) ≤ eps :=
  (report_certifies_iff hh).mpr (by linarith) x hx

/-- Finer reports nest: if a value is consistent with a report
at resolution `h'` around the same center and `h' ≤ h`, it is
consistent at resolution `h`. Publishing more digits only
shrinks the consistent set. -/
theorem inReport_mono_resolution {r h h' x : Rat}
    (hh : h' ≤ h) (hx : InReport r h' x) : InReport r h x := by
  unfold InReport at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

/-- Two reports of the same truth at resolutions `h1`, `h2`
around centers `r1`, `r2` force the centers within
`(h1 + h2) / 2`: reports that disagree by more cannot both be
roundings of one value. -/
theorem inReport_centers_close {r1 r2 h1 h2 x : Rat}
    (h1x : InReport r1 h1 x) (h2x : InReport r2 h2 x) :
    absRat (r1 - r2) ≤ (h1 + h2) / 2 := by
  rw [absRat_le_iff]
  unfold InReport at h1x h2x
  constructor <;> linarith [h1x.1, h1x.2, h2x.1, h2x.2]

/-- Lipschitz propagation through a pinned quantity: if a
readout `f` moves at most `L` per unit period, period reports at
resolution `h` leave readout uncertainty at most `L * h` between
any two consistent truths. Pinning tolerance must be set from
the readout sensitivity, not from habit. -/
theorem inReport_lipschitz {f : Rat → Rat} {L r h x y : Rat}
    (hL : 0 ≤ L)
    (hf : ∀ a b : Rat, absRat (f a - f b) ≤ L * absRat (a - b))
    (hx : InReport r h x) (hy : InReport r h y) :
    absRat (f x - f y) ≤ L * h := by
  have hdist := inReport_pair_dist hx hy
  have h1 := hf x y
  have h2 : L * absRat (x - y) ≤ L * h :=
    Rat.mul_le_mul_of_nonneg_left hdist hL
  linarith

/-- A joint pin: intervals for both periods, a phase, and an
amplitude, each of width at most the protocol tolerance. A pin
missing any component, or with any component too wide, is not a
joint pin. Widths are interval widths, not resolutions. -/
@[expose] def JointlyPinned
    (wPeriod1 wPeriod2 wPhase wAmp tol : Rat) : Prop :=
  wPeriod1 ≤ tol ∧ wPeriod2 ≤ tol ∧ wPhase ≤ tol ∧ wAmp ≤ tol

theorem jointlyPinned_all_le {a b c d tol : Rat}
    (h : JointlyPinned a b c d tol) :
    a ≤ tol ∧ b ≤ tol ∧ c ≤ tol ∧ d ≤ tol := h

theorem not_jointlyPinned_of_wide {a b c d tol : Rat}
    (h : tol < a) : ¬ JointlyPinned a b c d tol := by
  intro hj; linarith [hj.1]

theorem not_jointlyPinned_of_wide_phase {a b c d tol : Rat}
    (h : tol < c) : ¬ JointlyPinned a b c d tol := by
  intro hj; linarith [hj.2.2.1]

/-- Shrinking any interval width preserves a joint pin:
publishing more digits never unpins. -/
theorem jointlyPinned_mono {a a' b b' c c' d d' tol : Rat}
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d)
    (h : JointlyPinned a b c d tol) :
    JointlyPinned a' b' c' d' tol := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Total width of a joint pin is at most four tolerances; the
budget is spent per component, not shared. -/
theorem jointlyPinned_total_width {a b c d tol : Rat}
    (h : JointlyPinned a b c d tol) :
    a + b + c + d ≤ 4 * tol := by
  obtain ⟨h1, h2, h3, h4⟩ := h; linarith

/-- One-decimal reporting cannot certify a hundredth: resolution
`1/10` certifies exactly down to `1/20`, no finer. -/
theorem one_decimal_certifies_limit :
    (∀ x : Rat, InReport reportedPeriod1 reportResolution x
        → absRat (x - reportedPeriod1) ≤ 1 / 20)
      ∧ ¬ (∀ x : Rat, InReport reportedPeriod1 reportResolution x
        → absRat (x - reportedPeriod1) ≤ 1 / 100) := by
  constructor
  · intro x hx
    exact report_resolution_sufficient
      (by unfold reportResolution; norm_num)
      (by unfold reportResolution; norm_num) x hx
  · intro hcert
    have h := report_resolution_required (by unfold reportResolution; norm_num) hcert
    unfold reportResolution at h; norm_num at h

/-- MAIN. The declared record does not pin the periods to a
hundredth of a Gyr: truths a full tenth apart are consistent
with each reported period, so the pinning gate cannot pass on
rounded digits alone. Unrounded periods must be published. -/
theorem declared_periods_not_pinned :
    InReport reportedPeriod1 reportResolution (2775 / 100)
      ∧ InReport reportedPeriod1 reportResolution (2785 / 100)
      ∧ (2785 / 100 : Rat) - 2775 / 100 = 1 / 10
      ∧ InReport reportedPeriod2 reportResolution (1255 / 100)
      ∧ InReport reportedPeriod2 reportResolution (1265 / 100)
      ∧ ¬ (∀ x : Rat,
          InReport reportedPeriod1 reportResolution x
            → absRat (x - reportedPeriod1) ≤ 1 / 100)
      ∧ ¬ (∀ x : Rat,
          InReport reportedPeriod2 reportResolution x
            → absRat (x - reportedPeriod2) ≤ 1 / 100) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold InReport reportedPeriod1 reportResolution
    constructor <;> norm_num
  · unfold InReport reportedPeriod1 reportResolution
    constructor <;> norm_num
  · unfold InReport reportedPeriod2 reportResolution
    constructor <;> norm_num
  · unfold InReport reportedPeriod2 reportResolution
    constructor <;> norm_num
  · intro hcert
    have h := report_resolution_required (by unfold reportResolution; norm_num) hcert
    unfold reportResolution at h; norm_num at h
  · intro hcert
    have h := report_resolution_required (by unfold reportResolution; norm_num) hcert
    unfold reportResolution at h; norm_num at h

/-- What publishing unrounded periods to three decimals would
buy: resolution `1/1000` certifies within `1/2000`, a factor of
one hundred finer than the current one-decimal record. -/
theorem three_decimal_certifies :
    ∀ x : Rat, InReport reportedPeriod1 (1 / 1000) x
      → absRat (x - reportedPeriod1) ≤ 1 / 2000 := by
  intro x hx
  exact report_resolution_sufficient (by norm_num) (by norm_num) x hx

theorem pinning_gate_unknown_of_rounded :
    ¬ (∀ x : Rat, InReport reportedPeriod1 reportResolution x
        → absRat (x - reportedPeriod1) ≤ 1 / 100)
      → decisionOf [Gate.unknown] = .abstain := by
  intro _; rfl

/-- A pin recorded after unblinding does not become a
pre-registration by being precise: order and precision are
separate requirements, and both are necessary. -/
theorem precise_but_late_not_preregistered
    {pinTime unblindTime : Nat} {_r h eps : Rat}
    (hlate : unblindTime ≤ pinTime) (_hprecise : h ≤ 2 * eps) :
    ¬ pinnedBefore pinTime unblindTime :=
  not_pinnedBefore_of_le hlate

end

end LeanPool.DesiProtocol
