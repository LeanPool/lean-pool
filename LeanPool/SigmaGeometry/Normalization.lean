/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.SigmaGeometry.Geometry

/-!
# Sigma geometry: weighted versus site-count normalization

This is the load-bearing module. The geometry count gives
`6 / 19`; the action weights give `12 / 24 = 1 / 2`. The theorems
here characterize exactly when a weighted share can equal a count
share: precisely when the class weight equals the mean site weight.
For the shell on record the face weight is `2` and the mean weight
is `24 / 19`, so the two shares differ, and no rescaling, parallel
channel, or interpolation between the two normalizations reaches
the candidate except at the pure site-count endpoint.

Fence: this characterizes the un-derived step; it does not derive
it. Sigma is not derived. If site-count normalization cannot be
derived from the action energy, `6 / 19` is a count coincidence and
the tangent ratio `12 / 361` is the derived healing ratio.
-/

namespace LeanPool.SigmaGeometry

public section

/-- Count share of a class of `a` sites among `n` sites. -/
@[expose] def countShare (a n : Rat) : Rat := a / n

/-- Weighted share of a class of `a` sites of weight `w` when the
total weight over all sites is `W`. -/
@[expose] def weightedShare (w a W : Rat) : Rat := w * a / W

/-- Two-class weighted share: `a` sites of weight `wf`, `b` sites of
weight `we`. -/
@[expose] def twoClassShare (wf we a b : Rat) : Rat :=
  wf * a / (wf * a + we * b)

/-- Interpolated normalization between the site-count pair
`(6, 19)` at `s = 0` and the weighted pair `(12, 24)` at `s = 1`:
numerator and denominator both move linearly. -/
@[expose] def interpShare (s : Rat) : Rat :=
  (6 + 6 * s) / (19 + 5 * s)

/-! ## Cross-multiplication helpers -/

theorem div_le_div_of_cross {a b c d : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  apply div_le_of_le_mul hb
  have e : c / d * b = c * b / d := by grind
  rw [e]
  apply le_div_of_mul_le hd
  grind

theorem div_lt_div_of_cross {a b c d : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : a / b < c / d := by
  apply div_lt_of_lt_mul hb
  have e : c / d * b = c * b / d := by grind
  rw [e]
  apply lt_div_of_mul_lt hd
  grind

theorem div_eq_div_of_cross {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by grind

theorem cross_of_div_eq_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a / b = c / d) : a * d = c * b := by
  have h2 := congrArg (fun t => t * (b * d)) h
  grind

theorem cross_of_div_le_div {a b c d : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : a / b ≤ c / d) : a * d ≤ c * b := by
  have h2 := Rat.mul_le_mul_of_nonneg_right h
    (Rat.le_of_lt (Rat.mul_pos hb hd))
  have e1 : a / b * (b * d) = a * d := by grind
  have e2 : c / d * (b * d) = c * b := by grind
  rw [e1, e2] at h2
  exact h2

theorem cross_of_div_lt_div {a b c d : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : a / b < c / d) : a * d < c * b := by
  have h2 := Rat.mul_lt_mul_of_pos_right h (Rat.mul_pos hb hd)
  have e1 : a / b * (b * d) = a * d := by grind
  have e2 : c / d * (b * d) = c * b := by grind
  rw [e1, e2] at h2
  exact h2

/-! ## The mean-weight characterization

A weighted share equals the count share exactly when the class
weight equals the mean weight `W / n`. This is the precise content
of "site-count normalization is the un-derived step": using the
count denominator for a weighted numerator is legitimate exactly in
the equal-mean case, which the shell on record is not. -/

theorem weighted_eq_count_iff_mean {w a W n : Rat}
    (ha : 0 < a) (hW : 0 < W) (hn : 0 < n) :
    weightedShare w a W = countShare a n ↔ w = W / n := by
  unfold weightedShare countShare
  constructor
  · intro h
    have hc := cross_of_div_eq_div (by grind) (by grind) h
    have : w * n = W := by
      have h2 : (w * a) * n = a * W := hc
      grind
    grind
  · intro h
    apply div_eq_div_of_cross (by grind) (by grind)
    have h2 : w * n = W := by grind
    grind

theorem weighted_lt_count_iff {w a W n : Rat}
    (ha : 0 < a) (hW : 0 < W) (hn : 0 < n) :
    weightedShare w a W < countShare a n ↔ w < W / n := by
  unfold weightedShare countShare
  constructor
  · intro h
    have hc := cross_of_div_lt_div hW hn h
    apply lt_div_of_mul_lt hn
    have e : w * a * n = a * (w * n) := by grind
    rw [e] at hc
    exact (Rat.mul_lt_mul_left ha).mp hc
  · intro h
    apply div_lt_div_of_cross hW hn
    have h2 : w * n < W := by
      have := Rat.mul_lt_mul_of_pos_right h hn
      have e : W / n * n = W := by grind
      rw [e] at this
      exact this
    have h3 := Rat.mul_lt_mul_of_pos_left h2 ha
    have e1 : a * (w * n) = w * a * n := by grind
    rw [e1] at h3
    exact h3

theorem weighted_gt_count_iff {w a W n : Rat}
    (ha : 0 < a) (hW : 0 < W) (hn : 0 < n) :
    countShare a n < weightedShare w a W ↔ W / n < w := by
  unfold weightedShare countShare
  constructor
  · intro h
    have hc := cross_of_div_lt_div hn hW h
    rw [Rat.div_lt_iff hn]
    have e : w * a * n = a * (w * n) := by grind
    rw [e] at hc
    exact (Rat.mul_lt_mul_left ha).mp hc
  · intro h
    apply div_lt_div_of_cross hn hW
    have h2 : W < w * n := by
      have := Rat.mul_lt_mul_of_pos_right h hn
      have e : W / n * n = W := by grind
      rw [e] at this
      exact this
    have h3 := Rat.mul_lt_mul_of_pos_left h2 ha
    have e1 : a * (w * n) = w * a * n := by grind
    rw [e1] at h3
    exact h3

/-- Instance on record: face weight `2` exceeds mean weight
`24 / 19`, so weighted share `1 / 2` exceeds count share `6 / 19`.
The gap is forced by the weights, not a rounding artifact. -/
theorem record_weighted_gt_count :
    countShare 6 19 < weightedShare 2 6 24 := by
  rw [weighted_gt_count_iff (by grind) (by grind) (by grind)]
  grind

theorem record_shares_values :
    countShare 6 19 = 6 / 19 ∧ weightedShare 2 6 24 = 1 / 2 := by
  unfold countShare weightedShare
  constructor <;> grind

/-! ## Two-class shares

With two classes, weighted share equals count share exactly when
the two weights are equal. Equal weights are the only case where
site-count normalization of a weighted energy is automatic. -/

theorem twoClass_eq_count_iff {wf we a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwf : 0 < wf) (hwe : 0 < we) :
    twoClassShare wf we a b = countShare a (a + b) ↔ wf = we := by
  have hW : (0 : Rat) < wf * a + we * b := by
    have h1 := Rat.mul_pos hwf ha
    have h2 := Rat.mul_pos hwe hb
    grind
  have hn : (0 : Rat) < a + b := by grind
  have hshare : twoClassShare wf we a b
      = weightedShare wf a (wf * a + we * b) := rfl
  rw [hshare, weighted_eq_count_iff_mean ha hW hn]
  constructor
  · intro h
    have h2 : wf * (a + b) = wf * a + we * b := by grind
    grind
  · intro h
    subst h
    grind

/-- Equal-weight recovery: if both classes carry the same weight,
weighted share is count share for every class size. -/
theorem twoClass_equal_weights (w a b : Rat) (hw : w ≠ 0)
    (hn : a + b ≠ 0) :
    twoClassShare w w a b = countShare a (a + b) := by
  unfold twoClassShare countShare
  apply div_eq_div_of_cross (by grind) hn
  grind

theorem twoClass_share_pos {wf we a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwf : 0 < wf) (hwe : 0 < we) :
    0 < twoClassShare wf we a b := by
  unfold twoClassShare
  apply div_pos_of_pos (Rat.mul_pos hwf ha)
  have h1 := Rat.mul_pos hwf ha
  have h2 := Rat.mul_pos hwe hb
  grind

theorem twoClass_share_lt_one {wf we a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwf : 0 < wf) (hwe : 0 < we) :
    twoClassShare wf we a b < 1 := by
  unfold twoClassShare
  have h1 := Rat.mul_pos hwf ha
  have h2 := Rat.mul_pos hwe hb
  apply div_lt_of_lt_mul (by grind)
  grind

/-- Half-share threshold: the share is `1 / 2` exactly when the two
weighted class totals balance. On record `2 * 6 = 1 * 12`, which is
why the weighted share is exactly one half. -/
theorem twoClass_eq_half_iff {wf we a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwf : 0 < wf) (hwe : 0 < we) :
    twoClassShare wf we a b = 1 / 2 ↔ wf * a = we * b := by
  unfold twoClassShare
  have hW : (0 : Rat) < wf * a + we * b := by
    have h1 := Rat.mul_pos hwf ha
    have h2 := Rat.mul_pos hwe hb
    grind
  constructor
  · intro h
    have hc := cross_of_div_eq_div (by grind) (by grind) h
    grind
  · intro h
    apply div_eq_div_of_cross (by grind) (by grind)
    grind

theorem twoClass_lt_half_iff {wf we a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwf : 0 < wf) (hwe : 0 < we) :
    twoClassShare wf we a b < 1 / 2 ↔ wf * a < we * b := by
  unfold twoClassShare
  have hW : (0 : Rat) < wf * a + we * b := by
    have h1 := Rat.mul_pos hwf ha
    have h2 := Rat.mul_pos hwe hb
    grind
  constructor
  · intro h
    have hc := cross_of_div_lt_div hW (by grind) h
    grind
  · intro h
    apply div_lt_div_of_cross hW (by grind)
    grind

/-- Share is monotone in the class weight: raising `wf` cannot
lower the weighted share, and strictly raises it when the other
class is present. So there is no weight above the mean that still
gives the count share; the threshold is crossed once. -/
theorem twoClass_mono_weight {wf₁ wf₂ we a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwe : 0 < we)
    (h1 : 0 < wf₁) (h : wf₁ ≤ wf₂) :
    twoClassShare wf₁ we a b ≤ twoClassShare wf₂ we a b := by
  unfold twoClassShare
  apply div_le_div_of_cross
  · have p1 := Rat.mul_pos h1 ha
    have p2 := Rat.mul_pos hwe hb
    grind
  · have p1 : (0 : Rat) < wf₂ * a :=
      Rat.mul_pos (by grind) ha
    have p2 := Rat.mul_pos hwe hb
    grind
  · have key : wf₁ * a * (we * b) ≤ wf₂ * a * (we * b) := by
      apply Rat.mul_le_mul_of_nonneg_right _ (by
        have p2 := Rat.mul_pos hwe hb
        grind)
      exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt ha)
    grind

theorem twoClass_strictMono_weight {wf₁ wf₂ we a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwe : 0 < we)
    (h1 : 0 < wf₁) (h : wf₁ < wf₂) :
    twoClassShare wf₁ we a b < twoClassShare wf₂ we a b := by
  unfold twoClassShare
  apply div_lt_div_of_cross
  · have p1 := Rat.mul_pos h1 ha
    have p2 := Rat.mul_pos hwe hb
    grind
  · have p1 : (0 : Rat) < wf₂ * a :=
      Rat.mul_pos (by grind) ha
    have p2 := Rat.mul_pos hwe hb
    grind
  · have key : wf₁ * a * (we * b) < wf₂ * a * (we * b) := by
      apply Rat.mul_lt_mul_of_pos_right _ (Rat.mul_pos hwe hb)
      exact Rat.mul_lt_mul_of_pos_right h ha
    grind

/-- Weight-ratio threshold uniqueness: a target share `t` in
`(0, 1)` determines the weight ratio `wf / we` uniquely, and that
ratio indeed produces `t`. A derivation aiming at `6 / 19` through
weights must therefore produce exactly this ratio; on record the
ratio is `2`, which produces `1 / 2` instead. -/
theorem twoClass_weight_ratio_of_share {wf we a b t : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwf : 0 < wf) (hwe : 0 < we)
    (ht0 : 0 < t) (ht1 : t < 1)
    (h : twoClassShare wf we a b = t) :
    wf / we = t * b / ((1 - t) * a) := by
  unfold twoClassShare at h
  have hW : (wf * a + we * b) ≠ 0 := by
    have p1 := Rat.mul_pos hwf ha
    have p2 := Rat.mul_pos hwe hb
    grind
  have hc : wf * a = t * (wf * a + we * b) :=
    (div_eq_iff_mul_eq hW).mp h
  have hmain : wf * a * (1 - t) = t * (we * b) := by
    have e1 : t * (wf * a + we * b) = t * (wf * a) + t * (we * b) := by
      grind
    have e2 : wf * a * (1 - t) = wf * a - t * (wf * a) := by grind
    rw [e2, hc, e1]; grind
  have hden : (1 - t) * a ≠ 0 := by
    have hpos := Rat.mul_pos (show (0 : Rat) < 1 - t by grind) ha
    grind
  apply div_eq_div_of_cross (by grind) hden
  have e3 : wf * ((1 - t) * a) = wf * a * (1 - t) := by grind
  have e4 : t * b * we = t * (we * b) := by grind
  rw [e3, e4]
  exact hmain

theorem twoClass_share_of_weight_ratio {wf we a b t : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwe : 0 < we)
    (ht0 : 0 < t) (ht1 : t < 1)
    (h : wf / we = t * b / ((1 - t) * a)) :
    twoClassShare wf we a b = t := by
  have hden : (1 - t) * a ≠ 0 := by
    have hpos := Rat.mul_pos (show (0 : Rat) < 1 - t by grind) ha
    grind
  have hc := cross_of_div_eq_div (by grind) hden h
  have hwf : 0 < wf := by
    have hpos : 0 < t * b / ((1 - t) * a) :=
      div_pos_of_pos (Rat.mul_pos ht0 hb)
        (Rat.mul_pos (by grind) ha)
    rw [← h] at hpos
    by_cases hw : 0 < wf
    · exact hw
    · exfalso
      have hle : wf / we ≤ 0 := by
        rw [Rat.div_def]
        have hinv := Rat.le_of_lt (Rat.inv_pos.mpr hwe)
        have hnn := Rat.mul_nonneg (show (0 : Rat) ≤ -wf by grind) hinv
        grind
      grind
  unfold twoClassShare
  have hW : (wf * a + we * b) ≠ 0 := by
    have p1 := Rat.mul_pos hwf ha
    have p2 := Rat.mul_pos hwe hb
    grind
  apply (div_eq_iff_mul_eq hW).mpr
  have e1 : wf * ((1 - t) * a) = wf * a - t * (wf * a) := by grind
  have e2 : t * b * we = t * (we * b) := by grind
  rw [e1, e2] at hc
  have e3 : t * (wf * a + we * b) = t * (wf * a) + t * (we * b) := by
    grind
  rw [e3]
  grind

/-- On record the weight ratio needed for share `6 / 19` with class
sizes `6` and `12` is `12 / 13`, not the action ratio `2`. Stated as
arithmetic so the size of the miss is explicit. -/
theorem record_weight_ratio_needed :
    (6 / 19 : Rat) * 12 / ((1 - 6 / 19) * 6) = 12 / 13 := by
  apply div_eq_div_of_cross (by grind) (by grind)
  grind

theorem record_weight_ratio_miss : (2 : Rat) ≠ 12 / 13 := by grind

/-! ## Denominator uniqueness and the four pairings

For a fixed numerator, exactly one denominator gives a target
value. The candidate therefore needs the matched pair `(6, 19)` or
a common rescaling such as `(12, 38)`; the mixed pairings
`(6, 24)` and `(12, 19)` give different numbers, ordered around
the candidate. -/

theorem denominator_unique {E D t : Rat} (hE : E ≠ 0) (ht : t ≠ 0)
    (h : E / D = t) : D = E / t := by
  have hD : D ≠ 0 := by
    intro hD
    rw [hD] at h
    have h0 : E / (0 : Rat) = 0 := by simp [Rat.div_def]
    rw [h0] at h
    exact ht h.symm
  have hc : E = t * D := (div_eq_iff_mul_eq hD).mp h
  have hE' := hE
  apply Eq.symm
  rw [div_eq_iff_mul_eq ht]
  grind

theorem denominator_for_weighted_numerator {D : Rat}
    (h : (12 : Rat) / D = 6 / 19) : D = 38 := by
  have := denominator_unique (by grind) (by grind) h
  grind

theorem denominator_for_count_numerator {D : Rat}
    (h : (6 : Rat) / D = 6 / 19) : D = 19 := by
  have := denominator_unique (by grind) (by grind) h
  grind

theorem scaled_pair_recovers_candidate :
    (2 * 6 : Rat) / (2 * 19) = 6 / 19 ∧ (2 : Rat) * 19 = 38 := by
  constructor <;> grind

theorem four_pairings_ordered :
    (6 : Rat) / 24 < 6 / 19 ∧ (6 : Rat) / 19 < 12 / 24
      ∧ (12 : Rat) / 24 < 12 / 19 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem mixed_pairings_not_candidate :
    (6 : Rat) / 24 ≠ 6 / 19 ∧ (12 : Rat) / 19 ≠ 6 / 19 := by
  constructor <;> grind

/-- Numerator uniqueness at fixed denominator: at denominator `19`
only numerator `6` gives the candidate; the weighted numerator
`12` overshoots by exactly a factor of two. -/
theorem numerator_unique_at_site_count {E : Rat}
    (h : E / 19 = 6 / 19) : E = 6 := by
  have hc := cross_of_div_eq_div (by grind) (by grind) h
  grind

theorem weighted_numerator_double_candidate :
    (12 : Rat) / 19 = 2 * (6 / 19) := by grind

/-! ## Interpolation between normalizations

Moving continuously (rationally) from site-count to weighted
normalization, the share rises strictly from `6 / 19` to `1 / 2`.
The candidate occurs only at the pure site-count endpoint `s = 0`;
every partial weighting misses it. There is no interior point
where the two normalizations agree. -/

theorem interpShare_zero : interpShare 0 = 6 / 19 := by
  unfold interpShare; grind

theorem interpShare_one : interpShare 1 = 1 / 2 := by
  unfold interpShare; grind

theorem interpShare_denominator_pos {s : Rat} (hs : 0 ≤ s) :
    0 < 19 + 5 * s := by grind

theorem interpShare_strictMono {s₁ s₂ : Rat}
    (h1 : 0 ≤ s₁) (h : s₁ < s₂) :
    interpShare s₁ < interpShare s₂ := by
  unfold interpShare
  apply div_lt_div_of_cross
    (interpShare_denominator_pos h1)
    (interpShare_denominator_pos (by grind))
  have key : (84 : Rat) * s₁ < 84 * s₂ :=
    Rat.mul_lt_mul_of_pos_left h (by grind)
  grind

theorem interpShare_eq_candidate_iff {s : Rat} (hs : 0 ≤ s) :
    interpShare s = 6 / 19 ↔ s = 0 := by
  constructor
  · intro h
    by_cases hs0 : s = 0
    · exact hs0
    · exfalso
      have hlt := interpShare_strictMono (Rat.le_refl : (0 : Rat) ≤ 0) (by grind : (0 : Rat) < s)
      rw [interpShare_zero, h] at hlt
      grind
  · intro h
    rw [h, interpShare_zero]

theorem interpShare_eq_half_iff {s : Rat} (h0 : 0 ≤ s) (hs : s ≤ 1) :
    interpShare s = 1 / 2 ↔ s = 1 := by
  constructor
  · intro h
    by_cases hs1 : s = 1
    · exact hs1
    · exfalso
      have hlt := interpShare_strictMono h0
        (by grind : s < 1)
      rw [interpShare_one, h] at hlt
      grind
  · intro h
    rw [h, interpShare_one]

theorem interpShare_between {s : Rat} (h0 : 0 < s) (h1 : s < 1) :
    (6 : Rat) / 19 < interpShare s ∧ interpShare s < 1 / 2 := by
  constructor
  · have hlt := interpShare_strictMono (Rat.le_refl : (0 : Rat) ≤ 0) h0
    rwa [interpShare_zero] at hlt
  · have hlt := interpShare_strictMono (Rat.le_of_lt h0) h1
    rwa [interpShare_one] at hlt

end

end LeanPool.SigmaGeometry
