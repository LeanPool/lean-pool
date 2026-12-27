/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.ColdFrontMeasured.SignDecisiveness

/-!
# Precision requirements: exact thresholds

Candidate only; bounce predicted, not measured.
Hard boxes, not posteriors; confidence levels differ
between Vikhlinin et al. 2001 (arXiv:astro-ph/0008496)
and Sonkamble et al. 2024 (arXiv:2404.19549, 90 percent
spectral errors), stated not hidden. RXCJ0352 centre
statements use the certified satisfiable bracket
`763/1000 < q < 764/1000` around the centre squared
ratio `201/345`, never an exact rational square root.

How much better must the errors get before a sign
test decides? Every threshold here is an equivalence
or an explicit sandwich, so "enough precision" and
"not enough" are both proved, not estimated.

Headlines: RXCJ0352 centre ratio sits only about
4.4 percent above matching, so its sign needs
relative impedance precision below that scale:
`43/1000` relative half-width suffices, `45/1000`
does not, with the exact threshold `1 - 1 / z0`
between. Improving the contrast alone cannot decide
its sign while the temperature bracket stands;
improving the temperature factor alone can, exactly
when its floor clears `25/33`. A3667, by contrast,
keeps its sign until a `1139/2139` relative downward
error, over half its low-corner ratio.
-/

namespace LeanPool.ColdFrontMeasured

public section

/-! ## Relative half-width threshold, exact -/

/-- A centre ratio `z0 > 1` with relative half-width
`delta` keeps its whole interval above matching iff
`delta < 1 - 1 / z0`. This is the exact precision a
sign test needs; the threshold is the fractional
distance from centre to matching. -/
theorem rel_halfwidth_threshold {z0 delta : Rat}
    (hz0 : 1 < z0) :
    1 < z0 * (1 - delta) ↔ delta < 1 - 1 / z0 := by
  have hzpos : (0 : Rat) < z0 := by grind
  constructor
  · intro h
    by_cases hcon : delta < 1 - 1 / z0
    · exact hcon
    · have hle : 1 - 1 / z0 ≤ delta := by grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hle
        (by grind : (0 : Rat) ≤ z0)
      have he : (1 - 1 / z0) * z0 = z0 - 1 := by grind
      grind
  · intro h
    have hmul := Rat.mul_lt_mul_of_pos_right h hzpos
    have he : (1 - 1 / z0) * z0 = z0 - 1 := by grind
    grind

/-- Negative-side form: a centre ratio `z0 < 1` keeps
its interval below matching iff the relative
half-width is below `1 / z0 - 1`. -/
theorem rel_halfwidth_threshold_neg {z0 delta : Rat}
    (hz0 : 0 < z0) (_hz1 : z0 < 1) :
    z0 * (1 + delta) < 1 ↔ delta < 1 / z0 - 1 := by
  constructor
  · intro h
    by_cases hcon : delta < 1 / z0 - 1
    · exact hcon
    · have hle : 1 / z0 - 1 ≤ delta := by grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hle
        (by grind : (0 : Rat) ≤ z0)
      have he : (1 / z0 - 1) * z0 = 1 - z0 := by grind
      grind
  · intro h
    have hmul := Rat.mul_lt_mul_of_pos_right h hz0
    have he : (1 / z0 - 1) * z0 = 1 - z0 := by grind
    grind

/-! ## RXCJ0352: the 4.4 percent scale, sandwiched -/

/-- RXCJ0352 centre ratio bracket: contrast centre
`137/100` and certified centre bracket
`763/1000 < q < 764/1000` (endpoint squares straddle
`201/345`; satisfiable over `Rat`), so `z0` lies
between `104531/100000` and `104668/100000`. -/
theorem rxcj_centre_z_bracket {q : Rat}
    (hq1 : 763 / 1000 < q) (hq2 : q < 764 / 1000) :
    104531 / 100000 < zOf (137 / 100) q
    ∧ zOf (137 / 100) q < 104668 / 100000 := by
  unfold zOf
  constructor
  · have m := Rat.mul_lt_mul_of_pos_left hq1
      (by grind : (0 : Rat) < 137 / 100)
    grind
  · have m := Rat.mul_lt_mul_of_pos_left hq2
      (by grind : (0 : Rat) < 137 / 100)
    grind

/-- RXCJ0352 sign precision sandwich: relative
half-width at most `43/1000` decides the sign
positive from centre; half-width at least `45/1000`
does not. The exact threshold `1 - 1 / z0` lies
strictly between, by `rel_halfwidth_threshold`.
Current published errors are far wider than either:
the box straddles matching outright. -/
theorem rxcj_precision_threshold {q : Rat}
    (hq1 : 763 / 1000 < q) (hq2 : q < 764 / 1000) :
    (∀ delta : Rat, delta ≤ 43 / 1000 →
      1 < zOf (137 / 100) q * (1 - delta))
    ∧ (∀ delta : Rat, 45 / 1000 ≤ delta →
      ¬ 1 < zOf (137 / 100) q * (1 - delta)) := by
  have hb := rxcj_centre_z_bracket hq1 hq2
  constructor
  · intro delta hdelta
    have h1 : (1 : Rat) - delta ≥ 957 / 1000 := by grind
    have hzpos : (0 : Rat) < zOf (137 / 100) q := by
      grind
    have m1 : zOf (137 / 100) q * (957 / 1000)
        ≤ zOf (137 / 100) q * (1 - delta) :=
      Rat.mul_le_mul_of_nonneg_left h1 (by grind)
    have m2 : (104531 / 100000 : Rat) * (957 / 1000)
        < zOf (137 / 100) q * (957 / 1000) :=
      Rat.mul_lt_mul_of_pos_right hb.1 (by grind)
    grind
  · intro delta hdelta hcon
    have hzpos : (0 : Rat) < zOf (137 / 100) q := by
      grind
    by_cases hsign : 0 ≤ 1 - delta
    · have h1 : (1 : Rat) - delta ≤ 955 / 1000 := by
        grind
      have m1 : zOf (137 / 100) q * (1 - delta)
          ≤ zOf (137 / 100) q * (955 / 1000) :=
        Rat.mul_le_mul_of_nonneg_left h1 (by grind)
      have m2 : zOf (137 / 100) q * (955 / 1000)
          < (104668 / 100000 : Rat) * (955 / 1000) :=
        Rat.mul_lt_mul_of_pos_right hb.2 (by grind)
      grind
    · have hprod : zOf (137 / 100) q * (1 - delta)
          ≤ 0 := by
        have hnn := Rat.mul_nonneg (by grind : (0 : Rat) ≤ zOf (137 / 100) q)
          (by grind : (0 : Rat) ≤ -(1 - delta))
        grind
      grind

/-! ## Error-budget allocation between contrast and q -/

/-- Allocation criterion, exact: a centred box with
relative half-widths `u` (contrast) and `v`
(temperature factor) is sign-decisive positive iff
`(1 - u) * (1 - v) * z0 > 1`, where `z0` is the
centre ratio. Budget can be traded between the two
measurements along this curve and nowhere else. -/
theorem allocation_iff {c0 q0 u v : Rat}
    (hc0 : 0 < c0) (hq0 : 0 < q0)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    SignDecisivePos (c0 * (1 - u)) (c0 * (1 + u))
        (q0 * (1 - v)) (q0 * (1 + v))
    ↔ 1 < zOf c0 q0 * (1 - u) * (1 - v) := by
  have hclo : (0 : Rat) < c0 * (1 - u) :=
    Rat.mul_pos hc0 (by grind)
  have hqlo : (0 : Rat) < q0 * (1 - v) :=
    Rat.mul_pos hq0 (by grind)
  have hc : c0 * (1 - u) ≤ c0 * (1 + u) := by
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind : (0 : Rat) ≤ c0)
    grind
  have hq : q0 * (1 - v) ≤ q0 * (1 + v) := by
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind : (0 : Rat) ≤ q0)
    grind
  rw [sign_decisive_pos_iff hclo hqlo hc hq]
  unfold zOf
  constructor <;> intro h <;> grind

/-- Equal-split sandwich for RXCJ0352 centre: equal
relative errors of `21/1000` in contrast and
temperature factor decide the sign; `23/1000` each
do not. The exact curve is `allocation_iff`. -/
theorem rxcj_equal_split {q : Rat}
    (hq1 : 763 / 1000 < q) (hq2 : q < 764 / 1000) :
    1 < zOf (137 / 100) q * (1 - 21 / 1000)
        * (1 - 21 / 1000)
    ∧ ¬ 1 < zOf (137 / 100) q * (1 - 23 / 1000)
        * (1 - 23 / 1000) := by
  have hb := rxcj_centre_z_bracket hq1 hq2
  constructor
  · have m := Rat.mul_lt_mul_of_pos_right hb.1
      (by grind : (0 : Rat)
        < (1 - 21 / 1000) * (1 - 21 / 1000))
    grind
  · intro hcon
    have m := Rat.mul_lt_mul_of_pos_right hb.2
      (by grind : (0 : Rat)
        < (1 - 23 / 1000) * (1 - 23 / 1000))
    grind

/-- Contrast alone cannot decide RXCJ0352: while the
temperature floor stands at or below `678/1000`, any
contrast floor at or below the centre `137/100`
leaves the low corner below matching. The temperature
measurement is the bottleneck; no contrast precision
compensates. -/
theorem rxcj_contrast_alone_cannot {clo qlo : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ 137 / 100) (hq : qlo ≤ 678 / 1000) :
    clo * qlo < 1 := by
  have m1 := Rat.mul_le_mul_of_nonneg_right hc
    (by grind : (0 : Rat) ≤ qlo)
  have m2 := Rat.mul_le_mul_of_nonneg_left hq
    (by grind : (0 : Rat) ≤ 137 / 100)
  grind

/-- Temperature alone can, at an exact threshold:
with the published contrast floor `132/100` fixed,
decisiveness is equivalent to temperature floor
above `25/33`. Centre `q` is about `763/1000`, so the
floor must rise to within about `6/1000` of centre. -/
theorem rxcj_q_threshold {qlo qhi : Rat}
    (hqlo : 0 < qlo) (hq : qlo ≤ qhi) :
    SignDecisivePos (132 / 100) (142 / 100) qlo qhi
    ↔ 25 / 33 < qlo := by
  rw [decisive_pos_iff_qlo (by grind) hqlo
    (by grind) hq]
  constructor <;> intro h <;> grind

/-! ## A3667 robustness: how much error it can absorb -/

/-- A3667 low corner `2139/1000` keeps the sign until
relative downward error `1139/2139`, over half the
corner ratio. Exact threshold, from
`rel_halfwidth_threshold`. -/
theorem a3667_robustness (delta : Rat) :
    1 < (2139 / 1000 : Rat) * (1 - delta)
    ↔ delta < 1139 / 2139 := by
  have h := rel_halfwidth_threshold
    (z0 := 2139 / 1000) (delta := delta) (by grind)
  rw [h]
  constructor <;> intro h1 <;> grind

/-- A3667 contrast floor could fall from `31/10` to
anything above `100/69` before the sign is lost, with
the temperature floor fixed. Exact threshold. -/
theorem a3667_clo_threshold {clo chi : Rat}
    (hclo : 0 < clo) (hc : clo ≤ chi) :
    SignDecisivePos clo chi (69 / 100) (767 / 1000)
    ↔ 100 / 69 < clo := by
  rw [decisive_pos_iff_clo hclo (by grind) hc (by grind)]
  constructor <;> intro h <;> grind

/-- A3667 temperature floor could fall from the
rounded superset floor `69/100` to anything above
`10/31` before the sign is lost, with the contrast
floor fixed. Exact threshold for the rounded box;
`69/100` itself is below the observational floor. -/
theorem a3667_qlo_threshold {qlo qhi : Rat}
    (hqlo : 0 < qlo) (hq : qlo ≤ qhi) :
    SignDecisivePos (31 / 10) (47 / 10) qlo qhi
    ↔ 10 / 31 < qlo := by
  rw [decisive_pos_iff_qlo (by grind) hqlo
    (by grind) hq]
  constructor <;> intro h <;> grind

/-! ## Measurement precision: reading z back from R -/

/-- Exact readout sensitivity: impedance readouts of
two measured bounces differ by
`2 * (b - a) / ((1 - a) * (1 - b))`. Near matching
the factor is about `2`; near total reflection it
blows up, which is why high-bounce fronts need finer
amplitude precision for the same ratio precision. -/
theorem zFromR_sub {a b : Rat} (ha : a ≠ 1)
    (hb : b ≠ 1) :
    zFromR b - zFromR a
      = 2 * (b - a) / ((1 - a) * (1 - b)) := by
  unfold zFromR; grind

/-- Readout error bound: bounces in `[lo, hi]` with
`hi < 1`, measured within `eps` of each other, read
back to ratios within `2 * eps / (1 - hi)^2`. -/
theorem zFromR_error_bound {a b lo hi eps : Rat}
    (hhi : hi < 1)
    (_ha1 : lo ≤ a) (ha2 : a ≤ hi)
    (_hb1 : lo ≤ b) (hb2 : b ≤ hi)
    (heps : b - a ≤ eps) (heps2 : a - b ≤ eps)
    (_heps0 : 0 ≤ eps) :
    zFromR b - zFromR a ≤ 2 * eps / (1 - hi) ^ 2
    ∧ zFromR a - zFromR b ≤ 2 * eps / (1 - hi) ^ 2 := by
  have hsq : (0 : Rat) < (1 - hi) ^ 2 := by
    have h1 : (0 : Rat) < 1 - hi := by grind
    have h2 := Rat.mul_pos h1 h1
    grind
  have key : ∀ x y : Rat, x ≤ hi → y ≤ hi →
      x - y ≤ eps →
      zFromR x - zFromR y ≤ 2 * eps / (1 - hi) ^ 2 := by
    intro x y hx hy hxy
    have hden : (0 : Rat) < (1 - y) * (1 - x) :=
      Rat.mul_pos (by grind) (by grind)
    have hden2 : (1 - hi) ^ 2 ≤ (1 - y) * (1 - x) := by
      have m1 : (1 - hi) * (1 - hi)
          ≤ (1 - y) * (1 - hi) :=
        Rat.mul_le_mul_of_nonneg_right (by grind)
          (by grind)
      have m2 : (1 - y) * (1 - hi)
          ≤ (1 - y) * (1 - x) :=
        Rat.mul_le_mul_of_nonneg_left (by grind)
          (by grind)
      grind
    rw [zFromR_sub (by grind) (by grind),
      div_le_iff_of_pos hden]
    have hfrac : (2 * eps : Rat)
        ≤ 2 * eps / (1 - hi) ^ 2 * ((1 - y) * (1 - x)) := by
      have hnn : (0 : Rat) ≤ 2 * eps / (1 - hi) ^ 2 := by
        rw [le_div_iff_of_pos hsq]; grind
      have hmul := Rat.mul_le_mul_of_nonneg_left
        hden2 hnn
      have hne : (1 - hi) ^ 2 ≠ 0 := by
        intro h0
        rw [h0] at hsq
        grind
      have he : 2 * eps / (1 - hi) ^ 2 * (1 - hi) ^ 2
          = 2 * eps := by grind
      grind
    grind
  exact ⟨key b a hb2 ha2 heps, key a b ha2 hb2 heps2⟩

/-- Sign confirmation from a centre prediction: if the
centre bounce exceeds `21/1000` (RXCJ0352 centre) and
a measurement lands within `21/1000` below it, the
measured sign is positive. Precision needed to
confirm a sign is the centre bounce itself. -/
theorem sign_confirm_of_centre {r rc eps : Rat}
    (hrc : eps < rc) (hmeas : rc - eps ≤ r) :
    0 < r := by
  grind

theorem rxcj_sign_confirm {q r : Rat}
    (hq1 : 763 / 1000 < q) (hq2 : q < 764 / 1000)
    (hmeas : bounceOf (zOf (137 / 100) q)
      - 21 / 1000 ≤ r) :
    0 < r := by
  have hc := rxcj_centre_bounce hq1 hq2
  grind

theorem a3667_sign_confirm {r : Rat}
    (hmeas : bounceOf (2722 / 1000) - 362 / 1000 ≤ r) :
    0 < r := by
  have hc := a3667_centre_bounce
  grind

end

end LeanPool.ColdFrontMeasured
