/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.ColdFrontMeasured.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Positive.Field

/-!
# Interval propagation: exact images, no slack

Candidate only; bounce predicted, not measured.
Published errors enter as hard boxes, not posteriors,
and confidence levels differ between the two source
papers (Vikhlinin et al. 2001, arXiv:astro-ph/0008496,
for A3667; Sonkamble et al. 2024, arXiv:2404.19549,
spectral errors 90 percent confidence, for
RXCJ0352.9+1941). Printed centres and errors are exact
decimal rationals in this model, combined independently
as symmetric closed intervals; no covariance or
confidence conversion is claimed. The rational `q`
endpoints below are rounded outward, so the closed
boxes contain the rational points satisfying the published squared-ratio
constraints. Exactness below is exactness for the rounded
rational boxes, not observational attainment.

The point of this module is exactness. A hard box for
contrast and temperature factor maps to an impedance
interval and then a bounce interval, and both images
are attained in full: every value between the
endpoints occurs at an admissible point of the box.
So the propagated intervals carry no slack from the
propagation method itself; any width in them is width
in the published errors, and shrinking the interval
requires shrinking the errors, not a cleverer bound.
That exactness is what makes the sign and precision
criteria in later modules equivalences rather than
one-way sufficient conditions.
-/

namespace LeanPool.ColdFrontMeasured

public section

open scoped Pointwise

/-- Outward-rounded lower contrast bound for A3667. -/
abbrev a3667ContrastLower : Rat := 31 / 10

/-- Outward-rounded upper contrast bound for A3667. -/
abbrev a3667ContrastUpper : Rat := 47 / 10

/-- Outward-rounded lower temperature factor for A3667. -/
abbrev a3667TemperatureLower : Rat := 69 / 100

/-- Outward-rounded upper temperature factor for A3667. -/
abbrev a3667TemperatureUpper : Rat := 767 / 1000

/-- Outward-rounded lower contrast bound for RXCJ0352. -/
abbrev rxcjContrastLower : Rat := 132 / 100

/-- Outward-rounded upper contrast bound for RXCJ0352. -/
abbrev rxcjContrastUpper : Rat := 142 / 100

/-- Outward-rounded lower temperature factor for RXCJ0352. -/
abbrev rxcjTemperatureLower : Rat := 678 / 1000

/-- Outward-rounded upper temperature factor for RXCJ0352. -/
abbrev rxcjTemperatureUpper : Rat := 864 / 1000

/-- Membership in the outward-rounded rational box for A3667. -/
abbrev InA3667Box (c q : Rat) : Prop :=
  InBox a3667ContrastLower a3667ContrastUpper a3667TemperatureLower a3667TemperatureUpper c q

/-- Membership in the outward-rounded rational box for RXCJ0352. -/
abbrev InRxcjBox (c q : Rat) : Prop :=
  InBox rxcjContrastLower rxcjContrastUpper rxcjTemperatureLower rxcjTemperatureUpper c q

/-! ## Product interval: containment and exactness -/

theorem zOf_mem {clo chi qlo qhi c q : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (h : InBox clo chi qlo qhi c q) :
    clo * qlo ≤ zOf c q ∧ zOf c q ≤ chi * qhi := by
  obtain ⟨hc1, hc2, hq1, hq2⟩ := h
  unfold zOf
  constructor
  · have m1 := Rat.mul_le_mul_of_nonneg_right hc1
      (by grind : (0 : Rat) ≤ qlo)
    have m2 := Rat.mul_le_mul_of_nonneg_left hq1
      (by grind : (0 : Rat) ≤ c)
    grind
  · have m1 := Rat.mul_le_mul_of_nonneg_right hc2
      (by grind : (0 : Rat) ≤ q)
    have m2 := Rat.mul_le_mul_of_nonneg_left hq2
      (by grind : (0 : Rat) ≤ chi)
    grind

/-- Every ratio between the corner products is attained. Mathlib's interval-product
theorem applies in the ordered multiplicative group of positive rationals. -/
theorem zOf_image_exact {clo chi qlo qhi z : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi)
    (hz1 : clo * qlo ≤ z) (hz2 : z ≤ chi * qhi) :
    ∃ c q : Rat, InBox clo chi qlo qhi c q
      ∧ zOf c q = z := by
  let lowerContrast : {c : Rat // 0 < c} := ⟨clo, hclo⟩
  let upperContrast : {c : Rat // 0 < c} := ⟨chi, lt_of_lt_of_le hclo hc⟩
  let lowerTemperature : {q : Rat // 0 < q} := ⟨qlo, hqlo⟩
  let upperTemperature : {q : Rat // 0 < q} := ⟨qhi, lt_of_lt_of_le hqlo hq⟩
  let target : {r : Rat // 0 < r} := ⟨z, lt_of_lt_of_le (mul_pos hclo hqlo) hz1⟩
  have htarget : target ∈ Set.Icc lowerContrast upperContrast *
      Set.Icc lowerTemperature upperTemperature := by
    rw [Set.Icc_mul_Icc (show lowerContrast ≤ upperContrast from hc)
      (show lowerTemperature ≤ upperTemperature from hq)]
    exact ⟨hz1, hz2⟩
  obtain ⟨c, hc, q, hq, equation⟩ := htarget
  exact ⟨c.val, q.val, ⟨hc.1, hc.2, hq.1, hq.2⟩, congrArg Subtype.val equation⟩

/-- Bounce containment: every admissible point bounces
between the corner bounces. Monotonicity alone. -/
theorem bounce_mem_box {clo chi qlo qhi c q : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (h : InBox clo chi qlo qhi c q) :
    bounceOf (clo * qlo) ≤ bounceOf (zOf c q)
    ∧ bounceOf (zOf c q) ≤ bounceOf (chi * qhi) := by
  have hz := zOf_mem hclo hqlo h
  constructor
  · exact bounce_mono (Rat.mul_pos hclo hqlo) hz.1
  · obtain ⟨hc1, hc2, hq1, hq2⟩ := h
    have hc : 0 < c := by grind
    have hq : 0 < q := by grind
    have hzpos : 0 < zOf c q := by
      unfold zOf
      exact Rat.mul_pos hc hq
    exact bounce_mono hzpos hz.2

/-- Exactness of the bounce image: the set of bounces
from a box is exactly the closed interval between the
corner bounces. Forward, the readout `zFromR` of an
interior bounce lands in the impedance interval and
`zOf_image_exact` supplies the admissible point.
This is the no-slack statement the sign criteria
rest on. -/
theorem bounce_image_exact {clo chi qlo qhi r : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    (bounceOf (clo * qlo) ≤ r
      ∧ r ≤ bounceOf (chi * qhi))
    ↔ ∃ c q : Rat, InBox clo chi qlo qhi c q
      ∧ bounceOf (zOf c q) = r := by
  constructor
  · intro hr
    have hzlo : 0 < clo * qlo := Rat.mul_pos hclo hqlo
    have hzhi : 0 < chi * qhi := by
      have h1 : 0 < chi := by grind
      have h2 : 0 < qhi := by grind
      exact Rat.mul_pos h1 h2
    obtain ⟨hz1, hz2, hzb⟩ := zFromR_mem_of_bounce_mem hzlo hzhi hr.1 hr.2
    obtain ⟨c, q, hbox, hzcq⟩ :=
      zOf_image_exact hclo hqlo hc hq hz1 hz2
    exact ⟨c, q, hbox, by rw [hzcq]; exact hzb⟩
  · rintro ⟨c, q, hbox, hr⟩
    rw [← hr]
    exact bounce_mem_box hclo hqlo hbox

/-! ## Width of the propagated interval -/

/-- Width control: bounce-interval width is at most
`2 / (zlo + 1)^2` times impedance-interval width.
Fronts near matching (`zlo` near `1`) propagate
error at up to half rate; high-contrast fronts
propagate it far more slowly. -/
theorem bounce_width_le {zlo zhi : Rat}
    (hlo : 0 < zlo) (h : zlo ≤ zhi) :
    bounceOf zhi - bounceOf zlo
      ≤ 2 * (zhi - zlo) / (zlo + 1) ^ 2 :=
  bounce_lipschitz hlo Rat.le_refl h

theorem bounce_width_pos {zlo zhi : Rat}
    (hlo : 0 < zlo) (h : zlo < zhi) :
    0 < bounceOf zhi - bounceOf zlo := by
  have hmono := bounce_strictMono hlo h
  grind

/-! ## Error propagation with the cross term kept -/

/-- Multiplicative error identity: relative errors
`u` in contrast and `v` in temperature factor combine
as `u + v + u * v` in the impedance ratio. The cross
term is exact, not a second-order afterthought. -/
theorem rel_error_identity (c0 q0 u v : Rat) :
    zOf (c0 * (1 + u)) (q0 * (1 + v))
      = zOf c0 q0 * (1 + u + v + u * v) := by
  unfold zOf; grind

theorem mul_le_upper_of_bounds {u v U V : Rat}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu1 : -U ≤ u) (hu2 : u ≤ U)
    (hv1 : -V ≤ v) (hv2 : v ≤ V) :
    u * v ≤ U * V := by
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · have m1 := Rat.mul_le_mul_of_nonneg_right hu2 hv
      have m2 := Rat.mul_le_mul_of_nonneg_left hv2 hU
      grind
    · have h1 : u * v ≤ 0 := by
        have hnn := Rat.mul_nonneg hu
          (by grind : (0 : Rat) ≤ -v)
        grind
      have h2 : (0 : Rat) ≤ U * V := Rat.mul_nonneg hU hV
      grind
  · by_cases hv : 0 ≤ v
    · have h1 : u * v ≤ 0 := by
        have hnn := Rat.mul_nonneg
          (by grind : (0 : Rat) ≤ -u) hv
        grind
      have h2 : (0 : Rat) ≤ U * V := Rat.mul_nonneg hU hV
      grind
    · have m1 : (-u) * (-v) ≤ U * (-v) :=
        Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
      have m2 : U * (-v) ≤ U * V :=
        Rat.mul_le_mul_of_nonneg_left (by grind) hU
      grind

theorem mul_le_of_bounds {u v U V : Rat}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu1 : -U ≤ u) (hu2 : u ≤ U)
    (hv1 : -V ≤ v) (hv2 : v ≤ V) :
    u * v ≤ U * V ∧ -(U * V) ≤ u * v := by
  constructor
  · exact mul_le_upper_of_bounds hU hV hu1 hu2 hv1 hv2
  · have h := mul_le_upper_of_bounds hU hV
      (u := -u) (v := v) (by grind) (by grind) hv1 hv2
    grind

/-- Relative-error bound with cross term: if contrast
and temperature factor carry relative errors bounded
by `U` and `V`, the impedance ratio's relative error
is bounded by `U + V + U * V` on both sides. Dropping
the cross term understates the bound; this is the
exact hard-box form. -/
theorem rel_error_bound {c0 q0 u v U V : Rat}
    (hz0 : 0 < zOf c0 q0) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu1 : -U ≤ u) (hu2 : u ≤ U)
    (hv1 : -V ≤ v) (hv2 : v ≤ V) :
    zOf (c0 * (1 + u)) (q0 * (1 + v)) - zOf c0 q0
      ≤ zOf c0 q0 * (U + V + U * V)
    ∧ zOf c0 q0
        - zOf (c0 * (1 + u)) (q0 * (1 + v))
      ≤ zOf c0 q0 * (U + V + U * V) := by
  rw [rel_error_identity]
  have hmul := mul_le_of_bounds hU hV hu1 hu2 hv1 hv2
  constructor
  · have h1 : zOf c0 q0 * (1 + u + v + u * v)
        - zOf c0 q0
        = zOf c0 q0 * (u + v + u * v) := by grind
    rw [h1]
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
    grind
  · have h1 : zOf c0 q0
        - zOf c0 q0 * (1 + u + v + u * v)
        = zOf c0 q0 * (-(u + v + u * v)) := by grind
    rw [h1]
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
    grind

/-- Absolute-error identity: increments `dc`, `dq`
move the ratio by `q0 * dc + c0 * dq + dc * dq`. -/
theorem abs_error_identity (c0 q0 dc dq : Rat) :
    zOf (c0 + dc) (q0 + dq) - zOf c0 q0
      = q0 * dc + c0 * dq + dc * dq := by
  unfold zOf; grind

/-! ## Nested boxes: better errors, smaller interval -/

/-- Inclusion monotonicity: a box nested inside
another propagates to a bounce interval nested inside
the other's. Improved measurements can only shrink
the prediction interval, never move it outside the
old one; this is what makes successive error bars
comparable. -/
theorem bounce_interval_nested
    {clo chi qlo qhi clo' chi' qlo' qhi' : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (h1 : clo ≤ clo') (h2 : chi' ≤ chi)
    (h3 : qlo ≤ qlo') (h4 : qhi' ≤ qhi)
    (hc' : clo' ≤ chi') (hq' : qlo' ≤ qhi') :
    bounceOf (clo * qlo) ≤ bounceOf (clo' * qlo')
    ∧ bounceOf (chi' * qhi') ≤ bounceOf (chi * qhi) := by
  have hclo' : 0 < clo' := by grind
  have hqlo' : 0 < qlo' := by grind
  constructor
  · apply bounce_mono (Rat.mul_pos hclo hqlo)
    have m1 := Rat.mul_le_mul_of_nonneg_right h1
      (by grind : (0 : Rat) ≤ qlo)
    have m2 := Rat.mul_le_mul_of_nonneg_left h3
      (by grind : (0 : Rat) ≤ clo')
    grind
  · have hchi' : 0 < chi' := by grind
    have hqhi' : 0 < qhi' := by grind
    apply bounce_mono (Rat.mul_pos hchi' hqhi')
    have m1 := Rat.mul_le_mul_of_nonneg_right h2
      (by grind : (0 : Rat) ≤ qhi')
    have m2 := Rat.mul_le_mul_of_nonneg_left h4
      (by grind : (0 : Rat) ≤ chi)
    grind

/-! ## Energy intervals -/

/-- Reflected energy on a bounce interval is bounded
by an endpoint square: the maximum is attained at an
endpoint, so the bound is exact, not an estimate. -/
theorem reflected_le_endpoint {r lo hi : Rat}
    (h1 : lo ≤ r) (h2 : r ≤ hi) :
    reflected r ≤ lo * lo ∨ reflected r ≤ hi * hi := by
  by_cases hr : 0 ≤ r
  · right
    unfold reflected
    have m1 := Rat.mul_le_mul_of_nonneg_right h2 hr
    have m2 := Rat.mul_le_mul_of_nonneg_left h2
      (by grind : (0 : Rat) ≤ hi)
    grind
  · left
    unfold reflected
    have m1 : (-r) * (-r) ≤ (-lo) * (-r) :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    have m2 : (-lo) * (-r) ≤ (-lo) * (-lo) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
    grind

theorem energy_interval_pos {r lo hi : Rat}
    (hlo : 0 ≤ lo) (h1 : lo ≤ r) (h2 : r ≤ hi) :
    lo * lo ≤ reflected r ∧ reflected r ≤ hi * hi
    ∧ 1 - hi * hi ≤ transmitted r
    ∧ transmitted r ≤ 1 - lo * lo := by
  have hr : 0 ≤ r := by grind
  have e1 : lo * lo ≤ r * r := by
    have m1 := Rat.mul_le_mul_of_nonneg_right h1 hlo
    have m2 := Rat.mul_le_mul_of_nonneg_left h1 hr
    grind
  have e2 : r * r ≤ hi * hi := by
    have m1 := Rat.mul_le_mul_of_nonneg_right h2 hr
    have m2 := Rat.mul_le_mul_of_nonneg_left h2
      (by grind : (0 : Rat) ≤ hi)
    grind
  unfold reflected transmitted
  refine ⟨e1, e2, by grind, by grind⟩

/-! ## The two fronts: published boxes, tight brackets

A3667 (Vikhlinin, Markevitch & Murray 2001,
arXiv:astro-ph/0008496): density jump `3.9 ± 0.8`,
temperature drop factor `1.9 ± 0.2`, so contrast in
`[31/10, 47/10]`, `q^2` in `[10/21, 10/17]`, and the
strict rational bracket `69/100 < q < 767/1000`.
The lower endpoint is rounded down and the upper
endpoint rounded up: `(69/100)^2 < 10/21` and
`10/17 < (767/1000)^2`, so neither closed-box `q`
endpoint is observationally allowed by the published
squared interval. The exact rounded-box impedance top
is `47/10 * 767/1000 = 36049/10000`; `3619/1000` is a
valid but looser upper bound, not the box top.
Bounce in `(362/1000, 566/1000)` on the superset box.

RXCJ0352.9+1941 (Sonkamble et al. 2024,
arXiv:2404.19549): density jump `1.37 ± 0.05`,
temperatures `2.01 ± 0.19` keV inside,
`3.45 ± 0.50` keV outside (spectral errors 90 percent
confidence), so contrast in `[132/100, 142/100]`,
`q^2` in `[182/395, 44/59]`, and the strict outward
bracket `678/1000 < q < 864/1000`; again neither
closed-box `q` endpoint satisfies the published
squared interval. Bounce in `(-56/1000, 102/1000)`
on the superset box.

These brackets are tighter than the rounded
`(36/100, 57/100)` and `(-7/100, 11/100)` used in the
companion BounceInterface extension; the tightening
is arithmetic, not new data. -/

theorem a3667_q_bracket {q : Rat} (hq : 0 < q)
    (h1 : 10 / 21 ≤ q ^ 2) (h2 : q ^ 2 ≤ 10 / 17) :
    69 / 100 < q ∧ q < 767 / 1000 :=
  q_bracket_of_sq hq (by grind) (by grind)
    (by grind) h1 h2 (by grind)

theorem rxcj_q_bracket {q : Rat} (hq : 0 < q)
    (h1 : 182 / 395 ≤ q ^ 2) (h2 : q ^ 2 ≤ 44 / 59) :
    678 / 1000 < q ∧ q < 864 / 1000 :=
  q_bracket_of_sq hq (by grind) (by grind)
    (by grind) h1 h2 (by grind)

/-- Rounded-box endpoints are not observational
endpoints. For A3667, `(69/100)^2` is below the
published squared-ratio floor `10/21`, so `69/100`
itself is not allowed by the published interval; the
upper endpoint square is likewise above `10/17`.
The same outward rounding holds for RXCJ0352. The
exact A3667 rounded-box impedance top is
`36049/10000`, and `3619/1000` is only a looser valid
upper bound. Closed-box exactness and corner
attainment therefore describe the rounded rational
superset, while bounds over it still cover the
rational observational subset. -/
theorem rounded_box_endpoints_not_observational :
    (69 / 100 : Rat) ^ 2 < 10 / 21
    ∧ (10 / 17 : Rat) < (767 / 1000) ^ 2
    ∧ (678 / 1000 : Rat) ^ 2 < 182 / 395
    ∧ (44 / 59 : Rat) < (864 / 1000) ^ 2
    ∧ (47 / 10 : Rat) * (767 / 1000) = 36049 / 10000
    ∧ (36049 / 10000 : Rat) < 3619 / 1000 := by
  refine ⟨by grind, by grind, by grind, by grind,
    by grind, by grind⟩

/-- A3667 rounded superset box derived from the
published centre and errors, not from chosen
endpoints: contrast `39/10 ± 8/10`, drop factor
`19/10 ± 2/10`, `q^2 = 1 / f`. The conclusion uses
the closed outward-rounded `q` bracket; the strict
bracket in `a3667_q_bracket` is the observational
statement. -/
theorem a3667_box_from_published {c q f : Rat}
    (hq : 0 < q) (hqsq : q ^ 2 = 1 / f)
    (hc1 : 39 / 10 - 8 / 10 ≤ c)
    (hc2 : c ≤ 39 / 10 + 8 / 10)
    (hf1 : 19 / 10 - 2 / 10 ≤ f)
    (hf2 : f ≤ 19 / 10 + 2 / 10) :
    InA3667Box c q := by
  have hdrop := drop_factor_box (f := f) (a := 17 / 10)
    (b := 21 / 10) (by grind) (by grind) (by grind)
  have hqb := a3667_q_bracket hq
    (by rw [hqsq]; grind) (by rw [hqsq]; grind)
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- RXCJ0352 rounded superset box derived from the
published centre and errors: contrast
`137/100 ± 5/100`, inside temperature
`201/100 ± 19/100` keV, outside `345/100 ± 50/100`
keV, `q^2 = T_in / T_out`. Spectral errors are
90 percent confidence in the source; the box does not
upgrade them, and its closed `q` endpoints are
outward rounding, not observational endpoints. -/
theorem rxcj_box_from_published {c q tin tout : Rat}
    (hq : 0 < q) (hqsq : q ^ 2 = tin / tout)
    (hc1 : 137 / 100 - 5 / 100 ≤ c)
    (hc2 : c ≤ 137 / 100 + 5 / 100)
    (ht1 : 201 / 100 - 19 / 100 ≤ tin)
    (ht2 : tin ≤ 201 / 100 + 19 / 100)
    (ho1 : 345 / 100 - 50 / 100 ≤ tout)
    (ho2 : tout ≤ 345 / 100 + 50 / 100) :
    InRxcjBox c q := by
  have htemp := temp_ratio_box (tin := tin) (tout := tout) (a := 182 / 100)
    (b := 220 / 100) (c := 295 / 100) (d := 395 / 100)
    (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind)
  have hqb := rxcj_q_bracket hq
    (by rw [hqsq]; grind) (by rw [hqsq]; grind)
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- A3667 under published errors, tight form on the
closed rounded superset box: bounce in
`(362/1000, 566/1000)`, reflected energy in
`(131/1000, 321/1000)`, transmitted in
`(679/1000, 869/1000)`. The bounds cover the
rational observational subset; rounded-box corners are not
claimed observationally attained. Conditional on the
box; bounce predicted, not measured. -/
theorem a3667_measured_tight {c q : Rat}
    (h : InA3667Box c q) :
    362 / 1000 < bounceOf (zOf c q)
    ∧ bounceOf (zOf c q) < 566 / 1000
    ∧ 131 / 1000 < reflected (bounceOf (zOf c q))
    ∧ reflected (bounceOf (zOf c q)) < 321 / 1000
    ∧ 679 / 1000 < transmitted (bounceOf (zOf c q))
    ∧ transmitted (bounceOf (zOf c q)) < 869 / 1000 := by
  have hmem := bounce_mem_box (by grind) (by grind) h
  have hlo : (362 : Rat) / 1000
      < bounceOf (a3667ContrastLower * a3667TemperatureLower) := by
    unfold bounceOf; grind
  have hhi : bounceOf (a3667ContrastUpper * a3667TemperatureUpper)
      < 566 / 1000 := by
    unfold bounceOf; grind
  have hr1 : 362 / 1000 < bounceOf (zOf c q) := by grind
  have hr2 : bounceOf (zOf c q) < 566 / 1000 := by grind
  have he := energy_interval_pos (r := bounceOf (zOf c q)) (lo := 362 / 1000)
    (hi := 566 / 1000) (by grind) (by grind) (by grind)
  refine ⟨hr1, hr2, by grind, by grind, by grind,
    by grind⟩

/-- RXCJ0352 under published errors, tight form on
the closed rounded superset box: bounce in
`(-56/1000, 102/1000)`, reflected energy below
`2601/250000`, transmitted above `247399/250000`.
The bounds cover the rational observational subset; rounded-box
corners are not claimed observationally attained. The
sign is not decided (see SignDecisiveness); the energy
bound is. -/
theorem rxcj_measured_tight {c q : Rat}
    (h : InRxcjBox c q) :
    -56 / 1000 < bounceOf (zOf c q)
    ∧ bounceOf (zOf c q) < 102 / 1000
    ∧ reflected (bounceOf (zOf c q)) < 2601 / 250000
    ∧ 247399 / 250000
        < transmitted (bounceOf (zOf c q)) := by
  have hmem := bounce_mem_box (by grind) (by grind) h
  have hlo : (-56 : Rat) / 1000
      < bounceOf (rxcjContrastLower * rxcjTemperatureLower) := by
    unfold bounceOf; grind
  have hhi : bounceOf (rxcjContrastUpper * rxcjTemperatureUpper)
      < 102 / 1000 := by
    unfold bounceOf; grind
  have hr1 : -56 / 1000 < bounceOf (zOf c q) := by grind
  have hr2 : bounceOf (zOf c q) < 102 / 1000 := by grind
  have hsum := energy_sum (bounceOf (zOf c q))
  have hrefl : reflected (bounceOf (zOf c q))
      < 2601 / 250000 := by
    unfold reflected
    by_cases hsign : 0 ≤ bounceOf (zOf c q)
    · by_cases hz : bounceOf (zOf c q) = 0
      · rw [hz]; grind
      · have hpos : 0 < bounceOf (zOf c q) := by grind
        have m1 := Rat.mul_lt_mul_of_pos_right hr2 hpos
        have m2 := Rat.mul_lt_mul_of_pos_left hr2
          (by grind : (0 : Rat) < 102 / 1000)
        grind
    · have hneg : 0 < -bounceOf (zOf c q) := by grind
      have hlt : -bounceOf (zOf c q) < 102 / 1000 := by
        grind
      have m1 := Rat.mul_lt_mul_of_pos_right hlt hneg
      have m2 := Rat.mul_lt_mul_of_pos_left hlt
        (by grind : (0 : Rat) < 102 / 1000)
      grind
  refine ⟨hr1, hr2, hrefl, by grind⟩

/-- Any two admissible A3667 bounces differ by less
than `204/1000`; any two admissible RXCJ0352 bounces
by less than `158/1000`. A measurement resolving
inside a box must beat these widths. -/
theorem measured_bounce_spread
    {c1 q1 c2 q2 c3 q3 c4 q4 : Rat}
    (hA1 : InA3667Box c1 q1)
    (hA2 : InA3667Box c2 q2)
    (hX1 : InRxcjBox c3 q3)
    (hX2 : InRxcjBox c4 q4) :
    bounceOf (zOf c1 q1) - bounceOf (zOf c2 q2)
      < 204 / 1000
    ∧ bounceOf (zOf c3 q3) - bounceOf (zOf c4 q4)
      < 158 / 1000 := by
  have hA1' := a3667_measured_tight hA1
  have hA2' := a3667_measured_tight hA2
  have hX1' := rxcj_measured_tight hX1
  have hX2' := rxcj_measured_tight hX2
  constructor <;> grind

/-! ## Declared centres

Centre values are declared inputs for orientation;
the box statements above are the measurement claims.
The illustrative A3667 centre ratio `2722/1000` (sharp
bounce about `0.463`) is not derived here from the
published A3667 centres. For RXCJ0352, the published
centre contrast is `137/100` and the centre squared
temperature ratio is `(201/100) / (345/100) =
201/345`. No rational `q` has `q^2 = 201/345`, so no
theorem assumes that unsatisfiable rational equation.
Instead every downstream centre statement assumes the
certified rational bracket `763/1000 < q < 764/1000`,
whose endpoint squares straddle `201/345`; the bracket
is satisfiable over `Rat`, for example by
`1527/2000`. Centre bounce is about `0.022`. -/

/-- Certified, satisfiable RXCJ0352 centre bracket:
the endpoint squares straddle the published centre
squared ratio `201/345`, and a rational point lies
strictly inside. This replaces any exact rational
centre equation `q^2 = 201/345`, which is
unsatisfiable over `Rat`. -/
theorem rxcj_centre_bracket_certified :
    (763 / 1000 : Rat) ^ 2 < 201 / 345
    ∧ (201 / 345 : Rat) < (764 / 1000) ^ 2
    ∧ ∃ q : Rat, 763 / 1000 < q ∧ q < 764 / 1000 := by
  refine ⟨by grind, by grind, 1527 / 2000, by grind,
    by grind⟩

theorem a3667_centre_bounce :
    462 / 1000 < bounceOf (2722 / 1000)
    ∧ bounceOf (2722 / 1000) < 463 / 1000 := by
  constructor <;> unfold bounceOf <;> grind

theorem rxcj_centre_bounce {q : Rat}
    (hq1 : 763 / 1000 < q) (hq2 : q < 764 / 1000) :
    21 / 1000 < bounceOf (zOf (137 / 100) q)
    ∧ bounceOf (zOf (137 / 100) q) < 23 / 1000 := by
  have hmem := bounce_mem_box (c := 137 / 100) (q := q)
    (clo := 137 / 100) (chi := 137 / 100)
    (qlo := 763 / 1000) (qhi := 764 / 1000)
    (by grind) (by grind)
    ⟨Rat.le_refl, Rat.le_refl, by grind, by grind⟩
  have hlo : (21 : Rat) / 1000
      < bounceOf (137 / 100 * (763 / 1000)) := by
    unfold bounceOf; grind
  have hhi : bounceOf (137 / 100 * (764 / 1000))
      < 23 / 1000 := by
    unfold bounceOf; grind
  constructor <;> grind

end

end LeanPool.ColdFrontMeasured
