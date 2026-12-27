/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.ColdFrontMeasured.Intervals

/-!
# Sign decisiveness: exact criteria

Candidate only; bounce predicted, not measured.
Hard boxes from published errors (Vikhlinin et al.
2001, arXiv:astro-ph/0008496; Sonkamble et al. 2024,
arXiv:2404.19549, spectral errors 90 percent
confidence), not posteriors. The closed boxes are
outward-rounded rational supersets of the observational
squared-ratio sets; exact corner criteria are for those
rounded boxes, and decisive bounds cover the
observational subsets.

A sign test is decisive when every admissible point
of the box bounces with the same strict sign. Because
the bounce image of a box is exact (Intervals), the
criteria here are equivalences: decisiveness holds
exactly when the relevant corner product clears `1`,
and when it fails there is an admissible point with
the opposite or zero sign. No sufficient-condition
slack is hiding anywhere.

Headline contrast: A3667 is sign-decisive positive
under its published errors, with a wide margin.
RXCJ0352.9+1941 is not sign-decisive: admissible
interior points bounce negative, positive, and zero.
Its reflected-energy bound is decisive anyway.
-/

namespace LeanPool.ColdFrontMeasured

public section

/-- Every admissible point bounces strictly positive. -/
@[expose] def SignDecisivePos
    (clo chi qlo qhi : Rat) : Prop :=
  ∀ c q : Rat, InBox clo chi qlo qhi c q →
    0 < bounceOf (zOf c q)

/-- Every admissible point bounces strictly negative. -/
@[expose] def SignDecisiveNeg
    (clo chi qlo qhi : Rat) : Prop :=
  ∀ c q : Rat, InBox clo chi qlo qhi c q →
    bounceOf (zOf c q) < 0

/-- Positive decisiveness criterion, exact: a valid
box is sign-decisive positive iff its low corner
product exceeds `1`. Necessity is the corner point
itself; sufficiency is interval containment. -/
theorem sign_decisive_pos_iff {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    SignDecisivePos clo chi qlo qhi ↔ 1 < clo * qlo := by
  constructor
  · intro h
    have hcorner := h clo qlo
      ⟨Rat.le_refl, hc, Rat.le_refl, hq⟩
    have hz : (0 : Rat) < zOf clo qlo := by
      unfold zOf
      exact Rat.mul_pos hclo hqlo
    have hiff := (bounce_pos_iff hz).mp hcorner
    unfold zOf at hiff
    exact hiff
  · intro h c q hbox
    have hz := zOf_mem hclo hqlo hbox
    obtain ⟨hc1, hc2, hq1, hq2⟩ := hbox
    have hzpos : (0 : Rat) < zOf c q := by
      unfold zOf
      exact Rat.mul_pos (by grind) (by grind)
    exact (bounce_pos_iff hzpos).mpr (by grind)

/-- Negative decisiveness criterion, exact: a valid
box is sign-decisive negative iff its high corner
product is below `1`. -/
theorem sign_decisive_neg_iff {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    SignDecisiveNeg clo chi qlo qhi ↔ chi * qhi < 1 := by
  constructor
  · intro h
    have hcorner := h chi qhi
      ⟨hc, Rat.le_refl, hq, Rat.le_refl⟩
    have hz : (0 : Rat) < zOf chi qhi := by
      unfold zOf
      exact Rat.mul_pos (by grind) (by grind)
    have hiff := (bounce_neg_iff hz).mp hcorner
    unfold zOf at hiff
    exact hiff
  · intro h c q hbox
    have hz := zOf_mem hclo hqlo hbox
    obtain ⟨hc1, hc2, hq1, hq2⟩ := hbox
    have hzpos : (0 : Rat) < zOf c q := by
      unfold zOf
      exact Rat.mul_pos (by grind) (by grind)
    exact (bounce_neg_iff hzpos).mpr (by grind)

/-- Some admissible point bounces positive iff the
high corner clears `1`. Together with the decisiveness
criteria this separates "possible" from "forced". -/
theorem exists_pos_iff {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    (∃ c q : Rat, InBox clo chi qlo qhi c q
      ∧ 0 < bounceOf (zOf c q))
    ↔ 1 < chi * qhi := by
  constructor
  · rintro ⟨c, q, hbox, hpos⟩
    have hz := zOf_mem hclo hqlo hbox
    obtain ⟨hc1, hc2, hq1, hq2⟩ := hbox
    have hzpos : (0 : Rat) < zOf c q := by
      unfold zOf
      exact Rat.mul_pos (by grind) (by grind)
    have hiff := (bounce_pos_iff hzpos).mp hpos
    unfold zOf at hiff hz
    grind
  · intro h
    refine ⟨chi, qhi, ⟨hc, Rat.le_refl, hq, Rat.le_refl⟩,
      ?_⟩
    have hz : (0 : Rat) < zOf chi qhi := by
      unfold zOf
      exact Rat.mul_pos (by grind) (by grind)
    exact (bounce_pos_iff hz).mpr (by unfold zOf; grind)

theorem exists_neg_iff {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    (∃ c q : Rat, InBox clo chi qlo qhi c q
      ∧ bounceOf (zOf c q) < 0)
    ↔ clo * qlo < 1 := by
  constructor
  · rintro ⟨c, q, hbox, hneg⟩
    have hz := zOf_mem hclo hqlo hbox
    obtain ⟨hc1, hc2, hq1, hq2⟩ := hbox
    have hzpos : (0 : Rat) < zOf c q := by
      unfold zOf
      exact Rat.mul_pos (by grind) (by grind)
    have hiff := (bounce_neg_iff hzpos).mp hneg
    unfold zOf at hiff hz
    grind
  · intro h
    refine ⟨clo, qlo, ⟨Rat.le_refl, hc, Rat.le_refl, hq⟩,
      ?_⟩
    have hz : (0 : Rat) < zOf clo qlo := by
      unfold zOf
      exact Rat.mul_pos hclo hqlo
    exact (bounce_neg_iff hz).mpr (by unfold zOf; grind)

/-- Some admissible point bounces exactly zero iff
`1` lies in the impedance interval. The witness comes
from exactness of the product image. -/
theorem exists_zero_iff {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    (∃ c q : Rat, InBox clo chi qlo qhi c q
      ∧ bounceOf (zOf c q) = 0)
    ↔ clo * qlo ≤ 1 ∧ 1 ≤ chi * qhi := by
  constructor
  · rintro ⟨c, q, hbox, hzero⟩
    have hz := zOf_mem hclo hqlo hbox
    obtain ⟨hc1, hc2, hq1, hq2⟩ := hbox
    have hzpos : (0 : Rat) < zOf c q := by
      unfold zOf
      exact Rat.mul_pos (by grind) (by grind)
    have hiff := (bounce_zero_iff hzpos).mp hzero
    unfold zOf at hiff hz
    grind
  · rintro ⟨h1, h2⟩
    obtain ⟨c, q, hbox, hcq⟩ :=
      zOf_image_exact hclo hqlo hc hq h1 h2
    refine ⟨c, q, hbox, ?_⟩
    rw [hcq]
    unfold bounceOf; grind

/-- Box classification: every valid box is exactly one
of decisive positive, decisive negative, or
straddling (contains a zero-bounce point). The three
cases are stated with their sign behaviour, and the
corner conditions are mutually exclusive by order. -/
theorem box_trichotomy {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    (SignDecisivePos clo chi qlo qhi ∧ 1 < clo * qlo)
    ∨ (SignDecisiveNeg clo chi qlo qhi
      ∧ chi * qhi < 1)
    ∨ ((∃ c q : Rat, InBox clo chi qlo qhi c q
        ∧ bounceOf (zOf c q) = 0)
      ∧ clo * qlo ≤ 1 ∧ 1 ≤ chi * qhi) := by
  by_cases hpos : 1 < clo * qlo
  · exact Or.inl ⟨(sign_decisive_pos_iff hclo hqlo
      hc hq).mpr hpos, hpos⟩
  · by_cases hneg : chi * qhi < 1
    · exact Or.inr (Or.inl
        ⟨(sign_decisive_neg_iff hclo hqlo hc hq).mpr hneg,
          hneg⟩)
    · have h1 : clo * qlo ≤ 1 := by grind
      have h2 : 1 ≤ chi * qhi := by grind
      exact Or.inr (Or.inr
        ⟨(exists_zero_iff hclo hqlo hc hq).mpr ⟨h1, h2⟩,
          h1, h2⟩)

/-- Margin form: if the low corner clears `1` by
margin `m > 0`, every admissible bounce is at least
`m / (2 + m)`. Sign decisiveness with a stated floor,
not just a sign. -/
theorem sign_margin_lower {clo chi qlo qhi m c q : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hm : clo * qlo = 1 + m) (_hmpos : 0 < m)
    (hbox : InBox clo chi qlo qhi c q) :
    m / (2 + m) ≤ bounceOf (zOf c q) := by
  have hz := zOf_mem hclo hqlo hbox
  have hmono := bounce_mono
    (a := clo * qlo) (b := zOf c q)
    (Rat.mul_pos hclo hqlo) hz.1
  have hcorner : bounceOf (clo * qlo) = m / (2 + m) := by
    rw [hm]
    unfold bounceOf; grind
  grind

/-- Threshold form: with contrast floor `clo` fixed,
decisiveness is exactly `qlo > 1 / clo`. This is the
form precision requirements take in the next module. -/
theorem decisive_pos_iff_qlo {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    SignDecisivePos clo chi qlo qhi ↔ 1 / clo < qlo := by
  rw [sign_decisive_pos_iff hclo hqlo hc hq,
    Rat.div_lt_iff hclo]
  constructor <;> intro h <;> grind

theorem decisive_pos_iff_clo {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    SignDecisivePos clo chi qlo qhi ↔ 1 / qlo < clo := by
  rw [sign_decisive_pos_iff hclo hqlo hc hq,
    Rat.div_lt_iff hqlo]

/-- Decisiveness survives shrinking the box: better
errors cannot un-decide a decided sign. -/
theorem decisive_pos_nested
    {clo chi qlo qhi clo' chi' qlo' qhi' : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi)
    (h1 : clo ≤ clo') (h3 : qlo ≤ qlo')
    (hc' : clo' ≤ chi') (hq' : qlo' ≤ qhi')
    (hdec : SignDecisivePos clo chi qlo qhi) :
    SignDecisivePos clo' chi' qlo' qhi' := by
  have hcorner := (sign_decisive_pos_iff hclo hqlo
    hc hq).mp hdec
  have hclo' : 0 < clo' := by grind
  have hqlo' : 0 < qlo' := by grind
  apply (sign_decisive_pos_iff hclo' hqlo' hc' hq').mpr
  have m1 := Rat.mul_le_mul_of_nonneg_right h1
    (by grind : (0 : Rat) ≤ qlo)
  have m2 := Rat.mul_le_mul_of_nonneg_left h3
    (by grind : (0 : Rat) ≤ clo')
  grind

/-! ## The two fronts under published errors -/

/-- A3667 is sign-decisive positive, with low-corner
margin `1139/1000` above matching. Every admissible
point bounces above `362/1000` (Intervals). -/
theorem a3667_sign_decisive :
    SignDecisivePos (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000)
    ∧ (31 / 10 : Rat) * (69 / 100) - 1 = 1139 / 1000 := by
  constructor
  · exact (sign_decisive_pos_iff (by grind) (by grind)
      (by grind) (by grind)).mpr (by grind)
  · grind

/-- RXCJ0352 sign is not determined, with strict
interior witnesses at the single centre contrast
`137/100`: temperature factor `70/100` bounces
negative, `80/100` bounces positive, and `100/137`
sits exactly at matching. Every witness coordinate is
strictly inside the rounded box, and the three squared
temperature factors lie inside the published squared
interval `[182/395, 44/59]`, so the conclusion does
not depend on rounded endpoints or on varying the
contrast. -/
theorem rxcj_sign_not_determined :
    (∃ c q : Rat,
      InBox (132 / 100) (142 / 100) (678 / 1000)
        (864 / 1000) c q
      ∧ bounceOf (zOf c q) < 0)
    ∧ (∃ c q : Rat,
      InBox (132 / 100) (142 / 100) (678 / 1000)
        (864 / 1000) c q
      ∧ 0 < bounceOf (zOf c q))
    ∧ (∃ c q : Rat,
      InBox (132 / 100) (142 / 100) (678 / 1000)
        (864 / 1000) c q
      ∧ bounceOf (zOf c q) = 0) := by
  refine ⟨⟨137 / 100, 70 / 100, ⟨by grind, by grind,
      by grind, by grind⟩, by unfold bounceOf zOf; grind⟩,
    ⟨137 / 100, 80 / 100, ⟨by grind, by grind,
      by grind, by grind⟩, by unfold bounceOf zOf; grind⟩,
    ⟨137 / 100, 100 / 137, ⟨by grind, by grind,
      by grind, by grind⟩, by unfold bounceOf zOf; grind⟩⟩

/-- Neither decisiveness holds for RXCJ0352: the box
straddles matching. Stated through the criteria, so
it is the corner products that fail, exactly. -/
theorem rxcj_neither_decisive :
    ¬ SignDecisivePos (132 / 100) (142 / 100)
        (678 / 1000) (864 / 1000)
    ∧ ¬ SignDecisiveNeg (132 / 100) (142 / 100)
        (678 / 1000) (864 / 1000) := by
  constructor
  · rw [sign_decisive_pos_iff (by grind) (by grind)
      (by grind) (by grind)]
    grind
  · rw [sign_decisive_neg_iff (by grind) (by grind)
      (by grind) (by grind)]
    grind

/-- Energy decides where sign cannot: RXCJ0352
reflected energy is below `2601/250000` at every
admissible point, even though the sign is open.
A reflected-energy measurement at or above that bound
falsifies the box or the law regardless of sign. -/
theorem rxcj_energy_decisive {c q : Rat}
    (h : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) c q) :
    reflected (bounceOf (zOf c q)) < 2601 / 250000
    ∧ ¬ SignDecisivePos (132 / 100) (142 / 100)
        (678 / 1000) (864 / 1000) := by
  exact ⟨(rxcj_measured_tight h).2.2.1,
    rxcj_neither_decisive.1⟩

/-- Swapping regions flips a decisive sign: if a box
is decisive positive, every reciprocal ratio bounces
negative. Orientation of the front matters to phase,
not to energy. -/
theorem decisive_pos_reciprocal_neg
    {clo chi qlo qhi c q : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (_hc : clo ≤ chi) (_hq : qlo ≤ qhi)
    (hdec : SignDecisivePos clo chi qlo qhi)
    (hbox : InBox clo chi qlo qhi c q) :
    bounceOf (1 / zOf c q) < 0 := by
  have hpos := hdec c q hbox
  obtain ⟨hc1, hc2, hq1, hq2⟩ := hbox
  have hzpos : (0 : Rat) < zOf c q := by
    unfold zOf
    exact Rat.mul_pos (by grind) (by grind)
  have hrec := bounce_reciprocal (z := zOf c q)
    (by grind) (by grind)
  grind

end

end LeanPool.ColdFrontMeasured
