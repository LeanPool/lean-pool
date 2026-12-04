/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.C112DRE11Data

/-! A genuine all-real-budget bound. Endpoint inequalities are proved by exact
rational normalization; no endpoint conclusion or whole-interval inequality is
assumed. The finite cut partition is used only to select useful upper lines;
no active-line or intersection-completeness assertion is required. -/

@[expose] public section

namespace C112DRE11

private theorem affine_gap_on_interval (i j : Fin 4) {a b R : ℝ}
    (ha : a ≤ R) (hb : R ≤ b)
    (hga : nativeExactMinimumGap ≤ lowerChord i a - upperLine j a)
    (hgb : nativeExactMinimumGap ≤ lowerChord i b - upperLine j b) :
    nativeExactMinimumGap ≤ lowerChord i R - upperLine j R := by
  unfold lowerChord upperLine at *
  by_cases hm : 0 ≤ lowerSlope i - upperSlope j
  · have hs := mul_le_mul_of_nonneg_left ha hm
    nlinarith
  · have hs := mul_le_mul_of_nonpos_left hb (le_of_not_ge hm)
    nlinarith

private theorem interval_gap_0 {R : ℝ} (ha : cut 0 ≤ R)
    (hb : R ≤ cut 1) :
    nativeExactMinimumGap ≤ lowerChord 0 R - upperLine 0 R := by
  apply affine_gap_on_interval 0 0 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

private theorem interval_gap_1 {R : ℝ} (ha : cut 1 ≤ R)
    (hb : R ≤ cut 2) :
    nativeExactMinimumGap ≤ lowerChord 1 R - upperLine 0 R := by
  apply affine_gap_on_interval 1 0 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

private theorem interval_gap_2 {R : ℝ} (ha : cut 2 ≤ R)
    (hb : R ≤ cut 3) :
    nativeExactMinimumGap ≤ lowerChord 1 R - upperLine 1 R := by
  apply affine_gap_on_interval 1 1 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

private theorem interval_gap_3 {R : ℝ} (ha : cut 3 ≤ R)
    (hb : R ≤ cut 4) :
    nativeExactMinimumGap ≤ lowerChord 1 R - upperLine 1 R := by
  apply affine_gap_on_interval 1 1 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

private theorem interval_gap_4 {R : ℝ} (ha : cut 4 ≤ R)
    (hb : R ≤ cut 5) :
    nativeExactMinimumGap ≤ lowerChord 2 R - upperLine 1 R := by
  apply affine_gap_on_interval 2 1 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

private theorem interval_gap_5 {R : ℝ} (ha : cut 5 ≤ R)
    (hb : R ≤ cut 6) :
    nativeExactMinimumGap ≤ lowerChord 2 R - upperLine 1 R := by
  apply affine_gap_on_interval 2 1 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

private theorem interval_gap_6 {R : ℝ} (ha : cut 6 ≤ R)
    (hb : R ≤ cut 7) :
    nativeExactMinimumGap ≤ lowerChord 3 R - upperLine 1 R := by
  apply affine_gap_on_interval 3 1 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

private theorem interval_gap_7 {R : ℝ} (ha : cut 7 ≤ R)
    (hb : R ≤ cut 8) :
    nativeExactMinimumGap ≤ lowerChord 3 R - upperLine 2 R := by
  apply affine_gap_on_interval 3 2 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

private theorem interval_gap_8 {R : ℝ} (ha : cut 8 ≤ R)
    (hb : R ≤ cut 9) :
    nativeExactMinimumGap ≤ lowerChord 3 R - upperLine 2 R := by
  apply affine_gap_on_interval 3 2 ha hb <;>
    norm_num [nativeExactMinimumGap, lowerChord, upperLine, lowerSlope,
      lowerIntercept, upperSlope, upperIntercept, cut]

/-- The exact native scalar gap holds for every real R in the entire interval.
The proof selects one native upper line on each of nine covering intervals. -/
theorem uniform_exact_lower_sub_upper (R : ℝ) (h10 : 10 ≤ R) (h30 : R ≤ 30) :
    nativeExactMinimumGap ≤ lowerEnvelope R - upperEnvelope R := by
  by_cases h1 : R ≤ cut 1
  · have hg := interval_gap_0 (by simpa [cut] using h10) h1
    have hL := lowerEnvelope_eq_chord0 (by simpa [cut] using h1)
    have hU := upperEnvelope_le_line 0 R
    rw [hL]
    linarith
  by_cases h2 : R ≤ cut 2
  · have hg := interval_gap_1 (le_of_lt (lt_of_not_ge h1)) h2
    have ha : 12 ≤ R := by have := le_of_lt (lt_of_not_ge h1); simpa [cut] using this
    have hb : R ≤ 20 := le_trans h2 (by norm_num [cut])
    have hL := lowerEnvelope_eq_chord1 ha hb
    have hU := upperEnvelope_le_line 0 R
    rw [hL]
    linarith
  by_cases h3 : R ≤ cut 3
  · have hg := interval_gap_2 (le_of_lt (lt_of_not_ge h2)) h3
    have ha : 12 ≤ R := by have := le_of_lt (lt_of_not_ge h1); simpa [cut] using this
    have hb : R ≤ 20 := le_trans h3 (by norm_num [cut])
    have hL := lowerEnvelope_eq_chord1 ha hb
    have hU := upperEnvelope_le_line 1 R
    rw [hL]
    linarith
  by_cases h4 : R ≤ cut 4
  · have hg := interval_gap_3 (le_of_lt (lt_of_not_ge h3)) h4
    have ha : 12 ≤ R := by have := le_of_lt (lt_of_not_ge h1); simpa [cut] using this
    have hb : R ≤ 20 := by simpa [cut] using h4
    have hL := lowerEnvelope_eq_chord1 ha hb
    have hU := upperEnvelope_le_line 1 R
    rw [hL]
    linarith
  by_cases h5 : R ≤ cut 5
  · have hg := interval_gap_4 (le_of_lt (lt_of_not_ge h4)) h5
    have ha : 20 ≤ R := by have := le_of_lt (lt_of_not_ge h4); simpa [cut] using this
    have hb : R ≤ 25 := le_trans h5 (by norm_num [cut])
    have hL := lowerEnvelope_eq_chord2 ha hb
    have hU := upperEnvelope_le_line 1 R
    rw [hL]
    linarith
  by_cases h6 : R ≤ cut 6
  · have hg := interval_gap_5 (le_of_lt (lt_of_not_ge h5)) h6
    have ha : 20 ≤ R := by have := le_of_lt (lt_of_not_ge h4); simpa [cut] using this
    have hb : R ≤ 25 := by simpa [cut] using h6
    have hL := lowerEnvelope_eq_chord2 ha hb
    have hU := upperEnvelope_le_line 1 R
    rw [hL]
    linarith
  by_cases h7 : R ≤ cut 7
  · have hg := interval_gap_6 (le_of_lt (lt_of_not_ge h6)) h7
    have ha : 25 ≤ R := by have := le_of_lt (lt_of_not_ge h6); simpa [cut] using this
    have hL := lowerEnvelope_eq_chord3 ha
    have hU := upperEnvelope_le_line 1 R
    rw [hL]
    linarith
  by_cases h8 : R ≤ cut 8
  · have hg := interval_gap_7 (le_of_lt (lt_of_not_ge h7)) h8
    have ha : 25 ≤ R := by have := le_of_lt (lt_of_not_ge h6); simpa [cut] using this
    have hL := lowerEnvelope_eq_chord3 ha
    have hU := upperEnvelope_le_line 2 R
    rw [hL]
    linarith
  have hg := interval_gap_8 (le_of_lt (lt_of_not_ge h8)) (by simpa [cut] using h30)
  have ha : 25 ≤ R := by have := le_of_lt (lt_of_not_ge h6); simpa [cut] using this
  have hL := lowerEnvelope_eq_chord3 ha
  have hU := upperEnvelope_le_line 2 R
  rw [hL]
  linarith

/-- The exact scalar minimum is attained at the right endpoint. -/
theorem endpoint_30_exact_gap :
    lowerEnvelope 30 - upperEnvelope 30 = nativeExactMinimumGap := by
  norm_num [lowerEnvelope, lowerChord, upperEnvelope, upperLine, lowerSlope,
    lowerIntercept, upperSlope, upperIntercept, nativeExactMinimumGap]

theorem advertisedGap_le_exactMinimum : advertisedGap ≤ nativeExactMinimumGap := by
  norm_num [advertisedGap, nativeExactMinimumGap]

/-- The advertised decimal is interpreted exactly as 23249657352383 / 10^18. -/
theorem uniform_lower_sub_upper (R : ℝ) (h10 : 10 ≤ R) (h30 : R ≤ 30) :
    advertisedGap ≤ lowerEnvelope R - upperEnvelope R :=
  advertisedGap_le_exactMinimum.trans (uniform_exact_lower_sub_upper R h10 h30)

end C112DRE11
