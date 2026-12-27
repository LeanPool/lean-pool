/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedBinodal.Gap

/-!
# Prepared binodal: integer thresholds and the metastable band

Candidate only. Claims only what is proved below.

The exact threshold `3 * (y - 361)^4 >= 19^8` has integer
form: `3 * 274^4 < 19^8 < 3 * 275^4`, proved by exact
integer arithmetic. Hence the supporting line exists for
`y <= 86` and for `y >= 636`, and fails for
`87 <= y <= 635`. The spinodal region of merged
`PreparedStability`, where `compFpp y > 0`, is
`y <= 177` or `y >= 545` at integer bounds. The binodal
region is strictly smaller: the bands `87..177` and
`545..635` are locally convex but globally unsupported.
Local convexity does not imply global stability; the
reflected-density competitor beats the tangent line there.
The boundary densities `177` and `545` reflect to each
other and are explicit metastable examples with exact
negative reflected gap.

The integers `274`, `275`, `86`, `636` are derived bounds
proved below, not added model numbers.
-/

namespace LeanPool.PreparedBinodal

public section

open LeanPool.PreparedStability

/-! ## Integer threshold arithmetic -/

/-- Exact integer sandwich for the binodal threshold:
`3 * 274^4 = 16909217328 < 19^8 = 16983563041
< 17157421875 = 3 * 275^4`. -/
theorem integer_sandwich :
    3 * (274 : Rat) ^ 4 < 19 ^ 8
    ∧ (19 : Rat) ^ 8 < 3 * 275 ^ 4 := by
  constructor <;> grind

/-- Far densities clear the threshold: `|y - 361| >= 275`
implies `19^8 < 3 * (y - 361)^4`, strictly. -/
theorem threshold_of_far (y : Rat)
    (h : 275 ≤ y - 361 ∨ y - 361 ≤ -275) :
    19 ^ 8 < 3 * (y - 361) ^ 4 := by
  have h4 : (275 : Rat) ^ 4 ≤ (y - 361) ^ 4 := by
    rcases h with h | h
    · exact pow4_mono_bin (by grind) h
    · have h' : (275 : Rat) ≤ -(y - 361) := by grind
      have hmono := pow4_mono_bin (by grind : (0 : Rat) ≤ 275) h'
      rwa [neg_pow4_bin] at hmono
  have hsand := integer_sandwich.2
  grind

/-- Near densities miss the threshold: `|y - 361| <= 274`
implies `3 * (y - 361)^4 < 19^8`, strictly. -/
theorem below_of_near (y : Rat)
    (h1 : -274 ≤ y - 361) (h2 : y - 361 ≤ 274) :
    3 * (y - 361) ^ 4 < 19 ^ 8 := by
  have h4 : (y - 361) ^ 4 ≤ (274 : Rat) ^ 4 := by
    by_cases hc : 0 ≤ y - 361
    · exact pow4_mono_bin hc h2
    · have h' : -(y - 361) ≤ 274 := by grind
      have hnn : (0 : Rat) ≤ -(y - 361) := by grind
      have hmono := pow4_mono_bin hnn h'
      rwa [neg_pow4_bin] at hmono
  have hsand := integer_sandwich.1
  grind

/-! ## Integer regions -/

/-- Supporting line in the integer stable region:
`y <= 86` or `y >= 636`. This discharges the
`PreparedStability` supporting-line hypothesis
unconditionally there, with slope `compFp y`. -/
theorem supporting_integer_region (S0 y : Rat)
    (h : y ≤ 86 ∨ 636 ≤ y) :
    SupportingAt S0 y := by
  apply supporting_of_threshold
  have hfar := threshold_of_far y (by rcases h with h | h <;> grind)
  grind

/-- No supporting tangent line in the integer middle
region `87 <= y <= 635`. -/
theorem not_supporting_integer_middle (S0 y : Rat)
    (h1 : 87 ≤ y) (h2 : y ≤ 635) :
    ¬ SupportingAt S0 y :=
  not_supporting_of_below S0 y (below_of_near y (by grind) (by grind))

/-- Integer thresholds as one statement: the exact integer
sandwich, supporting outside `86..636`, failure inside
`87..635`. The boundary integers are sharp at integer
resolution: `86` and `636` support, `87` and `635` do
not. -/
theorem integer_thresholds :
    (3 * (274 : Rat) ^ 4 < 19 ^ 8
      ∧ (19 : Rat) ^ 8 < 3 * 275 ^ 4)
    ∧ (∀ S0 y : Rat, y ≤ 86 ∨ 636 ≤ y → SupportingAt S0 y)
    ∧ (∀ S0 y : Rat, 87 ≤ y → y ≤ 635 → ¬ SupportingAt S0 y) :=
  ⟨integer_sandwich, supporting_integer_region,
    not_supporting_integer_middle⟩

/-- Sharpness at the four boundary integers. -/
theorem boundary_integers (S0 : Rat) :
    SupportingAt S0 86 ∧ SupportingAt S0 636
    ∧ ¬ SupportingAt S0 87 ∧ ¬ SupportingAt S0 635 :=
  ⟨supporting_integer_region S0 86 (by grind),
    supporting_integer_region S0 636 (by grind),
    not_supporting_integer_middle S0 87 (by grind) (by grind),
    not_supporting_integer_middle S0 635 (by grind) (by grind)⟩

/-! ## Spinodal versus binodal -/

/-- Local convexity in the spinodal integer region, from
`PreparedStability`: `compFpp y > 0` for `y <= 177` and
for `y >= 545`. Restated here only to separate it from
the binodal region; the proof is imported. -/
theorem spinodal_convex (y : Rat) (h : y ≤ 177 ∨ 545 ≤ y) :
    0 < compFpp y := by
  rcases h with h | h
  · exact compFpp_pos_low h
  · exact compFpp_pos_high h

/-- Binodal strictly outside spinodal: in the bands
`87..177` and `545..635` the energy is locally convex
(`compFpp y > 0`, imported from `PreparedStability`) yet
no supporting tangent line exists. These are metastable
bands: splitting-stable locally, beaten globally by the
reflected-density competitor. -/
theorem spinodal_binodal_separation (S0 y : Rat)
    (h : (87 ≤ y ∧ y ≤ 177) ∨ (545 ≤ y ∧ y ≤ 635)) :
    0 < compFpp y ∧ ¬ SupportingAt S0 y := by
  constructor
  · apply spinodal_convex
    rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inl h2
    · exact Or.inr h1
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact not_supporting_integer_middle S0 y h1 (by grind)
    · exact not_supporting_integer_middle S0 y (by grind) h2

/-- The metastable bands are nonempty and contain the
spinodal boundary densities themselves. -/
theorem metastable_bands_nonempty (S0 : Rat) :
    (0 < compFpp 177 ∧ ¬ SupportingAt S0 177)
    ∧ (0 < compFpp 545 ∧ ¬ SupportingAt S0 545) :=
  ⟨spinodal_binodal_separation S0 177 (by grind),
    spinodal_binodal_separation S0 545 (by grind)⟩

/-! ## Metastable examples, exact -/

/-- Explicit metastable examples. Densities `177` and
`545` reflect to each other, both are locally convex, and
the reflected tangent gap at each is the exact negative
rational `-458575350058048 / 16983563041`. A supporting
line at either density is refuted by the other. -/
theorem metastable_examples (S0 : Rat) :
    0 < compFpp 177 ∧ 0 < compFpp 545
    ∧ tangentGap S0 545 177
        = -458575350058048 / 16983563041
    ∧ tangentGap S0 177 545
        = -458575350058048 / 16983563041
    ∧ ¬ SupportingAt S0 177 ∧ ¬ SupportingAt S0 545 := by
  have h177 := spinodal_binodal_separation S0 177 (by grind)
  have h545 := spinodal_binodal_separation S0 545 (by grind)
  refine ⟨h177.1, h545.1, ?_, ?_, h177.2, h545.2⟩
  · rw [show (545 : Rat) = 722 - 177 by grind,
      reflected_gap_exact]
    grind
  · rw [show (177 : Rat) = 722 - 545 by grind,
      reflected_gap_exact]
    grind

/-- The metastable gap values are negative, stated
separately so the sign does not rest on reading the
fraction. -/
theorem metastable_gap_neg (S0 : Rat) :
    tangentGap S0 545 177 < 0 ∧ tangentGap S0 177 545 < 0 := by
  have h := metastable_examples S0
  constructor
  · rw [h.2.2.1]; grind
  · rw [h.2.2.2.1]; grind

/-! ## No supporting slope at all in the middle -/

/-- Upper bound for the bracket near the tangent point.
For `|x - y| <= 1` the bracket is at most an explicit
nonnegative quantity depending only on `y`. This bounds
the quadratic term in the slope-gap identity so a small
step against any wrong slope beats it. -/
theorem gapBracket_le_near (x y : Rat)
    (h1 : -1 ≤ x - y) (h2 : x - y ≤ 1) :
    gapBracket x y
      ≤ (2 * (4 * (y - 361) ^ 2 + 1)
          * (4 * (y - 361) ^ 2 + 2) + 3 * (y - 361) ^ 4)
        / (4 * 19 ^ 8) := by
  unfold gapBracket
  have ht2 : (x - y) ^ 2 ≤ 1 := by
    have hnn1 : 0 ≤ (1 - (x - y)) * (1 + (x - y)) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have hA : ((x - 361) + (y - 361)) ^ 2
      ≤ 2 * (4 * (y - 361) ^ 2 + 1) := by
    have hnn : 0 ≤ ((x - y) - 2 * (y - 361)) ^ 2 :=
      by have h := sq_nonneg' ((x - y) - 2 * (y - 361)); grind
    grind
  have hB : (x - 361) ^ 2 + 2 * (y - 361) ^ 2
      ≤ 4 * (y - 361) ^ 2 + 2 := by
    have hnn : 0 ≤ ((x - y) - (y - 361)) ^ 2 :=
      by have h := sq_nonneg' ((x - y) - (y - 361)); grind
    grind
  have hAnn : 0 ≤ ((x - 361) + (y - 361)) ^ 2 :=
    by have h := sq_nonneg' ((x - 361) + (y - 361)); grind
  have hBnn : 0 ≤ (x - 361) ^ 2 + 2 * (y - 361) ^ 2 := by
    have h1' := sq_nonneg' (x - 361)
    have h2' := sq_nonneg' (y - 361)
    grind
  have hprod : ((x - 361) + (y - 361)) ^ 2
        * ((x - 361) ^ 2 + 2 * (y - 361) ^ 2)
      ≤ 2 * (4 * (y - 361) ^ 2 + 1)
        * (4 * (y - 361) ^ 2 + 2) := by
    have step1 := Rat.mul_le_mul_of_nonneg_right hB hAnn
    have step2 := Rat.mul_le_mul_of_nonneg_left hA
      (show (0 : Rat) ≤ 4 * (y - 361) ^ 2 + 2 by
        have := sq_nonneg' (y - 361); grind)
    grind
  have hden : (0 : Rat) < 4 * 19 ^ 8 := by grind
  have hdiv : (((x - 361) + (y - 361)) ^ 2
        * ((x - 361) ^ 2 + 2 * (y - 361) ^ 2)
      + 3 * (y - 361) ^ 4) / (4 * 19 ^ 8)
      ≤ (2 * (4 * (y - 361) ^ 2 + 1)
          * (4 * (y - 361) ^ 2 + 2) + 3 * (y - 361) ^ 4)
        / (4 * 19 ^ 8) := by
    exact div_le_div_bin (by grind) hden
  grind

/-- Explicit nonnegative upper bound for the bracket near
the tangent point, depending only on `y`. -/
@[expose] def bracketBound (y : Rat) : Rat :=
  (2 * (4 * (y - 361) ^ 2 + 1) * (4 * (y - 361) ^ 2 + 2)
    + 3 * (y - 361) ^ 4) / (4 * 19 ^ 8)

theorem bracketBound_nonneg (y : Rat) :
    0 ≤ bracketBound y := by
  unfold bracketBound
  have hden : (0 : Rat) < 4 * 19 ^ 8 := by grind
  have hnum : (0 : Rat) ≤ 2 * (4 * (y - 361) ^ 2 + 1)
        * (4 * (y - 361) ^ 2 + 2) + 3 * (y - 361) ^ 4 := by
    have h2 := sq_nonneg' (y - 361)
    have h4 := pow4_nonneg_bin (y - 361)
    have hprod : 0 ≤ 2 * (4 * (y - 361) ^ 2 + 1)
        * (4 * (y - 361) ^ 2 + 2) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind))
        (by grind)
    grind
  have hdiv := div_le_div_bin (a := 0)
    (b := 2 * (4 * (y - 361) ^ 2 + 1) * (4 * (y - 361) ^ 2 + 2)
      + 3 * (y - 361) ^ 4) hnum hden
  have hz : (0 : Rat) / (4 * 19 ^ 8) = 0 := by grind
  rw [hz] at hdiv
  exact hdiv

theorem gapBracket_le_bound (x y : Rat)
    (h1 : -1 ≤ x - y) (h2 : x - y ≤ 1) :
    gapBracket x y ≤ bracketBound y :=
  gapBracket_le_near x y h1 h2

/-- Small-step lemma, positive slope error: if the bracket
is at most `M`, a step `t = -d / (M + d + 1)` in
`[-1, 0]` makes `t^2 * B + d * t` strictly negative. The
linear term beats the bounded quadratic term. -/
theorem small_step_neg_pos {M d : Rat} (hM : 0 ≤ M)
    (hd : 0 < d) :
    ∃ t : Rat, -1 ≤ t ∧ t ≤ 0
      ∧ ∀ B : Rat, B ≤ M → t ^ 2 * B + d * t < 0 := by
  have hD : (0 : Rat) < M + d + 1 := by grind
  have hDt : (M + d + 1) * (-d / (M + d + 1)) = -d := by
    grind
  refine ⟨-d / (M + d + 1), ?_, ?_, ?_⟩
  · have h : 0 < (M + d + 1) * (-d / (M + d + 1) + 1) := by
      have e : (M + d + 1) * (-d / (M + d + 1) + 1)
          = M + 1 := by grind
      rw [e]; grind
    have hpos := pos_of_mul_pos_left_bin hD h
    grind
  ·
    have hneg := neg_of_mul_neg_left_bin hD
      (show (M + d + 1) * (-d / (M + d + 1)) < 0 by
        rw [hDt]; grind)
    grind
  · intro B hB
    have htneg : -d / (M + d + 1) < 0 :=
      neg_of_mul_neg_left_bin hD (by rw [hDt]; grind)
    have hpos : 0 < (-d / (M + d + 1)) * M + d := by
      have h : 0 < (M + d + 1)
          * ((-d / (M + d + 1)) * M + d) := by
        have e : (M + d + 1)
            * ((-d / (M + d + 1)) * M + d)
            = d * (d + 1) := by grind
        rw [e]
        exact Rat.mul_pos hd (by grind)
      exact pos_of_mul_pos_left_bin hD h
    have h1 : (-d / (M + d + 1)) ^ 2 * B
        ≤ (-d / (M + d + 1)) ^ 2 * M :=
      Rat.mul_le_mul_of_nonneg_left hB
        (by have h := sq_nonneg' (-d / (M + d + 1)); grind)
    have h2 : (-d / (M + d + 1)) ^ 2 * M
        + d * (-d / (M + d + 1)) < 0 := by
      have e : (-d / (M + d + 1)) ^ 2 * M
          + d * (-d / (M + d + 1))
          = (-d / (M + d + 1))
            * ((-d / (M + d + 1)) * M + d) := by grind
      rw [e]
      have hmul := mul_neg_bin hpos htneg
      grind
    grind

/-- Small-step lemma, negative slope error: mirror of the
positive case, with a step in `[0, 1]`. -/
theorem small_step_neg_neg {M d : Rat} (hM : 0 ≤ M)
    (hd : d < 0) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1
      ∧ ∀ B : Rat, B ≤ M → t ^ 2 * B + d * t < 0 := by
  have h := small_step_neg_pos hM (show (0 : Rat) < -d by grind)
  obtain ⟨t, ht1, ht2, ht3⟩ := h
  refine ⟨-t, by grind, by grind, ?_⟩
  intro B hB
  have h3 := ht3 B hB
  grind

/-- A supporting slope, if one exists at `y`, must be the
tangent slope. Any other slope is beaten by a sufficiently
small step against it, because the gap is quadratic with
bounded bracket near `y` while the slope error is linear.
This upgrades tangent-line failure to failure of every
slope, matching the arbitrary-slope hypothesis shape in
`PreparedStability`. -/
theorem slope_eq_compFp_of_supporting (S0 y s : Rat)
    (h : SupportingSlopeAt S0 y s) :
    s = compFp y := by
  by_cases hs : s = compFp y
  · exact hs
  · exfalso
    have hd : compFp y - s ≠ 0 := by grind
    have key : ∀ t : Rat, -1 ≤ t → t ≤ 1 →
        t ^ 2 * gapBracket (y + t) y + (compFp y - s) * t < 0 →
        False := by
      intro t _ _ htneg
      have hsupp := h (y + t)
      have hgap : compF S0 (y + t) - compF S0 y
          - s * ((y + t) - y)
          = t ^ 2 * gapBracket (y + t) y
            + (compFp y - s) * t := by
        rw [slope_gap_eq, tangent_gap_identity]
        grind
      grind
    by_cases hpos : 0 < compFp y - s
    · obtain ⟨t, ht1, ht2, ht3⟩ := small_step_neg_pos
        (bracketBound_nonneg y) hpos
      exact key t ht1 (by grind)
        (ht3 _ (gapBracket_le_bound (y + t) y (by grind)
          (by grind)))
    · have hneg : compFp y - s < 0 := by grind
      obtain ⟨t, ht1, ht2, ht3⟩ := small_step_neg_neg
        (bracketBound_nonneg y) hneg
      exact key t (by grind) ht2
        (ht3 _ (gapBracket_le_bound (y + t) y (by grind)
          (by grind)))

/-- No supporting slope at all in the integer middle
region: any supporting slope would have to be the tangent
slope, and the tangent line fails there. This refutes the
`PreparedStability` supporting-line hypothesis itself, at
every slope, for `87 <= y <= 635`, and discharges it at
slope `compFp y` outside. The hypothesis is therefore
exactly delimited at integer resolution. -/
theorem no_supporting_slope_middle (S0 y s : Rat)
    (h1 : 87 ≤ y) (h2 : y ≤ 635) :
    ¬ SupportingSlopeAt S0 y s := by
  intro h
  have hs : s = compFp y := slope_eq_compFp_of_supporting S0 y s h
  subst hs
  exact not_supporting_integer_middle S0 y h1 h2 h

/-- Supporting slope exists exactly outside the threshold,
any-slope form: some slope supports at `y` if and only if
`19^8 <= 3 * (y - 361)^4`, and then the slope is forced to
be `compFp y`. -/
theorem exists_supporting_slope_iff (S0 y : Rat) :
    (∃ s : Rat, SupportingSlopeAt S0 y s)
      ↔ 19 ^ 8 ≤ 3 * (y - 361) ^ 4 := by
  constructor
  · rintro ⟨s, hs⟩
    have hseq : s = compFp y :=
      slope_eq_compFp_of_supporting S0 y s hs
    subst hseq
    exact (supporting_iff_threshold S0 y).mp hs
  · intro h
    exact ⟨compFp y, supporting_of_threshold S0 y h⟩

end

end LeanPool.PreparedBinodal
