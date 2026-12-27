/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaBeat.Basic
public import LeanPool.DensitySigmaBeat.Evolution

/-! # Beat timing: the beat turn in the widths, sign,
thresholds, width design, and quarter-turn timing

Candidate model only. Claims only what Lean proves.

The beat turn has the closed form
`2 * dt * (sigmaA - sigmaB) / (4 * sigmaA * sigmaB + dt * dt)`
for positive widths. Its sign is exactly the sign of
`dt * (sigmaA - sigmaB)`: with positive step duration, the
narrower sector leads and the beat runs forward, the wider
sector lags and the beat runs backward, and equal widths give
no beat. The beat turn is strictly decreasing in `sigmaB`, so
a prescribed beat threshold is a sharp width threshold, an
if-and-only-if with no slack. Inverting the closed form gives
the explicit width that attains any prescribed beat turn in
the attainable range. When the beat turn is exactly `1`, the
relative phasor makes a quarter turn per step: anti-phase at
exactly two steps from alignment, back at four, with period
four thereafter. -/

namespace LeanPool

namespace DensitySigmaBeat

public section

/-! ## Sector turns and widths -/

/-- Sector `A` turn is positive for positive width and step
duration. -/
theorem turnA_pos {p : BeatParams} (hA : 0 < p.sigmaA)
    (hdt : 0 < p.dt) : 0 < turnA p := by
  unfold turnA; exact div_pos_of_pos hdt (by grind)

/-- Sector `B` turn is positive for positive width and step
duration. -/
theorem turnB_pos {p : BeatParams} (hB : 0 < p.sigmaB)
    (hdt : 0 < p.dt) : 0 < turnB p := by
  unfold turnB; exact div_pos_of_pos hdt (by grind)

/-- A quotient with positive numerator decreases as the
denominator grows. -/
theorem div_lt_div_of_denom_lt {d x y : Rat} (hd : 0 < d)
    (hx : 0 < x) (hxy : x < y) : d / y < d / x := by
  have hy : 0 < y := by grind
  have hprod : d * x < d * y := by
    have h := Rat.mul_pos hd (show (0 : Rat) < y - x by grind)
    grind
  rw [Rat.div_lt_iff hy]
  have heq : d / x * y = d * y / x := by
    have hxne : x ≠ 0 := by grind
    grind
  rw [heq, Rat.lt_div_iff hx]
  grind

/-- The narrower sector turns faster: if sector `B` is
narrower than sector `A`, its turn parameter is larger. -/
theorem turnB_gt_turnA_of_narrower {p : BeatParams}
    (hB : 0 < p.sigmaB) (h : p.sigmaB < p.sigmaA)
    (hdt : 0 < p.dt) : turnA p < turnB p := by
  unfold turnA turnB
  exact div_lt_div_of_denom_lt hdt (by grind) (by grind)

/-- The wider sector turns slower. -/
theorem turnB_lt_turnA_of_wider {p : BeatParams}
    (hA : 0 < p.sigmaA) (h : p.sigmaA < p.sigmaB)
    (hdt : 0 < p.dt) : turnB p < turnA p := by
  unfold turnA turnB
  exact div_lt_div_of_denom_lt hdt (by grind) (by grind)

/-! ## Closed form and sign of the beat turn -/

/-- The closed-form beat denominator is positive for positive
widths. -/
theorem beat_closed_denom_pos {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB) :
    0 < 4 * p.sigmaA * p.sigmaB + p.dt * p.dt := by
  have hprod := Rat.mul_pos hA hB
  have hsq := sq_nonneg p.dt
  grind

/-- The beat turn in closed form in the widths and step
duration, for positive widths. -/
theorem beatTurn_closed_form {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB) :
    beatTurn p
      = 2 * p.dt * (p.sigmaA - p.sigmaB)
        / (4 * p.sigmaA * p.sigmaB + p.dt * p.dt) := by
  have hAne : p.sigmaA ≠ 0 := by grind
  have hBne : p.sigmaB ≠ 0 := by grind
  unfold beatTurn turnA turnB
  grind

/-- Main result: closed form and exact sign of the beat turn.
The beat runs forward exactly when `dt * (sigmaA - sigmaB)`
is positive, backward exactly when it is negative, and is
zero exactly when the step duration is zero or the widths
are equal. With positive `dt`: narrower `B` leads, wider `B`
lags, equal widths do not beat. -/
theorem beatTurn_closed_form_sign {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB) :
    beatTurn p
        = 2 * p.dt * (p.sigmaA - p.sigmaB)
          / (4 * p.sigmaA * p.sigmaB + p.dt * p.dt)
      ∧ (0 < beatTurn p ↔ 0 < p.dt * (p.sigmaA - p.sigmaB))
      ∧ (beatTurn p < 0 ↔ p.dt * (p.sigmaA - p.sigmaB) < 0)
      ∧ (beatTurn p = 0 ↔ p.dt = 0 ∨ p.sigmaA = p.sigmaB) := by
  have hden := beat_closed_denom_pos hA hB
  have hdenne : 4 * p.sigmaA * p.sigmaB + p.dt * p.dt ≠ 0 := by
    grind
  have hnum : 2 * p.dt * (p.sigmaA - p.sigmaB)
      = 2 * (p.dt * (p.sigmaA - p.sigmaB)) := by grind
  rw [beatTurn_closed_form hA hB, hnum]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have := pos_of_div_pos hden h
      grind
    · intro h
      exact div_pos_of_pos (by grind) hden
  · constructor
    · intro h
      have := neg_of_div_neg hden h
      grind
    · intro h
      exact div_neg_of_neg (by grind) hden
  · constructor
    · intro h
      have hnum0 : 2 * (p.dt * (p.sigmaA - p.sigmaB)) = 0 := by
        by_cases h0 : 2 * (p.dt * (p.sigmaA - p.sigmaB)) = 0
        · exact h0
        · have hfrac : 2 * (p.dt * (p.sigmaA - p.sigmaB))
              / (4 * p.sigmaA * p.sigmaB + p.dt * p.dt) ≠ 0 := by
            grind
          exact absurd h hfrac
      by_cases hdt : p.dt = 0
      · exact Or.inl hdt
      · right
        by_cases hdiff : p.sigmaA - p.sigmaB = 0
        · grind
        · have hprod : p.dt * (p.sigmaA - p.sigmaB) ≠ 0 :=
            mul_ne_zero_of_ne hdt hdiff
          grind
    · rintro (hdt | heq)
      · rw [hdt]; grind
      · have : p.sigmaA - p.sigmaB = 0 := by grind
        rw [this]; grind

/-- A narrower sector `B` with positive step duration gives a
forward beat. -/
theorem beatTurn_pos_of_narrower {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    (h : p.sigmaB < p.sigmaA) (hdt : 0 < p.dt) :
    0 < beatTurn p := by
  rw [(beatTurn_closed_form_sign hA hB).2.1]
  have hprod := Rat.mul_pos hdt
    (show (0 : Rat) < p.sigmaA - p.sigmaB by grind)
  grind

/-- A wider sector `B` with positive step duration gives a
backward beat. -/
theorem beatTurn_neg_of_wider {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    (h : p.sigmaA < p.sigmaB) (hdt : 0 < p.dt) :
    beatTurn p < 0 := by
  rw [(beatTurn_closed_form_sign hA hB).2.2.1]
  have hprod := Rat.mul_pos hdt
    (show (0 : Rat) < p.sigmaB - p.sigmaA by grind)
  grind

/-- The sine of the beat turn is positive for a narrower
sector `B`: each step, the relative phasor moves to the
leading side. -/
theorem sinTurn_beatTurn_pos_of_narrower {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    (h : p.sigmaB < p.sigmaA) (hdt : 0 < p.dt) :
    0 < sinTurn (beatTurn p) :=
  sinTurn_pos_iff.mpr (beatTurn_pos_of_narrower hA hB h hdt)

/-- The sine of the beat turn is negative for a wider sector
`B`. -/
theorem sinTurn_beatTurn_neg_of_wider {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    (h : p.sigmaA < p.sigmaB) (hdt : 0 < p.dt) :
    sinTurn (beatTurn p) < 0 :=
  sinTurn_neg_of_neg (beatTurn_neg_of_wider hA hB h hdt)

/-- Cosine and sine of any turn lie in `[-1, 1]`, from the
exact unit-circle identity. -/
theorem cosTurn_mem_interval (s : Rat) :
    -1 ≤ cosTurn s ∧ cosTurn s ≤ 1
      ∧ -1 ≤ sinTurn s ∧ sinTurn s ≤ 1 := by
  have hid := cos_sq_add_sin_sq s
  have hc := sq_nonneg (cosTurn s)
  have hs := sq_nonneg (sinTurn s)
  have hcle : cosTurn s ≤ 1 := by
    by_cases h : cosTurn s ≤ 1
    · exact h
    · have hprod := Rat.mul_pos
        (show (0 : Rat) < cosTurn s - 1 by grind)
        (show (0 : Rat) < cosTurn s + 1 by grind)
      grind
  have hcge : -1 ≤ cosTurn s := by
    by_cases h : -1 ≤ cosTurn s
    · exact h
    · have hprod := Rat.mul_pos
        (show (0 : Rat) < -1 - cosTurn s by grind)
        (show (0 : Rat) < 1 - cosTurn s by grind)
      grind
  have hsle : sinTurn s ≤ 1 := by
    by_cases h : sinTurn s ≤ 1
    · exact h
    · have hprod := Rat.mul_pos
        (show (0 : Rat) < sinTurn s - 1 by grind)
        (show (0 : Rat) < sinTurn s + 1 by grind)
      grind
  have hsge : -1 ≤ sinTurn s := by
    by_cases h : -1 ≤ sinTurn s
    · exact h
    · have hprod := Rat.mul_pos
        (show (0 : Rat) < -1 - sinTurn s by grind)
        (show (0 : Rat) < 1 - sinTurn s by grind)
      grind
  exact ⟨hcge, hcle, hsge, hsle⟩

/-! ## Monotonicity and the sharp width threshold -/

/-- Difference of beat turns at two widths of sector `B`,
same sector `A` width and step duration, in closed form. The
numerator carries the width difference with a negative sign:
widening sector `B` always slows the beat. -/
theorem beatTurn_sub_beatTurn {sigmaA dt x y : Rat}
    (hA : 0 < sigmaA) (hx : 0 < x) (hy : 0 < y) :
    beatTurn ⟨sigmaA, y, dt⟩ - beatTurn ⟨sigmaA, x, dt⟩
      = (-2 * dt * (y - x) * (4 * sigmaA * sigmaA + dt * dt))
        / ((4 * sigmaA * y + dt * dt)
          * (4 * sigmaA * x + dt * dt)) := by
  have h1 : beatTurn ⟨sigmaA, y, dt⟩
      = 2 * dt * (sigmaA - y) / (4 * sigmaA * y + dt * dt) :=
    beatTurn_closed_form hA hy
  have h2 : beatTurn ⟨sigmaA, x, dt⟩
      = 2 * dt * (sigmaA - x) / (4 * sigmaA * x + dt * dt) :=
    beatTurn_closed_form hA hx
  have hd1 : 4 * sigmaA * y + dt * dt ≠ 0 := by
    have := beat_closed_denom_pos (p := ⟨sigmaA, y, dt⟩) hA hy
    grind
  have hd2 : 4 * sigmaA * x + dt * dt ≠ 0 := by
    have := beat_closed_denom_pos (p := ⟨sigmaA, x, dt⟩) hA hx
    grind
  rw [h1, h2]
  grind

/-- The beat turn is strictly decreasing in the width of
sector `B` at positive step duration. -/
theorem beatTurn_strictAnti_sigmaB {sigmaA dt x y : Rat}
    (hA : 0 < sigmaA) (hx : 0 < x) (hy : 0 < y)
    (hdt : 0 < dt) (hxy : x < y) :
    beatTurn ⟨sigmaA, y, dt⟩ < beatTurn ⟨sigmaA, x, dt⟩ := by
  have hdiff := beatTurn_sub_beatTurn (dt := dt) hA hx hy
  have hden : 0 < (4 * sigmaA * y + dt * dt)
      * (4 * sigmaA * x + dt * dt) := by
    apply Rat.mul_pos
    · have := beat_closed_denom_pos (p := ⟨sigmaA, y, dt⟩) hA hy
      grind
    · have := beat_closed_denom_pos (p := ⟨sigmaA, x, dt⟩) hA hx
      grind
  have hnum : -2 * dt * (y - x)
      * (4 * sigmaA * sigmaA + dt * dt) < 0 := by
    have hpos1 : (0 : Rat) < 2 * dt * (y - x) := by
      have h := Rat.mul_pos hdt (show (0 : Rat) < y - x by grind)
      grind
    have hpos2 : (0 : Rat) < 4 * sigmaA * sigmaA + dt * dt := by
      have h1 := Rat.mul_pos hA hA
      have h2 := sq_nonneg dt
      grind
    have h := Rat.mul_pos hpos1 hpos2
    grind
  have hneg : beatTurn ⟨sigmaA, y, dt⟩
      - beatTurn ⟨sigmaA, x, dt⟩ < 0 := by
    rw [hdiff]; exact div_neg_of_neg hnum hden
  grind

/-- Main result: sharp beat threshold. For a prescribed beat
turn `q` in the range where `dt + 2 * q * sigmaA` is
positive, the beat turn is at least `q` if and only if the
width of sector `B` is at most the explicit threshold
`dt * (2 * sigmaA - q * dt) / (2 * (dt + 2 * q * sigmaA))`.
No slack in either direction: this is the falsification
boundary for a claimed beat rate. -/
theorem beat_threshold_iff {p : BeatParams} (q : Rat)
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB) (_hdt : 0 < p.dt)
    (hq : 0 < p.dt + 2 * q * p.sigmaA) :
    q ≤ beatTurn p
      ↔ p.sigmaB ≤ p.dt * (2 * p.sigmaA - q * p.dt)
          / (2 * (p.dt + 2 * q * p.sigmaA)) := by
  have hden := beat_closed_denom_pos hA hB
  have hfactor : 0 < 2 * (p.dt + 2 * q * p.sigmaA) := by grind
  rw [beatTurn_closed_form hA hB]
  constructor
  · intro h
    apply le_div_of_mul_le hfactor
    by_cases hle : p.sigmaB * (2 * (p.dt + 2 * q * p.sigmaA))
        ≤ p.dt * (2 * p.sigmaA - q * p.dt)
    · grind
    · exfalso
      have hlt : q * (4 * p.sigmaA * p.sigmaB + p.dt * p.dt)
          > 2 * p.dt * (p.sigmaA - p.sigmaB) := by grind
      have h2 : 2 * p.dt * (p.sigmaA - p.sigmaB)
          / (4 * p.sigmaA * p.sigmaB + p.dt * p.dt) < q := by
        rw [Rat.div_lt_iff hden]; grind
      grind
  · intro h
    have hmul : p.sigmaB * (2 * (p.dt + 2 * q * p.sigmaA))
        ≤ p.dt * (2 * p.sigmaA - q * p.dt) := by
      by_cases hle : p.sigmaB * (2 * (p.dt + 2 * q * p.sigmaA))
          ≤ p.dt * (2 * p.sigmaA - q * p.dt)
      · exact hle
      · exfalso
        have hgt : p.dt * (2 * p.sigmaA - q * p.dt)
            / (2 * (p.dt + 2 * q * p.sigmaA)) < p.sigmaB := by
          rw [Rat.div_lt_iff hfactor]; grind
        grind
    apply le_div_of_mul_le hden
    grind

/-! ## Width design: attaining a prescribed beat -/

/-- Main result: width-design attainment. Given sector `A`
width `sigmaA`, step duration `dt`, and a prescribed beat
turn `q` in the attainable range
(`0 < 2 * sigmaA - q * dt` and `0 < dt + 2 * q * sigmaA`),
the explicit positive width
`dt * (2 * sigmaA - q * dt) / (2 * (dt + 2 * q * sigmaA))`
for sector `B` attains beat turn exactly `q`. The beat rate
is designed by the width, not fitted after the fact. -/
theorem sigma_design_attainment {sigmaA dt q : Rat}
    (hA : 0 < sigmaA) (hdt : 0 < dt)
    (h1 : 0 < 2 * sigmaA - q * dt)
    (h2 : 0 < dt + 2 * q * sigmaA) :
    ∃ sigmaB : Rat, 0 < sigmaB
      ∧ sigmaB = dt * (2 * sigmaA - q * dt)
          / (2 * (dt + 2 * q * sigmaA))
      ∧ beatTurn ⟨sigmaA, sigmaB, dt⟩ = q := by
  refine ⟨dt * (2 * sigmaA - q * dt)
    / (2 * (dt + 2 * q * sigmaA)), ?_, rfl, ?_⟩
  · apply div_pos_of_pos
    · exact Rat.mul_pos hdt h1
    · grind
  · have hBpos : 0 < dt * (2 * sigmaA - q * dt)
        / (2 * (dt + 2 * q * sigmaA)) :=
      div_pos_of_pos (Rat.mul_pos hdt h1) (by grind)
    have hBne : dt * (2 * sigmaA - q * dt)
        / (2 * (dt + 2 * q * sigmaA)) ≠ 0 := by grind
    have hAne : sigmaA ≠ 0 := by grind
    have hfactor : (2 : Rat) * (dt + 2 * q * sigmaA) ≠ 0 := by
      grind
    change beatTurn ⟨sigmaA,
      dt * (2 * sigmaA - q * dt) / (2 * (dt + 2 * q * sigmaA)),
      dt⟩ = q
    have hdtne : dt ≠ 0 := by grind
    have hnumne : 2 * sigmaA - q * dt ≠ 0 := by grind
    have hdenne : 4 * sigmaA
        * (dt * (2 * sigmaA - q * dt) / (2 * (dt + 2 * q * sigmaA)))
        + dt * dt ≠ 0 := by
      have hpos := beat_closed_denom_pos (p := ⟨sigmaA,
        dt * (2 * sigmaA - q * dt) / (2 * (dt + 2 * q * sigmaA)),
        dt⟩) hA hBpos
      grind
    rw [beatTurn_closed_form hA hBpos]
    grind

/-! ## Quarter-turn beat timing -/

/-- Rotating by turn parameter `1` is a quarter turn:
`(x, y)` goes to `(-y, x)`. -/
theorem rotateBy_one_phasor (z : Phasor) :
    rotateBy 1 z = ⟨-z.im, z.re⟩ := by
  apply phasor_ext <;>
    simp [rotateBy, mulPhasor, unitTurn, cosTurn, sinTurn] <;>
    grind

/-- Two quarter turns negate the phasor. -/
theorem rotatePow_one_two (z : Phasor) :
    rotatePow 1 2 z = negPhasor z := by
  change rotateBy 1 (rotateBy 1 z) = negPhasor z
  rw [rotateBy_one_phasor, rotateBy_one_phasor]
  apply phasor_ext <;> simp [negPhasor]

/-- Four quarter turns return the phasor. -/
theorem rotatePow_one_four (z : Phasor) :
    rotatePow 1 4 z = z := by
  have h : rotatePow 1 4 z
      = rotatePow 1 2 (rotatePow 1 2 z) := by
    rw [← rotatePow_add_count]
  rw [h, rotatePow_one_two, rotatePow_one_two]
  apply phasor_ext <;> simp [negPhasor]

/-- Rotation commutes with negation. -/
theorem rotateBy_negPhasor (s : Rat) (z : Phasor) :
    rotateBy s (negPhasor z) = negPhasor (rotateBy s z) := by
  apply phasor_ext <;>
    simp [rotateBy, mulPhasor, unitTurn, negPhasor] <;> grind

/-- Iterated rotation commutes with negation. -/
theorem rotatePow_negPhasor (s : Rat) (t : Nat) (z : Phasor) :
    rotatePow s t (negPhasor z) = negPhasor (rotatePow s t z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rotateBy s (rotatePow s t (negPhasor z)) = _
    rw [ih, rotateBy_negPhasor]
    rfl

/-- Main result: exact quarter-turn beat timing. When the
beat turn is `1` and the sectors start aligned with relative
phasor `⟨r, 0⟩`, `r > 0`, the relative phasor is `⟨0, r⟩`
after one step (sector `B` a quarter turn ahead), anti-phase
`⟨-r, 0⟩` after exactly two steps and not before, back to
`⟨r, 0⟩` after four, and the beat is periodic with period
four and anti-periodic with shift two from any step count. -/
theorem quarter_beat_timing {p : BeatParams}
    (hA : 0 < p.sigmaA) (hB : 0 < p.sigmaB)
    (hq : beatTurn p = 1) {s : BeatState} {r : Rat}
    (hr : 0 < r) (hrel : relative s = ⟨r, 0⟩) :
    relative (evolve p s 1) = ⟨0, r⟩
      ∧ relative (evolve p s 2) = ⟨-r, 0⟩
      ∧ antiPhase (relative (evolve p s 2))
      ∧ relative (evolve p s 4) = ⟨r, 0⟩
      ∧ ¬ antiPhase (relative (evolve p s 0))
      ∧ ¬ antiPhase (relative (evolve p s 1))
      ∧ (∀ t : Nat, relative (evolve p s (t + 4))
          = relative (evolve p s t))
      ∧ (∀ t : Nat, relative (evolve p s (t + 2))
          = negPhasor (relative (evolve p s t))) := by
  have h1 : relative (evolve p s 1) = ⟨0, r⟩ := by
    rw [relative_evolve_rotation hA hB, hq, hrel]
    change rotateBy 1 ⟨r, 0⟩ = ⟨0, r⟩
    rw [rotateBy_one_phasor]
    apply phasor_ext <;> simp
  have h2 : relative (evolve p s 2) = ⟨-r, 0⟩ := by
    rw [relative_evolve_rotation hA hB, hq, hrel,
      rotatePow_one_two]
    apply phasor_ext <;> simp [negPhasor]
  have h4 : relative (evolve p s 4) = ⟨r, 0⟩ := by
    rw [relative_evolve_rotation hA hB, hq, hrel,
      rotatePow_one_four]
  have hper : ∀ t : Nat, relative (evolve p s (t + 4))
      = relative (evolve p s t) := by
    intro t
    rw [relative_evolve_rotation hA hB,
      relative_evolve_rotation hA hB, hq,
      rotatePow_add_count, rotatePow_one_four]
  have hanti : ∀ t : Nat, relative (evolve p s (t + 2))
      = negPhasor (relative (evolve p s t)) := by
    intro t
    rw [relative_evolve_rotation hA hB,
      relative_evolve_rotation hA hB, hq,
      rotatePow_add_count, rotatePow_one_two,
      rotatePow_negPhasor]
  refine ⟨h1, h2, ?_, h4, ?_, ?_, hper, hanti⟩
  · rw [h2]
    refine ⟨rfl, ?_⟩
    change -r < 0; grind
  · change ¬ antiPhase (relative s)
    rw [hrel]
    intro hanti
    have hre : (0 : Rat) < r := hr
    have hlt : r < 0 := hanti.2
    grind
  · rw [h1]
    intro hanti
    have him : r = 0 := hanti.1
    grind

/-- Concrete quarter-beat parameters: widths `2` and `1/3`
with step duration `2` give beat turn exactly `1`. -/
theorem beatTurn_concrete_quarter :
    beatTurn ⟨2, 1 / 3, 2⟩ = 1 := by
  unfold beatTurn turnA turnB; grind

/-- Concrete beat parameters: widths `2` and `1` with step
duration `2` give beat turn exactly `1 / 3`, whose cosine is
`4 / 5` and sine is `3 / 5`. -/
theorem beatTurn_concrete_third :
    beatTurn ⟨2, 1, 2⟩ = 1 / 3
      ∧ cosTurn (beatTurn ⟨2, 1, 2⟩) = 4 / 5
      ∧ sinTurn (beatTurn ⟨2, 1, 2⟩) = 3 / 5 := by
  have h : beatTurn ⟨2, 1, 2⟩ = 1 / 3 := by
    unfold beatTurn turnA turnB; grind
  refine ⟨h, ?_, ?_⟩
  · rw [h]; unfold cosTurn; grind
  · rw [h]; unfold sinTurn; grind

end

end DensitySigmaBeat

end LeanPool
