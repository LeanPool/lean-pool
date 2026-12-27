/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeTransport.Energy

/-! # Rational dispersion identities and checkerboard growth

The interior substitution with nonzero rational spatial factor `z` gives the
symbol `2 - z - 1 / z`. Such a symbol lies outside the open interval `(0, 4)`.
The abstract test over `κ ∈ [0, 4]` concerns the sign of the temporal
discriminant. It does not give boundedness of every recurrence solution:
spatially constant affine-in-time solutions exist at every coupling.

The rational expression `c * (1 - A) / (1 - c * A)` is studied on
`0 < c ≤ 1` and `0 ≤ A < 1`. No dispersion derivative is used.
Outside the discriminant range a fixed checkerboard solution has an
exponentially growing magnitude at every site.
-/

namespace LeanPool.LatticeTransport

public section

/-- Spatial symbol `2 - z - 1/z`. For a unit-modulus spatial factor this is `4
sin^2(k/2) ∈ [0, 4]`; here it is exact rational algebra. -/
@[expose] def spatialSymbol (z : Rat) : Rat :=
  2 - z - 1 / z

/-- Temporal discriminant at symbol `κ`. -/ @[expose] def disc (c κ : Rat) : Rat
:= (2 - c * κ) * (2 - c * κ) - 4

/-- Rational frequency parameter `c * A` for the independent variable `A`. -/
@[expose] def freqSinSq (c A : Rat) : Rat := c * A

/-- Rational expression `c (1-A) / (1-cA)` for an algebraic parameter `A`. -/
@[expose] def groupVelSq (c A : Rat) : Rat :=
  c * (1 - A) / (1 - c * A)

/-- Interior mode residual for temporal factor `r` and spatial factor `z`: zero
is the dispersion relation `(r-1)^2 = c r (z + 1/z - 2)`. -/
@[expose] def modeResidual (c r z : Rat) : Rat :=
  (r - 1) * (r - 1) - c * r * (z + 1 / z - 2)

/-! ## Symbol and discriminant algebra -/
theorem spatialSymbol_one : spatialSymbol 1 = 0 := by
  unfold spatialSymbol; grind

theorem spatialSymbol_neg_one : spatialSymbol (-1) = 4 := by
  unfold spatialSymbol; grind

theorem spatialSymbol_eq {z : Rat} (_hz : z ≠ 0) :
    spatialSymbol z = -((z - 1) * (z - 1)) / z := by
  unfold spatialSymbol; grind

theorem spatialSymbol_nonneg_of_neg {z : Rat}
    (_hz : z < 0) : 0 < spatialSymbol z ∨ z = -1 := by
  by_cases h : z = -1
  · exact Or.inr h
  · left
    have hsq : 0 < (z - 1) * (z - 1) :=
      sq_pos (by grind)
    have heq : spatialSymbol z
        = ((z - 1) * (z - 1)) / (-z) := by
      rw [spatialSymbol_eq (by grind : z ≠ 0)]; grind
    rw [heq, Rat.lt_div_iff (by grind : (0:Rat) < -z)]
    grind

theorem spatialSymbol_reciprocal {z : Rat} (_hz : z ≠ 0) :
    spatialSymbol (1 / z) = spatialSymbol z := by
  unfold spatialSymbol; grind

theorem disc_eq (c κ : Rat) :
    disc c κ = c * κ * (c * κ - 4) := by
  unfold disc; grind

theorem disc_zero_symbol (c : Rat) : disc c 0 = 0 := by unfold disc; grind

theorem disc_checkerboard (c : Rat) :
    disc c 4 = (2 - 4 * c) * (2 - 4 * c) - 4 := by
  unfold disc; grind

/-- Discriminant sign is exactly the band condition `0 ≤ cκ ≤ 4`. -/
theorem disc_nonpos_iff (c κ : Rat) :
    disc c κ ≤ 0 ↔ 0 ≤ c * κ ∧ c * κ ≤ 4 := by
  rw [disc_eq]
  constructor
  · intro h
    constructor
    · by_cases h1 : 0 ≤ c * κ
      · exact h1
      · have h2 : c * κ - 4 < 0 := by grind
        have h3 := Rat.mul_pos
          (show (0:Rat) < -(c * κ) by grind)
          (show (0:Rat) < -(c * κ - 4) by grind)
        grind
    · by_cases h1 : c * κ ≤ 4
      · exact h1
      · have h3 := Rat.mul_pos
          (show (0:Rat) < c * κ by grind)
          (show (0:Rat) < c * κ - 4 by grind)
        grind
  · intro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos h1 (by grind)

/-- A negative discriminant rules out rational temporal roots by completing the square. -/
theorem no_real_root_of_disc_neg {c κ r : Rat}
    (h : disc c κ < 0) :
    r * r - (2 - c * κ) * r + 1 ≠ 0 := by
  intro hr
  have hsq := sq_nonneg (r - (2 - c * κ) / 2)
  unfold disc at h
  grind

theorem temporal_root_reciprocal {c κ r : Rat}
    (hr : r * r - (2 - c * κ) * r + 1 = 0) :
    r ≠ 0
      ∧ (1 / r) * (1 / r) - (2 - c * κ) * (1 / r) + 1
        = 0 := by
  constructor
  · intro h0
    rw [h0] at hr
    grind
  · grind

theorem temporal_root_product {c κ r s : Rat}
    (hr : r * r - (2 - c * κ) * r + 1 = 0)
    (hs : s = (2 - c * κ) - r) :
    r * s = 1 ∧ r + s = 2 - c * κ := by
  constructor <;> grind

/-- Interior plane-wave equation: at interior sites the mode `r^t z^x` satisfies
the update iff the residual vanishes (for `r, z ≠ 0`). The constant and
checkerboard solutions that obey the mirror boundary are treated separately. -/
theorem interior_mode_equation {c r z : Rat}
    (hr : r ≠ 0) (hz : z ≠ 0) (t x : Nat) :
    (r ^ (t + 2) * z ^ (x + 1)
        - 2 * (r ^ (t + 1) * z ^ (x + 1))
        + r ^ t * z ^ (x + 1))
      = c * (r ^ (t + 1) * z ^ (x + 2)
          + r ^ (t + 1) * z ^ x
          - 2 * (r ^ (t + 1) * z ^ (x + 1)))
      ↔ modeResidual c r z = 0 := by
  have hpow : ∀ a : Rat, ∀ n : Nat,
      a ^ (n + 2) = a * a * a ^ n := by
    intro a n
    rw [show n + 2 = (n + 1) + 1 by omega,
      pow_succ_eq, pow_succ_eq]
    grind
  rw [hpow r t, pow_succ_eq r t, hpow z x,
    pow_succ_eq z x]
  unfold modeResidual
  constructor
  · intro h
    have hfactor : r ^ t * z ^ x ≠ 0 := by
      intro h0
      cases Rat.mul_eq_zero.mp h0 with
      | inl h1 => exact pow_ne_zero hr t h1
      | inr h1 => exact pow_ne_zero hz x h1
    have h2 : r ^ t * z ^ x
          * ((r - 1) * (r - 1)
            - c * r * (z + 1 / z - 2)) = 0 := by
      grind
    cases Rat.mul_eq_zero.mp h2 with
    | inl h1 => exact absurd h1 hfactor
    | inr h1 => exact h1
  · intro h
    grind

/-- The symbol of a nonzero rational spatial factor misses the open band. -/
theorem spatialSymbol_outside_open_band {z : Rat} (hz : z ≠ 0) :
    spatialSymbol z ≤ 0 ∨ 4 ≤ spatialSymbol z := by
  by_cases hpos : 0 < z
  · left
    rw [spatialSymbol_eq hz]
    have hinv := Rat.le_of_lt (Rat.inv_pos.mpr hpos)
    have h := Rat.mul_nonneg (sq_nonneg (z - 1)) hinv
    grind [Rat.div_def]
  · right
    have hformula : spatialSymbol z - 4 = ((z + 1) * (z + 1)) / (-z) := by
      unfold spatialSymbol
      grind
    have hneg : 0 < -z := by grind
    have hinv := Rat.le_of_lt (Rat.inv_pos.mpr hneg)
    have h := Rat.mul_nonneg (sq_nonneg (z + 1)) hinv
    grind [Rat.div_def]

/-- The symbol formula and boundary values, discriminant tests, and bounds
on the possible rational spatial symbols. -/
theorem dispersion_relation (c : Rat) :
    spatialSymbol 1 = 0
      ∧ spatialSymbol (-1) = 4
      ∧ (∀ z : Rat, z ≠ 0 →
          spatialSymbol z
            = -((z - 1) * (z - 1)) / z)
      ∧ (∀ κ : Rat, disc c κ = c * κ * (c * κ - 4))
      ∧ (∀ κ : Rat, disc c κ ≤ 0
          ↔ 0 ≤ c * κ ∧ c * κ ≤ 4)
      ∧ (∀ κ r : Rat, disc c κ < 0 →
          r * r - (2 - c * κ) * r + 1 ≠ 0)
      ∧ (∀ z : Rat, z ≠ 0 → spatialSymbol z ≤ 0 ∨ 4 ≤ spatialSymbol z) := by
  refine ⟨spatialSymbol_one, spatialSymbol_neg_one,
    fun z hz => spatialSymbol_eq hz,
    fun κ => disc_eq c κ,
    fun κ => disc_nonpos_iff c κ,
    fun κ r h => no_real_root_of_disc_neg h,
    fun _ hz => spatialSymbol_outside_open_band hz⟩

/-! ## Rational frequency and velocity expressions -/
theorem freqSinSq_mem {c A : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    0 ≤ freqSinSq c A ∧ freqSinSq c A ≤ 1 := by
  unfold freqSinSq
  constructor
  · exact Rat.mul_nonneg hc0 hA0
  · have h := mul_le_mul_of_nonneg_both hc0 hc1 hA0 hA1
    grind

theorem freqSinSq_gt_one_of_gt {c : Rat} (hc : 1 < c) :
    1 < freqSinSq c 1 := by unfold freqSinSq; grind

theorem div_le_iff_of_pos' {a b d : Rat}
    (hd : 0 < d) : a / d ≤ b ↔ a ≤ b * d := by
  constructor
  · intro h
    by_cases hlt : b * d < a
    · have h2 : b < a / d := by
        rw [Rat.lt_div_iff hd]; grind
      grind
    · grind
  · intro h
    by_cases hlt : b < a / d
    · rw [Rat.lt_div_iff hd] at hlt; grind
    · grind

theorem groupVelSq_zero (c : Rat) : groupVelSq c 0 = c := by
  unfold groupVelSq; grind

theorem groupVelSq_one_coupling {A : Rat}
    (hA : A < 1) : groupVelSq 1 A = 1 := by
  unfold groupVelSq; grind

theorem denom_pos {c A : Rat}
    (_hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hA0 : 0 ≤ A) (hA1 : A < 1) :
    0 < 1 - c * A := by
  by_cases hc : c = 0
  · rw [hc]; grind
  · by_cases hA : A = 0
    · rw [hA]; grind
    · by_cases hc1' : c = 1
      · rw [hc1']; grind
      · have h1 : c * A < 1 * A :=
          Rat.mul_lt_mul_of_pos_right
            (show c < 1 by grind)
            (show (0:Rat) < A by grind)
        grind

/-- For `0 < c ≤ 1` and `0 ≤ A < 1`, the rational expression is positive
and bounded by `c` and by one. At `A = 0` it equals `c`. -/
theorem group_velocity_bound {c A : Rat}
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hA0 : 0 ≤ A) (hA1 : A < 1) :
    0 < groupVelSq c A
      ∧ groupVelSq c A ≤ c
      ∧ groupVelSq c A ≤ 1
      ∧ groupVelSq c 0 = c := by
  have hden : 0 < 1 - c * A :=
    denom_pos (by grind) hc1 hA0 hA1
  unfold groupVelSq
  refine ⟨?_, ?_, ?_, groupVelSq_zero c⟩
  · rw [Rat.lt_div_iff hden]
    have h := Rat.mul_pos hc0 (show (0:Rat) < 1 - A by grind)
    grind
  · rw [div_le_iff_of_pos' hden]
    have h := Rat.mul_nonneg (show (0:Rat) ≤ c by grind) hA0
    have h2 : c * (1 - A) ≤ c * (1 - c * A) := by
      have h3 : c * A * c ≤ c * A := by
        have h4 := Rat.mul_le_mul_of_nonneg_left hc1
          (show (0:Rat) ≤ c * A by grind)
        grind
      grind
    grind
  · have hle : c * (1 - A) / (1 - c * A) ≤ c := by
      rw [div_le_iff_of_pos' hden]
      have h3 : c * A * c ≤ c * A := by
        have h4 := Rat.mul_le_mul_of_nonneg_left hc1
          (show (0:Rat) ≤ c * A by
            exact Rat.mul_nonneg (show (0:Rat) ≤ c by grind) hA0)
        grind
      grind
    grind

theorem groupVelSq_lt_c {c A : Rat}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hA0 : 0 < A) (hA1 : A < 1) :
    groupVelSq c A < c := by
  have hden : 0 < 1 - c * A :=
    denom_pos (by grind) (by grind) (by grind) hA1
  unfold groupVelSq
  rw [Rat.div_lt_iff hden]
  have h1 : c * A * c < c * A := by
    have h2 := Rat.mul_lt_mul_of_pos_left hc1
      (show (0:Rat) < c * A from Rat.mul_pos hc0 hA0)
    grind
  grind

/-- Exact secant identity for the algebraic expression `groupVelSq c A`.
The parameters `A` and `B` are independent waveform inputs here. -/
theorem groupVelSq_secant {c A B : Rat}
    (hA : 1 - c * A ≠ 0) (hB : 1 - c * B ≠ 0) :
    groupVelSq c B - groupVelSq c A
      = -(c * (1 - c) * (B - A))
        / ((1 - c * B) * (1 - c * A)) := by
  have hprod : (1 - c * B) * (1 - c * A) ≠ 0 := by
    intro h0
    cases Rat.mul_eq_zero.mp h0 with
    | inl h1 => exact hB h1
    | inr h1 => exact hA h1
  unfold groupVelSq
  grind

theorem groupVelSq_anti {c A B : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hA0 : 0 ≤ A) (hAB : A ≤ B) (hB1 : B < 1) :
    groupVelSq c B ≤ groupVelSq c A := by
  have hdenA : 0 < 1 - c * A :=
    denom_pos hc0 hc1 hA0 (by grind)
  have hdenB : 0 < 1 - c * B :=
    denom_pos hc0 hc1 (by grind) hB1
  have hsec := groupVelSq_secant (c := c) (A := A)
    (B := B) (by grind) (by grind)
  have hnum : -(c * (1 - c) * (B - A)) ≤ 0 := by
    have h := Rat.mul_nonneg
      (Rat.mul_nonneg hc0 (by grind : (0:Rat) ≤ 1 - c))
      (by grind : (0:Rat) ≤ B - A)
    grind
  have hden : 0 < (1 - c * B) * (1 - c * A) :=
    Rat.mul_pos hdenB hdenA
  have hdiv : -(c * (1 - c) * (B - A))
        / ((1 - c * B) * (1 - c * A)) ≤ 0 := by
    by_cases hlt : 0 < -(c * (1 - c) * (B - A))
        / ((1 - c * B) * (1 - c * A))
    · rw [Rat.lt_div_iff hden] at hlt
      grind
    · grind
  grind

/-! ## Stability threshold and growth outside -/
/-- Nonpositive discriminant on the whole abstract band `[0, 4]` is equivalent
to `0 ≤ c ≤ 1`. The test at `κ = 4` forces both bounds. -/
theorem stability_threshold (c : Rat) :
    (∀ κ : Rat, 0 ≤ κ → κ ≤ 4 → disc c κ ≤ 0)
      ↔ 0 ≤ c ∧ c ≤ 1 := by
  constructor
  · intro h
    have h4 := (disc_nonpos_iff c 4).mp
      (h 4 (by grind) (by grind))
    constructor <;> grind
  · intro ⟨hc0, hc1⟩ κ hκ0 hκ4
    rw [disc_nonpos_iff]
    constructor
    · exact Rat.mul_nonneg hc0 hκ0
    · have h := mul_le_mul_of_nonneg_both hc0 hc1
        hκ0 hκ4
      grind

/-- Generic growth: a recurrence with coefficient `r + 1`, `r > 1`, started at
`1, 1`, grows by at least the factor `r` each step from step one on, hence
at least `r ^ t` at time `t + 1`. -/
theorem genSeq_growth {r : Rat} (hr : 1 < r) :
    ∀ t, 1 ≤ genSeq (r + 1) 1 1 t
      ∧ genSeq (r + 1) 1 1 t
          ≤ genSeq (r + 1) 1 1 (t + 1)
      ∧ (1 ≤ t → r * genSeq (r + 1) 1 1 t
          ≤ genSeq (r + 1) 1 1 (t + 1)) := by
  intro t
  induction t using two_step_induction with
  | h0 =>
    refine ⟨by grind [genSeq], by grind [genSeq], ?_⟩
    intro h; omega
  | h1 =>
    refine ⟨by grind [genSeq], ?_, ?_⟩
    · show genSeq (r + 1) 1 1 1
          ≤ genSeq (r + 1) 1 1 2
      rw [show (2 : Nat) = 0 + 2 by omega,
        genSeq_succ_succ, genSeq_one, genSeq_zero]
      grind
    · intro _
      show r * genSeq (r + 1) 1 1 1
          ≤ genSeq (r + 1) 1 1 2
      rw [show (2 : Nat) = 0 + 2 by omega,
        genSeq_succ_succ, genSeq_one, genSeq_zero]
      grind
  | hs t ih1 ih2 =>
    have hrec : genSeq (r + 1) 1 1 (t + 2)
        = (r + 1) * genSeq (r + 1) 1 1 (t + 1)
          - genSeq (r + 1) 1 1 t :=
      genSeq_succ_succ _ _ _ _
    have hgrow : r * genSeq (r + 1) 1 1 (t + 1)
        ≤ genSeq (r + 1) 1 1 (t + 2) := by
      rw [hrec]
      have h := ih1.2.1
      grind
    have hpos : 0 < genSeq (r + 1) 1 1 (t + 1) := by
      have h := ih2.1
      grind
    have hmono : genSeq (r + 1) 1 1 (t + 1)
        ≤ genSeq (r + 1) 1 1 (t + 2) := by
      have hmul : genSeq (r + 1) 1 1 (t + 1)
          < r * genSeq (r + 1) 1 1 (t + 1) := by
        have h := Rat.mul_lt_mul_of_pos_right hr hpos
        grind
      grind
    have hnext : r * genSeq (r + 1) 1 1 (t + 2)
        ≤ genSeq (r + 1) 1 1 (t + 2 + 1) := by
      have hrec2 : genSeq (r + 1) 1 1 (t + 3)
          = (r + 1) * genSeq (r + 1) 1 1 (t + 2)
            - genSeq (r + 1) 1 1 (t + 1) :=
        genSeq_succ_succ _ _ _ _
      have h3 : t + 2 + 1 = t + 3 := by omega
      rw [h3, hrec2]
      grind
    refine ⟨?_, ?_, fun _ => hnext⟩
    · have h := ih2.1
      grind
    · have h3 : t + 2 + 1 = t + 3 := by omega
      have hrec2 : genSeq (r + 1) 1 1 (t + 3)
          = (r + 1) * genSeq (r + 1) 1 1 (t + 2)
            - genSeq (r + 1) 1 1 (t + 1) :=
        genSeq_succ_succ _ _ _ _
      rw [h3, hrec2]
      have hpos2 : 0 < genSeq (r + 1) 1 1 (t + 2) := by
        have h := ih2.1
        grind
      have hmul : genSeq (r + 1) 1 1 (t + 2)
          < r * genSeq (r + 1) 1 1 (t + 2) := by
        have h := Rat.mul_lt_mul_of_pos_right hr hpos2
        grind
      grind

theorem genSeq_growth_pow {r : Rat} (hr : 1 < r) :
    ∀ t, r ^ t ≤ genSeq (r + 1) 1 1 (t + 1) := by
  intro t
  induction t with
  | zero => grind [genSeq]
  | succ t ih =>
    have h := (genSeq_growth hr (t + 1)).2.2 (by omega)
    have hmul : r * r ^ t
        ≤ r * genSeq (r + 1) 1 1 (t + 1) :=
      Rat.mul_le_mul_of_nonneg_left ih (by grind)
    have h2 : t + 1 + 1 = t + 2 := by omega
    rw [pow_succ_eq]
    grind

/-- Checkerboard amplitude with alternating sign removed: for `c > 1` it is the
growing sequence with factor `4c - 3`. -/
theorem checkerboard_amplitude_gt {c : Rat}
    (_hc : 1 < c) :
    ∀ t, genSeq (2 - 4 * c) 1 (-1) t
      = alt t * genSeq (4 * c - 2) 1 1 t := by
  intro t
  induction t using two_step_induction with
  | h0 => grind [genSeq, alt]
  | h1 => grind [genSeq, alt]
  | hs t ih1 ih2 =>
    rw [genSeq_succ_succ, genSeq_succ_succ, ih1, ih2]
    have halt : alt (t + 2) = alt t := by
      show -alt (t + 1) = alt t
      rw [alt_succ]; grind
    rw [halt, alt_succ]
    grind

/-- For a coupling outside `[0, 1]`, the growth factor and initial sign can
be chosen independently of time. -/
theorem checkerboard_growth_uniform {c : Rat} (hc : c < 0 ∨ 1 < c) :
    ∃ r s : Rat, 1 < r ∧ (s = 1 ∨ s = -1)
      ∧ (∀ t, r ^ t ≤ genSeq (r + 1) 1 1 (t + 1))
      ∧ ∀ t, genSeq (2 - 4 * c) 1 s (t + 1) =
          alt (t + 1) * genSeq (r + 1) 1 1 (t + 1)
          ∨ genSeq (2 - 4 * c) 1 s (t + 1) = genSeq (r + 1) 1 1 (t + 1) := by
  cases hc with
  | inl hc =>
    refine ⟨1 - 4 * c, 1, by grind, Or.inl rfl, genSeq_growth_pow (by grind), ?_⟩
    intro t
    right
    have hcoef : (1 - 4 * c) + 1 = 2 - 4 * c := by grind
    rw [hcoef]
  | inr hc =>
    refine ⟨4 * c - 3, -1, by grind, Or.inr rfl, genSeq_growth_pow (by grind), ?_⟩
    intro t
    left
    have hcoef : (4 * c - 3) + 1 = 4 * c - 2 := by grind
    rw [hcoef]
    exact checkerboard_amplitude_gt hc (t + 1)

/-- Pointwise form of the checkerboard growth comparison. -/
theorem checkerboard_growth_outside {c : Rat}
    (hc : c < 0 ∨ 1 < c) :
    ∃ r : Rat, 1 < r
      ∧ (∀ t, r ^ t ≤ genSeq (r + 1) 1 1 (t + 1))
      ∧ (∀ t, ∃ s : Rat, (s = 1 ∨ s = -1)
          ∧ (genSeq (2 - 4 * c) 1 s (t + 1)
              = alt (t + 1) * genSeq (r + 1) 1 1 (t + 1)
            ∨ genSeq (2 - 4 * c) 1 s (t + 1)
              = genSeq (r + 1) 1 1 (t + 1))) := by
  obtain ⟨r, s, hr, hs, hpow, hcompare⟩ := checkerboard_growth_uniform hc
  exact ⟨r, hr, hpow, fun t => ⟨s, hs, hcompare t⟩⟩

/-- A single exact checkerboard solution for coupling `c` whose squared
amplitude at time `t + 1` is at least `(r ^ t) ^ 2` at every site. -/
@[expose] def CheckerboardGrowth (c : Rat) : Prop :=
  ∃ r s : Rat, 1 < r ∧ (s = 1 ∨ s = -1)
    ∧ Sol c (fun t x => genSeq (2 - 4 * c) 1 s t * alt x)
    ∧ (∀ t, r ^ t ≤ genSeq (r + 1) 1 1 (t + 1))
    ∧ ∀ t x, (r ^ t) ^ 2 ≤ (genSeq (2 - 4 * c) 1 s (t + 1) * alt x) ^ 2

private theorem square_mul_alt (a : Rat) (x : Nat) :
    (a * alt x) ^ 2 = a ^ 2 := by
  have h := alt_sq x
  grind [pow_succ_eq]

/-- The supplied coupling determines a checkerboard solution with uniform
growth factor `1 - 4c` for `c < 0` or `4c - 3` for `1 < c`. -/
theorem checkerboard_amplitude_growth {c : Rat} (hc : c < 0 ∨ 1 < c) :
    CheckerboardGrowth c := by
  obtain ⟨r, s, hr, hs, hpow, hcompare⟩ := checkerboard_growth_uniform hc
  refine ⟨r, s, hr, hs, sol_checkerboard c s, hpow, ?_⟩
  intro t x
  rw [square_mul_alt]
  have hrpow : 0 ≤ r ^ t := Rat.pow_nonneg (by grind)
  have hsquare := mul_le_mul_of_nonneg_both hrpow (hpow t) hrpow (hpow t)
  have hbound : (r ^ t) ^ 2 ≤ (genSeq (r + 1) 1 1 (t + 1)) ^ 2 := by
    grind [pow_succ_eq]
  rcases hcompare t with h | h
  · rw [h, Rat.mul_comm, square_mul_alt]
    exact hbound
  · rw [h]
    exact hbound

end

end LeanPool.LatticeTransport
