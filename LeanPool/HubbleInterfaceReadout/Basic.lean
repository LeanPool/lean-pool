/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Hubble interface readout: discrepancy falls as inverse distance

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
Hubble relation and the specified dynamics. No
values are assigned and no data is invented.

Known relation, stated plainly: recession speed is
expansion rate times distance, `v = H * d`, in
declared units. The known qualitative record this
candidate addresses is that expansion-rate readouts
inferred by different routes do not agree exactly
(local distance-ladder route versus early-universe
route; cited qualitatively only in the card and
formalization, no measured value used anywhere).

Joe's candidate: an interface contributes a declared
offset speed `u` on top of the Hubble term, so the
speed a readout sees is `H * d + u` and the apparent
expansion rate inferred at distance `d` is
`H + u / d`. The discrepancy is therefore not a
constant: it falls in exact inverse proportion to
distance, keeps one sign at every distance, is
identified exactly by readouts at two distinct
distances, and is falsified by a third distance
whose readout breaks the exact consistency
condition. Whether any physical interface realizes
the offset remains open; identification, evolution,
attainment, discrimination, obstructions, and kill
criteria are what is proved.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout; no
square root, floating point, or Mathlib.
-/

namespace LeanPool.HubbleInterfaceReadout

public section

/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
  grind

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat)) ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

/-! ## Absolute value and powers -/

/-- Absolute value on `Rat`, by cases on sign. -/
@[expose] def absR (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) :
    absR a = a := by
  simp [absR, h]

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) :
    absR a = -a := by
  by_cases h1 : 0 ≤ a
  · have : a = 0 := by grind
    rw [this]
    simp [absR]
  · simp [absR, h1]

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; exact h
  · rw [absR_of_nonpos (by grind)]; grind

theorem le_absR (a : Rat) : a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem neg_le_absR (a : Rat) : -a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < absR a := by
  have h1 := absR_nonneg a
  by_cases h2 : absR a = 0
  · by_cases h3 : 0 ≤ a
    · rw [absR_of_nonneg h3] at h2; exact absurd h2 h
    · rw [absR_of_nonpos (by grind)] at h2
      exact absurd (by grind : a = 0) h
  · grind

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases h1 : 0 ≤ a
    · rw [absR_of_nonneg h1] at h; exact h
    · rw [absR_of_nonpos (by grind)] at h; grind
  · intro h; rw [h]; simp [absR]

theorem absR_neg (x : Rat) : absR (-x) = absR x := by
  by_cases h : 0 ≤ x
  · rw [absR_of_nonpos (by grind), absR_of_nonneg h]
    grind
  · rw [absR_of_nonneg (by grind),
      absR_of_nonpos (by grind)]

theorem absR_mul (a b : Rat) :
    absR (a * b) = absR a * absR b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absR_of_nonneg (Rat.mul_nonneg ha hb),
      absR_of_nonneg ha, absR_of_nonneg hb]
  · rw [absR_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha (by grind)),
      absR_of_nonneg ha, absR_of_nonpos (by grind : b ≤ 0)]
    grind
  · have hle : a * b ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos hb
        (show a ≤ 0 by grind)
      grind
    rw [absR_of_nonpos hle, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonneg hb]
    grind
  · have h : (0 : Rat) ≤ a * b := by
      have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind)
        (show (0 : Rat) ≤ -b by grind)
      grind
    rw [absR_of_nonneg h, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonpos (by grind : b ≤ 0)]
    grind

theorem absR_div_of_pos {a b : Rat} (hb : 0 < b) :
    absR (a / b) = absR a / b := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h,
      absR_of_nonneg
        (div_nonneg_of_nonneg_of_pos h hb)]
  · have hle : a / b ≤ 0 := by
      by_cases hc : a = 0
      · rw [hc]; grind
      · have hpos : 0 < (-a) / b :=
          div_pos_of_pos_of_pos (by grind) hb
        grind
    rw [absR_of_nonpos hle, absR_of_nonpos (by grind)]
    grind

/-- Rational power by recursion on the exponent. -/
@[expose] def powR (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => a * powR a n

theorem powR_zero (a : Rat) : powR a 0 = 1 := rfl

theorem powR_succ (a : Rat) (n : Nat) :
    powR a (n + 1) = a * powR a n := rfl

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) :
    0 ≤ powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; exact Rat.mul_nonneg ha ih

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; exact Rat.mul_pos ha ih

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have h := Rat.mul_le_mul_of_nonneg_left ih ha0
    grind

theorem powR_eq_zero_iff {a : Rat} {n : Nat} (hn : 0 < n) :
    powR a n = 0 ↔ a = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [powR_succ]
    constructor
    · intro h
      cases Rat.mul_eq_zero.mp h with
      | inl h1 => exact h1
      | inr h1 =>
        by_cases hk : k = 0
        · rw [hk] at h1; grind [powR]
        · exact (ih (by omega)).mp h1
    · intro h; rw [h]; grind

theorem absR_powR (a : Rat) (n : Nat) :
    absR (powR a n) = powR (absR a) n := by
  induction n with
  | zero => rw [powR_zero, powR_zero, absR_of_nonneg (by grind)]
  | succ k ih => rw [powR_succ, powR_succ, absR_mul, ih]

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + n * x ≤ powR (1 + x) n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [hcast]
    have hnn := nat_cast_nonneg k
    have h1 := Rat.mul_le_mul_of_nonneg_left ih
      (show (0 : Rat) ≤ 1 + x by grind)
    have h2 : (0 : Rat) ≤ k * (x * x) :=
      Rat.mul_nonneg hnn (sq_nonneg x)
    have hexp : (1 + x) * (1 + k * x)
        = 1 + ((k : Rat) + 1) * x + k * (x * x) := by
      grind
    grind

theorem powR_inv {r : Rat} (hr0 : 0 < r) (n : Nat) :
    powR (1 / r) n = 1 / powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ, ih]
    have hp := powR_pos hr0 k
    grind

theorem powR_decay_bound {r : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    powR r n ≤ 1 / (1 + n * ((1 - r) / r)) := by
  have hx : (0 : Rat) ≤ (1 - r) / r :=
    div_nonneg_of_nonneg_of_pos (by grind) hr0
  have hb := bernoulli hx n
  have hbase : (1 : Rat) + (1 - r) / r = 1 / r := by grind
  rw [hbase] at hb
  rw [powR_inv hr0 n] at hb
  have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
    have h := Rat.mul_nonneg (nat_cast_nonneg n) hx
    grind
  have hp := powR_pos hr0 n
  have hle : (1 + n * ((1 - r) / r)) * powR r n ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hb
      (by grind : (0 : Rat) ≤ powR r n)
    have e1 : 1 / powR r n * powR r n = 1 := by grind
    grind
  by_cases hc : powR r n
      ≤ 1 / (1 + n * ((1 - r) / r))
  · exact hc
  · exfalso
    have hlt : 1 / (1 + n * ((1 - r) / r)) < powR r n := by
      grind
    rw [Rat.div_lt_iff hden] at hlt
    grind

theorem powR_tendsto_zero {r : Rat} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, powR r n < eps := by
  by_cases hr : r = 0
  · exact ⟨1, by rw [hr]; grind [powR]⟩
  · have hrpos : 0 < r := by grind
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((1 / eps) / ((1 - r) / r))
    refine ⟨n, ?_⟩
    have hb := powR_decay_bound hrpos hr1 n
    have hx : (0 : Rat) < (1 - r) / r :=
      div_pos_of_pos_of_pos (by grind) hrpos
    have hgt : 1 / eps < n * ((1 - r) / r) := by
      rw [Rat.div_lt_iff hx] at hn
      have h := (Rat.mul_lt_mul_right hx).mpr hn
      grind
    have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
      have h := Rat.mul_nonneg (nat_cast_nonneg n)
        (by grind : (0 : Rat) ≤ (1 - r) / r)
      grind
    have hlt : 1 / (1 + n * ((1 - r) / r)) < eps := by
      rw [Rat.div_lt_iff hden]
      have h1 : (1 : Rat) / eps < 1 + n * ((1 - r) / r) := by
        grind
      have h2 := (Rat.mul_lt_mul_left heps).mpr h1
      have e : eps * (1 / eps) = 1 := by grind
      grind
    grind

/-! ## Readout definitions -/

/-- Speed a readout sees at declared expansion rate
`H`, distance `d`, and interface offset speed `u`:
the known Hubble term plus the candidate offset. -/
@[expose] def speed (H d u : Rat) : Rat := H * d + u

/-- Apparent expansion rate inferred at distance
`d`: speed over distance. -/
@[expose] def apparent (H d u : Rat) : Rat :=
  speed H d u / d

/-- Discrepancy of the apparent rate from the
declared rate. -/
@[expose] def discrepancy (H d u : Rat) : Rat :=
  apparent H d u - H

/-- Offset recovered from readouts `a1`, `a2` at
distances `d1`, `d2` by the exact two-distance
formula. -/
@[expose] def recoveredOffset
    (d1 d2 a1 a2 : Rat) : Rat :=
  (a1 - a2) / (1 / d1 - 1 / d2)

/-- Rate recovered from readouts `a1`, `a2` at
distances `d1`, `d2`. -/
@[expose] def recoveredRate
    (d1 d2 a1 a2 : Rat) : Rat :=
  a1 - recoveredOffset d1 d2 a1 a2 / d1

theorem apparent_eq {H d u : Rat} (hd : d ≠ 0) :
    apparent H d u = H + u / d := by
  unfold apparent speed
  grind

theorem discrepancy_eq {H d u : Rat} (hd : d ≠ 0) :
    discrepancy H d u = u / d := by
  unfold discrepancy
  rw [apparent_eq hd]
  grind

theorem speed_eq_of_apparent {H d u a : Rat}
    (hd : d ≠ 0) (h : apparent H d u = a) :
    speed H d u = a * d := by
  unfold apparent at h
  grind

theorem apparent_zero_offset (H d : Rat) (hd : d ≠ 0) :
    apparent H d 0 = H := by
  rw [apparent_eq hd]; grind

theorem discrepancy_zero_offset (H d : Rat) (hd : d ≠ 0) :
    discrepancy H d 0 = 0 := by
  rw [discrepancy_eq hd]; grind

theorem discrepancy_pos {H d u : Rat}
    (hd : 0 < d) (hu : 0 < u) :
    0 < discrepancy H d u := by
  rw [discrepancy_eq (by grind)]
  exact div_pos_of_pos_of_pos hu hd

theorem discrepancy_neg {H d u : Rat}
    (hd : 0 < d) (hu : u < 0) :
    discrepancy H d u < 0 := by
  rw [discrepancy_eq (by grind)]
  have hpos : 0 < (-u) / d :=
    div_pos_of_pos_of_pos (by grind) hd
  grind

theorem discrepancy_sign_constant {H d1 d2 u : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2) :
    (0 < discrepancy H d1 u ↔ 0 < discrepancy H d2 u)
      ∧ (discrepancy H d1 u < 0
        ↔ discrepancy H d2 u < 0)
      ∧ (discrepancy H d1 u = 0
        ↔ discrepancy H d2 u = 0) := by
  rw [discrepancy_eq (by grind : d1 ≠ 0),
    discrepancy_eq (by grind : d2 ≠ 0)]
  constructor
  · constructor
    · intro h
      by_cases hu : 0 < u
      · exact div_pos_of_pos_of_pos hu h2
      · have hle : u / d1 ≤ 0 := by
          by_cases hc : u = 0
          · rw [hc]; grind
          · have hp : 0 < (-u) / d1 :=
              div_pos_of_pos_of_pos (by grind) h1
            grind
        grind
    · intro h
      by_cases hu : 0 < u
      · exact div_pos_of_pos_of_pos hu h1
      · have hle : u / d2 ≤ 0 := by
          by_cases hc : u = 0
          · rw [hc]; grind
          · have hp : 0 < (-u) / d2 :=
              div_pos_of_pos_of_pos (by grind) h2
            grind
        grind
  constructor
  · constructor
    · intro h
      by_cases hu : u < 0
      · have hp : 0 < (-u) / d2 :=
          div_pos_of_pos_of_pos (by grind) h2
        grind
      · have hnn : 0 ≤ u / d1 :=
          div_nonneg_of_nonneg_of_pos (by grind) h1
        grind
    · intro h
      by_cases hu : u < 0
      · have hp : 0 < (-u) / d1 :=
          div_pos_of_pos_of_pos (by grind) h1
        grind
      · have hnn : 0 ≤ u / d2 :=
          div_nonneg_of_nonneg_of_pos (by grind) h2
        grind
  · constructor
    · intro h
      have hu : u = 0 := by
        by_cases hc : u = 0
        · exact hc
        · have : u / d1 ≠ 0 := by grind
          exact absurd h this
      rw [hu]; grind
    · intro h
      have hu : u = 0 := by
        by_cases hc : u = 0
        · exact hc
        · have : u / d2 ≠ 0 := by grind
          exact absurd h this
      rw [hu]; grind

theorem abs_discrepancy {H d u : Rat} (hd : 0 < d) :
    absR (discrepancy H d u) = absR u / d := by
  rw [discrepancy_eq (by grind), absR_div_of_pos hd]

theorem discrepancy_mul_distance {H d u : Rat}
    (hd : d ≠ 0) :
    d * discrepancy H d u = u := by
  rw [discrepancy_eq hd]; grind

theorem discrepancy_ratio {H d1 d2 u : Rat}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (hu : u ≠ 0) :
    discrepancy H d2 u / discrepancy H d1 u = d1 / d2 := by
  rw [discrepancy_eq h1, discrepancy_eq h2]
  grind

theorem abs_discrepancy_strict_mono {H d1 d2 u : Rat}
    (h1 : 0 < d1) (h2 : d1 < d2) (hu : u ≠ 0) :
    absR (discrepancy H d2 u)
      < absR (discrepancy H d1 u) := by
  rw [abs_discrepancy (by grind), abs_discrepancy h1]
  have hpos : 0 < absR u := absR_pos_of_ne hu
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < d2)]
  have h := (Rat.mul_lt_mul_left hpos).mpr h2
  have e : absR u / d1 * d2 = absR u * (d2 / d1) := by
    grind
  rw [e]
  have hgt : (1 : Rat) < d2 / d1 := by
    rw [Rat.lt_div_iff h1]; grind
  have h2' := (Rat.mul_lt_mul_left hpos).mpr hgt
  grind

theorem apparent_strict_mono_of_pos {H d1 d2 u : Rat}
    (h1 : 0 < d1) (h2 : d1 < d2) (hu : 0 < u) :
    apparent H d2 u < apparent H d1 u := by
  rw [apparent_eq (by grind : d2 ≠ 0),
    apparent_eq (by grind : d1 ≠ 0)]
  have h := abs_discrepancy_strict_mono (H := H) h1 h2
    (by grind : u ≠ 0)
  rw [abs_discrepancy (by grind), abs_discrepancy h1,
    absR_of_nonneg (by grind : (0 : Rat) ≤ u)] at h
  grind

theorem apparent_strict_anti_of_neg {H d1 d2 u : Rat}
    (h1 : 0 < d1) (h2 : d1 < d2) (hu : u < 0) :
    apparent H d1 u < apparent H d2 u := by
  rw [apparent_eq (by grind : d2 ≠ 0),
    apparent_eq (by grind : d1 ≠ 0)]
  have h := abs_discrepancy_strict_mono (H := H) h1 h2
    (by grind : u ≠ 0)
  rw [abs_discrepancy (by grind), abs_discrepancy h1,
    absR_of_nonpos (by grind : u ≤ 0)] at h
  have e1 : u / d1 = - ((-u) / d1) := by grind
  have e2 : u / d2 = - ((-u) / d2) := by grind
  rw [e1, e2]
  grind

/-- Main: the discrepancy is exactly the offset over
distance, keeps one sign, its absolute value is the
absolute offset over distance and strictly falls as
distance grows, and the ratio of discrepancies at
two distances is exactly the inverse distance
ratio. No constant discrepancy is possible at two
distinct distances unless the offset is zero. -/
theorem discrepancy_inverse_distance
    {H d1 d2 u : Rat}
    (h1 : 0 < d1) (h2 : d1 < d2) (hu : u ≠ 0) :
    discrepancy H d1 u = u / d1
      ∧ discrepancy H d2 u = u / d2
      ∧ absR (discrepancy H d1 u) = absR u / d1
      ∧ absR (discrepancy H d2 u)
        < absR (discrepancy H d1 u)
      ∧ discrepancy H d2 u / discrepancy H d1 u
        = d1 / d2
      ∧ discrepancy H d1 u ≠ discrepancy H d2 u
      ∧ (0 < discrepancy H d1 u
        ↔ 0 < discrepancy H d2 u) := by
  refine ⟨discrepancy_eq (by grind),
    discrepancy_eq (by grind), abs_discrepancy h1,
    abs_discrepancy_strict_mono h1 h2 hu,
    discrepancy_ratio (by grind) (by grind) hu, ?_,
    (discrepancy_sign_constant h1 (by grind)).1⟩
  intro hc
  have h := abs_discrepancy_strict_mono (H := H) h1 h2 hu
  rw [hc] at h
  grind

theorem inv_diff_ne {d1 d2 : Rat}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h12 : d1 ≠ d2) :
    1 / d1 - 1 / d2 ≠ 0 := by
  intro hc
  have e : (1 : Rat) / d1 - 1 / d2
      = (d2 - d1) / (d1 * d2) := by grind
  rw [e] at hc
  have hnum : d2 - d1 = 0 := by
    by_cases hn : d2 - d1 = 0
    · exact hn
    · have : (d2 - d1) / (d1 * d2) ≠ 0 := by grind
      exact absurd hc this
  exact h12 (by grind)

theorem recovered_of_apparent {H d1 d2 u : Rat}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h12 : d1 ≠ d2) :
    recoveredOffset d1 d2 (apparent H d1 u)
        (apparent H d2 u) = u
      ∧ recoveredRate d1 d2 (apparent H d1 u)
        (apparent H d2 u) = H := by
  rw [apparent_eq h1, apparent_eq h2]
  unfold recoveredOffset recoveredRate
  have hne := inv_diff_ne h1 h2 h12
  have e : H + u / d1 - (H + u / d2)
      = u * (1 / d1 - 1 / d2) := by grind
  rw [e]
  constructor
  · grind
  · unfold recoveredOffset
    rw [e]
    grind

theorem apparent_recovered {d1 d2 a1 a2 : Rat}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h12 : d1 ≠ d2) :
    apparent (recoveredRate d1 d2 a1 a2) d1
        (recoveredOffset d1 d2 a1 a2) = a1
      ∧ apparent (recoveredRate d1 d2 a1 a2) d2
        (recoveredOffset d1 d2 a1 a2) = a2 := by
  rw [apparent_eq h1, apparent_eq h2]
  unfold recoveredRate recoveredOffset
  have hne := inv_diff_ne h1 h2 h12
  constructor <;> grind

/-- Main: readouts at two distinct distances attain
exactly one pair (rate, offset): the recovered pair
reproduces both readouts, and every pair reproducing
both readouts equals it. Identification is exact,
with no fitted constant. -/
theorem two_distance_identification
    {d1 d2 a1 a2 : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2) (h12 : d1 ≠ d2) :
    apparent (recoveredRate d1 d2 a1 a2) d1
        (recoveredOffset d1 d2 a1 a2) = a1
      ∧ apparent (recoveredRate d1 d2 a1 a2) d2
        (recoveredOffset d1 d2 a1 a2) = a2
      ∧ ∀ H u : Rat,
        apparent H d1 u = a1 → apparent H d2 u = a2 →
        H = recoveredRate d1 d2 a1 a2
          ∧ u = recoveredOffset d1 d2 a1 a2 := by
  refine ⟨(apparent_recovered (by grind) (by grind) h12).1,
    (apparent_recovered (by grind) (by grind) h12).2, ?_⟩
  intro H u ha hb
  have hrec := recovered_of_apparent (H := H) (u := u)
    (by grind) (by grind) h12
  rw [ha, hb] at hrec
  exact ⟨hrec.2.symm, hrec.1.symm⟩

theorem three_distance_of_pair {H u d1 d2 d3 : Rat}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) :
    (apparent H d1 u - apparent H d2 u)
        * (1 / d1 - 1 / d3)
      = (apparent H d1 u - apparent H d3 u)
        * (1 / d1 - 1 / d2) := by
  rw [apparent_eq h1, apparent_eq h2, apparent_eq h3]
  grind

/-- Main: a third readout is consistent with some
(rate, offset) pair reproducing all three readouts
iff the exact cross condition holds. Mismatch is a
falsification of the candidate at those distances,
with no refit available. -/
theorem three_distance_consistency
    {d1 d2 d3 a1 a2 a3 : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3)
    (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) :
    (∃ H u : Rat, apparent H d1 u = a1
        ∧ apparent H d2 u = a2
        ∧ apparent H d3 u = a3)
      ↔ (a1 - a2) * (1 / d1 - 1 / d3)
        = (a1 - a3) * (1 / d1 - 1 / d2) := by
  constructor
  · rintro ⟨H, u, ha, hb, hc⟩
    have h := three_distance_of_pair (H := H) (u := u) (d1 := d1) (d2 := d2) (d3 := d3)
      (by grind) (by grind) (by grind)
    rw [ha, hb, hc] at h
    exact h
  · intro hcond
    refine ⟨recoveredRate d1 d2 a1 a2,
      recoveredOffset d1 d2 a1 a2,
      (apparent_recovered (by grind) (by grind) h12).1,
      (apparent_recovered (by grind) (by grind) h12).2, ?_⟩
    rw [apparent_eq (by grind : d3 ≠ 0)]
    unfold recoveredRate recoveredOffset
    have hne := inv_diff_ne (by grind : d1 ≠ 0)
      (by grind : d2 ≠ 0) h12
    have hne13 := inv_diff_ne (by grind : d1 ≠ 0)
      (by grind : d3 ≠ 0) h13
    grind

/-- Main: at positive distance the discrepancy is
within a declared tolerance iff the absolute offset
is below tolerance times distance; some distance
always attains the tolerance, and every distance at
or below the exact threshold fails it when the
offset is nonzero. The threshold is sharp. -/
theorem distance_tolerance_threshold
    {H u eps : Rat} (heps : 0 < eps) :
    (∀ d : Rat, 0 < d →
      (absR (discrepancy H d u) < eps
        ↔ absR u < eps * d))
      ∧ (∃ d : Rat, 0 < d
        ∧ absR (discrepancy H d u) < eps)
      ∧ ∀ d : Rat, 0 < d → u ≠ 0 →
        d ≤ absR u / eps →
        ¬ absR (discrepancy H d u) < eps := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [abs_discrepancy hd, Rat.div_lt_iff hd]
  · exact ⟨(absR u + eps) / eps,
      div_pos_of_pos_of_pos (a := absR u + eps) (b := eps) (by
        have := absR_nonneg u; grind) heps, by
      rw [abs_discrepancy
        (div_pos_of_pos_of_pos (a := absR u + eps) (b := eps) (by
          have := absR_nonneg u; grind) heps)]
      rw [Rat.div_lt_iff
        (div_pos_of_pos_of_pos (a := absR u + eps) (b := eps) (by
          have := absR_nonneg u; grind) heps)]
      have h1 : eps * ((absR u + eps) / eps)
          = absR u + eps := by grind
      grind⟩
  · intro d hd hu hle hlt
    rw [abs_discrepancy hd, Rat.div_lt_iff hd] at hlt
    have hpos : 0 < absR u := absR_pos_of_ne hu
    have h3 : eps * d ≤ absR u := by
      have h4 := Rat.mul_le_mul_of_nonneg_left hle (by grind : (0:Rat) ≤ eps)
      have e : eps * (absR u / eps) = absR u := by grind
      grind
    grind

end
