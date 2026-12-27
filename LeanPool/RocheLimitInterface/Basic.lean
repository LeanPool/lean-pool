/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Roche limit interface: cubed threshold

Known relation, stated plainly: the Roche limit,
the distance inside which tidal force pulls a
satellite apart against its own gravity, has
cubed distance proportional to a declared
coefficient times primary density over satellite
density. The coefficient absorbs the known
constants and the primary radius cubed and is
declared, not assigned. The Roche record is cited
qualitatively only; no measured value is used
anywhere, and no DOI is asserted for it in this
package. Candidate: the interface width sigma
softens the effective primary density by the
factor scale over scale plus sigma, so the cubed
Roche distance shrinks by exactly that factor, a
satellite that the sharp limit disrupts can stay
intact past an exact width threshold, and the
critical satellite density falls by the same
factor. Cubed quantities are carried directly; no
cube root is taken. The cubed shrinkage, the
intact window, and the width threshold are the
discriminator. Distinct from JeansCollapseInterface
(pressure against gravity in one cloud),
LostPlanetBreakup (far-loss breakup sign), and
ClusterCollisionOffset (centroid offset): here
width is read from where a satellite stops being
torn apart. Interval feasibility built in from
the start.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Roche
relation and the specified dynamics. No values
are assigned and no data is invented. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; no root and no floating
point.
-/

namespace LeanPool.RocheLimitInterface

public section

/-! ## Rational helpers -/


theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_pos {a : Rat} (ha : 0 < a) :
    0 < a * a :=
  Rat.mul_pos ha ha

theorem mul_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b :=
  Rat.mul_pos ha hb

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have hpos := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem div_lt_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff hc]

theorem lt_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a < b / c ↔ a * c < b := by
  rw [Rat.lt_div_iff hc]

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    by_cases he : a / c = b
    · have h2 : a = b * c := by
        have h3 := congrArg (fun x => x * c) he
        rw [Rat.div_mul_cancel (by grind : c ≠ 0)] at h3
        exact h3
      grind
    · have hlt : a / c < b := by grind
      rw [Rat.div_lt_iff hc] at hlt
      grind
  · intro h
    by_cases he : a = b * c
    · have h2 : a / c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b * c := by grind
      have h3 := (Rat.div_lt_iff hc).mpr hlt
      grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    by_cases he : a = b / c
    · have h2 : a * c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b / c := by grind
      rw [Rat.lt_div_iff hc] at hlt
      grind
  · intro h
    by_cases he : a * c = b
    · have h2 : a = b / c := by
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a * c < b := by grind
      have h3 := (Rat.lt_div_iff hc).mpr hlt
      grind

theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff_of_pos hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, le_div_iff_of_pos hd]

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem nat_cast_pos {n : Nat} (hn : 0 < n) :
    (0 : Rat) < n := by
  induction n with
  | zero => omega
  | succ k _ =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]
    have hnn := nat_cast_nonneg k
    grind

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

theorem mul_ne_zero_of_ne {x y : Rat}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h2 : y = x⁻¹ * (x * y) := by grind
  rw [h] at h2
  grind

/-! ## Candidate definitions -/

/-- Softening factor: scale over scale plus width.
The effective primary density is the sharp density
times this factor. -/
@[expose] def soft (H sigma : Rat) : Rat :=
  H / (H + sigma)

/-- Hesitance fraction: width over scale plus
width, the share of the sharp cubed Roche distance
held back. -/
@[expose] def hes (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Candidate cubed Roche distance: declared
coefficient times primary density times softening
over satellite density. -/
@[expose] def rocheCube
    (C P S H sigma : Rat) : Rat :=
  C * P * soft H sigma / S

/-- Sharp cubed Roche distance at zero width. -/
@[expose] def sharpCube (C P S : Rat) : Rat :=
  C * P / S

/-- Intact margin at cubed distance `x`: cubed
distance minus cubed Roche distance. Positive
means intact, negative means disrupted. -/
@[expose] def margin
    (C P S H sigma x : Rat) : Rat :=
  x - rocheCube C P S H sigma

/-- Critical satellite density at cubed distance
`x`: intact exactly above it, disrupted exactly
below it. -/
@[expose] def critSat
    (C P H sigma x : Rat) : Rat :=
  C * P * soft H sigma / x

/-- Critical primary density at cubed distance
`x`: intact exactly below it. -/
@[expose] def critPrim
    (C S H sigma x : Rat) : Rat :=
  x * S / (C * soft H sigma)

/-- Width recovered from a cubed Roche readout. -/
@[expose] def recoveredWidth
    (C P S H y : Rat) : Rat :=
  H * (C * P / (S * y) - 1)

/-- Softening recovered from a cubed Roche
readout. -/
@[expose] def recoveredSoft
    (C P S y : Rat) : Rat :=
  y * S / (C * P)

/-- Inspiral ramp in cubed distance: start minus
one declared decrement per step. -/
@[expose] def inspiral (x0 d : Rat) (n : Nat) : Rat :=
  x0 - n * d

/-- Accumulated intact margin along the inspiral
ramp, one margin readout per step. -/
@[expose] def marginSum
    (C P S H sigma x0 d : Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 => marginSum C P S H sigma x0 d n
      + margin C P S H sigma (inspiral x0 d n)

/-- Satellite density ramp: start plus one declared
increment per step. -/
@[expose] def densityRamp
    (S0 d : Rat) (n : Nat) : Rat :=
  S0 + n * d

theorem soft_def (H sigma : Rat) :
    soft H sigma = H / (H + sigma) := rfl

theorem hes_def (H sigma : Rat) :
    hes H sigma = sigma / (H + sigma) := rfl

theorem rocheCube_def (C P S H sigma : Rat) :
    rocheCube C P S H sigma
      = C * P * soft H sigma / S := rfl

theorem sharpCube_def (C P S : Rat) :
    sharpCube C P S = C * P / S := rfl

theorem margin_def (C P S H sigma x : Rat) :
    margin C P S H sigma x
      = x - rocheCube C P S H sigma := rfl

theorem critSat_def (C P H sigma x : Rat) :
    critSat C P H sigma x
      = C * P * soft H sigma / x := rfl

theorem critPrim_def (C S H sigma x : Rat) :
    critPrim C S H sigma x
      = x * S / (C * soft H sigma) := rfl

theorem recoveredWidth_def (C P S H y : Rat) :
    recoveredWidth C P S H y
      = H * (C * P / (S * y) - 1) := rfl

theorem recoveredSoft_def (C P S y : Rat) :
    recoveredSoft C P S y = y * S / (C * P) := rfl

theorem inspiral_def (x0 d : Rat) (n : Nat) :
    inspiral x0 d n = x0 - n * d := rfl

theorem densityRamp_def (S0 d : Rat) (n : Nat) :
    densityRamp S0 d n = S0 + n * d := rfl

/-! ## Softening facts -/

theorem soft_pos {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < soft H sigma := by
  show 0 < H / (H + sigma)
  rw [Rat.lt_div_iff (by grind)]
  grind

theorem soft_nonneg {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 ≤ soft H sigma := by
  show 0 ≤ H / (H + sigma)
  by_cases h : sigma = 0
  · rw [h]
    have hne : H + 0 ≠ 0 := by grind
    have e : H / (H + 0) = 1 := by grind
    rw [e]; grind
  · have hpos := soft_pos hH (show (0:Rat) < sigma by grind)
    have hpos2 : (0 : Rat) < H / (H + sigma) := hpos
    grind

theorem soft_lt_one {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    soft H sigma < 1 := by
  show H / (H + sigma) < 1
  rw [Rat.div_lt_iff (by grind)]
  grind

theorem soft_le_one {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    soft H sigma ≤ 1 := by
  by_cases h : sigma = 0
  · rw [h]
    show H / (H + 0) ≤ 1
    have hne : H + 0 ≠ 0 := by grind
    have e : H / (H + 0) = 1 := by grind
    rw [e]
    grind
  · have hlt := soft_lt_one hH (show (0:Rat) < sigma by grind)
    grind

theorem hes_pos {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < hes H sigma := by
  show 0 < sigma / (H + sigma)
  rw [Rat.lt_div_iff (by grind)]
  grind

theorem hes_lt_one {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    hes H sigma < 1 := by
  show sigma / (H + sigma) < 1
  rw [Rat.div_lt_iff (by grind)]
  grind

theorem soft_add_hes {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    soft H sigma + hes H sigma = 1 := by
  have hne : H + sigma ≠ 0 := by grind
  show H / (H + sigma) + sigma / (H + sigma) = 1
  grind

theorem soft_eq_half_at_scale {H : Rat}
    (hH : 0 < H) : soft H H = 1 / 2 := by
  have hne : H + H ≠ 0 := by grind
  show H / (H + H) = 1 / 2
  grind

theorem hes_eq_half_at_scale {H : Rat}
    (hH : 0 < H) : hes H H = 1 / 2 := by
  have hne : H + H ≠ 0 := by grind
  show H / (H + H) = 1 / 2
  grind

theorem soft_zero_width {H : Rat} (hH : 0 < H) :
    soft H 0 = 1 := by
  have hne : H + 0 ≠ 0 := by grind
  show H / (H + 0) = 1
  grind

theorem hes_zero_width {H : Rat} (_hH : 0 < H) :
    hes H 0 = 0 := by
  show 0 / (H + 0) = 0
  grind

theorem soft_antitone_width {H s1 s2 : Rat}
    (hH : 0 < H) (h1 : 0 < s1) (h2 : s1 < s2) :
    soft H s2 < soft H s1 := by
  show H / (H + s2) < H / (H + s1)
  rw [div_lt_div_of_pos (by grind) (by grind)]
  have key : H * (H + s1) < H * (H + s2) := by
    have hpos : 0 < H * (s2 - s1) :=
      Rat.mul_pos hH (by grind)
    have e : H * (H + s2)
        = H * (H + s1) + H * (s2 - s1) := by grind
    grind
  grind

theorem soft_monotone_scale {H1 H2 sigma : Rat}
    (h1 : 0 < H1) (h2 : H1 < H2)
    (hs : 0 < sigma) :
    soft H1 sigma < soft H2 sigma := by
  show H1 / (H1 + sigma) < H2 / (H2 + sigma)
  rw [div_lt_div_of_pos (by grind) (by grind)]
  have key : H1 * (H2 + sigma)
      < H2 * (H1 + sigma) := by
    have hpos : 0 < (H2 - H1) * sigma :=
      Rat.mul_pos (by grind) hs
    have e : H2 * (H1 + sigma)
        = H1 * (H2 + sigma) + (H2 - H1) * sigma := by
      grind
    grind
  grind

theorem soft_eq_iff_width_eq {H s1 s2 : Rat}
    (hH : 0 < H) (h1 : 0 < s1) (h2 : 0 < s2) :
    soft H s1 = soft H s2 ↔ s1 = s2 := by
  constructor
  · intro h
    by_cases hne : s1 = s2
    · exact hne
    · by_cases hlt : s1 < s2
      · have hlt2 := soft_antitone_width hH h1 hlt
        grind
      · have hlt3 : s2 < s1 := by grind
        have hlt4 := soft_antitone_width hH h2 hlt3
        grind
  · intro h; rw [h]

theorem soft_scaling (t H sigma : Rat)
    (ht : t ≠ 0) (_hH : H ≠ 0)
    (hsum : H + sigma ≠ 0) :
    soft (t * H) (t * sigma) = soft H sigma := by
  have hne : t * H + t * sigma ≠ 0 := by
    have e : t * H + t * sigma = t * (H + sigma) := by
      grind
    rw [e]
    exact mul_ne_zero_of_ne ht hsum
  show t * H / (t * H + t * sigma) = H / (H + sigma)
  grind

/-! ## Profile facts -/

theorem rocheCube_pos {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < rocheCube C P S H sigma :=
  div_pos_of_pos_of_pos
    (Rat.mul_pos (Rat.mul_pos hC hP)
      (soft_pos hH hs)) hS

theorem sharpCube_pos {C P S : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S) :
    0 < sharpCube C P S :=
  div_pos_of_pos_of_pos (Rat.mul_pos hC hP) hS

theorem rocheCube_eq_sharp_mul_soft
    {C P S H sigma : Rat} (_hS : S ≠ 0) :
    rocheCube C P S H sigma
      = sharpCube C P S * soft H sigma := by
  show C * P * soft H sigma / S
      = C * P / S * soft H sigma
  grind

theorem rocheCube_lt_sharp {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P S H sigma < sharpCube C P S := by
  rw [rocheCube_eq_sharp_mul_soft (by grind)]
  have hsharp := sharpCube_pos hC hP hS
  have hsoft := soft_lt_one hH hs
  have key := Rat.mul_lt_mul_of_pos_left hsoft hsharp
  grind

theorem sharp_sub_roche {C P S H sigma : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    sharpCube C P S - rocheCube C P S H sigma
      = sharpCube C P S * hes H sigma := by
  rw [rocheCube_eq_sharp_mul_soft (by grind)]
  have hsum := soft_add_hes hH hs
  have e : sharpCube C P S * hes H sigma
      = sharpCube C P S
        - sharpCube C P S * soft H sigma := by
    have h2 : sharpCube C P S * (soft H sigma
        + hes H sigma) = sharpCube C P S := by
      rw [hsum]; grind
    grind
  grind

theorem roche_ratio_sharp {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) :
    rocheCube C P S H sigma / sharpCube C P S
      = soft H sigma := by
  rw [rocheCube_eq_sharp_mul_soft (by grind)]
  have hne : sharpCube C P S ≠ 0 := by
    have := sharpCube_pos hC hP hS; grind
  grind

theorem rocheCube_at_scale {C P S H : Rat}
    (hH : 0 < H) (hS : S ≠ 0) :
    rocheCube C P S H H = sharpCube C P S / 2 := by
  rw [rocheCube_eq_sharp_mul_soft hS,
    soft_eq_half_at_scale hH]
  grind

theorem rocheCube_zero_width {C P S H : Rat}
    (hH : 0 < H) :
    rocheCube C P S H 0 = sharpCube C P S := by
  show C * P * soft H 0 / S = C * P / S
  rw [soft_zero_width hH]
  grind

theorem margin_pos_iff {C P S H sigma x : Rat} :
    0 < margin C P S H sigma x
      ↔ rocheCube C P S H sigma < x := by
  show 0 < x - rocheCube C P S H sigma ↔ _
  constructor <;> intro h <;> grind

theorem margin_neg_iff {C P S H sigma x : Rat} :
    margin C P S H sigma x < 0
      ↔ x < rocheCube C P S H sigma := by
  show x - rocheCube C P S H sigma < 0 ↔ _
  constructor <;> intro h <;> grind

theorem margin_zero_iff {C P S H sigma x : Rat} :
    margin C P S H sigma x = 0
      ↔ x = rocheCube C P S H sigma := by
  show x - rocheCube C P S H sigma = 0 ↔ _
  constructor <;> intro h <;> grind

theorem intact_iff_critSat {C P S H sigma x : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (hx : 0 < x) :
    rocheCube C P S H sigma < x
      ↔ critSat C P H sigma x < S := by
  show C * P * soft H sigma / S < x
      ↔ C * P * soft H sigma / x < S
  rw [Rat.div_lt_iff hS, Rat.div_lt_iff hx]
  constructor <;> intro h <;> grind

theorem disrupted_iff_critSat {C P S H sigma x : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (hx : 0 < x) :
    x < rocheCube C P S H sigma
      ↔ S < critSat C P H sigma x := by
  show x < C * P * soft H sigma / S
      ↔ S < C * P * soft H sigma / x
  rw [Rat.lt_div_iff hS, Rat.lt_div_iff hx]
  constructor <;> intro h <;> grind

theorem critSat_pos {C P H sigma x : Rat}
    (hC : 0 < C) (hP : 0 < P)
    (hH : 0 < H) (hs : 0 < sigma) (hx : 0 < x) :
    0 < critSat C P H sigma x :=
  div_pos_of_pos_of_pos
    (Rat.mul_pos (Rat.mul_pos hC hP)
      (soft_pos hH hs)) hx

theorem critSat_lt_sharp {C P H sigma x : Rat}
    (hC : 0 < C) (hP : 0 < P)
    (hH : 0 < H) (hs : 0 < sigma) (hx : 0 < x) :
    critSat C P H sigma x < C * P / x := by
  show C * P * soft H sigma / x < C * P / x
  rw [Rat.div_lt_iff hx]
  have e : C * P / x * x = C * P :=
    Rat.div_mul_cancel (by grind)
  rw [e]
  have hCP : 0 < C * P := Rat.mul_pos hC hP
  have key := Rat.mul_lt_mul_of_pos_left
    (soft_lt_one hH hs) hCP
  grind

theorem intact_window {C P S H sigma x : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (hlo : rocheCube C P S H sigma < x)
    (hhi : x < sharpCube C P S) :
    0 < margin C P S H sigma x
      ∧ x - sharpCube C P S < 0 := by
  constructor
  · exact margin_pos_iff.mpr hlo
  · grind

theorem width_threshold_intact
    {C P S H sigma x : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hx : 0 < x) :
    rocheCube C P S H sigma < x
      ↔ H * (C * P / (S * x) - 1) < sigma := by
  have hsoft := soft_pos hH hs
  have hsum : (0 : Rat) < H + sigma := by grind
  constructor
  · intro h
    have h2 : C * P * soft H sigma < x * S := by
      have := (Rat.div_lt_iff hS).mp h
      grind
    show H * (C * P / (S * x) - 1) < sigma
    rw [show H * (C * P / (S * x) - 1)
        = H * (C * P / (S * x)) - H by grind]
    have e1 : H * (C * P / (S * x))
        = H * (C * P) / (S * x) := by
      have hne : S * x ≠ 0 :=
        mul_ne_zero_of_ne (by grind) (by grind)
      grind
    rw [e1]
    suffices hgoal : H * (C * P) / (S * x)
        < sigma + H by grind
    rw [Rat.div_lt_iff (Rat.mul_pos hS hx)]
    have h3 : C * P * (H / (H + sigma)) < x * S := h2
    rw [show C * P * (H / (H + sigma))
        = C * P * H / (H + sigma) by
        have hne : H + sigma ≠ 0 := by grind
        grind] at h3
    rw [Rat.div_lt_iff hsum] at h3
    have key : H * (C * P)
        < (sigma + H) * (S * x) := by
      have e : (sigma + H) * (S * x)
          = x * S * (H + sigma) := by grind
      rw [e]
      have e2 : H * (C * P) = C * P * H := by grind
      rw [e2]; exact h3
    grind
  · intro h
    have h2 : H * (C * P / (S * x) - 1) < sigma := h
    rw [show H * (C * P / (S * x) - 1)
        = H * (C * P / (S * x)) - H by grind] at h2
    have e1 : H * (C * P / (S * x))
        = H * (C * P) / (S * x) := by
      have hne : S * x ≠ 0 :=
        mul_ne_zero_of_ne (by grind) (by grind)
      grind
    rw [e1] at h2
    have h2' : H * (C * P) / (S * x) < sigma + H := by
      grind
    rw [Rat.div_lt_iff (Rat.mul_pos hS hx)] at h2'
    show C * P * soft H sigma / S < x
    rw [Rat.div_lt_iff hS]
    show C * P * (H / (H + sigma)) < x * S
    rw [show C * P * (H / (H + sigma))
        = C * P * H / (H + sigma) by
        have hne : H + sigma ≠ 0 := by grind
        grind, Rat.div_lt_iff (by grind)]
    have key : C * P * H < x * S * (H + sigma) := by
      have e : x * S * (H + sigma)
          = (sigma + H) * (S * x) := by grind
      rw [e]
      have e2 : C * P * H = H * (C * P) := by grind
      rw [e2]
      have h3 : H * (C * P)
          < (sigma + H) * (S * x) := by grind
      exact h3
    exact key

theorem cross_readout_roche_critSat
    {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    critSat C P H sigma (rocheCube C P S H sigma)
      = S := by
  have hroche := rocheCube_pos hC hP hS hH hs
  have hne1 : S ≠ 0 := by grind
  have hne2 : C * P * soft H sigma ≠ 0 := by
    have hpos : 0 < C * P * soft H sigma :=
      Rat.mul_pos (Rat.mul_pos hC hP) (soft_pos hH hs)
    grind
  show C * P * soft H sigma
      / (C * P * soft H sigma / S) = S
  grind

theorem cross_readout_roche_critPrim
    {C P S H sigma : Rat}
    (hC : 0 < C) (_hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    critPrim C S H sigma (rocheCube C P S H sigma)
      = P := by
  have hne1 : S ≠ 0 := by grind
  have hne2 : C ≠ 0 := by grind
  have hne3 : soft H sigma ≠ 0 := by
    have := soft_pos hH hs; grind
  show (C * P * soft H sigma / S) * S
      / (C * soft H sigma) = P
  grind

theorem recoveredSoft_roche {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) :
    recoveredSoft C P S (rocheCube C P S H sigma)
      = soft H sigma := by
  have hne1 : C * P ≠ 0 := by
    have := Rat.mul_pos hC hP; grind
  have hne2 : S ≠ 0 := by grind
  show (C * P * soft H sigma / S) * S / (C * P)
      = soft H sigma
  grind

theorem recoveredWidth_roche {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    recoveredWidth C P S H
        (rocheCube C P S H sigma) = sigma := by
  have hne1 : H + sigma ≠ 0 := by grind
  have hne2 : S ≠ 0 := by grind
  have hne3 : C ≠ 0 := by grind
  have hne4 : P ≠ 0 := by grind
  have hne5 : H ≠ 0 := by grind
  show H * (C * P
      / (S * (C * P * (H / (H + sigma)) / S)) - 1)
      = sigma
  grind

theorem width_unique_of_roche_eq
    {C P S H s1 s2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (h1 : 0 < s1) (h2 : 0 < s2)
    (h : rocheCube C P S H s1
      = rocheCube C P S H s2) :
    s1 = s2 := by
  have e1 := recoveredWidth_roche hC hP hS hH h1
  have e2 := recoveredWidth_roche hC hP hS hH h2
  rw [h] at e1
  grind

theorem roche_antitone_width {C P S H s1 s2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (h1 : 0 < s1) (h2 : s1 < s2) :
    rocheCube C P S H s2 < rocheCube C P S H s1 := by
  have hsoft := soft_antitone_width hH h1 h2
  have hCP : 0 < C * P := Rat.mul_pos hC hP
  have key := Rat.mul_lt_mul_of_pos_left hsoft hCP
  show C * P * soft H s2 / S < C * P * soft H s1 / S
  rw [Rat.div_lt_iff hS]
  have e : C * P * soft H s1 / S * S
      = C * P * soft H s1 :=
    Rat.div_mul_cancel (by grind)
  rw [e]; exact key

theorem roche_monotone_primary {C P1 P2 S H sigma : Rat}
    (hC : 0 < C) (_h1 : 0 < P1) (h2 : P1 < P2)
    (hS : 0 < S) (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P1 S H sigma
      < rocheCube C P2 S H sigma := by
  have hsoft := soft_pos hH hs
  have key : C * P1 * soft H sigma
      < C * P2 * soft H sigma := by
    have h3 : C * P1 < C * P2 :=
      Rat.mul_lt_mul_of_pos_left h2 hC
    exact Rat.mul_lt_mul_of_pos_right h3 hsoft
  show C * P1 * soft H sigma / S
      < C * P2 * soft H sigma / S
  rw [Rat.div_lt_iff hS]
  have e : C * P2 * soft H sigma / S * S
      = C * P2 * soft H sigma :=
    Rat.div_mul_cancel (by grind)
  rw [e]; exact key

theorem roche_antitone_satellite
    {C P S1 S2 H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (h1 : 0 < S1)
    (h2 : S1 < S2) (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P S2 H sigma
      < rocheCube C P S1 H sigma := by
  have hnum : 0 < C * P * soft H sigma :=
    Rat.mul_pos (Rat.mul_pos hC hP) (soft_pos hH hs)
  show C * P * soft H sigma / S2
      < C * P * soft H sigma / S1
  rw [div_lt_div_of_pos (by grind) h1]
  have key : C * P * soft H sigma * S1
      < C * P * soft H sigma * S2 :=
    Rat.mul_lt_mul_of_pos_left h2 hnum
  grind

theorem roche_monotone_scale {C P S H1 H2 sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (h1 : 0 < H1) (h2 : H1 < H2) (hs : 0 < sigma) :
    rocheCube C P S H1 sigma
      < rocheCube C P S H2 sigma := by
  have hsoft := soft_monotone_scale h1 h2 hs
  have hCP : 0 < C * P := Rat.mul_pos hC hP
  have key := Rat.mul_lt_mul_of_pos_left hsoft hCP
  show C * P * soft H1 sigma / S
      < C * P * soft H2 sigma / S
  rw [Rat.div_lt_iff hS]
  have e : C * P * soft H2 sigma / S * S
      = C * P * soft H2 sigma :=
    Rat.div_mul_cancel (by grind)
  rw [e]; exact key

theorem ratio_two_satellite {C P S1 S2 H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (h1 : 0 < S1)
    (h2 : 0 < S2) (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P S1 H sigma
        / rocheCube C P S2 H sigma = S2 / S1 := by
  have hne1 : S1 ≠ 0 := by grind
  have hne2 : S2 ≠ 0 := by grind
  have hne3 : C * P * soft H sigma ≠ 0 := by
    have hpos : 0 < C * P * soft H sigma :=
      Rat.mul_pos (Rat.mul_pos hC hP) (soft_pos hH hs)
    grind
  show (C * P * soft H sigma / S1)
      / (C * P * soft H sigma / S2) = S2 / S1
  grind

theorem ratio_two_primary {C P1 P2 S H sigma : Rat}
    (hC : 0 < C) (_h1 : 0 < P1) (h2 : 0 < P2)
    (hS : 0 < S) (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P1 S H sigma
        / rocheCube C P2 S H sigma = P1 / P2 := by
  have hne1 : S ≠ 0 := by grind
  have hne2 : C ≠ 0 := by grind
  have hne3 : P2 ≠ 0 := by grind
  have hne4 : soft H sigma ≠ 0 := by
    have := soft_pos hH hs; grind
  show (C * P1 * soft H sigma / S)
      / (C * P2 * soft H sigma / S) = P1 / P2
  grind

theorem ratio_closure_three
    {C P S1 S2 S3 H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (h1 : 0 < S1)
    (h2 : 0 < S2) (h3 : 0 < S3)
    (hH : 0 < H) (hs : 0 < sigma) :
    (rocheCube C P S1 H sigma
        / rocheCube C P S2 H sigma)
      * (rocheCube C P S2 H sigma
        / rocheCube C P S3 H sigma)
      * (rocheCube C P S3 H sigma
        / rocheCube C P S1 H sigma) = 1 := by
  rw [ratio_two_satellite hC hP h1 h2 hH hs,
    ratio_two_satellite hC hP h2 h3 hH hs,
    ratio_two_satellite hC hP h3 h1 hH hs]
  have hne1 : S1 ≠ 0 := by grind
  have hne2 : S2 ≠ 0 := by grind
  have hne3 : S3 ≠ 0 := by grind
  grind

/-! ## Basic mains -/

theorem roche_profile_exact
    {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < rocheCube C P S H sigma
      ∧ rocheCube C P S H sigma
        = sharpCube C P S * soft H sigma
      ∧ rocheCube C P S H sigma < sharpCube C P S
      ∧ sharpCube C P S - rocheCube C P S H sigma
        = sharpCube C P S * hes H sigma
      ∧ rocheCube C P S H sigma / sharpCube C P S
        = soft H sigma
      ∧ soft H sigma + hes H sigma = 1
      ∧ 0 < soft H sigma ∧ soft H sigma < 1
      ∧ rocheCube C P S H H = sharpCube C P S / 2 := by
  refine ⟨rocheCube_pos hC hP hS hH hs,
    rocheCube_eq_sharp_mul_soft (by grind),
    rocheCube_lt_sharp hC hP hS hH hs,
    sharp_sub_roche hC hP hS hH hs,
    roche_ratio_sharp hC hP hS hH hs,
    soft_add_hes hH hs, soft_pos hH hs,
    soft_lt_one hH hs, ?_⟩
  rw [rocheCube_eq_sharp_mul_soft (by grind),
    soft_eq_half_at_scale hH]
  grind

theorem disruption_threshold
    {C P S H sigma x : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hx : 0 < x) :
    (0 < margin C P S H sigma x
      ↔ rocheCube C P S H sigma < x)
      ∧ (margin C P S H sigma x < 0
        ↔ x < rocheCube C P S H sigma)
      ∧ (margin C P S H sigma x = 0
        ↔ x = rocheCube C P S H sigma)
      ∧ (rocheCube C P S H sigma < x
        ↔ critSat C P H sigma x < S)
      ∧ (x < rocheCube C P S H sigma
        ↔ S < critSat C P H sigma x)
      ∧ 0 < critSat C P H sigma x
      ∧ critSat C P H sigma x < C * P / x := by
  exact ⟨margin_pos_iff, margin_neg_iff,
    margin_zero_iff,
    intact_iff_critSat hC hP hS hH hs hx,
    disrupted_iff_critSat hC hP hS hH hs hx,
    critSat_pos hC hP hH hs hx,
    critSat_lt_sharp hC hP hH hs hx⟩

theorem width_elimination_threshold
    {C P S H sigma x : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hx : 0 < x) :
    (rocheCube C P S H sigma < x
      ↔ H * (C * P / (S * x) - 1) < sigma)
      ∧ (rocheCube C P S H sigma < x
        → x < sharpCube C P S
        → 0 < margin C P S H sigma x
          ∧ x - sharpCube C P S < 0)
      ∧ rocheCube C P S H sigma < sharpCube C P S := by
  refine ⟨width_threshold_intact hC hP hS hH hs hx,
    fun hlo hhi => intact_window hC hP hS hH hs hlo hhi,
    rocheCube_lt_sharp hC hP hS hH hs⟩

theorem cross_readout_consistency
    {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    critSat C P H sigma (rocheCube C P S H sigma) = S
      ∧ critPrim C S H sigma
          (rocheCube C P S H sigma) = P
      ∧ recoveredSoft C P S
          (rocheCube C P S H sigma) = soft H sigma
      ∧ recoveredWidth C P S H
          (rocheCube C P S H sigma) = sigma := by
  exact ⟨cross_readout_roche_critSat hC hP hS hH hs,
    cross_readout_roche_critPrim hC hP hS hH hs,
    recoveredSoft_roche hC hP hS hH hs,
    recoveredWidth_roche hC hP hS hH hs⟩

theorem width_identification
    {C P S H s1 s2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (h1 : 0 < s1) (h2 : 0 < s2) :
    recoveredWidth C P S H
        (rocheCube C P S H s1) = s1
      ∧ (rocheCube C P S H s1
          = rocheCube C P S H s2 → s1 = s2)
      ∧ (soft H s1 = soft H s2 ↔ s1 = s2) := by
  exact ⟨recoveredWidth_roche hC hP hS hH h1,
    fun h => width_unique_of_roche_eq
      hC hP hS hH h1 h2 h,
    soft_eq_iff_width_eq hH h1 h2⟩

theorem ratio_closure
    {C P P2 S S2 S3 H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hP2 : 0 < P2)
    (hS : 0 < S) (hS2 : 0 < S2) (hS3 : 0 < S3)
    (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P S H sigma
        / rocheCube C P S2 H sigma = S2 / S
      ∧ rocheCube C P S H sigma
          / rocheCube C P2 S H sigma = P / P2
      ∧ (rocheCube C P S H sigma
            / rocheCube C P S2 H sigma)
          * (rocheCube C P S2 H sigma
            / rocheCube C P S3 H sigma)
          * (rocheCube C P S3 H sigma
            / rocheCube C P S H sigma) = 1 := by
  exact ⟨ratio_two_satellite hC hP hS hS2 hH hs,
    ratio_two_primary hC hP hP2 hS hH hs,
    ratio_closure_three hC hP hS hS2 hS3 hH hs⟩

theorem monotonicity_exact
    {C P P2 S S2 H H2 s1 s2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hP2 : P < P2)
    (hS : 0 < S) (hS2 : S < S2)
    (hH : 0 < H) (hH2 : H < H2)
    (h1 : 0 < s1) (h2 : s1 < s2) :
    rocheCube C P S H s2 < rocheCube C P S H s1
      ∧ rocheCube C P S H s1
          < rocheCube C P2 S H s1
      ∧ rocheCube C P S2 H s1
          < rocheCube C P S H s1
      ∧ rocheCube C P S H s1
          < rocheCube C P S H2 s1 := by
  exact ⟨roche_antitone_width hC hP hS hH h1 h2,
    roche_monotone_primary hC hP hP2 hS hH h1,
    roche_antitone_satellite hC hP hS hS2 hH h1,
    roche_monotone_scale hC hP hS hH hH2 h1⟩

