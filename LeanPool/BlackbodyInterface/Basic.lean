/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Blackbody interface: flux and peak readouts

Known relations, stated plainly: blackbody flux is
a declared coefficient times the fourth power of
temperature, and peak wavelength times temperature
is a declared coefficient. Both coefficients absorb
the known constants and are declared, not assigned.
The blackbody record (Stefan-Boltzmann flux law
and Wien displacement law) is cited qualitatively
only; no measured value is used anywhere, and no
DOI is asserted for it in this package. Candidate:
the radiating surface is read through an interface
of width sigma, so the effective temperature is the
sharp temperature times the softening share scale
over scale plus sigma. Flux then falls below sharp
by the fourth power of the softening share while
peak wavelength rises above sharp by its reciprocal,
and the two readouts must agree: flux times the
fourth power of peak wavelength is exactly the flux
coefficient times the fourth power of the peak
coefficient, independent of temperature, scale, and
width. That cross-readout invariant, with flux
suppressed quartically and peak shifted
reciprocally, is the discriminator. Distinct from
HawkingEvaporationInterface (temperature inverse in
mass), StandardCandleFluxInterface (flux inverse
square in distance), and AcousticRulerInterface
(angle inverse in distance): here one effective
temperature drives two readouts in opposite
directions and their product invariant must hold.
Interval feasibility built in from the start.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known blackbody
relations and the specified dynamics. No values
are assigned and no data is invented. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; the fourth power is
carried as repeated multiplication, no root or
floating point.
-/

namespace LeanPool.BlackbodyInterface

public section

/-! ## Rational helpers -/

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) :
    a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
  grind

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
  · have := div_pos_of_pos_of_pos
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
        exact Rat.div_mul_cancel (by grind)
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
    have := nat_cast_nonneg k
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


/-! ## Candidate definitions -/

/-- Softening share: scale over scale plus width. -/
@[expose] def soften (H sigma : Rat) : Rat :=
  H / (H + sigma)

/-- Hesitance share: width over scale plus width. -/
@[expose] def hesitance (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Fourth power as repeated multiplication. -/
@[expose] def quartic (x : Rat) : Rat :=
  x * x * x * x

/-- Effective temperature: sharp temperature times
the softening share. -/
@[expose] def effTemp (T H sigma : Rat) : Rat :=
  T * soften H sigma

/-- Sharp flux at zero width. -/
@[expose] def sharpFlux (a T : Rat) : Rat :=
  a * quartic T

/-- Candidate flux: coefficient times fourth power
of effective temperature. -/
@[expose] def flux (a T H sigma : Rat) : Rat :=
  a * quartic (effTemp T H sigma)

/-- Sharp peak wavelength at zero width. -/
@[expose] def sharpPeak (b T : Rat) : Rat :=
  b / T

/-- Candidate peak wavelength: peak coefficient
over effective temperature. -/
@[expose] def peak (b T H sigma : Rat) : Rat :=
  b / effTemp T H sigma

/-- Width recovered from sharp temperature, scale,
and an effective temperature readout. -/
@[expose] def recoveredWidth (T H e : Rat) : Rat :=
  H * (T - e) / e

/-- Effective temperature recovered from a peak
readout. -/
@[expose] def recoveredTemp (b lam : Rat) : Rat :=
  b / lam

/-- Width recovered from a peak readout. -/
@[expose] def recoveredWidthFromPeak
    (T H b lam : Rat) : Rat :=
  recoveredWidth T H (recoveredTemp b lam)

/-- Temperature ramp: start plus one declared
increment per step. -/
@[expose] def ramp (T0 h : Rat) (n : Nat) : Rat :=
  T0 + n * h

/-- Accumulated effective temperature along the
ramp. -/
@[expose] def effTempSum (T0 h H sigma : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => effTempSum T0 h H sigma n
      + effTemp (ramp T0 h n) H sigma

/-- Accumulated cross-readout invariant along the
ramp: flux times fourth power of peak, per step. -/
@[expose] def invariantSum
    (a b T0 h H sigma : Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 => invariantSum a b T0 h H sigma n
      + flux a (ramp T0 h n) H sigma
        * quartic (peak b (ramp T0 h n) H sigma)

/-- Accumulated flux along the ramp. -/
@[expose] def fluxSum (a T0 h H sigma : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => fluxSum a T0 h H sigma n
      + flux a (ramp T0 h n) H sigma

theorem soften_def (H sigma : Rat) :
    soften H sigma = H / (H + sigma) := rfl

theorem hesitance_def (H sigma : Rat) :
    hesitance H sigma = sigma / (H + sigma) := rfl

theorem quartic_def (x : Rat) :
    quartic x = x * x * x * x := rfl

theorem effTemp_def (T H sigma : Rat) :
    effTemp T H sigma = T * soften H sigma := rfl

theorem flux_def (a T H sigma : Rat) :
    flux a T H sigma
      = a * quartic (effTemp T H sigma) := rfl

theorem peak_def (b T H sigma : Rat) :
    peak b T H sigma = b / effTemp T H sigma := rfl

/-! ## Quartic helpers -/

theorem quartic_pos {x : Rat} (hx : 0 < x) :
    0 < quartic x := by
  unfold quartic
  have h1 : 0 < x * x := Rat.mul_pos hx hx
  have h2 : 0 < x * x * x := Rat.mul_pos h1 hx
  exact Rat.mul_pos h2 hx

theorem quartic_nonneg {x : Rat} (hx : 0 ≤ x) :
    0 ≤ quartic x := by
  unfold quartic
  have h1 : 0 ≤ x * x := Rat.mul_nonneg hx hx
  have h2 : 0 ≤ x * x * x := Rat.mul_nonneg h1 hx
  exact Rat.mul_nonneg h2 hx

theorem sq_lt_sq {x y : Rat} (hx : 0 ≤ x) (h : x < y) :
    x * x < y * y := by
  by_cases hx0 : x = 0
  · rw [hx0]
    have hy : 0 < y := by grind
    have := Rat.mul_pos hy hy
    grind
  · have hxp : 0 < x := by grind
    have hy : 0 < y := by grind
    have h1 := Rat.mul_lt_mul_of_pos_left h hxp
    have h2 := Rat.mul_lt_mul_of_pos_right h hy
    grind

theorem sq_le_sq {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) :
    x * x ≤ y * y := by
  by_cases he : x = y
  · rw [he]; grind
  · have := sq_lt_sq hx (show x < y by grind)
    grind

theorem quartic_lt_quartic {x y : Rat} (hx : 0 ≤ x)
    (h : x < y) : quartic x < quartic y := by
  unfold quartic
  have h2 := sq_lt_sq hx h
  have h2nn : 0 ≤ x * x := Rat.mul_nonneg hx hx
  have h4 := sq_lt_sq h2nn h2
  grind

theorem quartic_le_quartic {x y : Rat} (hx : 0 ≤ x)
    (h : x ≤ y) : quartic x ≤ quartic y := by
  by_cases he : x = y
  · rw [he]; grind
  · have := quartic_lt_quartic hx (show x < y by grind)
    grind

theorem quartic_eq_iff {x y : Rat} (hx : 0 < x)
    (hy : 0 < y) : quartic x = quartic y ↔ x = y := by
  constructor
  · intro h
    by_cases hlt : x < y
    · have := quartic_lt_quartic (by grind) hlt
      grind
    · by_cases hgt : y < x
      · have := quartic_lt_quartic (by grind) hgt
        grind
      · grind
  · intro h; rw [h]

theorem quartic_mul (x y : Rat) :
    quartic (x * y) = quartic x * quartic y := by
  unfold quartic; grind

theorem quartic_div {x y : Rat} (hy : y ≠ 0) :
    quartic (x / y) = quartic x / quartic y := by
  unfold quartic
  have h1 : y * y ≠ 0 := by grind
  have h2 : y * y * y ≠ 0 := by grind
  have h3 : y * y * y * y ≠ 0 := by grind
  grind

theorem quartic_one : quartic 1 = 1 := by
  unfold quartic; grind

theorem quartic_half (x : Rat) :
    quartic (x / 2) = quartic x / 16 := by
  unfold quartic; grind

theorem quartic_gt_self {x : Rat} (hx : 1 < x) :
    x < quartic x := by
  unfold quartic
  have h1 : x < x * x := by
    have := Rat.mul_lt_mul_of_pos_left hx
      (show (0:Rat) < x by grind)
    grind
  have h2 : x * x < x * x * x := by
    have hxp : (0:Rat) < x * x :=
      Rat.mul_pos (by grind) (by grind)
    have := Rat.mul_lt_mul_of_pos_left hx hxp
    grind
  have h3 : x * x * x < x * x * x * x := by
    have hxp : (0:Rat) < x * x * x := by
      have h1p : (0:Rat) < x * x :=
        Rat.mul_pos (by grind) (by grind)
      exact Rat.mul_pos h1p (by grind)
    have := Rat.mul_lt_mul_of_pos_left hx hxp
    grind
  grind

theorem quartic_lt_self {x : Rat} (hx0 : 0 < x)
    (hx1 : x < 1) : quartic x < x := by
  unfold quartic
  have h1 : x * x < x := by
    have := Rat.mul_lt_mul_of_pos_left hx1 hx0
    grind
  have h2 : x * x * x < x * x := by
    have hxp : (0:Rat) < x * x := Rat.mul_pos hx0 hx0
    have := Rat.mul_lt_mul_of_pos_left hx1 hxp
    grind
  have h3 : x * x * x * x < x * x * x := by
    have h1p : (0:Rat) < x * x := Rat.mul_pos hx0 hx0
    have hxp : (0:Rat) < x * x * x :=
      Rat.mul_pos h1p hx0
    have := Rat.mul_lt_mul_of_pos_left hx1 hxp
    grind
  grind

theorem quartic_lt_one {x : Rat} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : quartic x < 1 := by
  by_cases hx : x = 0
  · rw [hx]; unfold quartic; grind
  · have h := quartic_lt_self (show 0 < x by grind) hx1
    grind

/-! ## Softening and hesitance -/

theorem soften_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < soften H sigma :=
  div_pos_of_pos_of_pos hH (by grind)

theorem soften_le_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : soften H sigma ≤ 1 := by
  rw [soften_def, div_le_iff_of_pos (by grind : 0 < H + sigma)]
  grind

theorem soften_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : soften H sigma < 1 := by
  rw [soften_def, div_lt_iff_of_pos (by grind : 0 < H + sigma)]
  grind

theorem soften_eq_one_of_zero_width {H : Rat}
    (hH : 0 < H) : soften H 0 = 1 := by
  unfold soften
  have hne : H ≠ 0 := by grind
  grind

theorem soften_eq_one_iff {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    soften H sigma = 1 ↔ sigma = 0 := by
  constructor
  · intro h
    by_cases hsig : sigma = 0
    · exact hsig
    · have hlt := soften_lt_one hH
        (show 0 < sigma by grind)
      grind
  · intro h
    rw [h]
    exact soften_eq_one_of_zero_width hH

theorem hesitance_nonneg {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 ≤ hesitance H sigma :=
  div_nonneg_of_nonneg_of_pos hs (by grind)

theorem hesitance_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : 0 < hesitance H sigma :=
  div_pos_of_pos_of_pos hs (by grind)

theorem hesitance_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : hesitance H sigma < 1 := by
  rw [hesitance_def,
    div_lt_iff_of_pos (by grind : 0 < H + sigma)]
  grind

theorem soften_add_hesitance {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    soften H sigma + hesitance H sigma = 1 := by
  unfold soften hesitance
  have hne : H + sigma ≠ 0 := by grind
  grind

theorem soften_half {H : Rat} (hH : 0 < H) :
    soften H H = 1 / 2 := by
  unfold soften
  have hne : H + H ≠ 0 := by grind
  grind

theorem hesitance_half {H : Rat} (hH : 0 < H) :
    hesitance H H = 1 / 2 := by
  unfold hesitance
  have hne : H + H ≠ 0 := by grind
  grind

theorem soften_antitone {H s1 s2 : Rat} (hH : 0 < H)
    (hs1 : 0 ≤ s1) (h : s1 < s2) :
    soften H s2 < soften H s1 := by
  unfold soften
  rw [div_lt_div_of_pos (by grind) (by grind)]
  have h1 : H * (H + s1) < H * (H + s2) :=
    Rat.mul_lt_mul_of_pos_left (by grind) hH
  grind

theorem hesitance_mono {H s1 s2 : Rat} (hH : 0 < H)
    (hs1 : 0 ≤ s1) (h : s1 < s2) :
    hesitance H s1 < hesitance H s2 := by
  have e1 := soften_add_hesitance hH hs1
  have e2 := soften_add_hesitance hH (by grind : 0 ≤ s2)
  have hlt := soften_antitone hH hs1 h
  grind

theorem soften_scale {k H sigma : Rat} (hk : 0 < k)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    soften (k * H) (k * sigma) = soften H sigma := by
  unfold soften
  have h1 : k * H + k * sigma ≠ 0 := by
    have := Rat.mul_pos hk (show 0 < H + sigma by grind)
    grind
  have h2 : H + sigma ≠ 0 := by grind
  have h3 : k ≠ 0 := by grind
  grind

theorem hesitance_scale {k H sigma : Rat} (hk : 0 < k)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance (k * H) (k * sigma) = hesitance H sigma := by
  have e1 := soften_add_hesitance (Rat.mul_pos hk hH)
    (Rat.mul_nonneg (show (0 : Rat) ≤ k by grind) hs)
  have e2 := soften_add_hesitance hH hs
  have e3 := soften_scale hk hH hs
  grind


/-! ## Effective temperature -/

theorem effTemp_pos {T H sigma : Rat} (hT : 0 < T)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < effTemp T H sigma :=
  Rat.mul_pos hT (soften_pos hH hs)

theorem effTemp_le_T {T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effTemp T H sigma ≤ T := by
  unfold effTemp
  have h1 := soften_le_one hH hs
  have h2 := Rat.mul_le_mul_of_nonneg_left h1
    (by grind : (0 : Rat) ≤ T)
  grind

theorem effTemp_lt_T {T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) :
    effTemp T H sigma < T := by
  unfold effTemp
  have h1 := soften_lt_one hH hs
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hT
  grind

theorem effTemp_eq_sub {T H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    effTemp T H sigma
      = T - T * hesitance H sigma := by
  unfold effTemp
  have e := soften_add_hesitance hH hs
  grind

theorem held_back_pos {T H sigma : Rat} (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < T * hesitance H sigma :=
  Rat.mul_pos hT (hesitance_pos hH hs)

theorem effTemp_antitone {T H s1 s2 : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs1 : 0 ≤ s1)
    (h : s1 < s2) :
    effTemp T H s2 < effTemp T H s1 := by
  unfold effTemp
  exact Rat.mul_lt_mul_of_pos_left
    (soften_antitone hH hs1 h) hT

theorem effTemp_mono_le {T H s1 s2 : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs1 : 0 ≤ s1)
    (h : s1 ≤ s2) :
    effTemp T H s2 ≤ effTemp T H s1 := by
  by_cases he : s1 = s2
  · rw [he]; grind
  · have := effTemp_antitone hT hH hs1
      (show s1 < s2 by grind)
    grind

theorem effTemp_zero_width {T H : Rat} (hH : 0 < H) :
    effTemp T H 0 = T := by
  unfold effTemp
  rw [soften_eq_one_of_zero_width hH]
  grind

theorem effTemp_half {T H : Rat} (hH : 0 < H) :
    effTemp T H H = T / 2 := by
  unfold effTemp
  rw [soften_half hH]
  grind

theorem effTemp_mono_T {t1 t2 H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (h : t1 < t2) :
    effTemp t1 H sigma < effTemp t2 H sigma := by
  unfold effTemp
  exact Rat.mul_lt_mul_of_pos_right h (soften_pos hH hs)


/-! ## Flux readout -/

theorem flux_pos {a T H sigma : Rat} (ha : 0 < a)
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < flux a T H sigma :=
  Rat.mul_pos ha
    (quartic_pos (effTemp_pos hT hH hs))

theorem sharpFlux_pos {a T : Rat} (ha : 0 < a)
    (hT : 0 < T) : 0 < sharpFlux a T :=
  Rat.mul_pos ha (quartic_pos hT)

theorem flux_eq_sharp_mul {a T H sigma : Rat} :
    flux a T H sigma
      = sharpFlux a T * quartic (soften H sigma) := by
  unfold flux sharpFlux effTemp
  rw [quartic_mul]
  grind

theorem flux_div_sharp {a T H sigma : Rat} (ha : 0 < a)
    (hT : 0 < T) :
    flux a T H sigma / sharpFlux a T
      = quartic (soften H sigma) := by
  rw [flux_eq_sharp_mul]
  have hne : sharpFlux a T ≠ 0 := by
    have := sharpFlux_pos ha hT
    grind
  grind

theorem flux_le_sharp {a T H sigma : Rat} (ha : 0 < a)
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    flux a T H sigma ≤ sharpFlux a T := by
  rw [flux_eq_sharp_mul]
  have h1 : quartic (soften H sigma) ≤ 1 := by
    have hle := quartic_le_quartic
      (by have := soften_pos hH hs; grind)
      (soften_le_one hH hs)
    rw [quartic_one] at hle
    exact hle
  have h2 : sharpFlux a T * quartic (soften H sigma)
      ≤ sharpFlux a T * 1 :=
    Rat.mul_le_mul_of_nonneg_left h1
      (by have := sharpFlux_pos ha hT; grind)
  rwa [Rat.mul_one] at h2

theorem flux_lt_sharp {a T H sigma : Rat} (ha : 0 < a)
    (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) :
    flux a T H sigma < sharpFlux a T := by
  rw [flux_eq_sharp_mul]
  have h1 : quartic (soften H sigma) < 1 :=
    quartic_lt_one (x := soften H sigma)
      (by have := soften_pos (sigma := sigma) hH (by grind); grind)
      (soften_lt_one hH hs)
  have hpos := sharpFlux_pos ha hT
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hpos
  grind

theorem flux_deficit {a T H sigma : Rat} :
    sharpFlux a T - flux a T H sigma
      = sharpFlux a T
        * (1 - quartic (soften H sigma)) := by
  rw [flux_eq_sharp_mul]; grind

theorem flux_deficit_pos {a T H sigma : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 < sigma) :
    0 < sharpFlux a T - flux a T H sigma := by
  have := flux_lt_sharp ha hT hH hs
  grind

theorem flux_half {a T H : Rat} (hH : 0 < H) :
    flux a T H H = sharpFlux a T / 16 := by
  rw [flux_eq_sharp_mul, soften_half hH]
  unfold quartic
  have h : (1:Rat)/2 * (1/2) * (1/2) * (1/2) = 1/16 := by grind
  rw [h]; grind

theorem flux_zero_width {a T H : Rat} (hH : 0 < H) :
    flux a T H 0 = sharpFlux a T := by
  rw [flux_eq_sharp_mul,
    soften_eq_one_of_zero_width hH, quartic_one]
  grind

theorem flux_antitone_width {a T H s1 s2 : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs1 : 0 ≤ s1) (h : s1 < s2) :
    flux a T H s2 < flux a T H s1 := by
  unfold flux
  have h1 := effTemp_antitone hT hH hs1 h
  have h2 : quartic (effTemp T H s2)
      < quartic (effTemp T H s1) :=
    quartic_lt_quartic
      (by have := effTemp_pos (sigma := s2) hT hH (by grind); grind) h1
  exact Rat.mul_lt_mul_of_pos_left h2 ha

theorem flux_mono_width_le {a T H s1 s2 : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs1 : 0 ≤ s1) (h : s1 ≤ s2) :
    flux a T H s2 ≤ flux a T H s1 := by
  by_cases he : s1 = s2
  · rw [he]; grind
  · have := flux_antitone_width ha hT hH hs1
      (show s1 < s2 by grind)
    grind

theorem flux_mono_temp {a t1 t2 H sigma : Rat}
    (ha : 0 < a) (ht1 : 0 < t1) (h : t1 < t2)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    flux a t1 H sigma < flux a t2 H sigma := by
  unfold flux
  have h1 := effTemp_mono_T hH hs h
  have h2 := quartic_lt_quartic
    (by have := effTemp_pos ht1 hH hs; grind) h1
  exact Rat.mul_lt_mul_of_pos_left h2 ha

theorem flux_mono_coeff {a1 a2 T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : a1 < a2) :
    flux a1 T H sigma < flux a2 T H sigma := by
  unfold flux
  exact Rat.mul_lt_mul_of_pos_right h
    (quartic_pos (effTemp_pos hT hH hs))

theorem equal_flux_width_eq {a T H s1 s2 : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (heq : flux a T H s1 = flux a T H s2) :
    s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := flux_antitone_width ha hT hH hs1 hlt
    grind
  · by_cases hgt : s2 < s1
    · have := flux_antitone_width ha hT hH hs2 hgt
      grind
    · grind

theorem flux_quartic_readout {a T H sigma : Rat}
    (ha : 0 < a) :
    flux a T H sigma / a
      = quartic (effTemp T H sigma) := by
  unfold flux
  have hne : a ≠ 0 := by grind
  grind

/-! ## Peak readout -/

theorem peak_pos {b T H sigma : Rat} (hb : 0 < b)
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < peak b T H sigma :=
  div_pos_of_pos_of_pos hb (effTemp_pos hT hH hs)

theorem sharpPeak_pos {b T : Rat} (hb : 0 < b)
    (hT : 0 < T) : 0 < sharpPeak b T :=
  div_pos_of_pos_of_pos hb hT

theorem peak_mul_effTemp {b T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    peak b T H sigma * effTemp T H sigma = b := by
  unfold peak
  have hne : effTemp T H sigma ≠ 0 := by
    have := effTemp_pos hT hH hs
    grind
  grind

theorem sharpPeak_mul {b T : Rat} (hT : 0 < T) :
    sharpPeak b T * T = b := by
  unfold sharpPeak
  have hne : T ≠ 0 := by grind
  grind

theorem peak_eq_sharp_div_soften {b T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    peak b T H sigma
      = sharpPeak b T / soften H sigma := by
  unfold peak sharpPeak effTemp
  have h1 : T ≠ 0 := by grind
  have h2 : soften H sigma ≠ 0 := by
    have := soften_pos hH hs
    grind
  grind

theorem peak_ge_sharp {b T H sigma : Rat} (hb : 0 < b)
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    sharpPeak b T ≤ peak b T H sigma := by
  rw [peak_eq_sharp_div_soften hT hH hs,
    le_div_iff_of_pos (soften_pos hH hs)]
  have h1 := soften_le_one hH hs
  have h2 : sharpPeak b T * soften H sigma
      ≤ sharpPeak b T * 1 :=
    Rat.mul_le_mul_of_nonneg_left h1
      (by have := sharpPeak_pos hb hT; grind)
  rwa [Rat.mul_one] at h2

theorem peak_gt_sharp {b T H sigma : Rat} (hb : 0 < b)
    (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) :
    sharpPeak b T < peak b T H sigma := by
  rw [peak_eq_sharp_div_soften hT hH (by grind),
    lt_div_iff_of_pos (soften_pos (sigma := sigma) hH (by grind))]
  have h1 := soften_lt_one hH hs
  have hpos := sharpPeak_pos hb hT
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hpos
  grind

theorem peak_half {b T H : Rat} (hT : 0 < T)
    (hH : 0 < H) :
    peak b T H H = 2 * sharpPeak b T := by
  rw [peak_eq_sharp_div_soften hT hH (by grind),
    soften_half hH]
  grind

theorem peak_zero_width {b T H : Rat} (hT : 0 < T)
    (hH : 0 < H) :
    peak b T H 0 = sharpPeak b T := by
  rw [peak_eq_sharp_div_soften hT hH (by grind),
    soften_eq_one_of_zero_width hH]
  grind

theorem peak_mono_width {b T H s1 s2 : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs1 : 0 ≤ s1) (h : s1 < s2) :
    peak b T H s1 < peak b T H s2 := by
  unfold peak
  rw [div_lt_div_of_pos (effTemp_pos hT hH hs1)
    (effTemp_pos (sigma := s2) hT hH (by grind))]
  have h1 := effTemp_antitone hT hH hs1 h
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hb
  grind

theorem peak_mono_width_le {b T H s1 s2 : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs1 : 0 ≤ s1) (h : s1 ≤ s2) :
    peak b T H s1 ≤ peak b T H s2 := by
  by_cases he : s1 = s2
  · rw [he]; grind
  · have := peak_mono_width hb hT hH hs1
      (show s1 < s2 by grind)
    grind

theorem peak_antitone_temp {b t1 t2 H sigma : Rat}
    (hb : 0 < b) (ht1 : 0 < t1) (h : t1 < t2)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    peak b t2 H sigma < peak b t1 H sigma := by
  unfold peak
  rw [div_lt_div_of_pos
    (effTemp_pos (by grind) hH hs)
    (effTemp_pos ht1 hH hs)]
  have h1 := effTemp_mono_T hH hs h
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hb
  grind

theorem peak_mono_coeff {b1 b2 T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : b1 < b2) :
    peak b1 T H sigma < peak b2 T H sigma := by
  unfold peak
  rw [div_lt_div_of_pos (effTemp_pos hT hH hs)
    (effTemp_pos hT hH hs)]
  have hpos := effTemp_pos hT hH hs
  have h1 := Rat.mul_lt_mul_of_pos_right h hpos
  grind

theorem equal_peak_width_eq {b T H s1 s2 : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (heq : peak b T H s1 = peak b T H s2) :
    s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := peak_mono_width hb hT hH hs1 hlt
    grind
  · by_cases hgt : s2 < s1
    · have := peak_mono_width hb hT hH hs2 hgt
      grind
    · grind

/-! ## Identification -/

theorem recoveredWidth_eq {T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredWidth T H (effTemp T H sigma) = sigma := by
  unfold recoveredWidth effTemp soften
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : T * (H / (H + sigma)) ≠ 0 := by
    have hp := effTemp_pos hT hH hs
    unfold effTemp soften at hp
    grind
  grind

theorem effTemp_recovered {T H e : Rat} (hH : 0 < H)
    (he : 0 < e) (h : e ≤ T) :
    effTemp T H (recoveredWidth T H e) = e := by
  unfold effTemp soften recoveredWidth
  have h1 : e ≠ 0 := by grind
  have h2 : H + H * (T - e) / e ≠ 0 := by
    have hge : (0:Rat) ≤ H * (T - e) / e :=
      div_nonneg_of_nonneg_of_pos
        (Rat.mul_nonneg (by grind) (by grind)) he
    grind
  grind

theorem recoveredWidth_pos {T H e : Rat} (hH : 0 < H)
    (he : 0 < e) (h : e < T) :
    0 < recoveredWidth T H e := by
  unfold recoveredWidth
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hH (by grind)) he

theorem recoveredWidth_nonneg {T H e : Rat}
    (hH : 0 < H) (he : 0 < e) (h : e ≤ T) :
    0 ≤ recoveredWidth T H e := by
  unfold recoveredWidth
  exact div_nonneg_of_nonneg_of_pos
    (Rat.mul_nonneg (by grind) (by grind)) he

theorem recoveredTemp_peak {b T H sigma : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    recoveredTemp b (peak b T H sigma)
      = effTemp T H sigma := by
  unfold recoveredTemp peak
  have h1 : effTemp T H sigma ≠ 0 := by
    have := effTemp_pos hT hH hs
    grind
  have h2 : b ≠ 0 := by grind
  grind

theorem recoveredWidthFromPeak_eq {T H b sigma : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    recoveredWidthFromPeak T H b (peak b T H sigma)
      = sigma := by
  unfold recoveredWidthFromPeak
  rw [recoveredTemp_peak hb hT hH hs]
  exact recoveredWidth_eq hT hH hs

theorem effTemp_eq_of_peak_eq {b T H sigma lam : Rat}
    (_hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hlam : 0 < lam)
    (h : peak b T H sigma = lam) :
    effTemp T H sigma = b / lam := by
  have h1 := peak_mul_effTemp (b := b) hT hH hs
  rw [h] at h1
  have hne : lam ≠ 0 := by grind
  grind

/-! ## Cross-readout invariant and ratios -/

theorem cross_invariant {a b T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    flux a T H sigma * quartic (peak b T H sigma)
      = a * quartic b := by
  unfold flux peak
  have hne : effTemp T H sigma ≠ 0 := by
    have := effTemp_pos hT hH hs
    grind
  rw [quartic_div hne]
  have hq : quartic (effTemp T H sigma) ≠ 0 := by
    have := quartic_pos (effTemp_pos hT hH hs)
    grind
  grind

theorem cross_invariant_sharp {a b T : Rat}
    (hT : 0 < T) :
    sharpFlux a T * quartic (sharpPeak b T)
      = a * quartic b := by
  unfold sharpFlux sharpPeak
  have hne : T ≠ 0 := by grind
  rw [quartic_div hne]
  have hq : quartic T ≠ 0 := by
    have := quartic_pos hT
    grind
  grind

theorem cross_consistency {a b T H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    quartic (recoveredTemp b (peak b T H sigma))
      = flux a T H sigma / a := by
  rw [recoveredTemp_peak hb hT hH hs,
    flux_quartic_readout ha]

theorem cross_mismatch {a b T H sigma lam : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hlam : 0 < lam)
    (h : recoveredTemp b lam ≠ effTemp T H sigma) :
    quartic (recoveredTemp b lam)
      ≠ flux a T H sigma / a := by
  rw [flux_quartic_readout ha]
  intro heq
  have h1 : 0 < recoveredTemp b lam :=
    div_pos_of_pos_of_pos hb hlam
  have h2 := (quartic_eq_iff h1
    (effTemp_pos hT hH hs)).mp heq
  exact h h2

theorem flux_ratio_temps {a t1 t2 H sigma : Rat}
    (ha : 0 < a) (_ht1 : 0 < t1) (ht2 : 0 < t2)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    flux a t1 H sigma / flux a t2 H sigma
      = quartic (t1 / t2) := by
  unfold flux effTemp
  have h1 : soften H sigma ≠ 0 := by
    have := soften_pos hH hs
    grind
  have h2 : t2 ≠ 0 := by grind
  have h3 : a ≠ 0 := by grind
  rw [quartic_mul, quartic_mul, quartic_div h2]
  have hq1 : quartic t2 ≠ 0 := by
    have := quartic_pos ht2
    grind
  have hq2 : quartic (soften H sigma) ≠ 0 := by
    have := quartic_pos (soften_pos hH hs)
    grind
  grind

theorem peak_ratio_temps {b t1 t2 H sigma : Rat}
    (hb : 0 < b) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    peak b t1 H sigma / peak b t2 H sigma
      = t2 / t1 := by
  unfold peak effTemp
  have h1 : soften H sigma ≠ 0 := by
    have := soften_pos hH hs
    grind
  have h2 : t1 ≠ 0 := by grind
  have h3 : t2 ≠ 0 := by grind
  have h4 : b ≠ 0 := by grind
  grind

theorem flux_ratio_closure {a t1 t2 t3 H sigma : Rat}
    (ha : 0 < a) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (flux a t1 H sigma / flux a t2 H sigma)
      * (flux a t2 H sigma / flux a t3 H sigma)
      * (flux a t3 H sigma / flux a t1 H sigma)
      = 1 := by
  have h1 : flux a t1 H sigma ≠ 0 := by
    have := flux_pos ha ht1 hH hs
    grind
  have h2 : flux a t2 H sigma ≠ 0 := by
    have := flux_pos ha ht2 hH hs
    grind
  have h3 : flux a t3 H sigma ≠ 0 := by
    have := flux_pos ha ht3 hH hs
    grind
  grind

theorem peak_ratio_closure {b t1 t2 t3 H sigma : Rat}
    (hb : 0 < b) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (peak b t1 H sigma / peak b t2 H sigma)
      * (peak b t2 H sigma / peak b t3 H sigma)
      * (peak b t3 H sigma / peak b t1 H sigma)
      = 1 := by
  have h1 : peak b t1 H sigma ≠ 0 := by
    have := peak_pos hb ht1 hH hs
    grind
  have h2 : peak b t2 H sigma ≠ 0 := by
    have := peak_pos hb ht2 hH hs
    grind
  have h3 : peak b t3 H sigma ≠ 0 := by
    have := peak_pos hb ht3 hH hs
    grind
  grind

/-! ## Readout thresholds -/

theorem effTemp_lt_iff_width_gt {T H sigma e : Rat}
    (_hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma)
    (he : 0 < e) :
    effTemp T H sigma < e
      ↔ recoveredWidth T H e < sigma := by
  have hsum : (0:Rat) < H + sigma := by grind
  have heff : effTemp T H sigma
      = T * H / (H + sigma) := by
    unfold effTemp soften
    have hne : H + sigma ≠ 0 := by grind
    grind
  have hrec : recoveredWidth T H e < sigma
      ↔ H * (T - e) < sigma * e := by
    unfold recoveredWidth
    rw [div_lt_iff_of_pos he]
  rw [heff, div_lt_iff_of_pos hsum, hrec]
  constructor <;> intro h <;> grind

theorem effTemp_eq_iff_width_eq {T H sigma e : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma)
    (he : 0 < e) :
    effTemp T H sigma = e
      ↔ recoveredWidth T H e = sigma := by
  constructor
  · intro h
    rw [← h]
    exact recoveredWidth_eq hT hH hs
  · intro h
    by_cases hle : e ≤ T
    · have h2 := effTemp_recovered hH he hle
      rw [h] at h2
      exact h2
    · have hgt : T < e := by grind
      have hneg : recoveredWidth T H e < 0 := by
        unfold recoveredWidth
        rw [div_lt_iff_of_pos he]
        have h1 : H * (T - e) < 0 := by
          have := Rat.mul_pos hH
            (show (0:Rat) < e - T by grind)
          grind
        grind
      grind

theorem flux_lt_iff {a T H sigma e : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) :
    flux a T H sigma < a * quartic e
      ↔ effTemp T H sigma < e := by
  unfold flux
  constructor
  · intro h
    by_cases hlt : effTemp T H sigma < e
    · exact hlt
    · have hle : e ≤ effTemp T H sigma := by grind
      have hq := quartic_le_quartic (by grind) hle
      have h2 := Rat.mul_le_mul_of_nonneg_left hq
        (by grind : (0:Rat) ≤ a)
      grind
  · intro h
    have hq := quartic_lt_quartic
      (by have := effTemp_pos hT hH hs; grind) h
    exact Rat.mul_lt_mul_of_pos_left hq ha

theorem flux_eq_iff {a T H sigma e : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) :
    flux a T H sigma = a * quartic e
      ↔ effTemp T H sigma = e := by
  unfold flux
  constructor
  · intro h
    have hq : quartic (effTemp T H sigma)
        = quartic e := by
      have hne : a ≠ 0 := by grind
      grind
    exact (quartic_eq_iff (effTemp_pos hT hH hs)
      he).mp hq
  · intro h; rw [h]

theorem peak_lt_iff {b T H sigma lam : Rat}
    (_hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hlam : 0 < lam) :
    peak b T H sigma < lam
      ↔ b / lam < effTemp T H sigma := by
  unfold peak
  rw [div_lt_iff_of_pos (effTemp_pos hT hH hs),
    div_lt_iff_of_pos hlam]
  constructor <;> intro h <;> grind

theorem peak_gt_iff {b T H sigma lam : Rat}
    (_hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hlam : 0 < lam) :
    lam < peak b T H sigma
      ↔ effTemp T H sigma < b / lam := by
  unfold peak
  rw [lt_div_iff_of_pos (effTemp_pos hT hH hs),
    lt_div_iff_of_pos hlam]
  constructor <;> intro h <;> grind

theorem peak_eq_iff {b T H sigma lam : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hlam : 0 < lam) :
    peak b T H sigma = lam
      ↔ effTemp T H sigma = b / lam := by
  constructor
  · intro h
    exact effTemp_eq_of_peak_eq hb hT hH hs hlam h
  · intro h
    unfold peak
    rw [h]
    have h1 : b ≠ 0 := by grind
    have h2 : lam ≠ 0 := by grind
    grind

/-! ## Mains: Basic -/

/-- Main: softening_exact. -/
theorem softening_exact {T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) :
    soften H sigma + hesitance H sigma = 1
      ∧ 0 < soften H sigma ∧ soften H sigma < 1
      ∧ 0 < hesitance H sigma ∧ hesitance H sigma < 1
      ∧ soften H H = 1 / 2 ∧ hesitance H H = 1 / 2
      ∧ effTemp T H sigma < T
      ∧ effTemp T H sigma
        = T - T * hesitance H sigma
      ∧ 0 < T * hesitance H sigma := by
  exact ⟨soften_add_hesitance hH (by grind),
    soften_pos (sigma := sigma) hH (by grind), soften_lt_one hH hs,
    hesitance_pos hH hs,
    hesitance_lt_one hH (by grind),
    soften_half hH, hesitance_half hH,
    effTemp_lt_T hT hH hs,
    effTemp_eq_sub hH (by grind),
    held_back_pos hT hH hs⟩

/-- Main: flux_exact. -/
theorem flux_exact {a T H sigma : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 < sigma) :
    0 < flux a T H sigma
      ∧ flux a T H sigma < sharpFlux a T
      ∧ flux a T H sigma / sharpFlux a T
        = quartic (soften H sigma)
      ∧ flux a T H H = sharpFlux a T / 16
      ∧ sharpFlux a T - flux a T H sigma
        = sharpFlux a T
          * (1 - quartic (soften H sigma))
      ∧ flux a T H sigma / a
        = quartic (effTemp T H sigma) := by
  exact ⟨flux_pos ha hT hH (by grind),
    flux_lt_sharp ha hT hH hs,
    flux_div_sharp ha hT,
    flux_half hH,
    flux_deficit,
    flux_quartic_readout ha⟩

/-- Main: peak_exact. -/
theorem peak_exact {b T H sigma : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 < sigma) :
    0 < peak b T H sigma
      ∧ sharpPeak b T < peak b T H sigma
      ∧ peak b T H sigma
        = sharpPeak b T / soften H sigma
      ∧ peak b T H H = 2 * sharpPeak b T
      ∧ peak b T H sigma * effTemp T H sigma = b
      ∧ recoveredTemp b (peak b T H sigma)
        = effTemp T H sigma := by
  exact ⟨peak_pos hb hT hH (by grind),
    peak_gt_sharp hb hT hH hs,
    peak_eq_sharp_div_soften hT hH (by grind),
    peak_half hT hH,
    peak_mul_effTemp hT hH (by grind),
    recoveredTemp_peak hb hT hH (by grind)⟩

/-- Main: cross_readout_invariant. -/
theorem cross_readout_invariant {a b T H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    flux a T H sigma * quartic (peak b T H sigma)
      = a * quartic b
      ∧ sharpFlux a T * quartic (sharpPeak b T)
        = a * quartic b
      ∧ quartic (recoveredTemp b (peak b T H sigma))
        = flux a T H sigma / a
      ∧ (∀ lam : Rat, 0 < lam →
          recoveredTemp b lam ≠ effTemp T H sigma →
          quartic (recoveredTemp b lam)
            ≠ flux a T H sigma / a) := by
  exact ⟨cross_invariant hT hH hs,
    cross_invariant_sharp hT,
    cross_consistency ha hb hT hH hs,
    fun lam hlam h =>
      cross_mismatch ha hb hT hH hs hlam h⟩

/-- Main: readout_ordering. -/
theorem readout_ordering {a b T H s1 s2 : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs1 : 0 ≤ s1) (h : s1 < s2) :
    flux a T H s2 < flux a T H s1
      ∧ peak b T H s1 < peak b T H s2
      ∧ effTemp T H s2 < effTemp T H s1
      ∧ (flux a T H s1 = flux a T H s2 → s1 = s2)
      ∧ (peak b T H s1 = peak b T H s2 → s1 = s2) := by
  exact ⟨flux_antitone_width ha hT hH hs1 h,
    peak_mono_width hb hT hH hs1 h,
    effTemp_antitone hT hH hs1 h,
    fun heq => equal_flux_width_eq ha hT hH hs1
      (by grind) heq,
    fun heq => equal_peak_width_eq hb hT hH hs1
      (by grind) heq⟩

/-- Main: width_identification. -/
theorem width_identification {a b T H sigma : Rat}
    (_ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredWidth T H (effTemp T H sigma) = sigma
      ∧ recoveredWidthFromPeak T H b
          (peak b T H sigma) = sigma
      ∧ 0 < effTemp T H sigma
      ∧ effTemp T H sigma ≤ T
      ∧ (∀ e : Rat, 0 < e → e ≤ T →
          effTemp T H (recoveredWidth T H e) = e
          ∧ 0 ≤ recoveredWidth T H e) := by
  exact ⟨recoveredWidth_eq hT hH hs,
    recoveredWidthFromPeak_eq hb hT hH hs,
    effTemp_pos hT hH hs,
    effTemp_le_T hT hH hs,
    fun e he hle => ⟨effTemp_recovered hH he hle,
      recoveredWidth_nonneg hH he hle⟩⟩

/-- Main: readout_threshold. -/
theorem readout_threshold {a b T H sigma e lam : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hlam : 0 < lam) :
    (flux a T H sigma < a * quartic e
      ↔ effTemp T H sigma < e)
      ∧ (flux a T H sigma = a * quartic e
        ↔ effTemp T H sigma = e)
      ∧ (peak b T H sigma < lam
        ↔ b / lam < effTemp T H sigma)
      ∧ (lam < peak b T H sigma
        ↔ effTemp T H sigma < b / lam)
      ∧ (effTemp T H sigma < e
        ↔ recoveredWidth T H e < sigma) := by
  exact ⟨flux_lt_iff ha hT hH hs he,
    flux_eq_iff ha hT hH hs he,
    peak_lt_iff hb hT hH hs hlam,
    peak_gt_iff hb hT hH hs hlam,
    effTemp_lt_iff_width_gt hT hH hs he⟩

