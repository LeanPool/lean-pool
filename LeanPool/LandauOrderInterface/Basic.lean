/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # Landau order interface: width-shifted ordering

Known relation, stated plainly: Landau free
energy in the squared order parameter `u = m^2`
is `F(u) = a u / 2 + b u^2 / 4` with `b > 0`;
the quadratic coefficient `a` changes sign at
the transition, the minimizer is `u = -a / b`
when `a < 0` and `u = 0` when `a >= 0`, the
minimum energy is `-a^2 / (4 b)` in the ordered
phase, and the curvature at the minimum is
`-2 a` ordered against `a` disordered. The
Landau record is cited qualitatively only; no
measured value is used anywhere, and no DOI is
asserted for it in this package. Candidate: an
interface of width `sigma` against a scale `H`
shifts the quadratic coefficient by the
hesitance share, `a = t + C sigma / (H + sigma)`,
where `t` is the declared sharp temperature
distance and `C > 0` a declared coupling. Then
ordering survives exactly below a critical
width, the order parameter and minimum energy
are exact width readouts, and the curvature
ratio across the transition is exactly two.
That critical width is the discriminator.
Distinct from PreparedStability (sector-energy
convexity of a lattice ansatz) and
BubbleNucleationBarrier (critical radius of a
droplet): here width is read from whether a
Landau order parameter condenses. Interval
feasibility built in from the start.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Landau
relation and the specified dynamics. No values are
assigned and no data is invented. Greg D. Partin's
C19 foundation is credited distinctly in the card
and formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; squared quantities are carried
directly, no root and no floating point.
-/

namespace LeanPool.LandauOrderInterface

public section
/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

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

theorem mul_ne_zero_of_ne {x y : Rat}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h2 : y = x⁻¹ * (x * y) := by grind
  rw [h] at h2
  grind

theorem pow_pos_rat {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < a ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h := Rat.mul_pos ih ha
    grind

theorem pow_nonneg_rat {a : Rat} (ha : 0 ≤ a)
    (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h := Rat.mul_nonneg ih ha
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

/-! ## Candidate definitions -/

/-- Hesitance share of an interface of width
`sigma` against scale `H`. -/
@[expose] def hes (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Softening share, the complement of the
hesitance share. -/
@[expose] def soft (H sigma : Rat) : Rat :=
  H / (H + sigma)

/-- Effective quadratic Landau coefficient:
declared sharp temperature distance `t` shifted
by declared coupling `C` times the hesitance
share of the interface. -/
@[expose] def quadCoeff (t C H sigma : Rat) : Rat :=
  t + C * hes H sigma

/-- Landau free energy in the squared order
parameter `u = m^2`: `a u / 2 + b u^2 / 4`. -/
@[expose] def freeEnergy (a b u : Rat) : Rat :=
  a * u / 2 + b * u * u / 4

/-- Landau free energy in the order parameter
`m` itself. -/
@[expose] def freeEnergyM (a b m : Rat) : Rat :=
  freeEnergy a b (m * m)

/-- Squared order parameter at the minimum:
`-a / b` ordered, zero disordered. -/
@[expose] def orderSq (a b : Rat) : Rat :=
  if a < 0 then -a / b else 0

/-- Minimum free energy: `-a^2 / (4 b)` ordered,
zero disordered. -/
@[expose] def minEnergy (a b : Rat) : Rat :=
  if a < 0 then -(a * a) / (4 * b) else 0

/-- Curvature of the free energy in `m` at the
minimum, `a + 3 b u` at `u = orderSq a b`. -/
@[expose] def curvature (a b : Rat) : Rat :=
  a + 3 * b * orderSq a b

/-- Critical width at which ordering is exactly
eliminated, meaningful for `-C < t < 0`. -/
@[expose] def critWidth (t C H : Rat) : Rat :=
  H * (-t) / (C + t)

/-- Width recovered from a quadratic-coefficient
readout. -/
@[expose] def recoverWidth (t C H a : Rat) : Rat :=
  H * (a - t) / (C - (a - t))

theorem orderSq_of_neg {a b : Rat} (ha : a < 0) :
    orderSq a b = -a / b := by
  unfold orderSq
  rw [ite_eq_left ha]

theorem orderSq_of_nonneg {a b : Rat} (ha : 0 ≤ a) :
    orderSq a b = 0 := by
  unfold orderSq
  rw [ite_eq_right (by grind : ¬ a < 0)]

theorem minEnergy_of_neg {a b : Rat} (ha : a < 0) :
    minEnergy a b = -(a * a) / (4 * b) := by
  unfold minEnergy
  rw [ite_eq_left ha]

theorem minEnergy_of_nonneg {a b : Rat} (ha : 0 ≤ a) :
    minEnergy a b = 0 := by
  unfold minEnergy
  rw [ite_eq_right (by grind : ¬ a < 0)]

/-! ## Share profile -/

theorem hes_add_soft {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    hes H sigma + soft H sigma = 1 := by
  unfold hes soft
  have hne : H + sigma ≠ 0 := by grind
  grind

theorem hes_nonneg {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 ≤ hes H sigma :=
  div_nonneg_of_nonneg_of_pos hs (by grind)

theorem hes_lt_one {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    hes H sigma < 1 := by
  have h1 := hes_add_soft hH hs
  have h2 : 0 < soft H sigma :=
    div_pos_of_pos_of_pos hH (by grind)
  grind

theorem hes_pos {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < hes H sigma :=
  div_pos_of_pos_of_pos hs (by grind)

theorem soft_pos {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < soft H sigma :=
  div_pos_of_pos_of_pos hH (by grind)

theorem hes_zero_width {H : Rat} (_hH : 0 < H) :
    hes H 0 = 0 := by
  unfold hes
  grind

theorem hes_at_scale {H : Rat} (hH : 0 < H) :
    hes H H = 1 / 2 := by
  unfold hes
  have hne : H ≠ 0 := by grind
  grind

theorem hes_at_half_scale {H : Rat} (hH : 0 < H) :
    hes H (H / 2) = 1 / 3 := by
  unfold hes
  have hne : H ≠ 0 := by grind
  grind

theorem hes_strictMono_sigma {H s1 s2 : Rat}
    (hH : 0 < H) (h1 : 0 ≤ s1) (h12 : s1 < s2) :
    hes H s1 < hes H s2 := by
  unfold hes
  rw [Rat.div_lt_iff (by grind : (0:Rat) < H + s1)]
  have hne : H + s2 ≠ 0 := by grind
  have key : s1 * (H + s2) < s2 * (H + s1) := by
    have h := Rat.mul_lt_mul_of_pos_left h12 hH
    grind
  have e : s2 / (H + s2) * (H + s1)
      = s2 * (H + s1) / (H + s2) := by grind
  rw [e, Rat.lt_div_iff (by grind : (0:Rat) < H + s2)]
  grind

theorem hes_mono_sigma {H s1 s2 : Rat}
    (hH : 0 < H) (h1 : 0 ≤ s1) (h12 : s1 ≤ s2) :
    hes H s1 ≤ hes H s2 := by
  by_cases he : s1 = s2
  · subst he; grind
  · have hlt := hes_strictMono_sigma hH h1
      (show s1 < s2 by grind)
    grind

theorem hes_antitone_scale {H1 H2 sigma : Rat}
    (h1 : 0 < H1) (h12 : H1 < H2) (hs : 0 < sigma) :
    hes H2 sigma < hes H1 sigma := by
  unfold hes
  rw [Rat.div_lt_iff (by grind : (0:Rat) < H2 + sigma)]
  have hne : H1 + sigma ≠ 0 := by grind
  have key : sigma * (H1 + sigma)
      < sigma * (H2 + sigma) := by
    have h := Rat.mul_lt_mul_of_pos_left h12 hs
    grind
  have e : sigma / (H1 + sigma) * (H2 + sigma)
      = sigma * (H2 + sigma) / (H1 + sigma) := by grind
  rw [e, Rat.lt_div_iff (by grind : (0:Rat) < H1 + sigma)]
  grind

theorem hes_scaling {H sigma k : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hk : 0 < k) :
    hes (k * H) (k * sigma) = hes H sigma := by
  unfold hes
  have hne : H + sigma ≠ 0 := by grind
  have hkne : k ≠ 0 := by grind
  grind

/-! ## Coefficient profile -/

theorem quadCoeff_bounds {t C H sigma : Rat}
    (hC : 0 < C) (hH : 0 < H) (hs : 0 ≤ sigma) :
    t ≤ quadCoeff t C H sigma
      ∧ quadCoeff t C H sigma < t + C := by
  unfold quadCoeff
  have h1 := hes_nonneg hH hs
  have h2 := hes_lt_one hH hs
  have h3 := Rat.mul_nonneg (by grind : (0:Rat) ≤ C) h1
  have h4 : C * hes H sigma < C * 1 :=
    Rat.mul_lt_mul_of_pos_left h2 hC
  grind

theorem quadCoeff_zero_width {t C H : Rat}
    (hH : 0 < H) :
    quadCoeff t C H 0 = t := by
  unfold quadCoeff
  rw [hes_zero_width hH]
  grind

theorem quadCoeff_strictMono_sigma
    {t C H s1 s2 : Rat} (hC : 0 < C) (hH : 0 < H)
    (h1 : 0 ≤ s1) (h12 : s1 < s2) :
    quadCoeff t C H s1 < quadCoeff t C H s2 := by
  unfold quadCoeff
  have h := hes_strictMono_sigma hH h1 h12
  have h2 : C * hes H s1 < C * hes H s2 :=
    Rat.mul_lt_mul_of_pos_left h hC
  grind

theorem quadCoeff_mono_sigma
    {t C H s1 s2 : Rat} (hC : 0 < C) (hH : 0 < H)
    (h1 : 0 ≤ s1) (h12 : s1 ≤ s2) :
    quadCoeff t C H s1 ≤ quadCoeff t C H s2 := by
  by_cases he : s1 = s2
  · subst he; grind
  · have hlt : quadCoeff t C H s1
        < quadCoeff t C H s2 :=
      quadCoeff_strictMono_sigma hC hH h1
        (show s1 < s2 by grind)
    grind

theorem recoverWidth_quadCoeff
    {t C H sigma : Rat} (hC : 0 < C) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    recoverWidth t C H (quadCoeff t C H sigma)
      = sigma := by
  unfold recoverWidth quadCoeff hes
  have hne : H + sigma ≠ 0 := by grind
  have hCne : C ≠ 0 := by grind
  grind

theorem quadCoeff_recoverWidth
    {t C H a : Rat} (hC : 0 < C) (hH : 0 < H)
    (h2 : a < t + C) :
    quadCoeff t C H (recoverWidth t C H a) = a := by
  unfold quadCoeff recoverWidth hes
  have hne1 : C - (a - t) ≠ 0 := by grind
  have hne2 : H + H * (a - t) / (C - (a - t)) ≠ 0 := by
    rw [show H + H * (a - t) / (C - (a - t))
        = H * C / (C - (a - t)) by grind]
    have hpos : 0 < H * C / (C - (a - t)) :=
      div_pos_of_pos_of_pos (Rat.mul_pos hH (by grind))
        (by grind)
    grind
  grind

theorem recoverWidth_mono_a
    {t C H a1 a2 : Rat} (hC : 0 < C) (hH : 0 < H)
    (h12 : a1 ≤ a2) (h2 : a2 < t + C) :
    recoverWidth t C H a1
      ≤ recoverWidth t C H a2 := by
  unfold recoverWidth
  rw [show H * (a1 - t) / (C - (a1 - t))
      ≤ H * (a2 - t) / (C - (a2 - t)) ↔
      H * (a1 - t) * (C - (a2 - t))
        ≤ H * (a2 - t) * (C - (a1 - t)) from by
    constructor
    · intro h
      have hd1 : (0:Rat) < C - (a1 - t) := by grind
      have hd2 : (0:Rat) < C - (a2 - t) := by grind
      rw [div_le_iff_of_pos hd1] at h
      have h2 := Rat.mul_le_mul_of_nonneg_right h
        (by grind : (0:Rat) ≤ C - (a2 - t))
      have hne : C - (a2 - t) ≠ 0 := by grind
      grind
    · intro h
      have hd1 : (0:Rat) < C - (a1 - t) := by grind
      have hd2 : (0:Rat) < C - (a2 - t) := by grind
      rw [div_le_iff_of_pos hd1]
      have e : H * (a2 - t) / (C - (a2 - t))
            * (C - (a1 - t))
          = H * (a2 - t) * (C - (a1 - t))
            / (C - (a2 - t)) := by
        have hne : C - (a2 - t) ≠ 0 := by grind
        grind
      rw [e, le_div_iff_of_pos hd2]
      grind]
  have h3 : H * (a1 - t) * (C - (a2 - t))
      ≤ H * (a2 - t) * (C - (a1 - t)) := by
    have e : H * (a2 - t) * (C - (a1 - t))
        - H * (a1 - t) * (C - (a2 - t))
        = H * C * (a2 - a1) := by grind
    have h4 : 0 ≤ H * C * (a2 - a1) := by
      apply Rat.mul_nonneg
      · exact Rat.mul_nonneg (by grind) (by grind)
      · grind
    grind
  exact h3

/-! ## Free energy minimizer -/

theorem freeEnergy_complete_square
    {a b u : Rat} (hb : b ≠ 0) :
    freeEnergy a b u
      = b / 4 * (u + a / b) * (u + a / b)
        - (a * a) / (4 * b) := by
  unfold freeEnergy
  grind

theorem orderSq_nonneg {a b : Rat} (hb : 0 < b) :
    0 ≤ orderSq a b := by
  by_cases h : a < 0
  · rw [orderSq_of_neg h]
    exact div_nonneg_of_nonneg_of_pos (by grind) hb
  · rw [orderSq_of_nonneg (by grind)]
    grind

theorem orderSq_pos_iff {a b : Rat} (hb : 0 < b) :
    0 < orderSq a b ↔ a < 0 := by
  by_cases h : a < 0
  · rw [orderSq_of_neg h]
    constructor
    · intro _; exact h
    · intro _
      exact div_pos_of_pos_of_pos (by grind) hb
  · rw [orderSq_of_nonneg (by grind)]
    constructor
    · intro hpos; grind
    · intro hlt; grind

theorem orderSq_eq_zero_iff {a b : Rat} (hb : 0 < b) :
    orderSq a b = 0 ↔ 0 ≤ a := by
  have h : 0 < orderSq a b ↔ a < 0 :=
    orderSq_pos_iff hb
  have hnn : 0 ≤ orderSq a b := orderSq_nonneg hb
  constructor
  · intro he
    refine Classical.byContradiction fun hlt => ?_
    have : 0 < orderSq a b := h.mpr (by grind)
    grind
  · intro ha
    refine Classical.byContradiction fun hne => ?_
    have : 0 < orderSq a b := by grind
    have : a < 0 := h.mp this
    grind

theorem minEnergy_nonpos {a b : Rat} (hb : 0 < b) :
    minEnergy a b ≤ 0 := by
  by_cases h : a < 0
  · rw [minEnergy_of_neg h]
    have h1 : 0 ≤ (a * a) / (4 * b) :=
      div_nonneg_of_nonneg_of_pos (sq_nonneg a) (by grind)
    grind
  · rw [minEnergy_of_nonneg (by grind)]
    grind

theorem minEnergy_eq_zero_iff {a b : Rat} (hb : 0 < b) :
    minEnergy a b = 0 ↔ 0 ≤ a := by
  by_cases h : a < 0
  · rw [minEnergy_of_neg h]
    constructor
    · intro he
      have h1 : a * a = 0 := by
        have hne : (4 : Rat) * b ≠ 0 := by grind
        grind
      have : a = 0 := by
        refine Classical.byContradiction fun hne => ?_
        have hpos : 0 < a * a := by
          by_cases hp : 0 < a
          · exact Rat.mul_pos hp hp
          · have hn : 0 < -a := by grind
            have := Rat.mul_pos hn hn
            grind
        grind
      grind
    · intro ha; grind
  · rw [minEnergy_of_nonneg (by grind)]
    constructor
    · intro _; grind
    · intro _; rfl

theorem freeEnergy_gap_ordered {a b u : Rat}
    (hb : 0 < b) (ha : a < 0) :
    freeEnergy a b u - minEnergy a b
      = b / 4 * (u - orderSq a b) * (u - orderSq a b) := by
  rw [minEnergy_of_neg ha, orderSq_of_neg ha]
  unfold freeEnergy
  have hne : b ≠ 0 := by grind
  grind

theorem freeEnergy_gap_disordered {a b u : Rat}
    (_hb : 0 < b) (ha : 0 ≤ a) :
    freeEnergy a b u - minEnergy a b
      = a * u / 2 + b * u * u / 4 := by
  rw [minEnergy_of_nonneg ha]
  unfold freeEnergy
  grind

theorem freeEnergy_ge_min {a b u : Rat}
    (hb : 0 < b) (hu : 0 ≤ u) :
    minEnergy a b ≤ freeEnergy a b u := by
  by_cases ha : a < 0
  · have h : freeEnergy a b u - minEnergy a b
        = b / 4 * (u - orderSq a b) * (u - orderSq a b) :=
      freeEnergy_gap_ordered hb ha
    have hgap : 0 ≤ b / 4 * (u - orderSq a b)
        * (u - orderSq a b) := by
      have h1 := sq_nonneg (u - orderSq a b)
      have h2 : (0:Rat) ≤ b / 4 := by
        exact div_nonneg_of_nonneg_of_pos (by grind)
          (by grind)
      have h3 := Rat.mul_nonneg h2 h1
      grind
    grind
  · have h : freeEnergy a b u - minEnergy a b
        = a * u / 2 + b * u * u / 4 :=
      freeEnergy_gap_disordered hb (by grind)
    have hgap : 0 ≤ a * u / 2 + b * u * u / 4 := by
      have h1 : 0 ≤ a * u / 2 := by
        have := Rat.mul_nonneg (show (0:Rat) ≤ a by grind) hu
        grind
      have h2 : 0 ≤ b * u * u / 4 := by
        have hsq := sq_nonneg u
        have := Rat.mul_nonneg (by grind : (0:Rat) ≤ b) hsq
        grind
      grind
    grind

theorem freeEnergy_eq_min_iff {a b u : Rat}
    (hb : 0 < b) (hu : 0 ≤ u) :
    freeEnergy a b u = minEnergy a b
      ↔ u = orderSq a b := by
  by_cases ha : a < 0
  · have h : freeEnergy a b u - minEnergy a b
        = b / 4 * (u - orderSq a b) * (u - orderSq a b) :=
      freeEnergy_gap_ordered hb ha
    constructor
    · intro he
      have hgap : b / 4 * (u - orderSq a b)
          * (u - orderSq a b) = 0 := by grind
      have hsq : (u - orderSq a b) * (u - orderSq a b)
          = 0 := by
        have hne : b / 4 ≠ 0 := by grind
        grind
      refine Classical.byContradiction fun hne => ?_
      have hpos : 0 < (u - orderSq a b)
          * (u - orderSq a b) := by
        by_cases hp : 0 < u - orderSq a b
        · exact Rat.mul_pos hp hp
        · have hn : 0 < -(u - orderSq a b) := by grind
          have := Rat.mul_pos hn hn
          grind
      grind
    · intro he
      rw [he] at h
      grind
  · have h : freeEnergy a b u - minEnergy a b
        = a * u / 2 + b * u * u / 4 :=
      freeEnergy_gap_disordered hb (by grind)
    have hos : orderSq a b = 0 :=
      (orderSq_eq_zero_iff hb).mpr (by grind)
    constructor
    · intro he
      rw [hos]
      have hgap : a * u / 2 + b * u * u / 4 = 0 := by
        grind
      have h1 : 0 ≤ a * u / 2 := by
        have := Rat.mul_nonneg (show (0:Rat) ≤ a by grind) hu
        grind
      have h2 : 0 ≤ b * u * u / 4 := by
        have hsq := sq_nonneg u
        have := Rat.mul_nonneg (by grind : (0:Rat) ≤ b) hsq
        grind
      have h3 : b * u * u / 4 = 0 := by grind
      refine Classical.byContradiction fun hne => ?_
      have hpos : 0 < u := by grind
      have h4 : 0 < b * u * u / 4 := by
        have := Rat.mul_pos (Rat.mul_pos hb hpos) hpos
        grind
      grind
    · intro he
      rw [hos] at he
      rw [he] at h
      rw [minEnergy_of_nonneg (by grind : (0:Rat) ≤ a)]
      unfold freeEnergy
      grind

theorem orderSq_antitone_a {a1 a2 b : Rat}
    (hb : 0 < b) (h : a1 ≤ a2) :
    orderSq a2 b ≤ orderSq a1 b := by
  by_cases h2 : a2 < 0
  · have h1 : a1 < 0 := by grind
    rw [orderSq_of_neg h2, orderSq_of_neg h1]
    rw [div_le_iff_of_pos hb]
    have h3 : -a2 ≤ -a1 := by grind
    have h4 := Rat.mul_le_mul_of_nonneg_right h3
      (by grind : (0:Rat) ≤ b)
    rw [Rat.div_mul_cancel (by grind : b ≠ 0)]
    grind
  · rw [orderSq_of_nonneg (by grind : (0:Rat) ≤ a2)]
    exact orderSq_nonneg hb

theorem minEnergy_mono_a {a1 a2 b : Rat}
    (hb : 0 < b) (h : a1 ≤ a2) :
    minEnergy a1 b ≤ minEnergy a2 b := by
  by_cases h2 : a2 < 0
  · have h1 : a1 < 0 := by grind
    rw [minEnergy_of_neg h1, minEnergy_of_neg h2]
    have hsq : a2 * a2 ≤ a1 * a1 := by
      have e : a1 * a1 - a2 * a2
          = (a1 - a2) * (a1 + a2) := by grind
      have h3 : 0 ≤ (a1 - a2) * (a1 + a2) := by
        have hn1 : 0 ≤ -(a1 - a2) := by grind
        have hn2 : 0 ≤ -(a1 + a2) := by grind
        have := Rat.mul_nonneg hn1 hn2
        grind
      grind
    have h4 : (a2 * a2) / (4 * b) ≤ (a1 * a1) / (4 * b) := by
      rw [div_le_iff_of_pos (by grind : (0:Rat) < 4 * b)]
      have hne : (4 : Rat) * b ≠ 0 := by grind
      grind
    grind
  · have hnn := minEnergy_nonpos (a := a1) hb
    rw [minEnergy_of_nonneg (by grind : (0:Rat) ≤ a2)]
    exact hnn

theorem curvature_ordered {a b : Rat}
    (hb : 0 < b) (ha : a < 0) :
    curvature a b = -2 * a := by
  unfold curvature
  rw [orderSq_of_neg ha]
  have hne : b ≠ 0 := by grind
  grind

theorem curvature_disordered {a b : Rat}
    (ha : 0 ≤ a) :
    curvature a b = a := by
  unfold curvature
  rw [orderSq_of_nonneg ha]
  grind

/-! ## Main declarations -/

theorem free_energy_profile_exact
    {t C H sigma b : Rat} (hC : 0 < C) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hb : 0 < b) :
    (∀ u : Rat, freeEnergy (quadCoeff t C H sigma) b u
      = b / 4 * (u + quadCoeff t C H sigma / b)
          * (u + quadCoeff t C H sigma / b)
        - (quadCoeff t C H sigma
            * quadCoeff t C H sigma) / (4 * b))
    ∧ freeEnergy (quadCoeff t C H sigma) b 0 = 0
    ∧ (∀ m : Rat,
        freeEnergyM (quadCoeff t C H sigma) b (-m)
          = freeEnergyM (quadCoeff t C H sigma) b m)
    ∧ hes H sigma + soft H sigma = 1
    ∧ t ≤ quadCoeff t C H sigma
    ∧ quadCoeff t C H sigma < t + C
    ∧ quadCoeff t C H 0 = t := by
  refine ⟨?_, ?_, ?_, hes_add_soft hH hs, ?_, ?_,
    quadCoeff_zero_width hH⟩
  · intro u
    exact freeEnergy_complete_square (by grind)
  · unfold freeEnergy
    grind
  · intro m
    unfold freeEnergyM
    have e : (-m) * (-m) = m * m := by grind
    rw [e]
  · exact (quadCoeff_bounds hC hH hs).1
  · exact (quadCoeff_bounds hC hH hs).2

theorem minimizer_exact
    {a b : Rat} (hb : 0 < b) :
    (∀ u : Rat, 0 ≤ u →
      minEnergy a b ≤ freeEnergy a b u)
    ∧ (∀ u : Rat, 0 ≤ u →
      (freeEnergy a b u = minEnergy a b
        ↔ u = orderSq a b))
    ∧ 0 ≤ orderSq a b
    ∧ minEnergy a b ≤ 0
    ∧ (a < 0 →
        freeEnergy a b (orderSq a b) = minEnergy a b)
    ∧ (0 ≤ a → orderSq a b = 0 ∧ minEnergy a b = 0)
    ∧ (a < 0 → ∀ u : Rat,
        freeEnergy a b u - minEnergy a b
          = b / 4 * (u - orderSq a b)
            * (u - orderSq a b)) := by
  refine ⟨fun u hu => freeEnergy_ge_min hb hu,
    fun u hu => freeEnergy_eq_min_iff hb hu,
    orderSq_nonneg hb, minEnergy_nonpos hb, ?_, ?_, ?_⟩
  · intro ha
    exact (freeEnergy_eq_min_iff hb
      (orderSq_nonneg hb)).mpr rfl
  · intro ha
    exact ⟨(orderSq_eq_zero_iff hb).mpr ha,
      (minEnergy_eq_zero_iff hb).mpr ha⟩
  · intro ha u
    exact freeEnergy_gap_ordered hb ha

theorem threshold_regime_exact
    {t C H sigma b : Rat} (hC : 0 < C) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hb : 0 < b)
    (ht1 : -C < t) (ht2 : t < 0) :
    (sigma < critWidth t C H
      ↔ quadCoeff t C H sigma < 0)
    ∧ (sigma = critWidth t C H
      ↔ quadCoeff t C H sigma = 0)
    ∧ (critWidth t C H < sigma
      ↔ 0 < quadCoeff t C H sigma)
    ∧ (sigma < critWidth t C H
      ↔ 0 < orderSq (quadCoeff t C H sigma) b)
    ∧ 0 < critWidth t C H
    ∧ quadCoeff t C H (critWidth t C H) = 0 := by
  have hcrit_pos : 0 < critWidth t C H := by
    unfold critWidth
    exact div_pos_of_pos_of_pos
      (Rat.mul_pos hH (by grind)) (by grind)
  have hcrit_coeff : quadCoeff t C H (critWidth t C H)
      = 0 := by
    unfold quadCoeff critWidth hes
    have hne1 : C + t ≠ 0 := by grind
    have hne2 : H + H * (-t) / (C + t) ≠ 0 := by
      rw [show H + H * (-t) / (C + t)
          = H * C / (C + t) by grind]
      have hpos : 0 < H * C / (C + t) :=
        div_pos_of_pos_of_pos (Rat.mul_pos hH hC) (by grind)
      grind
    grind
  have hmono : 0 ≤ sigma → sigma < critWidth t C H →
      quadCoeff t C H sigma
        < quadCoeff t C H (critWidth t C H) :=
    quadCoeff_strictMono_sigma hC hH
  have hmono2 : 0 ≤ critWidth t C H →
      critWidth t C H < sigma →
      quadCoeff t C H (critWidth t C H)
        < quadCoeff t C H sigma :=
    quadCoeff_strictMono_sigma hC hH
  refine ⟨?_, ?_, ?_, ?_, hcrit_pos, hcrit_coeff⟩
  · constructor
    · intro hlt
      have := hmono hs hlt
      grind
    · intro hlt
      refine Classical.byContradiction fun hge => ?_
      by_cases he : sigma = critWidth t C H
      · rw [he] at hlt
        grind
      · have hgt : critWidth t C H < sigma := by grind
        have := hmono2 (by grind) hgt
        grind
  · constructor
    · intro he
      rw [he]
      exact hcrit_coeff
    · intro he
      refine Classical.byContradiction fun hne => ?_
      by_cases hlt : sigma < critWidth t C H
      · have := hmono hs hlt
        grind
      · have hgt : critWidth t C H < sigma := by grind
        have := hmono2 (by grind) hgt
        grind
  · constructor
    · intro hgt
      have := hmono2 (by grind) hgt
      grind
    · intro hgt
      refine Classical.byContradiction fun hle => ?_
      by_cases he : sigma = critWidth t C H
      · rw [he] at hgt
        grind
      · have hlt : sigma < critWidth t C H := by grind
        have := hmono hs hlt
        grind
  · constructor
    · intro hlt
      have h1 : quadCoeff t C H sigma < 0 := by
        have := hmono hs hlt
        grind
      exact (orderSq_pos_iff hb).mpr h1
    · intro hpos
      have h1 : quadCoeff t C H sigma < 0 :=
        (orderSq_pos_iff hb).mp hpos
      refine Classical.byContradiction fun hge => ?_
      by_cases he : sigma = critWidth t C H
      · rw [he] at h1
        grind
      · have hgt : critWidth t C H < sigma := by grind
        have := hmono2 (by grind) hgt
        grind

theorem cross_readout_consistency
    {t C H sigma b : Rat} (hC : 0 < C) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hb : 0 < b)
    (ha : quadCoeff t C H sigma < 0) :
    quadCoeff t C H sigma
      = -b * orderSq (quadCoeff t C H sigma) b
    ∧ minEnergy (quadCoeff t C H sigma) b
      = -(b / 4) * orderSq (quadCoeff t C H sigma) b
          * orderSq (quadCoeff t C H sigma) b
    ∧ curvature (quadCoeff t C H sigma) b
      = 2 * b * orderSq (quadCoeff t C H sigma) b
    ∧ curvature (quadCoeff t C H sigma) b
      = -2 * quadCoeff t C H sigma
    ∧ recoverWidth t C H (quadCoeff t C H sigma)
      = sigma
    ∧ (b * orderSq (quadCoeff t C H sigma) b)
        * (b * orderSq (quadCoeff t C H sigma) b)
      = -4 * b * minEnergy (quadCoeff t C H sigma) b := by
  have h1 : quadCoeff t C H sigma
      = -b * orderSq (quadCoeff t C H sigma) b := by
    rw [orderSq_of_neg ha]
    have hne : b ≠ 0 := by grind
    grind
  refine ⟨h1, ?_, ?_, curvature_ordered hb ha,
    recoverWidth_quadCoeff hC hH hs, ?_⟩
  · rw [minEnergy_of_neg ha, orderSq_of_neg ha]
    have hne : b ≠ 0 := by grind
    grind
  · rw [curvature_ordered hb ha, h1]
    grind
  · rw [minEnergy_of_neg ha, orderSq_of_neg ha]
    have hne : b ≠ 0 := by grind
    grind

theorem width_identification
    {t C H s1 s2 b : Rat} (hC : 0 < C) (hH : 0 < H)
    (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (hb : 0 < b) :
    (quadCoeff t C H s1 = quadCoeff t C H s2
      ↔ s1 = s2)
    ∧ recoverWidth t C H (quadCoeff t C H s1) = s1
    ∧ (s1 < s2
      ↔ quadCoeff t C H s1 < quadCoeff t C H s2)
    ∧ (quadCoeff t C H s1 < 0 →
        quadCoeff t C H s2 < 0 →
        (orderSq (quadCoeff t C H s1) b
            = orderSq (quadCoeff t C H s2) b
          ↔ s1 = s2)) := by
  refine ⟨?_, recoverWidth_quadCoeff hC hH h1, ?_, ?_⟩
  · constructor
    · intro he
      have r1 : recoverWidth t C H (quadCoeff t C H s1)
          = s1 := recoverWidth_quadCoeff hC hH h1
      have r2 : recoverWidth t C H (quadCoeff t C H s2)
          = s2 := recoverWidth_quadCoeff hC hH h2
      rw [he] at r1
      grind
    · intro he
      rw [he]
  · constructor
    · intro hlt
      exact quadCoeff_strictMono_sigma hC hH h1 hlt
    · intro hlt
      refine Classical.byContradiction fun hge => ?_
      by_cases he : s1 = s2
      · rw [he] at hlt
        grind
      · have hgt : s2 < s1 := by grind
        have hlt2 : quadCoeff t C H s2
            < quadCoeff t C H s1 :=
          quadCoeff_strictMono_sigma hC hH h2 hgt
        grind
  · intro ha1 ha2
    constructor
    · intro he
      rw [orderSq_of_neg ha1, orderSq_of_neg ha2] at he
      have hcoeff : quadCoeff t C H s1
          = quadCoeff t C H s2 := by
        have hne : b ≠ 0 := by grind
        grind
      have r1 : recoverWidth t C H (quadCoeff t C H s1)
          = s1 := recoverWidth_quadCoeff hC hH h1
      have r2 : recoverWidth t C H (quadCoeff t C H s2)
          = s2 := recoverWidth_quadCoeff hC hH h2
      rw [hcoeff] at r1
      grind
    · intro he
      rw [he]

theorem monotonicity_exact
    {t C H s1 s2 b : Rat} (hC : 0 < C) (hH : 0 < H)
    (h1 : 0 ≤ s1) (h12 : s1 ≤ s2) (hb : 0 < b) :
    quadCoeff t C H s1 ≤ quadCoeff t C H s2
    ∧ orderSq (quadCoeff t C H s2) b
      ≤ orderSq (quadCoeff t C H s1) b
    ∧ minEnergy (quadCoeff t C H s1) b
      ≤ minEnergy (quadCoeff t C H s2) b
    ∧ (∀ t2 : Rat, t ≤ t2 →
        quadCoeff t C H s1 ≤ quadCoeff t2 C H s1)
    ∧ (∀ C2 : Rat, C ≤ C2 →
        quadCoeff t C H s1 ≤ quadCoeff t C2 H s1)
    ∧ (0 < s1 → ∀ H2 : Rat, H < H2 →
        quadCoeff t C H2 s1 < quadCoeff t C H s1) := by
  have hcoeff : quadCoeff t C H s1
      ≤ quadCoeff t C H s2 :=
    quadCoeff_mono_sigma hC hH h1 h12
  refine ⟨hcoeff, orderSq_antitone_a hb hcoeff,
    minEnergy_mono_a hb hcoeff, ?_, ?_, ?_⟩
  · intro t2 ht
    unfold quadCoeff
    grind
  · intro C2 hC2
    unfold quadCoeff
    have hnn := hes_nonneg hH h1
    have := Rat.mul_le_mul_of_nonneg_right hC2 hnn
    grind
  · intro hs1 H2 hH2
    unfold quadCoeff
    have h := hes_antitone_scale hH hH2 hs1
    have h2 : C * hes H2 s1 < C * hes H s1 :=
      Rat.mul_lt_mul_of_pos_left h hC
    grind

end

end LeanPool.LandauOrderInterface
