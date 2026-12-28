/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ScaleBridge.Impedance

/-! # Equivalence principle interface: composition-dependent fall

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
relations and the specified dynamics. No values are
assigned and no data is invented. The only numerals
are structural ones inside the known relations: the
two in the Eötvös parameter definition, and the
halves and squares inside the discrete fall dynamics
in the companion modules. Concrete pairs in the
obstruction proofs are witnesses inside the relations,
not physical values.

Known relations, stated plainly. Two bodies in the
same gravitational field fall with accelerations
`a1` and `a2`; the Eötvös parameter is the known
dimensionless readout `2 * (a1 - a2) / (a1 + a2)`,
zero exactly when the accelerations agree. The known
qualitative record this candidate addresses is that
free-fall universality tests keep returning that
readout consistent with zero for different
compositions (Eötvös, Pekár and Fekete 1922;
MICROSCOPE, Touboul et al. 2022, cited for the
qualitative record only; no measured value from
either is used anywhere here).

Joe's candidate: gravity hesitates across an
interface of width `sigma` against a declared scale
`H`. The hesitance fraction is `sigma / (H + sigma)`,
and each composition couples to the hesitance with a
declared coupling `c`, so its fall acceleration is
`g * (1 + c * h)` in declared dimensionless units.
Equal couplings, or zero width, recover exact
universality. Unequal couplings at positive width
give a differential acceleration with exact sign,
exact Eötvös readout, exact three-body closure, and
exact field and width scaling: the shapes a
universality test would have to see, or kill. Whether
any physical interface realizes this remains open;
the readout algebra, the pair-fall evolution in the
companion modules, its attainment, regimes,
obstructions, and kill criteria are what is proved.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. The rational width and normalized-difference
identities reuse ScaleBridge.
-/

namespace LeanPool.EquivalencePrincipleInterface

public section

/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  have h1 := sq_nonneg a
  have h2 : a * a ≠ 0 := by
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h3 => exact h h3
    | inr h3 => exact h h3
  grind

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
  grind

theorem mul_neg_of_pos_of_neg
    {a b : Rat} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Rat.mul_pos ha (show (0 : Rat) < -b by grind)
  grind

theorem mul_neg_of_neg_of_pos
    {a b : Rat} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := Rat.mul_pos (show (0 : Rat) < -a by grind) hb
  grind

theorem pos_of_mul_pos_left
    {a b : Rat} (ha : 0 < a) (h : 0 < a * b) : 0 < b :=
  (Rat.mul_pos_iff_of_pos_left ha).mp h

theorem pos_of_mul_pos_right
    {a b : Rat} (hb : 0 < b) (h : 0 < a * b) : 0 < a :=
  (Rat.mul_pos_iff_of_pos_right hb).mp h

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have h2 := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem div_neg_of_neg_of_pos
    {a b : Rat} (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  have h := div_pos_of_pos_of_pos
    (show (0 : Rat) < -a by grind) hb
  have e : (-a) / b = -(a / b) := by grind
  grind

theorem div_lt_one_of_lt_of_pos
    {a b : Rat} (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [Rat.div_lt_iff hb]
  grind

theorem div_le_one_of_le_of_pos
    {a b : Rat} (hb : 0 < b) (h : a ≤ b) : a / b ≤ 1 := by
  by_cases hc : a = b
  · rw [hc]; grind
  · have h2 := div_lt_one_of_lt_of_pos hb
      (show a < b by grind)
    grind

theorem div_lt_div_iff_pos
    {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    rw [Rat.div_lt_iff hb] at h
    have h2 := (Rat.mul_lt_mul_right hd).mpr h
    have h3 : c / d * b * d = c * b := by grind
    grind
  · intro h
    rw [Rat.div_lt_iff hb]
    by_cases hc : a < c / d * b
    · exact hc
    · exfalso
      have h5 : c / d * b ≤ a := by grind
      have h6 := Rat.mul_le_mul_of_nonneg_right h5
        (show (0 : Rat) ≤ d by grind)
      have h3 : c / d * b * d = c * b := by grind
      grind

theorem div_le_div_iff_pos
    {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  by_cases h : a / b < c / d
  · have h2 := (div_lt_div_iff_pos hb hd).mp h
    constructor <;> intro _ <;> grind
  · by_cases h3 : a / b = c / d
    · have h4 : a * d = c * b := by
        have e1 : a / b * (b * d) = a * d := by grind
        have e2 : c / d * (b * d) = c * b := by grind
        grind
      constructor <;> intro _ <;> grind
    · have h5 : c / d < a / b := by grind
      have h6 := (div_lt_div_iff_pos hd hb).mp h5
      constructor <;> intro hc <;> grind

theorem div_eq_div_iff_pos
    {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have e1 : a / b * (b * d) = a * d := by grind
    have e2 : c / d * (b * d) = c * b := by grind
    grind
  · intro h
    by_cases hc : a / b = c / d
    · exact hc
    · exfalso
      by_cases hlt : a / b < c / d
      · have h2 := (div_lt_div_iff_pos hb hd).mp hlt
        grind
      · have h5 : c / d < a / b := by grind
        have h6 := (div_lt_div_iff_pos hd hb).mp h5
        grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := Rat.natCast_nonneg

theorem nat_cast_pos_succ (n : Nat) : (0 : Rat) < ((n + 1 : Nat) : Rat) :=
  Rat.natCast_pos.mpr (Nat.succ_pos n)

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · exfalso
        have h2 : (Rat.ceil x : Rat) < 0 := by
          have h3 : Rat.ceil x < 0 := by grind
          have h4 := Rat.intCast_le_intCast.mpr
            (show Rat.ceil x ≤ -1 by grind)
          grind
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

/-! ## Hesitance fraction -/

/-- Hesitance fraction of an interface of width
`sigma` against declared scale `H`. -/
@[expose] def hesitance (sigma H : Rat) : Rat :=
  sigma / (H + sigma)

theorem hesitance_unfold (sigma H : Rat) :
    hesitance sigma H = sigma / (H + sigma) := rfl

private theorem hesitance_eq_sub_atten {sigma H : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : hesitance sigma H = 1 - ScaleBridge.atten (sigma / H) := by
  unfold hesitance ScaleBridge.atten
  have hn : H ≠ 0 := by grind
  have hsum : H + sigma ≠ 0 := by grind
  have hratio : 1 + sigma / H = (H + sigma) / H := by grind
  rw [hratio]
  grind

theorem hesitance_nonneg
    {sigma H : Rat} (hs : 0 ≤ sigma) (hH : 0 < H) :
    0 ≤ hesitance sigma H := by
  rw [hesitance_eq_sub_atten hH hs]
  have attenuation := ScaleBridge.atten_le_one (div_nonneg_of_nonneg_of_pos hs hH)
  grind

theorem hesitance_pos
    {sigma H : Rat} (hs : 0 < sigma) (hH : 0 < H) :
    0 < hesitance sigma H :=
  div_pos_of_pos_of_pos hs (by grind)

theorem hesitance_lt_one
    {sigma H : Rat} (hs : 0 ≤ sigma) (hH : 0 < H) :
    hesitance sigma H < 1 := by
  rw [hesitance_eq_sub_atten hH hs]
  have attenuation := ScaleBridge.atten_pos (div_nonneg_of_nonneg_of_pos hs hH)
  grind

theorem hesitance_le_one
    {sigma H : Rat} (hs : 0 ≤ sigma) (hH : 0 < H) :
    hesitance sigma H ≤ 1 := by
  have h := hesitance_lt_one hs hH
  grind

theorem hesitance_eq_zero_iff
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance sigma H = 0 ↔ sigma = 0 := by
  unfold hesitance
  constructor
  · intro h
    by_cases hc : sigma = 0
    · exact hc
    · exfalso
      have h2 := div_pos_of_pos_of_pos
        (show (0 : Rat) < sigma by grind)
        (show (0 : Rat) < H + sigma by grind)
      grind
  · intro h
    rw [h]
    grind

theorem hesitance_zero_width (H : Rat) :
    hesitance 0 H = 0 := by
  unfold hesitance
  grind

theorem one_sub_hesitance
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    1 - hesitance sigma H = H / (H + sigma) := by
  unfold hesitance
  have hne : H + sigma ≠ 0 := by grind
  grind

theorem hesitance_add_complement
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance sigma H + H / (H + sigma) = 1 := by
  have h := one_sub_hesitance hH hs
  grind

theorem hesitance_mono_width
    {s1 s2 H : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h : s1 < s2) :
    hesitance s1 H < hesitance s2 H := by
  rw [hesitance_eq_sub_atten hH h1, hesitance_eq_sub_atten hH (by grind : 0 ≤ s2)]
  have ratio : s1 / H < s2 / H :=
    (div_lt_div_iff_pos hH hH).mpr ((Rat.mul_lt_mul_right hH).mpr h)
  have attenuation := ScaleBridge.atten_strict_anti (div_nonneg_of_nonneg_of_pos h1 hH) ratio
  grind

theorem hesitance_le_mono_width
    {s1 s2 H : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h : s1 ≤ s2) :
    hesitance s1 H ≤ hesitance s2 H := by
  by_cases hc : s1 = s2
  · rw [hc]; grind
  · have h2 := hesitance_mono_width hH h1
      (show s1 < s2 by grind)
    grind

theorem hesitance_injective_width
    {s1 s2 H : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (h : hesitance s1 H = hesitance s2 H) :
    s1 = s2 := by
  by_cases hc : s1 = s2
  · exact hc
  · exfalso
    by_cases hlt : s1 < s2
    · have h3 := hesitance_mono_width hH h1 hlt
      grind
    · have h3 := hesitance_mono_width hH h2
        (show s2 < s1 by grind)
      grind

theorem width_eq_of_hesitance
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    sigma = H * hesitance sigma H
      / (1 - hesitance sigma H) := by
  have inverse := ScaleBridge.loadOfAtten_atten (div_nonneg_of_nonneg_of_pos hs hH)
  unfold ScaleBridge.loadOfAtten at inverse
  have complement : 1 - hesitance sigma H = ScaleBridge.atten (sigma / H) := by
    rw [hesitance_eq_sub_atten hH hs]
    grind
  have hn : H ≠ 0 := by grind
  rw [complement, hesitance_eq_sub_atten hH hs]
  grind

theorem hesitance_of_width_ratio
    {sigma H : Rat} (hH : H ≠ 0) :
    hesitance sigma H
      = (sigma / H) / (1 + sigma / H) := by
  unfold hesitance
  grind

theorem width_ratio_eq_of_hesitance
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    sigma / H = hesitance sigma H
      / (1 - hesitance sigma H) := by
  have h := width_eq_of_hesitance hH hs
  have hne : H ≠ 0 := by grind
  grind

theorem hesitance_scale_invariant
    {sigma H t : Rat} (ht : t ≠ 0) :
    hesitance (t * sigma) (t * H) = hesitance sigma H := by
  unfold hesitance
  rw [show t * H + t * sigma = t * (H + sigma) by grind]
  by_cases hn : H + sigma = 0
  · simp [hn, Rat.div_def]
  · exact ScaleBridge.ratio_scale_invariant ht hn

theorem hesitance_lt_half_iff
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance sigma H < 1 / 2 ↔ sigma < H := by
  unfold hesitance
  rw [div_lt_div_iff_pos (by grind) (by grind : (0:Rat) < 2)]
  constructor <;> intro h <;> grind

theorem hesitance_eq_half_iff
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    hesitance sigma H = 1 / 2 ↔ sigma = H := by
  unfold hesitance
  rw [div_eq_div_iff_pos (by grind) (by grind : (0:Rat) < 2)]
  constructor <;> intro h <;> grind

theorem hesitance_gt_half_iff
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    1 / 2 < hesitance sigma H ↔ H < sigma := by
  unfold hesitance
  rw [div_lt_div_iff_pos (by grind : (0:Rat) < 2) (by grind)]
  constructor <;> intro h <;> grind

theorem hesitance_anti_mono_scale
    {sigma H1 H2 : Rat} (hs : 0 < sigma)
    (h1 : 0 < H1) (h : H1 < H2) :
    hesitance sigma H2 < hesitance sigma H1 := by
  unfold hesitance
  rw [div_lt_div_iff_pos (by grind) (by grind)]
  have hprod : 0 < sigma * (H2 - H1) :=
    Rat.mul_pos hs (by grind)
  grind

/-! ## Fall acceleration and differential acceleration -/

/-- Fall acceleration of a composition with declared
coupling `c` in field `g` at hesitance `h`. -/
@[expose] def accel (g h c : Rat) : Rat :=
  g * (1 + c * h)

theorem accel_unfold (g h c : Rat) :
    accel g h c = g * (1 + c * h) := rfl

theorem accel_zero_field (h c : Rat) :
    accel 0 h c = 0 := by
  unfold accel
  grind

theorem accel_zero_hesitance (g c : Rat) :
    accel g 0 c = g := by
  unfold accel
  grind

theorem accel_zero_coupling (g h : Rat) :
    accel g h 0 = g := by
  unfold accel
  grind

theorem accel_eq_field_add (g h c : Rat) :
    accel g h c = g + g * c * h := by
  unfold accel
  grind

theorem accel_mono_coupling
    {g h c1 c2 : Rat} (hg : 0 < g) (hh : 0 < h)
    (hc : c1 < c2) :
    accel g h c1 < accel g h c2 := by
  unfold accel
  have hprod : 0 < g * h * (c2 - c1) :=
    Rat.mul_pos (Rat.mul_pos hg hh) (by grind)
  grind

theorem accel_le_mono_coupling
    {g h c1 c2 : Rat} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hc : c1 ≤ c2) :
    accel g h c1 ≤ accel g h c2 := by
  unfold accel
  have hprod : 0 ≤ g * h * (c2 - c1) :=
    Rat.mul_nonneg (Rat.mul_nonneg hg hh) (by grind)
  grind

theorem accel_lt_iff
    {g h c1 c2 : Rat} (hg : 0 < g) (hh : 0 < h) :
    accel g h c1 < accel g h c2 ↔ c1 < c2 := by
  constructor
  · intro hlt
    by_cases hc : c1 < c2
    · exact hc
    · exfalso
      have h2 := accel_le_mono_coupling
        (show (0:Rat) ≤ g by grind)
        (show (0:Rat) ≤ h by grind)
        (show c2 ≤ c1 by grind)
      grind
  · intro hc
    exact accel_mono_coupling hg hh hc

theorem accel_eq_iff
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : h ≠ 0) :
    accel g h c1 = accel g h c2 ↔ c1 = c2 := by
  unfold accel
  constructor
  · intro hEq
    have h2 : g * h * (c1 - c2) = 0 := by grind
    have h3 : g * h ≠ 0 := by
      intro hc
      cases Rat.mul_eq_zero.mp hc with
      | inl h4 => exact hg h4
      | inr h4 => exact hh h4
    have h4 : c1 - c2 = 0 := by
      cases Rat.mul_eq_zero.mp h2 with
      | inl h5 => exact absurd h5 h3
      | inr h5 => exact h5
    grind
  · intro hEq
    rw [hEq]

theorem accel_pos_of_nonneg_coupling
    {g h c : Rat} (hg : 0 < g) (hh : 0 ≤ h)
    (hc : 0 ≤ c) :
    0 < accel g h c := by
  unfold accel
  have hprod : 0 ≤ c * h := Rat.mul_nonneg hc hh
  have h2 : (0:Rat) < 1 + c * h := by grind
  exact Rat.mul_pos hg h2

theorem accel_gt_field_iff
    {g h c : Rat} (hg : 0 < g) :
    g < accel g h c ↔ 0 < c * h := by
  unfold accel
  constructor
  · intro hlt
    by_cases hc : 0 < c * h
    · exact hc
    · exfalso
      have hprod : g * (c * h) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (show (0:Rat) ≤ g by grind) (by grind)
      grind
  · intro hc
    have hprod : 0 < g * (c * h) := Rat.mul_pos hg hc
    grind

theorem accel_lt_field_iff
    {g h c : Rat} (hg : 0 < g) :
    accel g h c < g ↔ c * h < 0 := by
  unfold accel
  constructor
  · intro hlt
    by_cases hc : c * h < 0
    · exact hc
    · exfalso
      have hprod : 0 ≤ g * (c * h) :=
        Rat.mul_nonneg (show (0:Rat) ≤ g by grind)
          (by grind)
      grind
  · intro hc
    have hprod : g * (c * h) < 0 :=
      mul_neg_of_pos_of_neg hg hc
    grind

/-- Differential acceleration between two compositions. -/
@[expose] def diffAccel (g h c1 c2 : Rat) : Rat :=
  accel g h c1 - accel g h c2

theorem diffAccel_eq (g h c1 c2 : Rat) :
    diffAccel g h c1 c2 = g * h * (c1 - c2) := by
  unfold diffAccel accel
  grind

theorem diffAccel_zero_field (h c1 c2 : Rat) :
    diffAccel 0 h c1 c2 = 0 := by
  rw [diffAccel_eq]
  grind

theorem diffAccel_zero_hesitance (g c1 c2 : Rat) :
    diffAccel g 0 c1 c2 = 0 := by
  rw [diffAccel_eq]
  grind

theorem diffAccel_equal_coupling (g h c : Rat) :
    diffAccel g h c c = 0 := by
  rw [diffAccel_eq]
  grind

theorem diffAccel_eq_zero_iff
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : h ≠ 0) :
    diffAccel g h c1 c2 = 0 ↔ c1 = c2 := by
  rw [diffAccel_eq]
  constructor
  · intro hEq
    have h3 : g * h ≠ 0 := by
      intro hc
      cases Rat.mul_eq_zero.mp hc with
      | inl h4 => exact hg h4
      | inr h4 => exact hh h4
    have h4 : c1 - c2 = 0 := by
      cases Rat.mul_eq_zero.mp hEq with
      | inl h5 => exact absurd h5 h3
      | inr h5 => exact h5
    grind
  · intro hEq
    rw [hEq]
    grind

theorem diffAccel_pos_iff
    {g h c1 c2 : Rat} (hg : 0 < g) (hh : 0 < h) :
    0 < diffAccel g h c1 c2 ↔ c2 < c1 := by
  rw [diffAccel_eq]
  constructor
  · intro hpos
    have h2 := pos_of_mul_pos_left
      (Rat.mul_pos hg hh) hpos
    grind
  · intro hc
    exact Rat.mul_pos (Rat.mul_pos hg hh) (by grind)

theorem diffAccel_neg_iff
    {g h c1 c2 : Rat} (hg : 0 < g) (hh : 0 < h) :
    diffAccel g h c1 c2 < 0 ↔ c1 < c2 := by
  rw [diffAccel_eq]
  constructor
  · intro hneg
    by_cases hc : c1 < c2
    · exact hc
    · exfalso
      have h2 : 0 ≤ g * h * (c1 - c2) :=
        Rat.mul_nonneg
          (Rat.mul_nonneg (show (0:Rat) ≤ g by grind)
            (show (0:Rat) ≤ h by grind))
          (by grind)
      grind
  · intro hc
    exact mul_neg_of_pos_of_neg
      (Rat.mul_pos hg hh) (by grind)

theorem diffAccel_swap (g h c1 c2 : Rat) :
    diffAccel g h c2 c1 = -diffAccel g h c1 c2 := by
  rw [diffAccel_eq, diffAccel_eq]
  grind

theorem diffAccel_three_body_add (g h c1 c2 c3 : Rat) :
    diffAccel g h c1 c2 + diffAccel g h c2 c3
      = diffAccel g h c1 c3 := by
  rw [diffAccel_eq, diffAccel_eq, diffAccel_eq]
  grind

theorem diffAccel_common_shift (g h c1 c2 t : Rat) :
    diffAccel g h (c1 + t) (c2 + t)
      = diffAccel g h c1 c2 := by
  rw [diffAccel_eq, diffAccel_eq]
  grind

theorem diffAccel_field_scale (g h c1 c2 t : Rat) :
    diffAccel (t * g) h c1 c2
      = t * diffAccel g h c1 c2 := by
  rw [diffAccel_eq, diffAccel_eq]
  grind

theorem diffAccel_hesitance_scale (g h c1 c2 t : Rat) :
    diffAccel g (t * h) c1 c2
      = t * diffAccel g h c1 c2 := by
  rw [diffAccel_eq, diffAccel_eq]
  grind

theorem diffAccel_field_ratio
    {g1 g2 h c1 c2 : Rat} (hg2 : g2 ≠ 0)
    (hh : h ≠ 0) (hc : c1 ≠ c2) :
    diffAccel g1 h c1 c2 / diffAccel g2 h c1 c2
      = g1 / g2 := by
  rw [diffAccel_eq, diffAccel_eq]
  grind

theorem diffAccel_three_body_ratio
    {g h c1 c2 c3 : Rat} (hg : g ≠ 0) (hh : h ≠ 0)
    (hc : c1 ≠ c3) :
    diffAccel g h c1 c2 / diffAccel g h c1 c3
      = (c1 - c2) / (c1 - c3) := by
  rw [diffAccel_eq, diffAccel_eq]
  grind

theorem diffAccel_three_body_cross
    (g h c1 c2 c3 : Rat) :
    diffAccel g h c1 c2 * (c1 - c3)
      = diffAccel g h c1 c3 * (c1 - c2) := by
  rw [diffAccel_eq, diffAccel_eq]
  grind

/-! ## Eötvös readout -/

/-- Eötvös parameter of two compositions in the same
field at hesitance `h`: the known readout
`2 * (a1 - a2) / (a1 + a2)`. -/
@[expose] def eotvos (g h c1 c2 : Rat) : Rat :=
  2 * (accel g h c1 - accel g h c2)
    / (accel g h c1 + accel g h c2)

theorem eotvos_formula
    {g h c1 c2 : Rat} (hg : g ≠ 0) :
    eotvos g h c1 c2
      = 2 * h * (c1 - c2) / (2 + h * (c1 + c2)) := by
  unfold eotvos accel
  grind

private theorem eotvos_eq_double_normalized_difference (g h c1 c2 : Rat) :
    eotvos g h c1 c2 = 2 * ScaleBridge.bounceOfPair (accel g h c1) (accel g h c2) := by
  unfold eotvos ScaleBridge.bounceOfPair
  grind

theorem eotvos_field_cancel
    {g h c1 c2 t : Rat} (hg : g ≠ 0) (ht : t ≠ 0) :
    eotvos (t * g) h c1 c2 = eotvos g h c1 c2 := by
  by_cases hsum : accel g h c1 + accel g h c2 ≠ 0
  · have rescale (c : Rat) : accel (t * g) h c = t * accel g h c := by
      unfold accel
      grind
    rw [eotvos_eq_double_normalized_difference, eotvos_eq_double_normalized_difference,
      rescale c1, rescale c2, ScaleBridge.bounceOfPair_scale_invariant ht hsum]
  · rw [eotvos_formula (by grind : t * g ≠ 0), eotvos_formula hg]

theorem eotvos_zero_hesitance
    {g c1 c2 : Rat} (hg : g ≠ 0) :
    eotvos g 0 c1 c2 = 0 := by
  rw [eotvos_formula hg]
  grind

theorem eotvos_equal_coupling
    {g h c : Rat} (hg : g ≠ 0) :
    eotvos g h c c = 0 := by
  rw [eotvos_formula hg]
  grind

theorem eotvos_eq_zero_iff
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : h ≠ 0)
    (hden : 2 + h * (c1 + c2) ≠ 0) :
    eotvos g h c1 c2 = 0 ↔ c1 = c2 := by
  rw [eotvos_formula hg]
  constructor
  · intro hEq
    by_cases hc : c1 = c2
    · exact hc
    · exfalso
      have hnum : 2 * h * (c1 - c2) ≠ 0 := by
        intro hzero
        have h2 : h * (c1 - c2) = 0 := by grind
        cases Rat.mul_eq_zero.mp h2 with
        | inl h3 => exact hh h3
        | inr h3 => exact hc (by grind)
      have h3 : 2 * h * (c1 - c2)
          / (2 + h * (c1 + c2)) ≠ 0 := by
        intro hzero
        have h4 : 2 * h * (c1 - c2) = 0 := by
          have e : 2 * h * (c1 - c2)
              / (2 + h * (c1 + c2))
              * (2 + h * (c1 + c2))
              = 2 * h * (c1 - c2) := by grind
          grind
        exact hnum h4
      exact h3 hEq
  · intro hEq
    rw [hEq]
    grind

theorem eotvos_pos_iff
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : 0 < h)
    (hden : 0 < 2 + h * (c1 + c2)) :
    0 < eotvos g h c1 c2 ↔ c2 < c1 := by
  rw [eotvos_formula hg]
  constructor
  · intro hpos
    have h2 : 0 < 2 * h * (c1 - c2) := by
      by_cases hc : 0 < 2 * h * (c1 - c2)
      · exact hc
      · exfalso
        have h3 : 2 * h * (c1 - c2)
            / (2 + h * (c1 + c2)) ≤ 0 := by
          by_cases hz : 2 * h * (c1 - c2) = 0
          · rw [hz]; grind
          · have h4 := div_neg_of_neg_of_pos
              (show 2 * h * (c1 - c2) < 0 by grind) hden
            grind
        grind
    have h3 := pos_of_mul_pos_left
      (show (0:Rat) < 2 * h by
        have h4 := Rat.mul_pos
          (show (0:Rat) < 2 by grind) hh
        grind) h2
    grind
  · intro hc
    apply div_pos_of_pos_of_pos _ hden
    have h2 : (0:Rat) < 2 * h :=
      Rat.mul_pos (by grind) hh
    exact Rat.mul_pos h2 (by grind)

theorem eotvos_neg_iff
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : 0 < h)
    (hden : 0 < 2 + h * (c1 + c2)) :
    eotvos g h c1 c2 < 0 ↔ c1 < c2 := by
  rw [eotvos_formula hg]
  constructor
  · intro hneg
    by_cases hc : c1 < c2
    · exact hc
    · exfalso
      have h2 : 0 ≤ 2 * h * (c1 - c2)
          / (2 + h * (c1 + c2)) :=
        div_nonneg_of_nonneg_of_pos
          (Rat.mul_nonneg
            (Rat.mul_nonneg (by grind)
              (show (0:Rat) ≤ h by grind))
            (by grind)) hden
      grind
  · intro hc
    apply div_neg_of_neg_of_pos _ hden
    have h2 : (0:Rat) < 2 * h :=
      Rat.mul_pos (by grind) hh
    exact mul_neg_of_pos_of_neg h2 (by grind)

theorem eotvos_swap
    {g h c1 c2 : Rat} (hg : g ≠ 0) :
    eotvos g h c2 c1 = -eotvos g h c1 c2 := by
  rw [eotvos_formula hg, eotvos_formula hg]
  grind

theorem eotvos_opposite_coupling
    {g h c : Rat} (hg : g ≠ 0) :
    eotvos g h c (-c) = 2 * h * c := by
  rw [eotvos_formula hg]
  grind

theorem eotvos_one_zero_coupling
    {g h c : Rat} (hg : g ≠ 0) :
    eotvos g h c 0 = 2 * h * c / (2 + h * c) := by
  rw [eotvos_formula hg]
  grind

theorem eotvos_invert_hesitance
    {g h c1 c2 : Rat} (hg : g ≠ 0)
    (hden2 : 2 + h * (c1 + c2) ≠ 0)
    (hden : 2 * (c1 - c2)
      - eotvos g h c1 c2 * (c1 + c2) ≠ 0) :
    h = 2 * eotvos g h c1 c2
      / (2 * (c1 - c2)
        - eotvos g h c1 c2 * (c1 + c2)) := by
  rw [eotvos_formula hg] at hden ⊢
  grind

theorem eotvos_invert_gap
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : h ≠ 0)
    (hden2 : 2 + h * (c1 + c2) ≠ 0) :
    c1 - c2 = eotvos g h c1 c2
      * (2 + h * (c1 + c2)) / (2 * h) := by
  rw [eotvos_formula hg]
  grind

theorem eotvos_mono_hesitance
    {g h1 h2 c1 c2 : Rat} (hg : g ≠ 0)
    (hc : c2 < c1) (hh : h1 < h2)
    (hb1 : 0 < 2 + h1 * (c1 + c2))
    (hb2 : 0 < 2 + h2 * (c1 + c2)) :
    eotvos g h1 c1 c2 < eotvos g h2 c1 c2 := by
  rw [eotvos_formula hg, eotvos_formula hg,
    div_lt_div_iff_pos hb1 hb2]
  have hprod : 0 < (c1 - c2) * (h2 - h1) :=
    Rat.mul_pos (by grind) (by grind)
  grind

theorem eotvos_anti_mono_hesitance
    {g h1 h2 c1 c2 : Rat} (hg : g ≠ 0)
    (hc : c1 < c2) (hh : h1 < h2)
    (hb1 : 0 < 2 + h1 * (c1 + c2))
    (hb2 : 0 < 2 + h2 * (c1 + c2)) :
    eotvos g h2 c1 c2 < eotvos g h1 c1 c2 := by
  rw [eotvos_formula hg, eotvos_formula hg,
    div_lt_div_iff_pos hb2 hb1]
  have hprod : 0 < (c2 - c1) * (h2 - h1) :=
    Rat.mul_pos (by grind) (by grind)
  grind

theorem eotvos_common_shift_formula
    {g h c1 c2 t : Rat} (hg : g ≠ 0) :
    eotvos g h (c1 + t) (c2 + t)
      = 2 * h * (c1 - c2)
        / (2 + h * (c1 + c2 + 2 * t)) := by
  rw [eotvos_formula hg]
  grind

/-! ## Main declarations: readout algebra -/

/-- Main: exact universality holds exactly at zero
width or equal couplings, and the readout sign is
exactly the coupling ordering at positive width and positive
normalized denominator. -/
theorem eotvos_null_condition
    {g sigma H c1 c2 : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (hden : 0 < 2 + hesitance sigma H * (c1 + c2)) :
    (eotvos g (hesitance sigma H) c1 c2 = 0
      ↔ sigma = 0 ∨ c1 = c2)
    ∧ (0 < eotvos g (hesitance sigma H) c1 c2
      ↔ 0 < sigma ∧ c2 < c1)
    ∧ (eotvos g (hesitance sigma H) c1 c2 < 0
      ↔ 0 < sigma ∧ c1 < c2)
    ∧ diffAccel g (hesitance sigma H) c1 c2
      = g * hesitance sigma H * (c1 - c2) := by
  have hg' : g ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, diffAccel_eq g _ c1 c2⟩
  · by_cases hsig : sigma = 0
    · constructor
      · intro _
        exact Or.inl hsig
      · intro _
        rw [hsig, hesitance_zero_width]
        exact eotvos_zero_hesitance hg'
    · have hh : hesitance sigma H ≠ 0 := by
        intro hc
        exact hsig
          ((hesitance_eq_zero_iff hH hs).mp hc)
      have hden' : 2 + hesitance sigma H * (c1 + c2)
          ≠ 0 := by grind
      constructor
      · intro hEq
        exact Or.inr
          ((eotvos_eq_zero_iff hg' hh hden').mp hEq)
      · intro hOr
        cases hOr with
        | inl h2 => exact absurd h2 hsig
        | inr h2 =>
          exact (eotvos_eq_zero_iff hg' hh hden').mpr h2
  · by_cases hsig : 0 < sigma
    · have hh : 0 < hesitance sigma H :=
        hesitance_pos hsig hH
      constructor
      · intro hpos
        exact ⟨hsig,
          (eotvos_pos_iff hg' hh hden).mp hpos⟩
      · intro hAnd
        exact (eotvos_pos_iff hg' hh hden).mpr hAnd.2
    · have hsig0 : sigma = 0 := by grind
      constructor
      · intro hpos
        exfalso
        rw [hsig0, hesitance_zero_width,
          eotvos_zero_hesitance hg'] at hpos
        grind
      · intro hAnd
        grind
  · by_cases hsig : 0 < sigma
    · have hh : 0 < hesitance sigma H :=
        hesitance_pos hsig hH
      constructor
      · intro hneg
        exact ⟨hsig,
          (eotvos_neg_iff hg' hh hden).mp hneg⟩
      · intro hAnd
        exact (eotvos_neg_iff hg' hh hden).mpr hAnd.2
    · have hsig0 : sigma = 0 := by grind
      constructor
      · intro hneg
        exfalso
        rw [hsig0, hesitance_zero_width,
          eotvos_zero_hesitance hg'] at hneg
        grind
      · intro hAnd
        grind

/-- Main: the hesitance fraction identifies the width
exactly, is strictly increasing in width, saturates
below one, and is scale invariant. -/
theorem hesitance_width_identification
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 ≤ hesitance sigma H
    ∧ hesitance sigma H < 1
    ∧ sigma = H * hesitance sigma H
        / (1 - hesitance sigma H)
    ∧ (∀ s2 : Rat, sigma < s2
        → hesitance sigma H < hesitance s2 H)
    ∧ (∀ t : Rat, t ≠ 0
        → hesitance (t * sigma) (t * H)
          = hesitance sigma H)
    ∧ (hesitance sigma H = 0 ↔ sigma = 0) := by
  refine ⟨hesitance_nonneg hs hH,
    hesitance_lt_one hs hH,
    width_eq_of_hesitance hH hs, ?_, ?_,
    hesitance_eq_zero_iff hH hs⟩
  · intro s2 hlt
    exact hesitance_mono_width hH hs hlt
  · intro t ht
    exact hesitance_scale_invariant ht

/-- Main: the Eötvös readout inverts exactly to the
hesitance and to the coupling gap, cancels the field,
and is strictly monotone in hesitance at fixed
unequal couplings. -/
theorem eotvos_exact_formula_inversion
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : h ≠ 0)
    (hden2 : 2 + h * (c1 + c2) ≠ 0)
    (hc : c2 < c1)
    (hden : 2 * (c1 - c2)
      - eotvos g h c1 c2 * (c1 + c2) ≠ 0) :
    eotvos g h c1 c2
      = 2 * h * (c1 - c2) / (2 + h * (c1 + c2))
    ∧ h = 2 * eotvos g h c1 c2
        / (2 * (c1 - c2)
          - eotvos g h c1 c2 * (c1 + c2))
    ∧ c1 - c2 = eotvos g h c1 c2
        * (2 + h * (c1 + c2)) / (2 * h)
    ∧ (∀ t : Rat, t ≠ 0
        → eotvos (t * g) h c1 c2 = eotvos g h c1 c2)
    ∧ (∀ h2 : Rat, h < h2
        → 0 < 2 + h * (c1 + c2)
        → 0 < 2 + h2 * (c1 + c2)
        → eotvos g h c1 c2 < eotvos g h2 c1 c2) := by
  refine ⟨eotvos_formula hg,
    eotvos_invert_hesitance hg hden2 hden,
    eotvos_invert_gap hg hh hden2, ?_, ?_⟩
  · intro t ht
    exact eotvos_field_cancel hg ht
  · intro h2 hlt hb1 hb2
    exact eotvos_mono_hesitance hg hc hlt hb1 hb2

/-- Main: three-body closure. Differential
accelerations add exactly around any triple, their
ratio is the coupling-gap ratio with field and width
cancelled, and the cross condition holds with no
refit. -/
theorem three_body_closure_ratios
    {g h c1 c2 c3 : Rat} (hg : g ≠ 0) (hh : h ≠ 0)
    (hc : c1 ≠ c3) :
    diffAccel g h c1 c2 + diffAccel g h c2 c3
      = diffAccel g h c1 c3
    ∧ diffAccel g h c1 c2 / diffAccel g h c1 c3
      = (c1 - c2) / (c1 - c3)
    ∧ diffAccel g h c1 c2 * (c1 - c3)
      = diffAccel g h c1 c3 * (c1 - c2)
    ∧ (∀ t : Rat,
        diffAccel g h (c1 + t) (c2 + t)
          = diffAccel g h c1 c2) := by
  refine ⟨diffAccel_three_body_add g h c1 c2 c3,
    diffAccel_three_body_ratio hg hh hc,
    diffAccel_three_body_cross g h c1 c2 c3, ?_⟩
  intro t
  exact diffAccel_common_shift g h c1 c2 t

