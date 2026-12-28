/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Cluster collision offset in a density-sector ocean

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
variable or falls out of the known relations and the
specified dynamics. No values are assigned anywhere.

Clowe et al. locate projected mass peaks through weak-lensing maps and the
plasma peaks through Chandra X-ray imaging in the Bullet Cluster. This formalization
uses a separate prescribed two-component rational model. Its assumptions are a
mass-weighted centroid, a common initial position, constant sector speed, and
a fixed multiplicative retention factor for the gas at each step.

Declared inputs: sector mass `M`, gas mass `m`,
sector speed `v`, initial gas speed `u`, retention
`q`, positions, targets. Everything else falls out.

Greg D. Partin's C19 foundation is credited distinctly
in the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
The model uses exact rational arithmetic.
-/

namespace LeanPool.ClusterCollisionOffset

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
  by_cases h : 0 ≤ a / b
  · exact h
  · exfalso
    have hlt : a / b < 0 := by grind
    rw [Rat.div_lt_iff hb] at hlt
    grind

theorem div_le_div_of_cross {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v ≤ u * y) :
    x / y ≤ u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hnn : 0 ≤ (u * y - x * v) / (v * y) :=
    div_nonneg_of_nonneg_of_pos (by grind) (Rat.mul_pos hv hy)
  grind

theorem div_lt_div_of_cross_lt {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v < u * y) :
    x / y < u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hpos : 0 < (u * y - x * v) / (v * y) :=
    div_pos_of_pos_of_pos (by grind) (Rat.mul_pos hv hy)
  grind

theorem mul_lt_mul_of_neg_right {a b c : Rat}
    (h : a < b) (hc : c < 0) : b * c < a * c := by
  have h1 : (b - a) * (-c) > 0 :=
    Rat.mul_pos (by grind) (by grind)
  grind

theorem mul_le_mul_of_nonpos_right {a b c : Rat}
    (h : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  have h1 : (0 : Rat) ≤ (b - a) * (-c) :=
    Rat.mul_nonneg (by grind) (by grind)
  grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem nat_cast_pos {n : Nat} (hn : 0 < n) :
    (0 : Rat) < n := by
  cases n with
  | zero => omega
  | succ k =>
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

/-! ## Powers -/

theorem powR_le_one {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : Nat, x ^ n ≤ 1
  | 0 => by grind
  | n + 1 => by
    have ih := powR_le_one hx0 hx1 n
    have h := Rat.pow_succ x n
    rw [h]
    have hmul := Rat.mul_le_mul_of_nonneg_right ih hx0
    grind

theorem powR_lt_one {x : Rat} (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ {n : Nat}, 0 < n → x ^ n < 1
  | 0, hn => by omega
  | n + 1, _ => by
    have h := Rat.pow_succ x n
    have hle := powR_le_one (by grind : (0:Rat) ≤ x) (by grind : x ≤ 1) n
    have hpos := Rat.pow_pos (n := n) hx0
    rw [h]
    have hmul : x ^ n * x < x ^ n * 1 :=
      Rat.mul_lt_mul_of_pos_left hx1 hpos
    generalize x ^ n = y at hle hmul ⊢
    grind

theorem powR_strictAnti_succ {x : Rat}
    (hx0 : 0 < x) (hx1 : x < 1) (n : Nat) :
    x ^ (n + 1) < x ^ n := by
  have h := Rat.pow_succ x n
  have hpos := Rat.pow_pos (n := n) hx0
  rw [h]
  have hmul : x ^ n * x < x ^ n * 1 :=
    Rat.mul_lt_mul_of_pos_left hx1 hpos
  grind

/-! ## Definitions: the known centroid relation -/

/-- Mass centroid of the collisionless sector component
(mass `M`, position `xc`) and the gas component (mass
`m`, position `xg`): the mass-weighted average. This
is the lensing centroid in the candidate picture. -/
@[expose] def centroid (M m xc xg : Rat) : Rat :=
  (M * xc + m * xg) / (M + m)

/-- Separation of the sector component ahead of the gas. -/
@[expose] def separation (xc xg : Rat) : Rat := xc - xg

/-- Offset of the lensing centroid ahead of the gas
centroid: the measured-pattern quantity. -/
@[expose] def offsetGas (M m xc xg : Rat) : Rat :=
  centroid M m xc xg - xg

/-- Offset of the sector component ahead of the lensing
centroid. -/
@[expose] def offsetSector (M m xc xg : Rat) : Rat :=
  xc - centroid M m xc xg

/-- Sector mass fraction. Falls out of the declared
masses; no value is assigned. -/
@[expose] def massFraction (M m : Rat) : Rat := M / (M + m)

/-! ## Centroid algebra -/

theorem centroid_eq_gas_add_fraction
    {M m xc xg : Rat} (hsum : M + m ≠ 0) :
    centroid M m xc xg
      = xg + massFraction M m * separation xc xg := by
  simp [centroid, massFraction, separation]
  grind

theorem centroid_eq_sector_sub
    {M m xc xg : Rat} (hsum : M + m ≠ 0) :
    centroid M m xc xg
      = xc - (m / (M + m)) * separation xc xg := by
  simp [centroid, separation]
  grind

theorem offsetGas_eq {M m xc xg : Rat} (hsum : M + m ≠ 0) :
    offsetGas M m xc xg
      = massFraction M m * separation xc xg := by
  simp [offsetGas, centroid_eq_gas_add_fraction hsum]
  grind

theorem offsetSector_eq {M m xc xg : Rat}
    (hsum : M + m ≠ 0) :
    offsetSector M m xc xg
      = (m / (M + m)) * separation xc xg := by
  simp [offsetSector, centroid_eq_sector_sub hsum]
  grind

theorem offset_sum_eq_separation
    {M m xc xg : Rat} :
    offsetGas M m xc xg + offsetSector M m xc xg = separation xc xg := by
  unfold offsetGas offsetSector separation
  grind

theorem massFraction_pos {M m : Rat}
    (hM : 0 < M) (hm : 0 < m) :
    0 < massFraction M m :=
  div_pos_of_pos_of_pos hM (by grind)

theorem massFraction_lt_one {M m : Rat}
    (hM : 0 < M) (hm : 0 < m) :
    massFraction M m < 1 := by
  simp [massFraction]
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < M + m)]
  grind

theorem gas_fraction_pos {M m : Rat}
    (hM : 0 < M) (hm : 0 < m) :
    0 < m / (M + m) :=
  div_pos_of_pos_of_pos hm (by grind)

theorem gas_fraction_lt_one {M m : Rat}
    (hM : 0 < M) (hm : 0 < m) :
    m / (M + m) < 1 := by
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < M + m)]
  grind

theorem fraction_sum_eq_one {M m : Rat}
    (hsum : M + m ≠ 0) :
    massFraction M m + m / (M + m) = 1 := by
  simp [massFraction]
  grind

theorem centroid_between {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) (hsep : xg ≤ xc) :
    xg ≤ centroid M m xc xg
      ∧ centroid M m xc xg ≤ xc := by
  have hsum : M + m ≠ 0 := by grind
  have h1 := centroid_eq_gas_add_fraction hsum
    (M := M) (m := m) (xc := xc) (xg := xg)
  have h2 := centroid_eq_sector_sub hsum
    (M := M) (m := m) (xc := xc) (xg := xg)
  have hf := massFraction_pos hM hm
  have hg := gas_fraction_pos hM hm
  have hs : 0 ≤ separation xc xg := by
    simp [separation]; grind
  have h3 := Rat.mul_nonneg (by grind : (0:Rat) ≤ massFraction M m) hs
  have h4 := Rat.mul_nonneg (by grind : (0:Rat) ≤ m / (M + m)) hs
  constructor <;> grind

theorem centroid_strict_between {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) (hsep : xg < xc) :
    xg < centroid M m xc xg
      ∧ centroid M m xc xg < xc := by
  have hsum : M + m ≠ 0 := by grind
  have h1 := centroid_eq_gas_add_fraction hsum
    (M := M) (m := m) (xc := xc) (xg := xg)
  have h2 := centroid_eq_sector_sub hsum
    (M := M) (m := m) (xc := xc) (xg := xg)
  have hf := massFraction_pos hM hm
  have hg := gas_fraction_pos hM hm
  have hs : 0 < separation xc xg := by
    simp [separation]; grind
  have h3 := Rat.mul_pos hf hs
  have h4 := Rat.mul_pos hg hs
  constructor <;> grind

theorem offsetGas_pos_iff {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) :
    0 < offsetGas M m xc xg ↔ xg < xc := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetGas_eq hsum]
  have hf := massFraction_pos hM hm
  constructor
  · intro h
    by_cases hc : xg < xc
    · exact hc
    · exfalso
      have hs : separation xc xg ≤ 0 := by
        simp [separation]; grind
      have := mul_nonpos_of_nonneg_of_nonpos (by grind : (0:Rat) ≤ massFraction M m) hs
      grind
  · intro h
    have hs : 0 < separation xc xg := by
      simp [separation]; grind
    exact Rat.mul_pos hf hs

theorem offsetGas_eq_zero_iff {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) :
    offsetGas M m xc xg = 0 ↔ xc = xg := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetGas_eq hsum]
  have hf := massFraction_pos hM hm
  constructor
  · intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 => grind
    | inr h1 => simp [separation] at h1; grind
  · intro h
    simp [separation, h]
    grind

theorem offsetGas_sign_eq_separation_sign
    {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m) :
    (0 < offsetGas M m xc xg ↔ 0 < separation xc xg)
      ∧ (offsetGas M m xc xg < 0 ↔ separation xc xg < 0)
      ∧ (offsetGas M m xc xg = 0 ↔ separation xc xg = 0) := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetGas_eq hsum]
  have hf := massFraction_pos hM hm
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hc : 0 < separation xc xg
      · exact hc
      · exfalso
        have := mul_nonpos_of_nonneg_of_nonpos
          (by grind : (0:Rat) ≤ massFraction M m)
          (show separation xc xg ≤ 0 by grind)
        grind
    · intro h; exact Rat.mul_pos hf h
  · constructor
    · intro h
      by_cases hc : separation xc xg < 0
      · exact hc
      · exfalso
        have := Rat.mul_nonneg
          (by grind : (0:Rat) ≤ massFraction M m)
          (show (0 : Rat) ≤ separation xc xg by grind)
        grind
    · intro h
      have h2 : massFraction M m * separation xc xg
          = -(massFraction M m * (-separation xc xg)) := by
        grind
      rw [h2]
      have := Rat.mul_pos hf (show (0 : Rat) < -separation xc xg
        by grind)
      grind
  · constructor
    · intro h
      cases Rat.mul_eq_zero.mp h with
      | inl h1 => grind
      | inr h1 => exact h1
    · intro h; simp [h]

theorem offset_ratio_eq_mass_ratio
    {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m)
    (hsep : separation xc xg ≠ 0) :
    offsetGas M m xc xg / offsetSector M m xc xg = M / m := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetGas_eq hsum, offsetSector_eq hsum]
  simp [massFraction]
  grind

/-- Multiplying the signed offset difference by the total mass removes the denominator. -/
theorem scaled_offset_difference {M m xc xg : Rat} (hsum : M + m ≠ 0) :
    (offsetGas M m xc xg - offsetSector M m xc xg) * (M + m) =
      (M - m) * separation xc xg := by
  rw [offsetGas_eq hsum, offsetSector_eq hsum]
  unfold massFraction
  grind

theorem offset_order_iff {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m) :
    (offsetSector M m xc xg < offsetGas M m xc xg ↔ 0 < (M - m) * separation xc xg) ∧
    (offsetGas M m xc xg < offsetSector M m xc xg ↔ (M - m) * separation xc xg < 0) := by
  have htotal : 0 < M + m := by grind
  have hscale := scaled_offset_difference (xc := xc) (xg := xg) (by grind : M + m ≠ 0)
  have hpos := Rat.mul_lt_mul_right htotal
    (a := 0) (b := offsetGas M m xc xg - offsetSector M m xc xg)
  have hneg := Rat.mul_lt_mul_right htotal
    (a := offsetGas M m xc xg - offsetSector M m xc xg) (b := 0)
  rw [Rat.zero_mul, hscale] at hpos hneg
  grind

theorem offsetGas_gt_offsetSector_iff
    {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m) (hsep : 0 < separation xc xg) :
    offsetSector M m xc xg < offsetGas M m xc xg ↔ m < M := by
  rw [(offset_order_iff hM hm).1]
  have h := Rat.mul_lt_mul_right hsep (a := 0) (b := M - m)
  rw [Rat.zero_mul] at h
  grind

theorem equal_masses_midpoint {M xc xg : Rat} (hM : 0 < M) :
    centroid M M xc xg = (xc + xg) / 2
      ∧ offsetGas M M xc xg = separation xc xg / 2
      ∧ offsetSector M M xc xg = separation xc xg / 2 := by
  have hsum : M + M ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩
  · simp [centroid]; grind
  · rw [offsetGas_eq hsum]; simp [massFraction, separation]
    grind
  · rw [offsetSector_eq hsum]; simp [separation]; grind

theorem centroid_scale_invariant
    {M m xc xg t : Rat} (ht : t ≠ 0) (hsum : M + m ≠ 0) :
    centroid (t * M) (t * m) xc xg = centroid M m xc xg := by
  simp [centroid]
  grind

theorem offset_scale_invariant
    {M m xc xg t : Rat} (ht : t ≠ 0) (hsum : M + m ≠ 0) :
    offsetGas (t * M) (t * m) xc xg = offsetGas M m xc xg
      ∧ offsetSector (t * M) (t * m) xc xg
        = offsetSector M m xc xg := by
  simp [offsetGas, offsetSector,
    centroid_scale_invariant ht hsum]

theorem centroid_translation_invariant
    {M m xc xg d : Rat} (hsum : M + m ≠ 0) :
    centroid M m (xc + d) (xg + d) = centroid M m xc xg + d
      ∧ offsetGas M m (xc + d) (xg + d) = offsetGas M m xc xg
      ∧ separation (xc + d) (xg + d) = separation xc xg := by
  refine ⟨?_, ?_, ?_⟩
  · simp [centroid]; grind
  · simp [offsetGas, centroid]; grind
  · simp [separation]; grind

theorem massFraction_strictMono_mass
    {M₁ M₂ m : Rat} (hm : 0 < m) (h : M₁ < M₂)
    (h1 : 0 < M₁ + m) (h2 : 0 < M₂ + m) :
    massFraction M₁ m < massFraction M₂ m := by
  simp [massFraction]
  apply div_lt_div_of_cross_lt h1 h2
  have hprod : M₁ * m < M₂ * m :=
    Rat.mul_lt_mul_of_pos_right h hm
  grind

theorem massFraction_eq_iff_mass_eq
    {M₁ M₂ m : Rat} (hm : 0 < m)
    (h1 : 0 < M₁ + m) (h2 : 0 < M₂ + m) :
    massFraction M₁ m = massFraction M₂ m ↔ M₁ = M₂ := by
  constructor
  · intro h
    by_cases hc : M₁ = M₂
    · exact hc
    · exfalso
      by_cases hlt : M₁ < M₂
      · have := massFraction_strictMono_mass hm hlt h1 h2
        grind
      · have hgt : M₂ < M₁ := by grind
        have := massFraction_strictMono_mass hm hgt h2 h1
        grind
  · intro h; simp [h]

theorem fraction_identifies_ratio {M m : Rat}
    (hM : 0 < M) (hm : 0 < m) :
    massFraction M m / (1 - massFraction M m) = M / m := by
  have hsum : M + m ≠ 0 := by grind
  simp [massFraction]
  grind

/-- Main: the known centroid relations. Offset is the
mass fraction times separation; offsets sum to the
separation; their ratio is the mass ratio; the
centroid lies strictly between the components exactly
when they are separated. -/
theorem known_centroid_relations
    {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m)
    (hsep : xg < xc) :
    offsetGas M m xc xg
        = massFraction M m * separation xc xg
      ∧ offsetSector M m xc xg
        = (m / (M + m)) * separation xc xg
      ∧ offsetGas M m xc xg + offsetSector M m xc xg
        = separation xc xg
      ∧ offsetGas M m xc xg / offsetSector M m xc xg = M / m
      ∧ xg < centroid M m xc xg
      ∧ centroid M m xc xg < xc
      ∧ 0 < massFraction M m
      ∧ massFraction M m < 1 := by
  have hsum : M + m ≠ 0 := by grind
  have hsep' : separation xc xg ≠ 0 := by
    simp [separation]; grind
  have hbetween := centroid_strict_between hM hm hsep
  exact ⟨offsetGas_eq hsum, offsetSector_eq hsum,
    offset_sum_eq_separation,
    offset_ratio_eq_mass_ratio hM hm hsep',
    hbetween.1, hbetween.2,
    massFraction_pos hM hm, massFraction_lt_one hM hm⟩

/-- Main: offset sign regimes. The lensing centroid is
ahead of the gas exactly when the sector component is
ahead of the gas, behind exactly when it is behind,
and coincident exactly when they coincide. No offset
without separation, and no reversed offset. -/
theorem offset_sign_regimes
    {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m) :
    (0 < offsetGas M m xc xg ↔ xg < xc)
      ∧ (offsetGas M m xc xg < 0 ↔ xc < xg)
      ∧ (offsetGas M m xc xg = 0 ↔ xc = xg)
      ∧ (offsetSector M m xc xg < offsetGas M m xc xg
          ↔ (m < M ∧ xg < xc) ∨ (M < m ∧ xc < xg)) := by
  refine ⟨offsetGas_pos_iff hM hm, ?_,
    offsetGas_eq_zero_iff hM hm, ?_⟩
  · have h : offsetGas M m xc xg < 0 ↔ separation xc xg < 0 :=
      (offsetGas_sign_eq_separation_sign hM hm).2.1
    simp [separation] at h ⊢
    constructor
    · intro hh; have := h.mp hh; grind
    · intro hh; apply h.mpr; grind
  · by_cases hs : xg < xc
    · have hsep : 0 < separation xc xg := by
        simp [separation]; grind
      rw [offsetGas_gt_offsetSector_iff hM hm hsep]
      constructor
      · intro h; exact Or.inl ⟨h, hs⟩
      · intro h
        rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact h1
        · grind
    · by_cases hs2 : xc < xg
      · have hsep : 0 < -separation xc xg := by unfold separation; grind
        rw [(offset_order_iff hM hm).1]
        have h := Rat.mul_lt_mul_right hsep (a := M - m) (b := 0)
        rw [Rat.zero_mul] at h
        grind
      · have heq : xc = xg := by grind
        have hsum : M + m ≠ 0 := by grind
        rw [offsetGas_eq hsum, offsetSector_eq hsum]
        simp [separation, heq]
        grind

end

end ClusterCollisionOffset

end LeanPool
