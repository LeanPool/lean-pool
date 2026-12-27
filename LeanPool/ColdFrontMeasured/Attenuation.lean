/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.ColdFrontMeasured.Precision

/-!
# Boundary attenuation: declared model, identifiability

Candidate only; bounce predicted, not measured.
Declared rational attenuation model: dimensionless
boundary load `t ≥ 0` (width and scatter combined,
declared not derived), factor `A(t) = 1 / (1 + t)`,
coherent bounce `R_eff = R_sharp * A(t)`. A transfer
matrix gate checks the qualitative law (width
attenuates monotonically; roughness feeds a diffuse
part); this module proves the rational-model
consequences exactly, for both signs of sharp bounce,
and states the identifiability obstruction plainly:
one coherent measurement cannot separate impedance
ratio from boundary load. Attenuation only pulls the
coherent bounce toward zero, never past the sharp
value, so it cannot explain a bounce above the sharp
box top.
-/

namespace LeanPool.ColdFrontMeasured

public section

/-- Declared attenuation factor for boundary load `t`. -/
@[expose] def atten (t : Rat) : Rat := 1 / (1 + t)

/-- Effective coherent bounce under load `t`. -/
@[expose] def rEff (z t : Rat) : Rat :=
  bounceOf z * atten t

/-- Diffuse reflected energy: sharp reflected minus
coherent reflected, by construction of the model. -/
@[expose] def diffuse (z t : Rat) : Rat :=
  bounceOf z * bounceOf z - rEff z t * rEff z t

theorem atten_zero : atten 0 = 1 := by
  unfold atten; grind

theorem rEff_zero_load (z : Rat) :
    rEff z 0 = bounceOf z := by
  unfold rEff; rw [atten_zero]; grind

theorem atten_pos {t : Rat} (ht : 0 ≤ t) :
    0 < atten t := by
  unfold atten
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < 1 + t)]
  grind

theorem atten_le_one {t : Rat} (ht : 0 ≤ t) :
    atten t ≤ 1 := by
  unfold atten
  rw [div_le_iff_of_pos (by grind : (0 : Rat) < 1 + t)]
  grind

theorem atten_lt_one {t : Rat} (ht : 0 < t) :
    atten t < 1 := by
  unfold atten
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + t)]
  grind

theorem atten_anti {a b : Rat} (ha : 0 ≤ a)
    (hab : a < b) : atten b < atten a := by
  have hdiff : atten a - atten b
      = (b - a) / ((1 + a) * (1 + b)) := by
    unfold atten; grind
  have hden : (0 : Rat) < (1 + a) * (1 + b) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : 0 < atten a - atten b := by
    rw [hdiff, Rat.lt_div_iff hden]; grind
  grind

theorem atten_load_one : atten 1 = 1 / 2 := by
  unfold atten; grind

/-! ## General attenuation factor, both signs -/

/-- Any factor in `(0, 1]` preserves sign and shrinks
magnitude toward zero, for either sign of sharp
bounce. This is the model-independent core: width and
scatter, however modelled, cannot flip or amplify the
coherent bounce while the factor stays in `(0, 1]`. -/
theorem atten_general {r alpha m : Rat}
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (h1 : -m ≤ r) (h2 : r ≤ m) :
    -m ≤ alpha * r ∧ alpha * r ≤ m
    ∧ (0 < r → 0 < alpha * r)
    ∧ (r < 0 → alpha * r < 0) := by
  refine ⟨?_, ?_, fun hr => Rat.mul_pos ha0 hr,
    fun hr => by
      have hpos := Rat.mul_pos ha0 (by grind : (0 : Rat) < -r)
      grind⟩
  · by_cases hr : 0 ≤ r
    · have hnn : (0 : Rat) ≤ alpha * r :=
        Rat.mul_nonneg (by grind) hr
      grind
    · have m1 : alpha * (-r) ≤ 1 * (-r) :=
        Rat.mul_le_mul_of_nonneg_right ha1 (by grind)
      grind
  · by_cases hr : 0 ≤ r
    · have m1 : alpha * r ≤ 1 * r :=
        Rat.mul_le_mul_of_nonneg_right ha1 hr
      grind
    · have hnn : alpha * r ≤ 0 := by
        have h := Rat.mul_nonneg (by grind : (0 : Rat) ≤ alpha)
          (by grind : (0 : Rat) ≤ -r)
        grind
      grind

/-- Energy under a general factor scales by its
square; the diffuse remainder is the complementary
fraction of sharp reflected energy. -/
theorem atten_energy {r alpha : Rat}
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    reflected (alpha * r) = alpha * alpha * reflected r
    ∧ reflected r - reflected (alpha * r)
      = (1 - alpha * alpha) * reflected r
    ∧ 0 ≤ reflected r - reflected (alpha * r) := by
  have hrefl := reflected_nonneg r
  have hsq : alpha * alpha ≤ 1 := by
    have m1 := Rat.mul_le_mul_of_nonneg_right ha1 ha0
    grind
  unfold reflected at hrefl
  unfold reflected
  refine ⟨by grind, by grind, ?_⟩
  have hnn := Rat.mul_nonneg (by grind :
    (0 : Rat) ≤ 1 - alpha * alpha) hrefl
  grind

/-! ## Effective bounce: sign, shrinkage, strictness -/

theorem rEff_pos_iff {z t : Rat} (hz : 0 < z)
    (ht : 0 ≤ t) : 0 < rEff z t ↔ 1 < z := by
  unfold rEff
  have ha := atten_pos ht
  constructor
  · intro h
    by_cases hcon : 1 < z
    · exact hcon
    · have hle : bounceOf z ≤ 0 :=
        (bounce_nonpos_iff hz).mpr (by grind)
      have hnn := Rat.mul_nonneg (by grind :
        (0 : Rat) ≤ -bounceOf z) (by grind :
        (0 : Rat) ≤ atten t)
      grind
  · intro h
    exact Rat.mul_pos ((bounce_pos_iff hz).mpr h) ha

/-- Shrinkage toward zero, both sides: effective
bounce lies between zero and the sharp bounce,
whichever sign the sharp bounce has. -/
theorem rEff_between {z t : Rat} (_hz : 0 < z)
    (ht : 0 ≤ t) :
    (0 ≤ rEff z t ∧ rEff z t ≤ bounceOf z)
    ∨ (bounceOf z ≤ rEff z t ∧ rEff z t ≤ 0) := by
  have ha0 := atten_pos ht
  have ha1 := atten_le_one ht
  unfold rEff
  by_cases hsign : 0 ≤ bounceOf z
  · left
    constructor
    · exact Rat.mul_nonneg hsign (by grind)
    · have m1 : bounceOf z * atten t
          ≤ bounceOf z * 1 :=
        Rat.mul_le_mul_of_nonneg_left ha1 hsign
      grind
  · right
    constructor
    · have m1 : bounceOf z * 1
          ≤ bounceOf z * atten t := by
        have h := Rat.mul_le_mul_of_nonneg_left ha1
          (by grind : (0 : Rat) ≤ -bounceOf z)
        grind
      grind
    · have hnn := Rat.mul_nonneg (by grind :
        (0 : Rat) ≤ -bounceOf z) (by grind :
        (0 : Rat) ≤ atten t)
      grind

theorem rEff_strict_shrink {z t : Rat} (_hz : 0 < z)
    (_hz1 : z ≠ 1) (ht : 0 < t) :
    (0 < bounceOf z → rEff z t < bounceOf z)
    ∧ (bounceOf z < 0 → bounceOf z < rEff z t) := by
  have ha1 := atten_lt_one ht
  unfold rEff
  constructor
  · intro hr
    have m1 := Rat.mul_lt_mul_of_pos_left ha1 hr
    grind
  · intro hr
    have m1 := Rat.mul_lt_mul_of_pos_left ha1
      (by grind : (0 : Rat) < -bounceOf z)
    grind

theorem diffuse_nonneg {z t : Rat} (_hz : 0 < z)
    (ht : 0 ≤ t) : 0 ≤ diffuse z t := by
  have h := atten_energy (r := bounceOf z)
    (alpha := atten t) (by
      have := atten_pos ht; grind) (atten_le_one ht)
  unfold diffuse rEff reflected at *
  grind

theorem coherent_add_diffuse (z t : Rat) :
    rEff z t * rEff z t + diffuse z t
      = bounceOf z * bounceOf z := by
  unfold diffuse; grind

/-! ## Identifiability: one measurement, two unknowns -/

/-- Degeneracy, exact: any positive target coherent
bounce below the sharp bounce is attained at a unique
nonnegative load. So a single coherent measurement is
compatible with every impedance ratio whose sharp
bounce exceeds it; ratio and load cannot be separated
without a second observable (another frequency, a
width measurement, or the diffuse part). -/
theorem attenuation_degeneracy {z y : Rat}
    (hz : 1 < z) (hy : 0 < y) (hyle : y ≤ bounceOf z) :
    ∃ t : Rat, 0 ≤ t ∧ rEff z t = y
      ∧ ∀ t' : Rat, 0 ≤ t' → rEff z t' = y → t' = t := by
  have hr : 0 < bounceOf z :=
    (bounce_pos_iff (by grind)).mpr hz
  refine ⟨bounceOf z / y - 1, ?_, ?_, ?_⟩
  · have h1 : (1 : Rat) ≤ bounceOf z / y := by
      rw [le_div_iff_of_pos hy]
      grind
    grind
  · unfold rEff atten
    grind
  · intro t' ht' h'
    unfold rEff atten at h'
    grind

/-- Two distinct fronts, one measurement: ratios `2`
and `3` under loads `1/3` and `1` give the same
coherent bounce `1/4`. Identifiability obstruction in
concrete form; no fitting procedure removes it. -/
theorem attenuation_not_identifiable :
    rEff 2 (1 / 3) = 1 / 4 ∧ rEff 3 1 = 1 / 4
    ∧ (2 : Rat) ≠ 3 ∧ (1 / 3 : Rat) ≠ 1 := by
  refine ⟨by unfold rEff atten bounceOf; grind,
    by unfold rEff atten bounceOf; grind,
    by grind, by grind⟩

/-- Load recovery when the ratio is known: the load
is forced. The obstruction is joint, not per-variable. -/
theorem load_recovery {z t y : Rat} (_hz : 1 < z)
    (_ht : 0 ≤ t) (h : rEff z t = y) (hy : y ≠ 0) :
    t = bounceOf z / y - 1 := by
  unfold rEff atten at h
  grind

/-! ## Attenuated interval image, exact -/

/-- With ratio in `[zlo, zhi]`, `1 ≤ zlo`, and load in
`[0, T]`, the coherent bounce attains exactly
`[bounceOf zlo / (1 + T), bounceOf zhi]`: containment
by shrinkage and monotonicity, attainment by walking
load at fixed `zlo`, then ratio at zero load. -/
theorem rEff_image_exact {zlo zhi T y : Rat}
    (hzlo : 1 ≤ zlo) (hz : zlo ≤ zhi) (hT : 0 ≤ T) :
    (bounceOf zlo / (1 + T) ≤ y ∧ y ≤ bounceOf zhi)
    ↔ ∃ z t : Rat, zlo ≤ z ∧ z ≤ zhi
      ∧ 0 ≤ t ∧ t ≤ T ∧ rEff z t = y := by
  have hrlo : 0 ≤ bounceOf zlo :=
    (bounce_nonneg_iff (by grind)).mpr hzlo
  constructor
  · rintro ⟨hy1, hy2⟩
    by_cases hcase : y ≤ bounceOf zlo
    · by_cases hy0 : y = 0
      · subst hy0
        by_cases hz1 : zlo = 1
        · exact ⟨1, 0, by grind, by grind, by grind,
            hT, by unfold rEff bounceOf atten; grind⟩
        · have hrpos : 0 < bounceOf zlo :=
            (bounce_pos_iff (by grind)).mpr (by grind)
          have hpos : (0 : Rat)
              < bounceOf zlo / (1 + T) := by
            rw [Rat.lt_div_iff (by grind)]; grind
          grind
      · have hypos : 0 < y := by
          have hnn : (0 : Rat)
              ≤ bounceOf zlo / (1 + T) := by
            rw [le_div_iff_of_pos (by grind)]; grind
          grind
        obtain ⟨t, ht0, htEq, -⟩ :=
          attenuation_degeneracy (z := zlo) (y := y)
            (by
              by_cases hz1 : zlo = 1
              · subst hz1
                have : bounceOf (1 : Rat) = 0 := by
                  unfold bounceOf; grind
                grind
              · grind)
            hypos hcase
        refine ⟨zlo, t, Rat.le_refl, hz, ht0, ?_, htEq⟩
        have hload : t = bounceOf zlo / y - 1 :=
          load_recovery (by
            by_cases hz1 : zlo = 1
            · subst hz1
              have : bounceOf (1 : Rat) = 0 := by
                unfold bounceOf; grind
              grind
            · grind) ht0 htEq (by grind)
        rw [hload]
        have h1 : bounceOf zlo ≤ y * (1 + T) := by
          have hle := hy1
          rw [div_le_iff_of_pos (by grind :
            (0 : Rat) < 1 + T)] at hle
          grind
        have h2 : bounceOf zlo / y ≤ 1 + T := by
          rw [div_le_iff_of_pos hypos]
          grind
        grind
    · have hylo : bounceOf zlo < y := by grind
      have hrhi : bounceOf zlo ≤ bounceOf zhi :=
        bounce_mono (by grind) hz
      have hy1' : -1 < y := by
        have h := (bounce_mem (z := zlo) (by grind)).1
        grind
      have hy2' : y < 1 := by
        have h := (bounce_mem (z := zhi) (by grind)).2
        grind
      have hzpos : 0 < zFromR y := zFromR_pos hy1' hy2'
      have hzb : bounceOf (zFromR y) = y :=
        bounceOf_zFromR (by grind) (by grind)
      have hz1 : zlo ≤ zFromR y := by
        by_cases hcon : zlo ≤ zFromR y
        · exact hcon
        · have hmono := bounce_strictMono hzpos
            (by grind : zFromR y < zlo)
          grind
      have hz2 : zFromR y ≤ zhi := by
        by_cases hcon : zFromR y ≤ zhi
        · exact hcon
        · have hmono := bounce_strictMono
            (by grind : (0 : Rat) < zhi)
            (by grind : zhi < zFromR y)
          grind
      exact ⟨zFromR y, 0, hz1, hz2, by grind, hT, by
        rw [rEff_zero_load]; exact hzb⟩
  · rintro ⟨z, t, hz1, hz2, ht0, htT, hy⟩
    subst hy
    have hbetween := rEff_between (z := z) (t := t)
      (by grind) ht0
    have hmono : bounceOf z ≤ bounceOf zhi :=
      bounce_mono (by grind) hz2
    have hmono2 : bounceOf zlo ≤ bounceOf z :=
      bounce_mono (by grind) hz1
    constructor
    · unfold rEff
      have ha : atten T ≤ atten t :=
        by
          by_cases he : t = T
          · rw [he]; exact Rat.le_refl
          · have hlt := atten_anti ht0 (by grind : t < T)
            grind
      have h1 : bounceOf zlo * atten T
          ≤ bounceOf z * atten t := by
        have m1 := Rat.mul_le_mul_of_nonneg_right
          hmono2 (by
            have := atten_pos hT; grind :
            (0 : Rat) ≤ atten T)
        have m2 := Rat.mul_le_mul_of_nonneg_left ha
          (by
            have hr : 0 ≤ bounceOf z :=
              (bounce_nonneg_iff (by grind)).mpr
                (by grind)
            exact hr)
        grind
      have he : bounceOf zlo / (1 + T)
          = bounceOf zlo * atten T := by
        have hne : (1 : Rat) + T ≠ 0 := by
          intro h0; grind
        unfold atten; grind
      grind
    · have hrhi : 0 ≤ bounceOf zhi :=
        (bounce_nonneg_iff (by grind)).mpr (by grind)
      rcases hbetween with ⟨-, hle⟩ | ⟨hle, hle0⟩ <;> grind

/-! ## The 57/100 threshold under any attenuation -/

theorem bounceOf_157_43 : bounceOf (157 / 43)
    = 57 / 100 := by
  unfold bounceOf; grind

/-- A coherent bounce at or above `57/100`, under any
attenuation factor in `(0, 1]`, forces impedance
ratio at least `157/43`, above both the exact A3667
rounded-box top `36049/10000` and the looser valid
upper bound `3619/1000`. Scatter cannot explain it;
scatter only pulls down. With a strictly attenuating
factor the ratio is strictly above `157/43`. -/
theorem measured_57_forces {z alpha : Rat}
    (hz : 0 < z) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (h : 57 / 100 ≤ alpha * bounceOf z) :
    157 / 43 ≤ z ∧ 36049 / 10000 < z
    ∧ 3619 / 1000 < z
    ∧ (alpha < 1 → 157 / 43 < z) := by
  have hrpos : 0 < bounceOf z := by
    by_cases hcon : 0 < bounceOf z
    · exact hcon
    · have hnn := Rat.mul_nonneg (by grind :
        (0 : Rat) ≤ alpha) (by grind :
        (0 : Rat) ≤ -bounceOf z)
      grind
  have hsharp : 57 / 100 ≤ bounceOf z := by
    have m1 : alpha * bounceOf z ≤ 1 * bounceOf z :=
      Rat.mul_le_mul_of_nonneg_right ha1 (by grind : (0 : Rat) ≤ bounceOf z)
    grind
  have hzge : 157 / 43 ≤ z := by
    by_cases hcon : 157 / 43 ≤ z
    · exact hcon
    · have hmono := bounce_strictMono hz
        (by grind : z < 157 / 43)
      rw [bounceOf_157_43] at hmono
      grind
  refine ⟨hzge, by grind, by grind, fun halt => ?_⟩
  by_cases hcon : 157 / 43 < z
  · exact hcon
  · have hzeq : z = 157 / 43 := by grind
    subst hzeq
    rw [bounceOf_157_43] at h
    have m1 : alpha * (57 / 100 : Rat) < 57 / 100 := by
      have := Rat.mul_lt_mul_of_pos_right halt
        (by grind : (0 : Rat) < 57 / 100)
      grind
    grind

/-- Illustrative declared load: at load `1/12` the
factor is `12/13` (about the gate's `kw = 1`
attenuation, declared not derived), and the declared
A3667 gate-centre coherent bounce lies in
`(426/1000, 428/1000)`. -/
theorem a3667_centre_attenuated :
    atten (1 / 12) = 12 / 13
    ∧ 426 / 1000 < rEff (2722 / 1000) (1 / 12)
    ∧ rEff (2722 / 1000) (1 / 12) < 428 / 1000 := by
  refine ⟨by unfold atten; grind,
    by unfold rEff atten bounceOf; grind,
    by unfold rEff atten bounceOf; grind⟩

end

end LeanPool.ColdFrontMeasured
