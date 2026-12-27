/-
Copyright (c) 2026 AgcDarkGalaxy contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcDarkGalaxy.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Surface-brightness scaling and detection thresholds

The model relates mean brightness within the effective radius to stellar
mass, mass-to-light ratio, and twice the geometric aperture coefficient.
The brightness cut gives a deterministic threshold mass. The threshold's
radius dependence and the equal-brightness examples show that brightness
alone cannot determine both mass and radius. The projected-area correction
uses a prescribed compression factor and compares brightness at fixed mass.
-/

namespace LeanPool.AgcDarkGalaxy

public section

/-! ## Basic form and positivity -/

theorem surfaceBrightness_eq {m q k re : Rat} :
    surfaceBrightness m q k re = m / (q * k * re ^ 2) := by
  unfold surfaceBrightness luminosityOf
  grind

/-- With k equal to twice the aperture coefficient, the brightness uses
half the total luminosity inside the effective radius. -/
theorem surfaceBrightness_half_light (m q apertureCoefficient re : Rat) :
    surfaceBrightness m q (2 * apertureCoefficient) re =
      (luminosityOf m q / 2) / searchArea apertureCoefficient re := by
  unfold surfaceBrightness searchArea
  grind

private theorem brightness_denominator_pos {q k re : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) : 0 < q * k * re ^ 2 :=
  mul_pos (mul_pos hq hk) (pow_pos hre 2)

theorem surfaceBrightness_pos {m q k re : Rat}
    (hm : 0 < m) (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) :
    0 < surfaceBrightness m q k re := by
  rw [surfaceBrightness_eq]
  exact div_pos_of hm (brightness_denominator_pos hq hk hre)

theorem surfaceBrightness_nonneg {m q k re : Rat}
    (hm : 0 ≤ m) (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) :
    0 ≤ surfaceBrightness m q k re := by
  rw [surfaceBrightness_eq]
  exact div_nonneg_of hm (brightness_denominator_pos hq hk hre)

theorem luminosityOf_pos {m q : Rat}
    (hm : 0 < m) (hq : 0 < q) : 0 < luminosityOf m q :=
  div_pos_of hm hq

theorem luminosityOf_mass_scaling {m q s : Rat} :
    luminosityOf (s * m) q = s * luminosityOf m q := by
  unfold luminosityOf
  grind

theorem luminosityOf_q_scaling {m q s : Rat} :
    luminosityOf m (s * q) = luminosityOf m q / s := by
  unfold luminosityOf
  grind

/-! ## Scaling laws -/

theorem surfaceBrightness_mass_scaling {m q k re s : Rat} :
    surfaceBrightness (s * m) q k re
      = s * surfaceBrightness m q k re := by
  unfold surfaceBrightness luminosityOf
  grind

theorem surfaceBrightness_q_scaling {m q k re s : Rat} :
    surfaceBrightness m (s * q) k re
      = surfaceBrightness m q k re / s := by
  unfold surfaceBrightness luminosityOf
  grind

theorem surfaceBrightness_radius_scaling {m q k re s : Rat} :
    surfaceBrightness m q k (s * re)
      = surfaceBrightness m q k re / s ^ 2 := by
  unfold surfaceBrightness luminosityOf
  grind

theorem surfaceBrightness_shape_scaling {m q k re s : Rat} :
    surfaceBrightness m q (s * k) re
      = surfaceBrightness m q k re / s := by
  unfold surfaceBrightness luminosityOf
  grind

/-- Joint scaling: mass by `s ^ 2` and radius by `s` leaves
surface brightness unchanged. This one line is why a
non-detection is a curve, not a point. -/
theorem surfaceBrightness_joint_scaling {m q k re s : Rat}
    (hq : q ≠ 0) (hk : k ≠ 0) (hre : re ≠ 0) (hs : s ≠ 0) :
    surfaceBrightness (s ^ 2 * m) q k (s * re)
      = surfaceBrightness m q k re := by
  unfold surfaceBrightness luminosityOf
  grind

theorem surfaceBrightness_doubling_radius {m q k re : Rat} :
    surfaceBrightness m q k (2 * re)
      = surfaceBrightness m q k re / 4 := by
  have h : surfaceBrightness m q k (2 * re)
      = surfaceBrightness m q k re / 2 ^ 2 :=
    surfaceBrightness_radius_scaling
  grind

theorem surfaceBrightness_doubling_mass {m q k re : Rat} :
    surfaceBrightness (2 * m) q k re
      = 2 * surfaceBrightness m q k re :=
  surfaceBrightness_mass_scaling

theorem surfaceBrightness_doubling_q {m q k re : Rat} :
    surfaceBrightness m (2 * q) k re
      = surfaceBrightness m q k re / 2 :=
  surfaceBrightness_q_scaling

/-- Main declaration: the three scaling laws together, with
the joint mass-radius invariance that makes surface
brightness a curve constraint. Declared model law only. -/
theorem surface_brightness_scaling {m q k re s : Rat}
    (hq : q ≠ 0) (hk : k ≠ 0) (hre : re ≠ 0) (hs : s ≠ 0) :
    surfaceBrightness (s * m) q k re
        = s * surfaceBrightness m q k re
      ∧ surfaceBrightness m (s * q) k re
        = surfaceBrightness m q k re / s
      ∧ surfaceBrightness m q k (s * re)
        = surfaceBrightness m q k re / s ^ 2
      ∧ surfaceBrightness (s ^ 2 * m) q k (s * re)
        = surfaceBrightness m q k re
      ∧ surfaceBrightness m q k (2 * re)
        = surfaceBrightness m q k re / 4 := by
  refine ⟨surfaceBrightness_mass_scaling,
    surfaceBrightness_q_scaling,
    surfaceBrightness_radius_scaling,
    surfaceBrightness_joint_scaling hq hk hre hs, ?_⟩
  exact surfaceBrightness_doubling_radius

/-! ## Monotonicity -/

theorem surfaceBrightness_mono_mass {m m' q k re : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) (h : m ≤ m') :
    surfaceBrightness m q k re
      ≤ surfaceBrightness m' q k re := by
  simp only [surfaceBrightness_eq]
  exact div_le_div_of_nonneg_right h (le_of_lt (brightness_denominator_pos hq hk hre))

theorem surfaceBrightness_strictMono_mass {m m' q k re : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) (h : m < m') :
    surfaceBrightness m q k re
      < surfaceBrightness m' q k re := by
  simp only [surfaceBrightness_eq]
  exact div_lt_div_of_pos_right h (brightness_denominator_pos hq hk hre)

theorem surfaceBrightness_anti_radius {m q k re re' : Rat}
    (hm : 0 ≤ m) (hq : 0 < q) (hk : 0 < k)
    (hre : 0 < re) (h : re ≤ re') :
    surfaceBrightness m q k re'
      ≤ surfaceBrightness m q k re := by
  simp only [surfaceBrightness_eq]
  apply div_le_div_of_nonneg_left hm (brightness_denominator_pos hq hk hre)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hre) h 2)
    (le_of_lt (mul_pos hq hk))

theorem surfaceBrightness_anti_q {m q q' k re : Rat}
    (hm : 0 ≤ m) (hq : 0 < q) (hk : 0 < k)
    (hre : 0 < re) (h : q ≤ q') :
    surfaceBrightness m q' k re
      ≤ surfaceBrightness m q k re := by
  simp only [surfaceBrightness_eq]
  apply div_le_div_of_nonneg_left hm (brightness_denominator_pos hq hk hre)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (le_of_lt hk))
    (le_of_lt (pow_pos hre 2))

/-! ## Detection threshold characterisation -/

/-- A surface-brightness limit is exactly a mass threshold:
`lim ≤ sb m` iff `thresholdMass lim q k re ≤ m`, at positive
declared `q`, `k`, `re`. No approximation. -/
theorem threshold_le_iff {lim m q k re : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) :
    lim ≤ surfaceBrightness m q k re
      ↔ thresholdMass lim q k re ≤ m := by
  rw [surfaceBrightness_eq, le_div_iff₀ (brightness_denominator_pos hq hk hre)]
  simp only [thresholdMass, mul_assoc]

theorem lt_threshold_iff {lim m q k re : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) :
    surfaceBrightness m q k re < lim
      ↔ m < thresholdMass lim q k re := by
  have h := threshold_le_iff (lim := lim) (m := m) hq hk hre
  constructor <;> intro hc <;> grind

theorem thresholdMass_at_limit {lim q k re : Rat}
    (hq : q ≠ 0) (hk : k ≠ 0) (hre : re ≠ 0) :
    surfaceBrightness (thresholdMass lim q k re) q k re = lim := by
  unfold surfaceBrightness luminosityOf thresholdMass
  grind

theorem thresholdMass_pos {lim q k re : Rat}
    (hlim : 0 < lim) (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) :
    0 < thresholdMass lim q k re := by
  unfold thresholdMass
  have h1 : (0 : Rat) < re * re := Rat.mul_pos hre hre
  have h2 := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hlim hq) hk) h1
  grind

theorem thresholdMass_radius_scaling {lim q k re s : Rat} :
    thresholdMass lim q k (s * re)
      = s ^ 2 * thresholdMass lim q k re := by
  unfold thresholdMass
  grind

/-- Doubling the radius quadruples the threshold at the same aperture coefficient. -/
theorem thresholdMass_doubling_radius {lim q k re : Rat} :
    thresholdMass lim q k (2 * re) = 4 * thresholdMass lim q k re := by
  simpa only [show (2 : Rat) ^ 2 = 4 by norm_num] using
    thresholdMass_radius_scaling (lim := lim) (q := q) (k := k) (re := re) (s := 2)

theorem thresholdMass_q_scaling {lim q k re s : Rat} :
    thresholdMass lim (s * q) k re
      = s * thresholdMass lim q k re := by
  unfold thresholdMass
  grind

theorem thresholdMass_limit_scaling {lim q k re s : Rat} :
    thresholdMass (s * lim) q k re
      = s * thresholdMass lim q k re := by
  unfold thresholdMass
  grind

theorem thresholdMass_mono_radius {lim q k re re' : Rat}
    (hlim : 0 ≤ lim) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (hre : 0 ≤ re) (h : re ≤ re') :
    thresholdMass lim q k re ≤ thresholdMass lim q k re' := by
  unfold thresholdMass
  have hsq : re * re ≤ re' * re' := sq_mono hre h
  have h1 := Rat.mul_le_mul_of_nonneg_left hsq
    (Rat.mul_nonneg (Rat.mul_nonneg hlim hq) hk)
  grind

theorem thresholdMass_mono_q {lim q q' k re : Rat}
    (hlim : 0 ≤ lim) (hk : 0 ≤ k) (h : q ≤ q') :
    thresholdMass lim q k re ≤ thresholdMass lim q' k re := by
  unfold thresholdMass
  have h1 := Rat.mul_le_mul_of_nonneg_left h hlim
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 hk
  have h3 := Rat.mul_le_mul_of_nonneg_right h2
    (by have := sq_nonneg re; grind : (0 : Rat) ≤ re ^ 2)
  grind

/-- Main declaration: detection threshold characterisation
with its radius and mass-to-light scaling. Doubling the
declared radius quadruples the mass a limit can hide;
doubling `q` doubles it. A stellar-mass limit without its
radius and `q` declarations is incomplete. -/
theorem detection_threshold_iff {lim m q k re : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) :
    (lim ≤ surfaceBrightness m q k re
        ↔ thresholdMass lim q k re ≤ m)
      ∧ (surfaceBrightness m q k re < lim
        ↔ m < thresholdMass lim q k re)
      ∧ thresholdMass lim q k (2 * re)
        = 4 * thresholdMass lim q k re
      ∧ thresholdMass lim (2 * q) k re
        = 2 * thresholdMass lim q k re
      ∧ surfaceBrightness (thresholdMass lim q k re) q k re
        = lim := by
  refine ⟨threshold_le_iff hq hk hre,
    lt_threshold_iff hq hk hre, ?_, ?_,
    thresholdMass_at_limit (by grind) (by grind) (by grind)⟩
  · exact thresholdMass_doubling_radius
  · have h := thresholdMass_q_scaling (s := 2)
      (lim := lim) (q := q) (k := k) (re := re)
    grind

/-- Toy-model threshold comparison for a common cut and aperture coefficient.
Monaci et al. §3.4 report visibility at both radii at the same injected stellar mass.
The ratio of cut thresholds below comes from the declared brightness model. -/
theorem paper_visibility_threshold_ratio {lim k : Rat}
    (hlim : lim ≠ 0) (hk : k ≠ 0) :
    thresholdMass lim 1 k paperVisibleRadiusOne
        / thresholdMass lim (1 / 2) k paperVisibleRadiusHalf
      = 32 / 25 := by
  unfold thresholdMass paperVisibleRadiusOne
    paperVisibleRadiusHalf
  grind

theorem paper_visibility_order :
    paperVisibleRadiusOne < paperVisibleRadiusHalf
      ∧ paperVisibleRadiusHalf ^ 2
        / paperVisibleRadiusOne ^ 2 = 25 / 16 := by
  unfold paperVisibleRadiusOne paperVisibleRadiusHalf
  grind

/-! ## Non-identifiability from surface brightness alone -/

/-- Same surface brightness, masses in ratio 9: radius 3
against radius 1 at equal `q` and `k`. -/
theorem same_sb_mass_ratio_nine {m q k : Rat}
    (hq : q ≠ 0) (hk : k ≠ 0) :
    surfaceBrightness (9 * m) q k 3
      = surfaceBrightness m q k 1 := by
  unfold surfaceBrightness luminosityOf
  grind

theorem same_sb_radius_pair {m q k : Rat}
    (hq : q ≠ 0) (hk : k ≠ 0) :
    surfaceBrightness (4 * m) q k 2
      = surfaceBrightness m q k 1 := by
  unfold surfaceBrightness luminosityOf
  grind

/-- Main declaration: no decoder recovers stellar mass from
surface brightness alone across radii, and none recovers
radius from surface brightness alone across masses, at fixed
declared `q` and `k`. A non-detection constrains the curve
`m = lim * q * k * re ^ 2`, not a point on it. -/
theorem sb_nonidentifiability {q k : Rat}
    (hq : q ≠ 0) (hk : k ≠ 0) :
    surfaceBrightness 9 q k 3 = surfaceBrightness 1 q k 1
      ∧ (9 : Rat) ≠ 1
      ∧ (¬ ∃ f : Rat → Rat, ∀ m re : Rat,
          f (surfaceBrightness m q k re) = m)
      ∧ (¬ ∃ g : Rat → Rat, ∀ m re : Rat,
          g (surfaceBrightness m q k re) = re) := by
  have hsb : surfaceBrightness 9 q k 3 = surfaceBrightness 1 q k 1 := by
    simpa only [mul_one] using same_sb_mass_ratio_nine (m := 1) hq hk
  refine ⟨hsb, by grind, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 9 3
    have h2 := hf 1 1
    rw [hsb] at h1
    grind
  · rintro ⟨g, hg⟩
    have h1 := hg 9 3
    have h2 := hg 1 1
    rw [hsb] at h1
    grind

/-- Equal surface brightness at positive declarations is
exactly equal `m / re ^ 2`: the curve, characterised. -/
theorem sb_eq_iff {m m' q k re re' : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) (hre' : 0 < re') :
    surfaceBrightness m q k re = surfaceBrightness m' q k re'
      ↔ m * re' ^ 2 = m' * re ^ 2 := by
  simp only [surfaceBrightness_eq]
  rw [div_eq_div_iff (ne_of_gt (brightness_denominator_pos hq hk hre))
    (ne_of_gt (brightness_denominator_pos hq hk hre'))]
  have hqk : q * k ≠ 0 := ne_of_gt (mul_pos hq hk)
  constructor
  · intro h
    apply mul_left_cancel₀ hqk
    linear_combination h
  · intro h
    linear_combination (q * k) * h

/-! ## Projection / inclination factor -/

theorem surfaceBrightnessProj_face_on {m q k re : Rat} :
    surfaceBrightnessProj m q k re 1
      = surfaceBrightness m q k re := by
  unfold surfaceBrightnessProj
  grind

theorem surfaceBrightnessProj_scaling {m q k re a s : Rat} :
    surfaceBrightnessProj m q k re (s * a)
      = surfaceBrightnessProj m q k re a / s := by
  unfold surfaceBrightnessProj
  grind

/-- Compressing apparent area (smaller factor) raises
surface brightness: at positive mass, a counterpart with
area factor `a ≤ 1` is at least as bright as face-on, and
one with factor at least `a0 > 0` is at most `1 / a0` times
face-on. Face-on or spherical is the hardest case at fixed
mass, as the paper caveats. -/
theorem surfaceBrightnessProj_bounds {m q k re a a0 : Rat}
    (hm : 0 < m) (hq : 0 < q) (hk : 0 < k) (hre : 0 < re)
    (ha0 : 0 < a0) (ha : a0 ≤ a) (ha1 : a ≤ 1) :
    surfaceBrightness m q k re
        ≤ surfaceBrightnessProj m q k re a
      ∧ surfaceBrightnessProj m q k re a
        ≤ surfaceBrightness m q k re / a0 := by
  have hsb : 0 < surfaceBrightness m q k re :=
    surfaceBrightness_pos hm hq hk hre
  have ha_pos : 0 < a := by grind
  unfold surfaceBrightnessProj
  constructor
  · have h' : surfaceBrightness m q k re / 1
        ≤ surfaceBrightness m q k re / a :=
      div_le_div_of_cross (by grind) ha_pos
        (by have h3 := Rat.mul_le_mul_of_nonneg_left ha1
              (by grind : (0 : Rat) ≤ surfaceBrightness m q k re)
            grind)
    grind
  · exact div_le_div_of_cross ha_pos ha0
      (by have h3 := Rat.mul_le_mul_of_nonneg_left ha
            (by grind : (0 : Rat) ≤ surfaceBrightness m q k re)
          grind)

/-- A positive projected area factor gives the exact mass cutoff in the declared model. -/
theorem projected_threshold_iff {lim m q k re a : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) (ha : 0 < a) :
    lim ≤ surfaceBrightnessProj m q k re a ↔ a * thresholdMass lim q k re ≤ m := by
  unfold surfaceBrightnessProj
  rw [le_div_iff₀ ha, threshold_le_iff hq hk hre]
  simp only [thresholdMass, mul_comm lim a, mul_assoc]

theorem thresholdMass_proj_scaling {lim q k re a : Rat}
    (hq : 0 < q) (hk : 0 < k) (hre : 0 < re) (ha : 0 < a) :
    lim ≤ surfaceBrightnessProj (a * thresholdMass lim q k re)
        q k re a := by
  exact (projected_threshold_iff hq hk hre ha).2 (le_refl _)

/-- Main declaration: projection bounds collected. The
declared area factor moves the threshold mass by exactly
that factor, so an inclination declaration is part of any
stellar-mass limit, alongside radius and `q`. -/
theorem inclination_projection_bounds {m q k re a a0 lim : Rat}
    (hm : 0 < m) (hq : 0 < q) (hk : 0 < k) (hre : 0 < re)
    (ha0 : 0 < a0) (ha : a0 ≤ a) (ha1 : a ≤ 1) :
    surfaceBrightnessProj m q k re 1
        = surfaceBrightness m q k re
      ∧ surfaceBrightness m q k re
        ≤ surfaceBrightnessProj m q k re a
      ∧ surfaceBrightnessProj m q k re a
        ≤ surfaceBrightness m q k re / a0
      ∧ lim ≤ surfaceBrightnessProj
          (a * thresholdMass lim q k re) q k re a := by
  have hb := surfaceBrightnessProj_bounds hm hq hk hre ha0 ha ha1
  exact ⟨surfaceBrightnessProj_face_on, hb.1, hb.2,
    thresholdMass_proj_scaling hq hk hre (by grind)⟩

end

end LeanPool.AgcDarkGalaxy
