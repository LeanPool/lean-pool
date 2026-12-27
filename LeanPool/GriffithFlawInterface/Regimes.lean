/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GriffithFlawInterface.Basic

/-! # Admissible regimes and scaling

Physically admissible regimes are characterized
exactly. Positive stress and surface energy give a
positive critical width and a flip. Zero stress
never flips: slope stays at twice surface energy
and energy grows linearly. Zero surface energy is
unstable at every positive width. Against specimen
size H: critical width below H flips inside the
specimen, critical width at H is marginal at the
boundary, and critical width at or beyond H means
every admissible flaw below H is stable, so no flip
occurs inside the specimen. Energy is positive
exactly between zero and twice critical width,
zero at both ends, negative past twice critical
width. Scaling regimes are exact. -/

namespace LeanPool.GriffithFlawInterface

public section

theorem slope_zero_stress {E g a : Rat} :
    slope 0 E g a = 2 * g := by
  unfold slope drive; grind

theorem energy_zero_stress {E g a : Rat} :
    energy 0 E g a = 2 * g * a := by
  unfold energy drive; grind

theorem energy_zero_stress_mono {E g a b : Rat}
    (hg : 0 < g) (hab : a < b) :
    energy 0 E g a < energy 0 E g b := by
  rw [energy_zero_stress, energy_zero_stress]
  have h := Rat.mul_lt_mul_of_pos_left hab
    (show (0 : Rat) < 2 * g by grind)
  grind

theorem energy_zero_surface {s E a : Rat} :
    energy s E 0 a = -(drive s E) * a ^ 2 := by
  unfold energy; grind

theorem slope_zero_surface {s E a : Rat} :
    slope s E 0 a = -(2 * drive s E * a) := by
  unfold slope; grind

theorem slope_zero_surface_neg {s E a : Rat} (hs : 0 < s)
    (hE : 0 < E) (ha : 0 < a) : slope s E 0 a < 0 := by
  rw [slope_zero_surface]
  have hd := drive_pos hs hE
  have h := Rat.mul_pos (show (0 : Rat) < 2 * drive s E by
    grind) ha
  grind

theorem critWidth_zero_surface {s E : Rat} :
    critWidth s E 0 = 0 := by
  unfold critWidth; grind

theorem barrier_zero_surface {s E : Rat} :
    barrier s E 0 = 0 := by
  unfold barrier; grind

theorem specimen_flip_inside {s E g H : Rat} (hs : 0 < s)
    (hE : 0 < E) (hg : 0 < g)
    (h : critWidth s E g < H) :
    (∃ sigma : Rat, sigma < H ∧ slope s E g sigma < 0)
      ∧ (∃ sigma : Rat, 0 < sigma ∧ sigma < H
        ∧ 0 < slope s E g sigma) := by
  have hcrit := critWidth_pos hs hE hg
  refine ⟨⟨(critWidth s E g + H) / 2, by grind,
    (slope_neg_iff hs hE).mpr (by grind)⟩,
    ⟨critWidth s E g / 2, by grind, by grind,
      (slope_pos_iff hs hE).mpr (by grind)⟩⟩

theorem specimen_no_flip {s E g H : Rat} (hs : 0 < s)
    (hE : 0 < E) (h : H ≤ critWidth s E g) :
    ∀ sigma : Rat, sigma < H → 0 < slope s E g sigma :=
  fun sigma hsg => (slope_pos_iff hs hE).mpr (by grind)

theorem specimen_marginal {s E g H : Rat} (hs : 0 < s)
    (hE : 0 < E) (h : critWidth s E g = H) :
    slope s E g H = 0
      ∧ ∀ sigma : Rat, sigma < H → 0 < slope s E g sigma := by
  refine ⟨(slope_zero_iff hs hE).mpr (by grind),
    fun sigma hsg => (slope_pos_iff hs hE).mpr (by grind)⟩

theorem energy_neg_past_two_crit {s E g a : Rat}
    (hs : 0 < s) (hE : 0 < E) (hg : 0 < g)
    (h : 2 * critWidth s E g < a) :
    energy s E g a < 0 := by
  have hd := drive_pos hs hE
  have hfac : energy s E g a = a * (2 * g - drive s E * a) := by
    unfold energy; grind
  rw [hfac]
  have hcrit := critWidth_pos hs hE hg
  have ha : (0 : Rat) < a := by grind
  have hneg : 2 * g - drive s E * a < 0 := by
    have h3 := drive_mul_critWidth (g := g) hs hE
    have h4 := Rat.mul_lt_mul_of_pos_left h hd
    grind
  exact mul_neg_pos_neg ha hneg

theorem energy_half_crit {s E g : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    energy s E g (critWidth s E g / 2)
      = 3 * barrier s E g / 4 := by
  rw [energy_eq_barrier_sub hs hE,
    barrier_eq_g_mul_critWidth hs hE]
  have h := drive_mul_critWidth (g := g) hs hE
  grind

theorem critWidth_stress_scale {s E g k : Rat} (hk : k ≠ 0) :
    critWidth (k * s) E g = critWidth s E g / k ^ 2 := by
  unfold critWidth
  have h1 : k ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos hk)
  grind

theorem barrier_stress_scale {s E g k : Rat} (hk : k ≠ 0) :
    barrier (k * s) E g = barrier s E g / k ^ 2 := by
  unfold barrier
  have h1 : k ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos hk)
  grind

theorem critWidth_surface_scale {s E g k : Rat} :
    critWidth s E (k * g) = k * critWidth s E g := by
  unfold critWidth; grind

theorem barrier_surface_scale {s E g k : Rat} :
    barrier s E (k * g) = k ^ 2 * barrier s E g := by
  unfold barrier; grind

theorem critWidth_modulus_scale {s E g k : Rat} :
    critWidth s (k * E) g = k * critWidth s E g := by
  unfold critWidth; grind

theorem barrier_modulus_scale {s E g k : Rat} :
    barrier s (k * E) g = k * barrier s E g := by
  unfold barrier; grind

theorem drive_stress_scale {s E k : Rat} :
    drive (k * s) E = k ^ 2 * drive s E := by
  unfold drive; grind

theorem margin_length_scale {s E g sigma k : Rat} :
    margin s E (k * g) (k * sigma) = k * margin s E g sigma := by
  unfold margin
  rw [critWidth_surface_scale]; grind

theorem energy_length_scale {s E g a k : Rat} :
    energy s E (k * g) (k * a) = k ^ 2 * energy s E g a := by
  unfold energy; grind

theorem critWidth_joint_invariant {s E g k : Rat}
    (hk : k ≠ 0) :
    critWidth (k * s) E (k ^ 2 * g) = critWidth s E g := by
  unfold critWidth
  have h1 : k ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos hk)
  grind

/-! ## Main declarations -/

theorem admissible_regimes :
    ∀ {s E g H sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hH : 0 < H) (_hsg : 0 ≤ sigma),
    0 < critWidth s E g ∧
    (∀ a : Rat, slope 0 E g a = 2 * g
        ∧ energy 0 E g a = 2 * g * a) ∧
    (∀ a b : Rat, a < b
        → energy 0 E g a < energy 0 E g b) ∧
    (∀ a : Rat, 0 < a → slope s E 0 a < 0) ∧
    critWidth s E 0 = 0 ∧ barrier s E 0 = 0 ∧
    (critWidth s E g < H
        → (∃ w : Rat, w < H ∧ slope s E g w < 0)
          ∧ ∃ w : Rat, 0 < w ∧ w < H
            ∧ 0 < slope s E g w) ∧
    (H ≤ critWidth s E g → ∀ w : Rat, w < H
        → 0 < slope s E g w) ∧
    (critWidth s E g = H → slope s E g H = 0) ∧
    (2 * critWidth s E g < sigma → energy s E g sigma < 0) ∧
    (0 < sigma → sigma < 2 * critWidth s E g
        → 0 < energy s E g sigma) ∧
    energy s E g (critWidth s E g / 2)
      = 3 * barrier s E g / 4 := by
  intro s E g H sigma hs hE hg _hH _hsg
  exact ⟨critWidth_pos hs hE hg,
    fun a => ⟨slope_zero_stress, energy_zero_stress⟩,
    fun a b hab => energy_zero_stress_mono hg hab,
    fun a ha => slope_zero_surface_neg hs hE ha,
    critWidth_zero_surface, barrier_zero_surface,
    fun h => specimen_flip_inside hs hE hg h,
    fun h => specimen_no_flip hs hE h,
    fun h => (specimen_marginal hs hE h).1,
    fun h => energy_neg_past_two_crit hs hE hg h,
    fun h1 h2 => (energy_pos_iff hs hE hg).mpr ⟨h1, h2⟩,
    energy_half_crit hs hE⟩

theorem scaling_regimes :
    ∀ {s E g sigma k : Rat} (_hk : k ≠ 0),
    critWidth (k * s) E g = critWidth s E g / k ^ 2 ∧
    barrier (k * s) E g = barrier s E g / k ^ 2 ∧
    critWidth s E (k * g) = k * critWidth s E g ∧
    barrier s E (k * g) = k ^ 2 * barrier s E g ∧
    critWidth s (k * E) g = k * critWidth s E g ∧
    barrier s (k * E) g = k * barrier s E g ∧
    drive (k * s) E = k ^ 2 * drive s E ∧
    margin s E (k * g) (k * sigma)
      = k * margin s E g sigma ∧
    energy s E (k * g) (k * sigma)
      = k ^ 2 * energy s E g sigma ∧
    critWidth (k * s) E (k ^ 2 * g) = critWidth s E g := by
  intro s E g sigma k hk
  exact ⟨critWidth_stress_scale hk, barrier_stress_scale hk,
    critWidth_surface_scale, barrier_surface_scale,
    critWidth_modulus_scale, barrier_modulus_scale,
    drive_stress_scale, margin_length_scale,
    energy_length_scale, critWidth_joint_invariant hk⟩
