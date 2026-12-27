/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BubbleNucleationBarrier.Attainment

/-! # Scaling laws, no-barrier regimes, Laplace threshold

Declared rescaling of the surface and volume
coefficients moves the critical radius and barrier by
exact powers. When either coefficient loses its sign
the barrier disappears with an exact sign. The known
Laplace pressure relation reads the same threshold:
supercritical exactly when Laplace pressure falls
below its critical-radius value. Candidate only;
no added numbers.
-/

namespace LeanPool.BubbleNucleationBarrier

public section

/-! ## Scaling laws -/

theorem critRadius_surface_scaling {a b t : Rat} :
    critRadius a (t * b) = t * critRadius a b := by
  by_cases ha : a = 0
  · simp [critRadius, ha] <;> grind
  · simp [critRadius]; grind

theorem barrier_surface_scaling {a b t : Rat} :
    barrier a (t * b) = (t * t * t) * barrier a b := by
  by_cases ha : a = 0
  · simp [barrier, critRadius, freeEnergy, ha] <;> grind
  · rw [barrier_formula ha, barrier_formula ha]
    grind

theorem critRadius_volume_scaling {a b t : Rat} :
    critRadius (t * a) b = critRadius a b / t := by
  by_cases ha : a = 0
  · simp [critRadius, ha] <;> grind
  by_cases ht : t = 0
  · simp [critRadius, ht] <;> grind
  · simp [critRadius]; grind

theorem barrier_volume_scaling {a b t : Rat} :
    barrier (t * a) b = barrier a b / (t * t) := by
  by_cases ha : a = 0
  · simp [barrier, critRadius, freeEnergy, ha] <;> grind
  by_cases ht : t = 0
  · simp [barrier, critRadius, freeEnergy, ht] <;> grind
  · rw [barrier_formula (by grind : t * a ≠ 0), barrier_formula ha]
    grind

theorem critRadius_joint_scaling {a b t : Rat} (ht : t ≠ 0) :
    critRadius (t * a) (t * b) = critRadius a b := by
  by_cases ha : a = 0
  · simp [critRadius, ha] <;> grind
  · simp [critRadius]; grind

theorem barrier_joint_scaling {a b t : Rat} :
    barrier (t * a) (t * b) = t * barrier a b := by
  by_cases ha : a = 0
  · simp [barrier, critRadius, freeEnergy, ha] <;> grind
  by_cases ht : t = 0
  · simp [barrier, critRadius, freeEnergy, ht] <;> grind
  · rw [barrier_formula (by grind : t * a ≠ 0), barrier_formula ha]
    grind

theorem freeEnergy_radius_scaling (a b t R : Rat) :
    freeEnergy a b (t * R)
      = (t * t) * freeEnergy (t * a) b R := by
  simp [freeEnergy]; grind

theorem zeroRadius_joint_scaling {a b t : Rat} (ht : t ≠ 0) :
    zeroRadius (t * a) (t * b) = zeroRadius a b := by
  by_cases ha : a = 0
  · simp [zeroRadius, ha] <;> grind
  · simp [zeroRadius]; grind

/-! ## Two-bubble gap -/

theorem powR_ge_one {q : Rat} (hq : 1 ≤ q) :
    ∀ n : Nat, 1 ≤ q ^ n
  | 0 => by grind
  | n + 1 => by
    have ih := powR_ge_one hq n
    have hpow : q ^ (n + 1) = q ^ n * q := by grind
    rw [hpow]
    have hnn : 0 ≤ q ^ n :=
      Rat.pow_nonneg (n := n) (by grind)
    have h1 : q ^ n * 1 ≤ q ^ n * q :=
      Rat.mul_le_mul_of_nonneg_left hq hnn
    grind

theorem two_bubble_order_preserved
    {a b h x y : Rat} (ha : 0 < a) (hh : 0 < h)
    (hxy : x < y) (n : Nat) :
    iter a b h n x < iter a b h n y := by
  have hgap := iter_sub_iter (a := a) (b := b) (h := h)
    x y n
  have hpow := Rat.pow_pos (n := n) (factor_pos ha hh)
  have hprod : 0 < (1 + 3 * a * h) ^ n * (y - x) :=
    Rat.mul_pos hpow (by grind)
  generalize iter a b h n x = X at hgap ⊢
  generalize iter a b h n y = Y at hgap ⊢
  grind

theorem two_bubble_gap_grows
    {a b h x y : Rat} (ha : 0 < a) (hh : 0 < h)
    (hxy : x < y) (m : Nat) :
    y - x < iter a b h (m + 1) y - iter a b h (m + 1) x := by
  have hgap := iter_sub_iter (a := a) (b := b) (h := h)
    x y (m + 1)
  have hq : 1 < 1 + 3 * a * h := factor_gt_one ha hh
  have hpow : 1 < (1 + 3 * a * h) ^ (m + 1) := by
    have hge := powR_ge_one (show (1 : Rat)
      ≤ 1 + 3 * a * h by grind) m
    have hpow_eq : (1 + 3 * a * h) ^ (m + 1)
        = (1 + 3 * a * h) ^ m * (1 + 3 * a * h) := by
      grind
    rw [hpow_eq]
    have h1 : (1 : Rat) * (1 + 3 * a * h)
        ≤ (1 + 3 * a * h) ^ m * (1 + 3 * a * h) :=
      Rat.mul_le_mul_of_nonneg_right hge (by grind)
    grind
  have hprod : y - x
      < (1 + 3 * a * h) ^ (m + 1) * (y - x) := by
    have h1 := Rat.mul_lt_mul_of_pos_right hpow
      (show (0 : Rat) < y - x by grind)
    grind
  generalize iter a b h (m + 1) x = X at hgap ⊢
  generalize iter a b h (m + 1) y = Y at hgap ⊢
  grind

/-! ## No-barrier regimes -/

theorem freeEnergy_neg_of_surface_nonpos
    {a b R : Rat} (ha : 0 < a) (hb : b ≤ 0)
    (hR : 0 < R) : freeEnergy a b R < 0 := by
  rw [freeEnergy_factor]
  have hsq : 0 < R * R := Rat.mul_pos hR hR
  have hterm : b - a * R < 0 := by
    have h1 := Rat.mul_pos ha hR
    grind
  exact mul_neg_of_pos_of_neg hsq hterm

theorem growth_pos_of_surface_nonpos
    {a b R : Rat} (ha : 0 < a) (hb : b ≤ 0)
    (hR : 0 < R) : 0 < growth a b R := by
  simp [growth]
  have h1 := Rat.mul_pos ha hR
  grind

theorem freeEnergy_pos_of_volume_nonpos
    {a b R : Rat} (ha : a ≤ 0) (hb : 0 < b)
    (hR : 0 < R) : 0 < freeEnergy a b R := by
  rw [freeEnergy_factor]
  have hsq : 0 < R * R := Rat.mul_pos hR hR
  have hterm : 0 < b - a * R := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos
      (show (0 : Rat) ≤ -a by grind)
      (show -R ≤ 0 by grind)
    grind
  exact Rat.mul_pos hsq hterm

theorem growth_neg_of_volume_nonpos
    {a b R : Rat} (ha : a ≤ 0) (hb : 0 < b)
    (hR : 0 < R) : growth a b R < 0 := by
  simp [growth]
  have h1 := mul_nonpos_of_nonneg_of_nonpos
    (show (0 : Rat) ≤ -a by grind)
    (show -R ≤ 0 by grind)
  grind

theorem freeEnergy_volume_zero (b R : Rat) :
    freeEnergy 0 b R = b * (R * R) := by
  simp [freeEnergy]; grind

theorem slope_volume_zero (b R : Rat) :
    slope 0 b R = 2 * b * R := by
  simp [slope]; grind

theorem growth_volume_zero (b R : Rat) :
    growth 0 b R = -2 * b := by
  simp [growth]; grind

theorem critRadius_surface_zero (a : Rat) : critRadius a 0 = 0 := by
  simp [critRadius]; grind

theorem barrier_surface_zero (a : Rat) : barrier a 0 = 0 := by
  simp [barrier, freeEnergy, critRadius]
  grind

/-! ## Laplace pressure -/

theorem laplace_pos {gamma R : Rat}
    (hg : 0 < gamma) (hR : 0 < R) :
    0 < laplace gamma R :=
  div_pos_of_pos_of_pos (by grind) hR

theorem laplace_strictAnti {gamma x y : Rat}
    (hg : 0 < gamma) (hx : 0 < x) (hxy : x < y) :
    laplace gamma y < laplace gamma x := by
  have hy : 0 < y := by grind
  have hpos : 0 < laplace gamma x := laplace_pos hg hx
  have heq : laplace gamma x * x = 2 * gamma := by
    simp [laplace]; grind
  have hmul : laplace gamma x * x
      < laplace gamma x * y :=
    Rat.mul_lt_mul_of_pos_left hxy hpos
  simp only [laplace]
  rw [Rat.div_lt_iff hy]
  grind

theorem laplace_ratio {gamma x y : Rat} (hg : gamma ≠ 0) :
    laplace gamma x / laplace gamma y = y / x := by
  by_cases hx : x = 0
  · simp [laplace, hx] <;> grind
  by_cases hy : y = 0
  · simp [laplace, hy] <;> grind
  · simp [laplace]; grind

theorem laplace_critRadius (a b gamma : Rat) :
    laplace gamma (critRadius a b) = 3 * a * gamma / b := by
  by_cases ha : a = 0
  · simp [laplace, critRadius, ha] <;> grind
  by_cases hb : b = 0
  · simp [laplace, critRadius, hb] <;> grind
  · simp [laplace, critRadius]; grind

theorem laplace_eq_iff {gamma x y : Rat} (hg : gamma ≠ 0) :
    laplace gamma x = laplace gamma y ↔ x = y := by
  constructor
  · intro h
    by_cases hx : x = 0
    · simp only [laplace, hx] at h
      grind
    by_cases hy : y = 0
    · simp only [laplace, hy] at h
      grind
    unfold laplace at h
    grind
  · rintro rfl
    rfl

theorem supercritical_iff_laplace_below
    {a b gamma R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < gamma) (hR : 0 < R) :
    critRadius a b < R
      ↔ laplace gamma R < laplace gamma (critRadius a b) := by
  have hcpos := critRadius_pos ha hb
  constructor
  · intro hc
    exact laplace_strictAnti hg hcpos hc
  · intro hlap
    by_cases hc : critRadius a b < R
    · exact hc
    · by_cases heq : R = critRadius a b
      · rw [heq] at hlap; grind
      · have hlt : R < critRadius a b := by grind
        have hanti := laplace_strictAnti hg hR hlt
        grind

theorem subcritical_iff_laplace_above
    {a b gamma R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < gamma) (hR : 0 < R) :
    R < critRadius a b
      ↔ laplace gamma (critRadius a b)
        < laplace gamma R := by
  have hcpos := critRadius_pos ha hb
  constructor
  · intro hc
    exact laplace_strictAnti hg hR hc
  · intro hlap
    by_cases hc : R < critRadius a b
    · exact hc
    · by_cases heq : R = critRadius a b
      · rw [heq] at hlap; grind
      · have hgt : critRadius a b < R := by grind
        have hanti := laplace_strictAnti hg hcpos hgt
        grind

/-! ## Main declarations 9-11 -/

/-- Main 9: exact scaling laws. Surface rescaling
moves critical radius linearly and barrier cubically;
volume rescaling moves them inversely and inverse
square; joint rescaling fixes the radius and scales
the barrier linearly. -/
theorem barrier_scaling_laws
    {a b t R : Rat} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    critRadius a (t * b) = t * critRadius a b
    ∧ barrier a (t * b) = (t * t * t) * barrier a b
    ∧ critRadius (t * a) b = critRadius a b / t
    ∧ barrier (t * a) b = barrier a b / (t * t)
    ∧ critRadius (t * a) (t * b) = critRadius a b
    ∧ barrier (t * a) (t * b) = t * barrier a b
    ∧ zeroRadius (t * a) (t * b) = zeroRadius a b
    ∧ freeEnergy a b (t * R)
      = (t * t) * freeEnergy (t * a) b R
    ∧ 0 < barrier a b := by
  exact ⟨critRadius_surface_scaling,
    barrier_surface_scaling,
    critRadius_volume_scaling,
    barrier_volume_scaling,
    critRadius_joint_scaling (by grind),
    barrier_joint_scaling,
    zeroRadius_joint_scaling (by grind),
    freeEnergy_radius_scaling a b t R,
    barrier_pos ha hb⟩

/-- Main 10: no-barrier regimes. Nonpositive surface
coefficient makes free energy negative and growth
positive at every positive radius; nonpositive volume
coefficient makes free energy positive and growth
negative; the boundary cases are exact. -/
theorem no_barrier_regimes
    {a b R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) :
    (∀ b' : Rat, b' ≤ 0 → freeEnergy a b' R < 0)
    ∧ (∀ b' : Rat, b' ≤ 0 → 0 < growth a b' R)
    ∧ (∀ a' : Rat, a' ≤ 0 → 0 < freeEnergy a' b R)
    ∧ (∀ a' : Rat, a' ≤ 0 → growth a' b R < 0)
    ∧ freeEnergy 0 b R = b * (R * R)
    ∧ slope 0 b R = 2 * b * R
    ∧ growth 0 b R = -2 * b
    ∧ critRadius a 0 = 0
    ∧ barrier a 0 = 0 := by
  exact ⟨fun b' hb' =>
      freeEnergy_neg_of_surface_nonpos ha hb' hR,
    fun b' hb' =>
      growth_pos_of_surface_nonpos ha hb' hR,
    fun a' ha' =>
      freeEnergy_pos_of_volume_nonpos ha' hb hR,
    fun a' ha' =>
      growth_neg_of_volume_nonpos ha' hb hR,
    freeEnergy_volume_zero b R,
    slope_volume_zero b R,
    growth_volume_zero b R,
    critRadius_surface_zero a,
    barrier_surface_zero a⟩

/-- Main 11: Laplace pressure threshold. Pressure is
positive, strictly falls with radius, inverts by
ratio, takes the exact value `3aγ/b` at the critical
radius, and supercritical is exactly pressure below
that value. -/
theorem laplace_pressure_threshold
    {a b gamma R x y : Rat} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < gamma) (hR : 0 < R) (hx : 0 < x)
    (hxy : x < y) :
    0 < laplace gamma R
    ∧ laplace gamma y < laplace gamma x
    ∧ laplace gamma x / laplace gamma y = y / x
    ∧ laplace gamma (critRadius a b)
      = 3 * a * gamma / b
    ∧ (critRadius a b < R
        ↔ laplace gamma R
          < laplace gamma (critRadius a b))
    ∧ (R < critRadius a b
        ↔ laplace gamma (critRadius a b)
          < laplace gamma R)
    ∧ (laplace gamma x = laplace gamma y ↔ x = y) := by
  exact ⟨laplace_pos hg hR,
    laplace_strictAnti hg hx hxy,
    laplace_ratio (by grind),
    laplace_critRadius a b gamma,
    supercritical_iff_laplace_below ha hb hg hR,
    subcritical_iff_laplace_above ha hb hg hR,
    laplace_eq_iff (by grind)⟩
