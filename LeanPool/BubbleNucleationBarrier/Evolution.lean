/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BubbleNucleationBarrier.Basic

/-! # Specified evolution of the bubble radius

The radius moves by declared step size times the
growth driver. Deviation from the critical radius
multiplies by exactly `1 + 3 * a * h` each step, so
the critical radius is an unstable fixed point:
supercritical bubbles run away upward, subcritical
bubbles run away downward, and free energy falls
along the evolution on both sides. Candidate model
only; no added numbers.
-/

namespace LeanPool.BubbleNucleationBarrier

public section

theorem step_sub_critRadius {a b h R : Rat}
    (ha : a ≠ 0) :
    step a b h R - critRadius a b
      = (1 + 3 * a * h) * (R - critRadius a b) := by
  simp [step, growth, critRadius]
  grind

theorem step_sub_step (a b h x y : Rat) :
    step a b h y - step a b h x
      = (1 + 3 * a * h) * (y - x) := by
  simp [step, growth]; grind

theorem iter_zero (a b h R : Rat) :
    iter a b h 0 R = R := rfl

theorem iter_succ (a b h : Rat) (n : Nat) (R : Rat) :
    iter a b h (n + 1) R = step a b h (iter a b h n R) :=
  rfl

theorem iter_sub_critRadius {a b h : Rat} (ha : a ≠ 0)
    (R : Rat) :
    ∀ n : Nat,
      iter a b h n R - critRadius a b
        = (1 + 3 * a * h) ^ n * (R - critRadius a b)
  | 0 => by
    show R - critRadius a b
      = (1 + 3 * a * h) ^ 0 * (R - critRadius a b)
    grind
  | n + 1 => by
    have ih := iter_sub_critRadius (b := b) (h := h) ha R n
    rw [iter_succ, step_sub_critRadius ha, ih]
    have hpow : (1 + 3 * a * h) ^ (n + 1)
        = (1 + 3 * a * h) ^ n * (1 + 3 * a * h) := by
      grind
    rw [hpow]
    grind

theorem iter_eq {a b h : Rat} (ha : a ≠ 0) (R : Rat)
    (n : Nat) :
    iter a b h n R
      = critRadius a b
        + (1 + 3 * a * h) ^ n * (R - critRadius a b) := by
  have h := iter_sub_critRadius (b := b) (h := h) ha R n
  grind

theorem iter_sub_iter {a b h : Rat} (x y : Rat) :
    ∀ n : Nat,
      iter a b h n y - iter a b h n x
        = (1 + 3 * a * h) ^ n * (y - x)
  | 0 => by
    show y - x = (1 + 3 * a * h) ^ 0 * (y - x)
    grind
  | n + 1 => by
    have ih := iter_sub_iter (a := a) (b := b) (h := h) x y n
    rw [iter_succ, iter_succ, step_sub_step, ih]
    have hpow : (1 + 3 * a * h) ^ (n + 1)
        = (1 + 3 * a * h) ^ n * (1 + 3 * a * h) := by
      grind
    rw [hpow]
    grind

theorem growth_iter {a b h : Rat} (ha : a ≠ 0)
    (R : Rat) (n : Nat) :
    growth a b (iter a b h n R)
      = (1 + 3 * a * h) ^ n * growth a b R := by
  rw [growth_eq ha, growth_eq ha,
    iter_sub_critRadius ha R n]
  grind

theorem factor_pos {a h : Rat}
    (ha : 0 < a) (hh : 0 < h) : 0 < 1 + 3 * a * h := by
  have h1 := Rat.mul_pos ha hh
  grind

theorem factor_gt_one {a h : Rat}
    (ha : 0 < a) (hh : 0 < h) : 1 < 1 + 3 * a * h := by
  have h1 := Rat.mul_pos ha hh
  grind

theorem iter_gt_critRadius {a b h R : Rat}
    (ha : 0 < a) (hh : 0 < h)
    (hc : critRadius a b < R) (n : Nat) :
    critRadius a b < iter a b h n R := by
  have hpow := powR_pos (factor_pos ha hh) n
  have hd : 0 < R - critRadius a b := by grind
  have hprod : 0 < (1 + 3 * a * h) ^ n
      * (R - critRadius a b) :=
    Rat.mul_pos hpow hd
  rw [iter_eq (by grind : a ≠ 0) R n]
  grind

theorem iter_lt_critRadius {a b h R : Rat}
    (ha : 0 < a) (hh : 0 < h)
    (hc : R < critRadius a b) (n : Nat) :
    iter a b h n R < critRadius a b := by
  have hpow := powR_pos (factor_pos ha hh) n
  have hd : R - critRadius a b < 0 := by grind
  have hprod : (1 + 3 * a * h) ^ n
      * (R - critRadius a b) < 0 :=
    mul_neg_of_pos_of_neg hpow hd
  rw [iter_eq (by grind : a ≠ 0) R n]
  grind

theorem iter_critRadius {a b h : Rat} (ha : a ≠ 0)
    (n : Nat) :
    iter a b h n (critRadius a b) = critRadius a b := by
  have h := iter_sub_critRadius (b := b) (h := h) ha (critRadius a b) n
  grind

theorem step_gt_of_supercritical {a b h R : Rat}
    (ha : 0 < a) (hh : 0 < h)
    (hc : critRadius a b < R) : R < step a b h R := by
  have hg : 0 < growth a b R :=
    (growth_pos_iff ha).mpr hc
  simp [step]
  have h1 := Rat.mul_pos hh hg
  grind

theorem step_lt_of_subcritical {a b h R : Rat}
    (ha : 0 < a) (hh : 0 < h)
    (hc : R < critRadius a b) : step a b h R < R := by
  have hg : growth a b R < 0 :=
    (growth_neg_iff ha).mpr hc
  simp [step]
  have h1 := mul_neg_of_pos_of_neg hh hg
  grind

theorem iter_strictMono_succ_supercritical
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : critRadius a b < R) (n : Nat) :
    iter a b h n R < iter a b h (n + 1) R := by
  rw [iter_succ]
  exact step_gt_of_supercritical ha hh
    (iter_gt_critRadius ha hh hc n)

theorem iter_strictAnti_succ_subcritical
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : R < critRadius a b) (n : Nat) :
    iter a b h (n + 1) R < iter a b h n R := by
  rw [iter_succ]
  exact step_lt_of_subcritical ha hh
    (iter_lt_critRadius ha hh hc n)

theorem iter_ne_critRadius_of_ne {a b h R : Rat}
    (ha : 0 < a) (hh : 0 < h)
    (hne : R ≠ critRadius a b) (n : Nat) :
    iter a b h n R ≠ critRadius a b := by
  have hdev := iter_sub_critRadius (b := b) (h := h)
    (by grind : a ≠ 0) R n
  have hfactor : (1 : Rat) + 3 * a * h ≠ 0 := by
    have hpos := factor_pos ha hh
    grind
  have hpow := powR_ne_zero hfactor n
  intro heq
  rw [heq] at hdev
  have hprod : (1 + 3 * a * h) ^ n
      * (R - critRadius a b) = 0 := by grind
  cases Rat.mul_eq_zero.mp hprod with
  | inl h1 => exact hpow h1
  | inr h1 => exact hne (by grind)

theorem step_eq_self_iff {a b h R : Rat} :
    step a b h R = R ↔ h = 0 ∨ growth a b R = 0 := by
  simp [step]
  constructor
  · intro heq
    have hprod : h * growth a b R = 0 := by grind
    cases Rat.mul_eq_zero.mp hprod with
    | inl h1 => exact Or.inl h1
    | inr h1 => exact Or.inr h1
  · intro hor
    cases hor with
    | inl h1 => rw [h1]; grind
    | inr h1 => rw [h1]; grind

/-! ## Energy along the evolution -/

/-- Free energy written from the barrier down. -/
theorem freeEnergy_eq_barrier_sub {a b R : Rat}
    (ha : a ≠ 0) :
    freeEnergy a b R
      = barrier a b
        - a * ((R - critRadius a b)
            * (R - critRadius a b))
          * (R + critRadius a b / 2) := by
  have h := barrier_sub_freeEnergy (a := a) (b := b) ha R
  grind

theorem energy_fall_supercritical_step
    {a b h R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hc : critRadius a b < R) :
    freeEnergy a b (step a b h R) < freeEnergy a b R := by
  have hcpos := critRadius_pos ha hb
  have hq : 1 < 1 + 3 * a * h := factor_gt_one ha hh
  have hd : 0 < R - critRadius a b := by grind
  have hstep := step_sub_critRadius (a := a) (b := b)
    (h := h) (R := R) (by grind : a ≠ 0)
  have hqd : R - critRadius a b
      < (1 + 3 * a * h) * (R - critRadius a b) := by
    have h1 := Rat.mul_lt_mul_of_pos_right hq hd
    grind
  have hsq : (R - critRadius a b) * (R - critRadius a b)
      < ((1 + 3 * a * h) * (R - critRadius a b))
        * ((1 + 3 * a * h) * (R - critRadius a b)) := by
    have h1 : (R - critRadius a b)
          * (R - critRadius a b)
        < (R - critRadius a b)
          * ((1 + 3 * a * h) * (R - critRadius a b)) :=
      Rat.mul_lt_mul_of_pos_left hqd hd
    have h2 : (R - critRadius a b)
          * ((1 + 3 * a * h) * (R - critRadius a b))
        < ((1 + 3 * a * h) * (R - critRadius a b))
          * ((1 + 3 * a * h) * (R - critRadius a b)) :=
      Rat.mul_lt_mul_of_pos_right hqd (by grind)
    grind
  have hlin : R + critRadius a b / 2
      < step a b h R + critRadius a b / 2 := by
    have := step_gt_of_supercritical ha hh hc
    grind
  have hprod : ((R - critRadius a b)
        * (R - critRadius a b))
        * (R + critRadius a b / 2)
      < (((1 + 3 * a * h) * (R - critRadius a b))
          * ((1 + 3 * a * h) * (R - critRadius a b)))
        * (step a b h R + critRadius a b / 2) := by
    have h1 : ((R - critRadius a b)
          * (R - critRadius a b))
          * (R + critRadius a b / 2)
        < (((1 + 3 * a * h) * (R - critRadius a b))
            * ((1 + 3 * a * h) * (R - critRadius a b)))
          * (R + critRadius a b / 2) :=
      Rat.mul_lt_mul_of_pos_right hsq (by grind)
    have h2 : (((1 + 3 * a * h) * (R - critRadius a b))
            * ((1 + 3 * a * h) * (R - critRadius a b)))
          * (R + critRadius a b / 2)
        < (((1 + 3 * a * h) * (R - critRadius a b))
            * ((1 + 3 * a * h) * (R - critRadius a b)))
          * (step a b h R + critRadius a b / 2) :=
      Rat.mul_lt_mul_of_pos_left hlin (by
        have hpos : 0 < (1 + 3 * a * h)
            * (R - critRadius a b) := by grind
        exact Rat.mul_pos hpos hpos)
    grind
  rw [freeEnergy_eq_barrier_sub (a := a) (b := b)
      (R := R) (by grind : a ≠ 0),
    freeEnergy_eq_barrier_sub (a := a) (b := b)
      (R := step a b h R) (by grind : a ≠ 0), hstep]
  have hscale : a * (((1 + 3 * a * h)
        * (R - critRadius a b))
        * ((1 + 3 * a * h) * (R - critRadius a b)))
        * (step a b h R + critRadius a b / 2)
      > a * ((R - critRadius a b)
          * (R - critRadius a b))
        * (R + critRadius a b / 2) := by
    have h1 := Rat.mul_lt_mul_of_pos_left hprod ha
    grind
  grind

theorem energy_fall_subcritical_step
    {a b h R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hR : 0 ≤ R)
    (hc : R < critRadius a b)
    (hstep_nonneg : 0 ≤ step a b h R) :
    freeEnergy a b (step a b h R) < freeEnergy a b R := by
  -- Both radii are nonnegative and below the critical
  -- radius, and the step shrinks the radius.  On this
  -- side free energy rises with radius, proved by the
  -- exact difference factorization below.
  have hcpos := critRadius_pos ha hb
  have hlt : step a b h R < R :=
    step_lt_of_subcritical ha hh hc
  have hdiff : freeEnergy a b R
        - freeEnergy a b (step a b h R)
      = (R - step a b h R)
        * (b * (R + step a b h R)
          - a * (R * R + R * step a b h R
            + step a b h R * step a b h R)) := by
    simp [freeEnergy]; grind
  have hterm : 0 < b * (R + step a b h R)
      - a * (R * R + R * step a b h R
        + step a b h R * step a b h R) := by
    have hcle : 3 * a * critRadius a b = 2 * b := by
      simp [critRadius]; grind
    have h1 : R * R ≤ critRadius a b * R := by
      have h := Rat.mul_le_mul_of_nonneg_right
        (show R ≤ critRadius a b by grind) hR
      grind
    have h2 : step a b h R * step a b h R
        ≤ critRadius a b * step a b h R := by
      have h := Rat.mul_le_mul_of_nonneg_right
        (show step a b h R ≤ critRadius a b by grind)
        hstep_nonneg
      grind
    have h3 : R * step a b h R
        ≤ critRadius a b * (R + step a b h R) / 2 := by
      have hsq := sq_nonneg (R - step a b h R)
      have h4 : R * step a b h R
          ≤ (R * R + step a b h R * step a b h R) / 2 := by
        grind
      grind
    have hsum : a * (R * R + R * step a b h R
          + step a b h R * step a b h R)
        ≤ a * (critRadius a b * (R + step a b h R)
          + critRadius a b * (R + step a b h R) / 2) := by
      have hle : R * R + R * step a b h R
            + step a b h R * step a b h R
          ≤ critRadius a b * (R + step a b h R)
            + critRadius a b * (R + step a b h R) / 2 := by
        grind
      have h := Rat.mul_le_mul_of_nonneg_left hle
        (show (0 : Rat) ≤ a by grind)
      grind
    have heq : a * (critRadius a b * (R + step a b h R)
          + critRadius a b * (R + step a b h R) / 2)
        = b * (R + step a b h R) := by
      have h5 : a * critRadius a b = 2 * b / 3 := by
        simp [critRadius]; grind
      grind
    have hstrict : a * (R * R + R * step a b h R
          + step a b h R * step a b h R)
        < b * (R + step a b h R) := by
      by_cases hcase : R = 0
      · rw [hcase] at hlt
        grind
      · have hRpos : 0 < R := by grind
        have h1s : R * R < critRadius a b * R := by
          have h := Rat.mul_lt_mul_of_pos_right hc hRpos
          grind
        have hsum_strict : R * R + R * step a b h R
              + step a b h R * step a b h R
            < critRadius a b * (R + step a b h R)
              + critRadius a b * (R + step a b h R) / 2 := by
          grind
        have hmul := Rat.mul_lt_mul_of_pos_left
          hsum_strict ha
        grind
    grind
  have hprod : 0 < (R - step a b h R)
      * (b * (R + step a b h R)
        - a * (R * R + R * step a b h R
          + step a b h R * step a b h R)) :=
    Rat.mul_pos (by grind) hterm
  grind

theorem energy_le_barrier_iter {a b h R : Rat}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hc : critRadius a b < R) (n : Nat) :
    freeEnergy a b (iter a b h n R) < barrier a b := by
  have hgt := iter_gt_critRadius ha hh hc n
  have hcpos := critRadius_pos ha hb
  exact freeEnergy_lt_barrier_of_ne ha hb (by grind)
    (by grind)

/-! ## Main declarations 4-5 -/

/-- Main 4: deviation from the critical radius
multiplies by exactly `1 + 3ah` per step, with exact
closed forms for radius, gap between two bubbles, and
growth driver. The critical radius is unstable. -/
theorem deviation_evolution_closed_form
    {a b h R x y : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (n : Nat) :
    step a b h R - critRadius a b
      = (1 + 3 * a * h) * (R - critRadius a b)
    ∧ iter a b h n R
      = critRadius a b
        + (1 + 3 * a * h) ^ n * (R - critRadius a b)
    ∧ iter a b h n y - iter a b h n x
      = (1 + 3 * a * h) ^ n * (y - x)
    ∧ growth a b (iter a b h n R)
      = (1 + 3 * a * h) ^ n * growth a b R
    ∧ 1 < 1 + 3 * a * h
    ∧ 0 < critRadius a b
    ∧ (critRadius a b < R
        → critRadius a b < iter a b h n R)
    ∧ (R < critRadius a b
        → iter a b h n R < critRadius a b)
    ∧ iter a b h n (critRadius a b) = critRadius a b
    ∧ (R ≠ critRadius a b
        → iter a b h n R ≠ critRadius a b) := by
  exact ⟨step_sub_critRadius (by grind),
    iter_eq (by grind) R n,
    iter_sub_iter x y n,
    growth_iter (by grind) R n,
    factor_gt_one ha hh,
    critRadius_pos ha hb,
    fun hc => iter_gt_critRadius ha hh hc n,
    fun hc => iter_lt_critRadius ha hh hc n,
    iter_critRadius (by grind) n,
    fun hne => iter_ne_critRadius_of_ne ha hh hne n⟩

/-- Main 5: free energy falls along the evolution on
both sides of the barrier. Supercritical steps always
lower it; subcritical steps lower it while the radius
stays nonnegative. Radius itself strictly rises
supercritical and strictly falls subcritical. -/
theorem energy_falls_along_evolution
    {a b h R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (n : Nat) :
    (critRadius a b < R
      → freeEnergy a b (step a b h R)
        < freeEnergy a b R)
    ∧ (0 ≤ R → R < critRadius a b
        → 0 ≤ step a b h R
        → freeEnergy a b (step a b h R)
          < freeEnergy a b R)
    ∧ (critRadius a b < R
        → iter a b h n R < iter a b h (n + 1) R)
    ∧ (R < critRadius a b
        → iter a b h (n + 1) R < iter a b h n R)
    ∧ (critRadius a b < R
        → freeEnergy a b (iter a b h n R)
          < barrier a b) := by
  exact ⟨fun hc =>
      energy_fall_supercritical_step ha hb hh hc,
    fun hR hc hs =>
      energy_fall_subcritical_step ha hb hh hR hc hs,
    fun hc =>
      iter_strictMono_succ_supercritical ha hh hc n,
    fun hc =>
      iter_strictAnti_succ_subcritical ha hh hc n,
    fun hc => energy_le_barrier_iter ha hb hh hc n⟩

/-! ## Energy and deviation along iterates -/

theorem energy_fall_iter_supercritical
    {a b h R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hc : critRadius a b < R) (n : Nat) :
    freeEnergy a b (iter a b h (n + 1) R)
      < freeEnergy a b (iter a b h n R) := by
  rw [iter_succ]
  exact energy_fall_supercritical_step ha hb hh
    (iter_gt_critRadius ha hh hc n)

theorem deviation_grows_supercritical
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : critRadius a b < R) (n : Nat) :
    iter a b h n R - critRadius a b
      < iter a b h (n + 1) R - critRadius a b := by
  have hlt := iter_strictMono_succ_supercritical
    ha hh hc n
  generalize iter a b h n R = X at hlt ⊢
  generalize iter a b h (n + 1) R = Y at hlt ⊢
  grind

theorem deviation_magnitude_grows_subcritical
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : R < critRadius a b) (n : Nat) :
    critRadius a b - iter a b h n R
      < critRadius a b - iter a b h (n + 1) R := by
  have hlt := iter_strictAnti_succ_subcritical
    ha hh hc n
  generalize iter a b h n R = X at hlt ⊢
  generalize iter a b h (n + 1) R = Y at hlt ⊢
  grind

theorem step_order_preserved
    {a b h x y : Rat} (ha : 0 < a) (hh : 0 < h)
    (hxy : x < y) : step a b h x < step a b h y := by
  have hgap := step_sub_step a b h x y
  have hprod : 0 < (1 + 3 * a * h) * (y - x) :=
    Rat.mul_pos (factor_pos ha hh) (by grind)
  generalize step a b h x = X at hgap ⊢
  generalize step a b h y = Y at hgap ⊢
  grind

theorem iter_energy_below_start_supercritical
    {a b h R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hc : critRadius a b < R) (m : Nat) :
    freeEnergy a b (iter a b h (m + 1) R)
      < freeEnergy a b R := by
  induction m with
  | zero =>
    have h := energy_fall_iter_supercritical
      ha hb hh hc 0
    rwa [iter_zero] at h
  | succ k ih =>
    have hfall := energy_fall_iter_supercritical
      ha hb hh hc (k + 1)
    generalize iter a b h (k + 1) R = X at ih hfall ⊢
    generalize iter a b h (k + 1 + 1) R = Y at hfall ⊢
    grind
