/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Prescribed-heat Stefan balance

The reduced model prescribes delivered heat and the latent coefficient per
unit width. The advance is the unique solution of the scalar balance when
the latent coefficient is nonzero. The full Stefan boundary condition in
[Continuum Methods for Industry, §1.2](https://people.maths.ox.ac.uk/howell/Infomm/notes1.pdf#page=2)
relates the heat-flux jump to the latent heat consumed by the moving interface.

The exact rational comparisons below distinguish positions strictly below
and above the boundary from exact arrival. Greg D. Partin is credited for
the C19 background.
-/

namespace LeanPool.StefanFrontInterface

public section
/-! ## Rational helpers -/

theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem div_nonneg_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (hb : 0 < b) : 0 ≤ a / b := by
  have h := Rat.div_lt_iff hb (a := a) (b := b) (c := (0 : Rat))
  grind

theorem ne_zero_of_pos {x : Rat} (h : 0 < x) : x ≠ 0 := by
  intro e; rw [e] at h; grind

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  have h := Rat.lt_div_iff hc (a := b) (b := a)
  grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have h := Rat.div_lt_iff hc (a := b) (b := c) (c := a)
  grind

theorem div_lt_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff hc]

theorem lt_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a < b / c ↔ a * c < b := by
  rw [Rat.lt_div_iff hc]

theorem mul_ne_zero_rat {x y : Rat} (hx : x ≠ 0)
    (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h2 : y = x⁻¹ * (x * y) := by grind
  rw [h] at h2
  grind

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n :=
  _root_.exists_nat_gt x

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by grind
    rw [h]; grind

theorem nat_cast_succ (n : Nat) :
    (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by grind

theorem nat_cast_lt_of_lt {m n : Nat} (h : m < n) :
    (m : Rat) < n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hm : m = k
    · subst hm
      rw [nat_cast_succ]; grind
    · have hmk : m < k := by omega
      have := ih hmk
      rw [nat_cast_succ]; grind

theorem nat_cast_le_of_le {m n : Nat} (h : m ≤ n) :
    (m : Rat) ≤ n := by
  by_cases hm : m = n
  · subst hm; grind
  · have := nat_cast_lt_of_lt (show m < n by omega)
    grind

/-! ## Specified dynamics: the Stefan heat balance

The advance in one step is not stipulated. It is
the unique solution of the balance L * x = q, and
the front position is defined by iterating that
balance. Closed forms are theorems. -/

/-- Width advance per step forced by the balance. -/
@[expose] def stepWidth (L q : Rat) : Rat := q / L

/-- One front step under the heat balance. -/
@[expose] def frontStep (L q s : Rat) : Rat :=
  s + stepWidth L q

/-- Front width after n steps of the balance. -/
@[expose] def frontAt (L q s0 : Rat) : Nat → Rat
  | 0 => s0
  | n + 1 => frontStep L q (frontAt L q s0 n)

/-- Accumulated delivered heat after n steps. -/
@[expose] def heatAt (q : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => heatAt q n + q

/-- Remaining unmelted width. -/
@[expose] def remaining (H s : Rat) : Rat := H - s

/-- Melted fraction of the specimen. -/
@[expose] def meltFrac (H s : Rat) : Rat := s / H

/-- Heat recovered from width gained. -/
@[expose] def recoveredHeat (L s0 s : Rat) : Rat :=
  L * (s - s0)

/-- Width forced by a delivered heat amount. -/
@[expose] def widthOfHeat (L s0 t : Rat) : Rat :=
  s0 + t / L

/-- Heat needed to melt through from s0. -/
@[expose] def critHeat (L H s0 : Rat) : Rat :=
  L * (H - s0)

/-- Latent heat recovered from heat and advance. -/
@[expose] def recoveredLatent (q adv : Rat) : Rat :=
  q / adv

theorem stepWidth_balance {L q : Rat} (hL : L ≠ 0) :
    L * stepWidth L q = q := by
  unfold stepWidth; grind

theorem balance_unique {L q x : Rat} (hL : L ≠ 0)
    (h : L * x = q) : x = stepWidth L q := by
  unfold stepWidth; grind

theorem balance_iff {L q x : Rat} (hL : L ≠ 0) :
    L * x = q ↔ x = stepWidth L q :=
  ⟨balance_unique hL, fun h => by
    rw [h]; exact stepWidth_balance hL⟩

theorem frontStep_balance {L q s : Rat} (hL : L ≠ 0) :
    L * (frontStep L q s - s) = q := by
  unfold frontStep
  have := stepWidth_balance (L := L) (q := q) hL
  grind

theorem frontAt_zero {L q s0 : Rat} :
    frontAt L q s0 0 = s0 := rfl

theorem frontAt_succ {L q s0 : Rat} (n : Nat) :
    frontAt L q s0 (n + 1)
      = frontAt L q s0 n + stepWidth L q := rfl

theorem heatAt_zero {q : Rat} : heatAt q 0 = 0 := rfl

theorem heatAt_succ {q : Rat} (n : Nat) :
    heatAt q (n + 1) = heatAt q n + q := rfl

theorem stepWidth_pos {L q : Rat} (hL : 0 < L)
    (hq : 0 < q) : 0 < stepWidth L q :=
  div_pos_of_pos hq hL

theorem stepWidth_nonneg {L q : Rat} (hL : 0 < L)
    (hq : 0 ≤ q) : 0 ≤ stepWidth L q :=
  div_nonneg_of_nonneg hq hL

theorem stepWidth_neg {L q : Rat} (hL : 0 < L)
    (hq : q < 0) : stepWidth L q < 0 := by
  unfold stepWidth
  rw [div_lt_iff_of_pos hL]; grind

theorem stepWidth_eq_zero {L q : Rat} (hL : L ≠ 0) :
    stepWidth L q = 0 ↔ q = 0 := by
  unfold stepWidth; grind

theorem stepWidth_sign {L q : Rat} (hL : 0 < L) :
    (0 < stepWidth L q ↔ 0 < q)
      ∧ (stepWidth L q = 0 ↔ q = 0)
      ∧ (stepWidth L q < 0 ↔ q < 0) := by
  have hb := stepWidth_balance (L := L) (q := q)
    (ne_zero_of_pos hL)
  refine ⟨⟨fun h => ?_, stepWidth_pos hL⟩,
    stepWidth_eq_zero (ne_zero_of_pos hL),
    ⟨fun h => ?_, stepWidth_neg hL⟩⟩
  · have := Rat.mul_pos hL h; grind
  · have h2 : L * stepWidth L q < 0 := by
      have := Rat.mul_pos hL (show (0 : Rat) < -stepWidth L q by grind)
      grind
    grind

theorem remaining_pos {H s : Rat} :
    0 < remaining H s ↔ s < H := by
  unfold remaining; grind

theorem remaining_eq_zero {H s : Rat} :
    remaining H s = 0 ↔ s = H := by
  unfold remaining; grind

theorem remaining_neg {H s : Rat} :
    remaining H s < 0 ↔ H < s := by
  unfold remaining; grind

theorem meltFrac_lt_one {H s : Rat} (hH : 0 < H) :
    meltFrac H s < 1 ↔ s < H := by
  unfold meltFrac
  rw [div_lt_iff_of_pos hH]; grind

theorem meltFrac_eq_one {H s : Rat} (hH : H ≠ 0) :
    meltFrac H s = 1 ↔ s = H := by
  unfold meltFrac; grind

theorem meltFrac_gt_one {H s : Rat} (hH : 0 < H) :
    1 < meltFrac H s ↔ H < s := by
  unfold meltFrac
  rw [lt_div_iff_of_pos hH]; grind

theorem frac_remaining_pinned {H s : Rat} (hH : H ≠ 0) :
    meltFrac H s + remaining H s / H = 1 := by
  unfold meltFrac remaining; grind

theorem recoveredHeat_frontStep {L q s0 s : Rat}
    (hL : L ≠ 0) :
    recoveredHeat L s0 (frontStep L q s)
      = recoveredHeat L s0 s + q := by
  unfold recoveredHeat frontStep
  have := stepWidth_balance (L := L) (q := q) hL
  grind

theorem critHeat_pos {L H s0 : Rat} (hL : 0 < L)
    (h : s0 < H) : 0 < critHeat L H s0 := by
  unfold critHeat
  exact Rat.mul_pos hL (by grind)

theorem critHeat_eq_zero {L H s0 : Rat} (hL : L ≠ 0) :
    critHeat L H s0 = 0 ↔ s0 = H := by
  unfold critHeat; grind

theorem recoveredHeat_crit {L H s0 : Rat} :
    recoveredHeat L s0 H = critHeat L H s0 := rfl

theorem width_from_heat {L s0 t : Rat} (hL : L ≠ 0) :
    recoveredHeat L s0 (widthOfHeat L s0 t) = t := by
  unfold recoveredHeat widthOfHeat; grind

theorem heat_from_width {L s0 s : Rat} (hL : L ≠ 0) :
    widthOfHeat L s0 (recoveredHeat L s0 s) = s := by
  unfold recoveredHeat widthOfHeat; grind

theorem recoveredLatent_step {L q : Rat} (hL : L ≠ 0)
    (hq : q ≠ 0) :
    recoveredLatent q (stepWidth L q) = L := by
  unfold recoveredLatent stepWidth; grind

theorem stepWidth_mono_q {L q1 q2 : Rat} (hL : 0 < L)
    (h : q1 < q2) : stepWidth L q1 < stepWidth L q2 := by
  unfold stepWidth
  rw [div_lt_iff_of_pos hL]
  have h2 : q1 < (q2 / L) * L := by grind
  exact h2

theorem stepWidth_anti_L {L1 L2 q : Rat} (h1 : 0 < L1)
    (h2 : L1 < L2) (hq : 0 < q) :
    stepWidth L2 q < stepWidth L1 q := by
  unfold stepWidth
  rw [div_lt_iff_of_pos (by grind : (0 : Rat) < L2)]
  have h3 : q * L1 < q * L2 := by
    have := Rat.mul_pos hq (show (0 : Rat) < L2 - L1 by grind)
    grind
  have h4 : (q / L1) * L2 = q * L2 / L1 := by grind
  rw [h4, lt_div_iff_of_pos h1]
  grind

-- @main
theorem front_profile_exact {L q H s0 : Rat}
    (hL : 0 < L) (hq : 0 < q) (hH : 0 < H)
    (hs0 : 0 ≤ s0) (hlt : s0 < H) :
    0 < stepWidth L q
      ∧ 0 < critHeat L H s0
      ∧ 0 < remaining H s0
      ∧ meltFrac H s0 < 1
      ∧ 0 ≤ meltFrac H s0
      ∧ L * stepWidth L q = q
      ∧ meltFrac H s0 + remaining H s0 / H = 1
      ∧ recoveredHeat L s0 H = critHeat L H s0
      ∧ frontAt L q s0 1 = s0 + stepWidth L q
      ∧ heatAt q 1 = q := by
  refine ⟨stepWidth_pos hL hq, critHeat_pos hL hlt,
    remaining_pos.mpr hlt, (meltFrac_lt_one hH).mpr hlt,
    div_nonneg_of_nonneg hs0 hH,
    stepWidth_balance (ne_zero_of_pos hL),
    frac_remaining_pinned (ne_zero_of_pos hH), rfl,
    rfl, by simp [heatAt]⟩

-- @main
theorem derived_front_law {L q H s0 s x : Rat}
    (hL : L ≠ 0) (hH : H ≠ 0) :
    (L * x = q ↔ x = stepWidth L q)
      ∧ L * (frontStep L q s - s) = q
      ∧ recoveredHeat L s0 (frontStep L q s)
        = recoveredHeat L s0 s + q
      ∧ meltFrac H s + remaining H s / H = 1
      ∧ recoveredHeat L s0 (s0 + q / L) = q
      ∧ s0 + recoveredHeat L s0 s / L = s := by
  exact ⟨balance_iff hL, frontStep_balance hL,
    recoveredHeat_frontStep hL,
    frac_remaining_pinned hH, width_from_heat hL,
    heat_from_width hL⟩

-- @main
theorem threshold_regime_exact {H s : Rat} (hH : 0 < H) :
    (s < H ↔ meltFrac H s < 1)
      ∧ (s < H ↔ 0 < remaining H s)
      ∧ (s = H ↔ meltFrac H s = 1)
      ∧ (s = H ↔ remaining H s = 0)
      ∧ (H < s ↔ 1 < meltFrac H s)
      ∧ (H < s ↔ remaining H s < 0) := by
  exact ⟨(meltFrac_lt_one hH).symm, remaining_pos.symm,
    (meltFrac_eq_one (ne_zero_of_pos hH)).symm,
    remaining_eq_zero.symm, (meltFrac_gt_one hH).symm,
    remaining_neg.symm⟩

-- @main
theorem width_flips_meltthrough {L H s0 s1 s2 : Rat}
    (hL : 0 < L) (hH : 0 < H) (h1 : s1 < H)
    (h2 : H < s2) :
    0 < remaining H s1 ∧ remaining H s2 < 0
      ∧ meltFrac H s1 < 1 ∧ 1 < meltFrac H s2
      ∧ recoveredHeat L s0 s1 < critHeat L H s0
      ∧ critHeat L H s0 < recoveredHeat L s0 s2
      ∧ meltFrac H H = 1 ∧ remaining H H = 0 := by
  refine ⟨remaining_pos.mpr h1, remaining_neg.mpr h2,
    (meltFrac_lt_one hH).mpr h1,
    (meltFrac_gt_one hH).mpr h2, ?_, ?_,
    (meltFrac_eq_one (ne_zero_of_pos hH)).mpr rfl,
    remaining_eq_zero.mpr rfl⟩
  · unfold recoveredHeat critHeat
    have := Rat.mul_pos hL (show (0 : Rat) < H - s1 by grind)
    grind
  · unfold recoveredHeat critHeat
    have := Rat.mul_pos hL (show (0 : Rat) < s2 - H by grind)
    grind

-- @main
theorem cross_readout_consistency {L1 L2 q H s0 : Rat}
    (h1 : 0 < L1) (h2 : 0 < L2) (hq : 0 < q)
    (hH : 0 < H) :
    L1 * stepWidth L1 q = L2 * stepWidth L2 q
      ∧ recoveredLatent q (stepWidth L1 q) = L1
      ∧ recoveredLatent q (stepWidth L2 q) = L2
      ∧ (L1 < L2 → stepWidth L2 q < stepWidth L1 q)
      ∧ critHeat L1 H s0 / L1 = critHeat L2 H s0 / L2
      ∧ meltFrac H s0 + remaining H s0 / H = 1 := by
  refine ⟨?_, recoveredLatent_step (ne_zero_of_pos h1)
      (ne_zero_of_pos hq),
    recoveredLatent_step (ne_zero_of_pos h2)
      (ne_zero_of_pos hq),
    fun h => stepWidth_anti_L h1 h hq, ?_,
    frac_remaining_pinned (ne_zero_of_pos hH)⟩
  · rw [stepWidth_balance (ne_zero_of_pos h1),
      stepWidth_balance (ne_zero_of_pos h2)]
  · unfold critHeat; grind

-- @main
theorem width_identification {L q H s0 s t : Rat}
    (hL : L ≠ 0) (hH : H ≠ 0) (hq : q ≠ 0) :
    (recoveredHeat L s0 s = t ↔ s = s0 + t / L)
      ∧ (meltFrac H s = t ↔ s = t * H)
      ∧ recoveredLatent q (stepWidth L q) = L
      ∧ (stepWidth L q = t → t ≠ 0
        → recoveredLatent q t = L)
      ∧ s0 + recoveredHeat L s0 s / L = s := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩,
    recoveredLatent_step hL hq, fun h _ => ?_,
    heat_from_width hL⟩
  · unfold recoveredHeat at h; grind
  · rw [h]; exact width_from_heat hL
  · unfold meltFrac at h; grind
  · unfold meltFrac; rw [h]; grind
  · rw [← h]; exact recoveredLatent_step hL hq

end

end LeanPool.StefanFrontInterface
