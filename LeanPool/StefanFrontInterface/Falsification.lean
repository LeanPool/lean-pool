/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StefanFrontInterface.Basic
public import LeanPool.StefanFrontInterface.Evolution
public import LeanPool.StefanFrontInterface.Interval
public import LeanPool.StefanFrontInterface.Regimes

/-! # Stefan front: degeneracy and kill criteria

No single readout across systems returns the
latent heat or delivered heat, by explicit witness
pairs. Kill criteria are exact: advance under
nonpositive heat, melt-through below critical
heat, fraction above one below H, and recovered
mismatch each kill the candidate with no refit.
Candidate only, declared inputs only, no added
numbers.
-/

namespace LeanPool.StefanFrontInterface

public section

theorem advance_witness :
    stepWidth 1 1 = stepWidth 2 2
      ∧ (1 : Rat) ≠ 2 := by
  unfold stepWidth; grind

theorem frac_witness :
    meltFrac 1 (1 / 2) = meltFrac 2 1
      ∧ (1 : Rat) ≠ 2 := by
  unfold meltFrac; grind

theorem heat_witness :
    recoveredHeat 1 0 2 = recoveredHeat 2 0 1
      ∧ (2 : Rat) ≠ 1 := by
  unfold recoveredHeat; grind

theorem crit_witness :
    critHeat 1 2 0 = critHeat 2 1 0
      ∧ (2 : Rat) ≠ 1 := by
  unfold critHeat; grind

theorem no_advance_nonpos {L q : Rat} (hL : 0 < L)
    (hq : q ≤ 0) : stepWidth L q ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg hq hL.le

theorem no_meltthrough_below_crit {L H s0 t : Rat}
    (hL : 0 < L) (h : t < critHeat L H s0) :
    widthOfHeat L s0 t < H := by
  have hmono := widthOfHeat_strictMono (s0 := s0) hL h
  rwa [widthOfHeat_crit (ne_zero_of_pos hL)] at hmono

theorem frac_le_one_below {H s : Rat} (hH : 0 < H)
    (h : s ≤ H) : meltFrac H s ≤ 1 := by
  unfold meltFrac
  rw [div_le_iff_of_pos hH]; grind

theorem recovered_mismatch_kills {L s0 s t : Rat}
    (hL : L ≠ 0) (h : recoveredHeat L s0 s ≠ t) :
    widthOfHeat L s0 t ≠ s := by
  intro he
  apply h
  have e := width_from_heat (L := L)
    (s0 := s0) (t := t) hL
  rw [he] at e
  exact e

theorem pinned_violation_kills {L q s0 : Rat}
    (hL : L ≠ 0) (n : Nat)
    (h : recoveredHeat L s0 (frontAt L q s0 n)
      ≠ heatAt q n) : False :=
  h (pinned_heat_width hL n)

-- @main
theorem degeneracy_obstruction :
    (stepWidth 1 1 = stepWidth 2 2 ∧ (1 : Rat) ≠ 2)
      ∧ (meltFrac 1 (1 / 2) = meltFrac 2 1
        ∧ (1 : Rat) ≠ 2)
      ∧ (recoveredHeat 1 0 2 = recoveredHeat 2 0 1
        ∧ (2 : Rat) ≠ 1)
      ∧ (critHeat 1 2 0 = critHeat 2 1 0
        ∧ (2 : Rat) ≠ 1)
      ∧ (∀ L q : Rat,
        stepWidth (2 * L) (2 * q) = stepWidth L q) := by
  exact ⟨advance_witness, frac_witness, heat_witness,
    crit_witness,
    fun L q => scale_step_joint (by grind)⟩

-- @main
theorem falsification_kill_criteria {L q H s0 s t : Rat}
    (hL : 0 < L) (hH : 0 < H) :
    (q ≤ 0 → stepWidth L q ≤ 0)
      ∧ (t < critHeat L H s0 → widthOfHeat L s0 t < H)
      ∧ (s ≤ H → meltFrac H s ≤ 1)
      ∧ (s < H → meltFrac H s < 1
        ∧ 0 < remaining H s)
      ∧ (recoveredHeat L s0 s ≠ t
        → widthOfHeat L s0 t ≠ s)
      ∧ (∀ n : Nat,
        recoveredHeat L s0 (frontAt L q s0 n)
          = heatAt q n)
      ∧ (q = 0 → ∀ n : Nat, frontAt L q s0 n = s0)
      ∧ (H < s → 1 < meltFrac H s
        ∧ remaining H s < 0) := by
  exact ⟨fun h => no_advance_nonpos hL h,
    fun h => no_meltthrough_below_crit hL h,
    fun h => frac_le_one_below hH h,
    fun h => ⟨(meltFrac_lt_one hH).mpr h,
      remaining_pos.mpr h⟩,
    fun h => recovered_mismatch_kills
      (ne_zero_of_pos hL) h,
    fun n => pinned_heat_width (ne_zero_of_pos hL) n,
    fun h n => by rw [h]; exact frontAt_pinned_step n,
    fun h => ⟨(meltFrac_gt_one hH).mpr h,
      remaining_neg.mpr h⟩⟩

/- The capstone keeps the algebraic critical-heat readout distinct from
   sampled arrival. A sampled front reaches `H` exactly at a step only under
   the cumulative-heat equality in `finite_arrival_obstruction`. -/
-- @main
theorem capstone_stefan_front {L q H s0 : Rat}
    (hL : 0 < L) (hq : 0 < q) (hH : 0 < H)
    (hlt : s0 < H) :
    (∀ x : Rat, L * x = q ↔ x = stepWidth L q)
      ∧ (∀ n : Nat,
        recoveredHeat L s0 (frontAt L q s0 n)
          = heatAt q n)
      ∧ meltFrac H s0 < 1
      ∧ 0 < remaining H s0
      ∧ (∃ n : Nat, H < frontAt L q s0 n
        ∧ remaining H (frontAt L q s0 n) < 0)
      ∧ widthOfHeat L s0 (critHeat L H s0) = H
      ∧ stepWidth (2 * L) (2 * q) = stepWidth L q
      ∧ stepWidth 1 1 = stepWidth 2 2 := by
  obtain ⟨n, hn, -⟩ := front_cross hL hq
    (s0 := s0) (bound := H)
  exact ⟨fun x => balance_iff (ne_zero_of_pos hL),
    fun n => pinned_heat_width (ne_zero_of_pos hL) n,
    (meltFrac_lt_one hH).mpr hlt,
    remaining_pos.mpr hlt,
    ⟨n, hn, remaining_neg.mpr hn⟩,
    widthOfHeat_crit (ne_zero_of_pos hL),
    scale_step_joint (by grind),
    advance_witness.1⟩

end

end LeanPool.StefanFrontInterface
