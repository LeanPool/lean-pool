/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Completion
public import LeanPool.SlotTrees.Rescale
public import LeanPool.SlotTrees.Main
public import LeanPool.SlotTrees.Place

/-!
# Exact volume (§6)

The integer and LP feasible sets are the usual ones. The added condition
is on total weight. Repeated sizes are allowed, with distinct labels.
-/

@[expose] public section

namespace SlotTree
open Bins ThreeLists Finset Real Filter Topology
noncomputable section

open scoped Classical in
/-- An instance with 3m near-third labels whose total volume and both LP optima equal m. -/
def ExactVolume (m p : ℕ) (ε : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ),
    Fintype.card I = 3 * m ∧ 0 < C ∧ TwoThree C w ∧
    (∀ i, |(w i : ℝ) / C - 1 / 3| < ε) ∧ (∑ i, w i) = m * C ∧
    IsLeast {d | Packs C w d} p ∧
    ∀ M : Model, IsLeast (Costs M C w) (m : ℝ)

variable {m p k G t j q : ℕ} {P : ThreeLists k}

open scoped Classical in
theorem volume_weights (h : Strong P G) (ht : 0 < t) (plan : P.TightPlan t) :
    ∑ i, weights P G 0 i = k * (144 * G) := by
  have ends : (∑ i, (38 * G - P.finish i)) + ∑ i, P.finish i = k * (38 * G) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Fin k, 38 * G := sum_congr rfl fun i _ =>
        Nat.sub_add_cancel (by have := (h.2 i).2.2; omega)
      _ = _ := by simp
  have bal := plan.balanced ht
  simp [weights, Items, Fintype.sum_sum_type, sum_add_distrib]
  nlinarith

open scoped Classical in
theorem volume_transfer (ht : 0 < t) (plan : P.TightPlan t) (deficit : P.deficit q)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ p, ExactVolume k p ε ∧ 8 * k + q ≤ 8 * p := by
  obtain ⟨G, hG⟩ := scale P
  have range := size_range (r := 0) hG
  have card : Fintype.card (Items k 0) = 3 * k := by simp [Items]; omega
  have yes : ∃ p, Packs (144 * G) (weights P G 0) p :=
    ⟨3 * k, Place.total (pairs range univ _ (by rw [card_univ, card]; omega))⟩
  let p := Nat.find yes
  have opt : IsLeast {d | Packs (144 * G) (weights P G 0) d} p :=
    ⟨Nat.find_spec yes, fun _ h => Nat.find_min' yes h⟩
  obtain ⟨D, rng, close⟩ := shift_close (by have := hG.1; omega) range pos
  refine ⟨p, ⟨Items k 0, inferInstance, 144 * G + 3 * D, fun i => weights P G 0 i + D,
    card, by have := hG.1; omega, rng, close, ?_, ?_, ?_⟩, integral_lower hG deficit opt.1⟩
  · rw [sum_add_distrib, volume_weights hG ht plan, sum_const, card_univ, card, smul_eq_mul]
    ring
  · simpa only [shift_packs range] using opt
  · intro M
    rw [shift_costs range]
    have h := (fractional_core hG ht plan.plan).optimal range M
    rw [card] at h
    convert h using 1
    push_cast
    ring

open scoped Classical in
/-- Finite transfer for every legal t-fold plan. The two successive
losses are at most a factor two and a factor eight. -/
theorem exact_volume_finite (ht : 0 < t) (plan : P.Plan t) (loss : P.deficit q)
    (room : k * (1 + t ^ 2) ≤ m) {ε : ℝ} (pos : 0 < ε) :
    ∃ p, ExactVolume m p ε ∧ 16 * m + q ≤ 16 * p := by
  obtain ⟨Q, tight, h⟩ := complete_lists ht plan loss room
  obtain ⟨p, inst, hp⟩ := volume_transfer ht tight h pos
  exact ⟨p, inst, by omega⟩

open scoped Classical in
theorem volume_tree (ht : 0 < t) (hq : 0 < q) (height : j + q = j * t)
    (size : slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ≤ k * t)
    (room : k * (1 + t ^ 2) ≤ m) {ε : ℝ} (pos : 0 < ε) :
    ∃ p, ExactVolume m p ε ∧ 16 * m + q ≤ 16 * p := by
  obtain ⟨P, plan, loss⟩ := prescribed ht hq height size
  exact exact_volume_finite ht plan loss room pos

open scoped Classical in
/-- §6 numerical example, with extra padding allowed. -/
theorem volume_gap_two (room : slots 343 19 306 / 18 * 325 ≤ m)
    {ε : ℝ} (pos : 0 < ε) : ∃ p, ExactVolume m p ε ∧ m + 2 ≤ p := by
  obtain ⟨p, h, hp⟩ := volume_tree (t := 18) (q := 17) (j := 1)
    (k := slots 343 19 306 / 18) (by decide) (by decide) (by decide) (by decide) room pos
  exact ⟨p, h, by omega⟩

open scoped Classical in
/-- The factor 3(1+t²) fits inside the single factor B already set
aside in the slot count. No subsequence or change of height is needed. -/
theorem volume_estimate {n : ℕ} (size : 3 * m = n)
    (hn : 0 < log n) (hd : 0 < log (log n))
    (ht : 2 ≤ t) (small : 10 * (t : ℝ) ^ 2 ≤ √(log (log n)))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ p, ExactVolume m p ε ∧ binCountFor n t + m ≤ 2 * p := by
  let j := ⌊(2 * F n - 3) / t⌋₊
  let q := j * (t - 1)
  have bounds : (j : ℝ) * t + 3 ≤ 2 * F n ∧ 2 * F n < (j + 1 : ℝ) * t + 3 ∧
      17 < j ∧ j + q = j * t ∧ 17 < q := height_parameters n t hn hd ht small
  obtain ⟨high, _, large, eq, hq⟩ := bounds
  let k := slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) + 1
  have B : 3 * (1 + t ^ 2) ≤ 1 + t * (j * t + 1) := by
    nlinarith only [ht, Nat.mul_le_mul_right (t ^ 2) (show 3 ≤ j by omega)]
  have cost : 3 * (1 + t ^ 2) * k ≤ n := affordable_factor hn hd ht small eq B high
  have room : k * (1 + t ^ 2) ≤ m := by
    rw [mul_assoc, mul_comm (1 + t ^ 2)] at cost
    omega
  have fit : slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ≤ k * t :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right k (by omega))
  obtain ⟨p, h, hp⟩ := volume_tree (by omega) (by omega) eq fit room pos
  refine ⟨p, h, ?_⟩
  change (n - 3) / 3 + q / 8 + m ≤ 2 * p
  omega

open scoped Classical in
/-- For every sufficiently large multiple of three the packing gap
is at least (1/8 - δ) F(n), with any prescribed proximity to 1/3. -/
theorem exact_volume {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ p, ExactVolume m p ε ∧ (1 / 8 - δ) * F (3 * m) ≤ (p : ℝ) - m := by
  have hn : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp hn
  have tr : Tendsto (fun m : ℕ => 3 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 3 * m by omega) tendsto_id
  have lim := main_explicit.2.eventually
    (lt_mem_nhds (show (1 : ℝ) / 4 - 2 * δ < 1 / 4 by linarith))
  filter_upwards [tr.eventually lim, tr.eventually (hn.eventually (eventually_gt_atTop 0)),
    tr.eventually (hl.eventually (eventually_gt_atTop 0)),
    tr.eventually (groupSize_limit.eventually (eventually_ge_atTop 2))] with m bound h l ht
  intro ε pos
  obtain ⟨p, hp, cost⟩ := volume_estimate rfl h l ht (groupSize_bound _) pos
  refine ⟨p, hp, ?_⟩
  have fp : 0 < F (3 * m) := sqrt_pos.mpr (div_pos h l)
  have g : (binCount (3 * m) : ℝ) + m ≤ 2 * p := by
    exact_mod_cast (show binCount (3 * m) + m ≤ 2 * p from cost)
  have b := (lt_div_iff₀ fp).mp bound
  push_cast at b
  linarith

end
end SlotTree
