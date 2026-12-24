/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.ModePacking

/-! # Paired -/

@[expose] public section

noncomputable section
namespace Twist.Lower
open Real
variable {n : ℕ} [NeZero n]

/-- One coordinate for each pair, and one for the possible antipodal jump. -/
def reps (T : Finset (ZMod n)) :=
  (circulant T).neighborFinset 0 |>.filter fun a => a.val ≤ (-a).val

/-- The factor of a self-inverse jump is halved in the one-sided sum. -/
def modeWeight (k a : ZMod n) : ℝ :=
  if - a = a then (1 - cos (twist k a)) / 2 else 1 - cos (twist k a)

private theorem flip_mem {T : Finset (ZMod n)} {a : ZMod n} :
    -a ∈ (circulant T).neighborFinset 0 ↔ a ∈ (circulant T).neighborFinset 0 := by
  simp only [mem_jumps, neg_ne_zero, neg_neg, or_comm]

private theorem split_reps (T : Finset (ZMod n)) (f : ZMod n → ℝ)
    (hf : ∀ a, f (-a) = f a) :
    (∑ a ∈ (circulant T).neighborFinset 0, f a) =
    ∑ a ∈ reps T, (if - a = a then f a else 2 * f a) := by
  let S := (circulant T).neighborFinset 0
  let Q := fun a : ZMod n => a.val ≤ (-a).val
  have split : (∑ a ∈ S.filter (fun a => ¬ Q a), f a) =
      ∑ a ∈ (reps T).filter (fun a => ¬ -a = a), f a := by
    refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ (fun a _ => (hf a).symm)
    · intro a ha
      obtain ⟨ha, hq⟩ := Finset.mem_filter.mp ha
      have hlt := lt_of_not_ge hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨flip_mem.mpr ha, ?_⟩, ?_⟩
      · simpa only [neg_neg] using hlt.le
      · rw [neg_neg]; exact fun h => hlt.ne (congrArg ZMod.val h.symm)
    · intro a _ b _ h
      exact neg_injective h
    · intro a ha
      obtain ⟨ha, hne⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha, hqa⟩ := Finset.mem_filter.mp ha
      refine ⟨-a, Finset.mem_filter.mpr ⟨flip_mem.mpr ha, ?_⟩, neg_neg a⟩
      unfold Q
      rw [neg_neg]
      exact fun h => hne (ZMod.val_injective n (le_antisymm h hqa))
  rw [← Finset.sum_filter_add_sum_filter_not S Q f, split, Finset.sum_filter (s := reps T)]
  change ((∑ a ∈ reps T, f a) + _) = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : -a = a <;> simp [h, two_mul]

theorem reps_degree (T : Finset (ZMod n)) :
    (circulant T).degree 0 ≤ 2 * (reps T).card ∧ 2 * (reps T).card ≤ (circulant T).degree 0
      + 1 := by
  let I := (reps T).filter fun a => -a = a
  have hs : I.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have v (x : ZMod n) (hx : x ∈ I) : 2 * x.val = n := by
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hx
      have hne := (mem_jumps.mp (Finset.mem_filter.mp hm).1).1
      have h := ZMod.neg_val x
      rw [ite_eq_right hne, he] at h
      have := x.val_lt
      omega
    apply ZMod.val_injective n
    have := v a ha
    have := v b hb
    omega
  have hd : ((circulant T).degree 0: ℝ) = 2 * (reps T).card - (I.card : ℝ) := by
    calc
      _ = ∑ _a ∈ (circulant T).neighborFinset 0, (1 : ℝ) := by simp
      _ = ∑ a ∈ reps T, (2 - (if - a = a then 1 else 0) : ℝ) := by
        rw [split_reps T _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun a _ => ?_
        split <;> norm_num
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
        simp [I, mul_comm]
  have hdi : (circulant T).degree 0 + I.card = 2 * (reps T).card := by
    exact_mod_cast (show ((circulant T).degree 0: ℝ) + I.card = 2 * (reps T).card by linarith)
  omega

theorem half_mode (T : Finset (ZMod n)) (p k : ZMod n) :
    modeSum T p k = 2* ∑ a ∈ reps T, modeWeight k a * cos (angle (p * a)) := by
  rw [modeSum, split_reps T _ (by intro a; rw [cos_neg_jump, cos_neg_jump]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold modeWeight twist
  split <;> ring

theorem reps_separated {T : Finset (ZMod n)} (hc : (circulant T).Connected)
    (hns : ∀ p, p ≠ 0 → ¬ Stable T p) : Separated (reps T) := by
  intro k hk
  by_contra! hf
  apply hns k hk
  apply stable_of_positive hc
  intro u v huv
  rw [cos_diff]
  have h (a : ZMod n) (ha : a ∈ reps T) : 0 < cos (twist k a) := by
    rw [twist, ← cos_rho]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [pi_pos, mul_nonneg pi_pos.le (rho_nn (k * a))]
    · nlinarith [hf a ha, pi_pos]
  have e : u - v ∈ (circulant T).neighborFinset 0 := by
    rw [mem_jumps, neg_sub]
    exact ⟨sub_ne_zero.mpr huv.1, huv.2.symm⟩
  rcases le_total (u - v).val (-(u - v)).val with le | le
  · exact h _ (Finset.mem_filter.mpr ⟨e, le⟩)
  rw [← cos_neg_jump]
  exact h _ (Finset.mem_filter.mpr ⟨flip_mem.mpr e, by simpa using le⟩)

omit [NeZero n] in
theorem modeWeight_bounds (k a : ZMod n) : 0 ≤ modeWeight k a ∧ modeWeight k a ≤ 2 := by
  have h1 := Real.neg_one_le_cos (twist k a)
  have h2 := Real.cos_le_one (twist k a)
  unfold modeWeight
  split <;> constructor <;> linarith

theorem modeWeight_big {k a : ZMod n} (h : 1 / 8 ≤ rho (k * a)) :
    1 / 4 ≤ modeWeight k a := by
  have hu : 2 * π * rho (k * a) ≤ π := by nlinarith [rho_half (k * a), pi_pos]
  have hp : π / 4 ≤ 2 * π * rho (k * a) := by nlinarith [pi_pos]
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / 4 by positivity) hu hp
  rw [cos_rho, Real.cos_pi_div_four] at he
  have hsq : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold modeWeight twist
  split
  next ha =>
    have hx : k * a ≠ 0 := by intro e; norm_num [e, rho] at h
    have hy := ZMod.neg_val (k * a)
    rw [ite_eq_right hx, ← mul_neg, ha] at hy
    have hh : rho (k * a) = 1 / 2 := by
      have := (k * a).val_lt
      have hj : (2 : ℝ) * (min (k * a).val (n - (k * a).val) : ℕ) = n := by
        exact_mod_cast (show 2 * min (k * a).val (n - (k * a).val) = n by omega)
      rw [rho, div_eq_iff (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)]
      linarith
    rw [← cos_rho, hh, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
    norm_num
  · linarith

theorem modeWeight_extra {k a : ZMod n} {j : ℕ} (h : 1 / 4 ≤ (5 : ℝ) ^ j * rho (k * a)) :
    1 / (8 * (25 : ℝ) ^ j) ≤ modeWeight k a := by
  have hw : 4 * (rho (k * a)) ^ 2 ≤ modeWeight k a := by
    unfold modeWeight twist
    split <;> nlinarith [chord_lower (k * a)]
  apply le_trans _ hw
  rw [div_le_iff₀ (by positivity)]
  have he : (25 : ℝ) ^ j = ((5 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [he]
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) h 2
  nlinarith only [hh]

end Twist.Lower
