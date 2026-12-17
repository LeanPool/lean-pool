/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Transfer
public import LeanPool.SlotTrees.Counting
public import LeanPool.SlotTrees.Tight

/-!
# Proposition 6: the half-integral family

We keep t = 2 and count the unpadded instances of (9), with two
occurrences of each label, rather than prescribing n by interpolation.
-/

@[expose] public section

namespace SlotTree
open Bins Finset Real Filter Topology
noncomputable section

/-- Count by depth instead of recursively. The root is term i = 0. -/
theorem slots_sum (B b h : ℕ) :
    slots B h b = ∑ i ∈ range h, b ^ (i + 1) * B ^ (i * (i + 1) / 2) := by
  induction h generalizing b with
  | zero => simp [slots]
  | succ h ih =>
    rw [slots, ih, Finset.sum_range_succ', Nat.mul_add, Finset.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      have e : (i + 1) * (i + 1 + 1) / 2 = (i + 1) + i * (i + 1) / 2 := by
        rw [show (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) by ring]
        omega
      rw [e, pow_add, mul_pow, pow_succ b (i + 1)]
      ring
    · simp

/-- The number of labels per list in the unpadded half-integral family. -/
def pairLabels (q : ℕ) := slots (1 + 2 * (q * 2 + 1)) (q * 2 + 1) (2 * q) / 2

/-- The total number of items in the unpadded half-integral family. -/
def pairItems (q : ℕ) := 3 * pairLabels q

/-- The factor 3/2 in (9) is exact. -/
theorem pair_count (q : ℕ) :
    2 * pairItems q =
      3 * ∑ i ∈ range (2 * q + 1), (2 * q) ^ (i + 1) * (4 * q + 3) ^ (i * (i + 1) / 2) := by
  rw [← slots_sum, show 4 * q + 3 = 1 + 2 * (q * 2 + 1) by omega, Nat.mul_comm 2 q]
  unfold pairItems pairLabels
  rw [Nat.mul_comm q 2, slots, Nat.mul_assoc 2 q]
  omega

private theorem double_marginal {k : ℕ} (u : Fin (k * 2) ≃ Fin k × Fin 2) :
    Marginal (fun _ => 1 / 2) (fun a => (u a).1) := by
  intro i
  rw [u.sum_comp (fun j => if j.1 = i then (1 : ℝ) / 2 else 0), Fintype.sum_prod_type]
  norm_num [← ite_mul, Finset.sum_ite_irrel]

/-- Exactly 2k rows with weight 1/2 each. A repeated row is allowed,
but no row repeats a physical item. -/
def HalfWitness (q : ℕ) : Prop :=
  let k := pairLabels q
  ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ) (p : Fin (k * 2) → I → ℕ),
    Fintype.card I = pairItems q ∧ 0 < C ∧ TwoThree C w ∧
    (∀ M : Model, ∀ a, Allowed M C w (p a)) ∧
    (∀ i, ∑ a, (1 / 2 : ℝ) * p a i = 1) ∧ (∑ _ : Fin (k * 2), (1 / 2 : ℝ)) = k ∧
    IsLeast {d | Packs C w d} (k + (q + 7) / 8) ∧
    ∀ M : Model, IsLeast (Costs M C w) (k : ℝ)

theorem half_finite (q : ℕ) (hq : 0 < q) : HalfWitness q := by
  obtain ⟨k, P, eq, ⟨X, Y, Z, fits⟩, loss, attain⟩ :=
    grouping (j := q) (t := 2) (by decide) hq (by omega)
  have hk : pairLabels q = k := by rw [pairLabels, ← eq, Nat.mul_div_cancel _ (by decide)]
  have hx := double_marginal X
  have hy := double_marginal Y
  have hz := double_marginal Z
  obtain ⟨C, w, hC, range, _, good, opt, lp⟩ :=
    weighted_transfer loss attain fits (fun _ => by norm_num) hx hy hz
      (by norm_num : (0 : ℝ) < 1)
  unfold HalfWitness pairItems
  rw [hk]
  refine ⟨Items k 0, inferInstance, C, w, fun a => xyz (X a).1 (Y a).1 (Z a).1,
    by simp [Items]; omega, hC, range, ?_, xyz_cover hx hy hz, hx.mass, opt, lp⟩
  intro M a
  have h := (good _ _ _).mpr (fits a)
  exact ⟨h.1, fun _ => h.2 rfl⟩

namespace PairGrowth

/-- Complementary lower estimate to slot_bound. -/
private theorem lower {q B : ℕ} (hB : q ≤ B) (h d b : ℕ) (hb : q ^ (d + 1) ≤ b) :
    q ^ (exponent h d) ≤ slots B h b + 1 := by
  induction h generalizing b d with
  | zero => simp [slots, exponent]
  | succ h ih =>
    have step : q ^ (d + 1 + 1) ≤ b * B := by
      rw [pow_succ]
      exact Nat.mul_le_mul hb hB
    rw [slots, exponent, pow_add]
    exact (Nat.mul_le_mul hb (ih _ _ step)).trans (Nat.le_succ _)

/-- The exponent used to bound the size of the half-integral family. -/
def power (q : ℕ) := (2 * q + 1) * (q + 1)

/-- The leading term of log n needs only one triangular exponent.
Coarsen the base to the interval [q,7q] and spend one more power above. -/
theorem sandwich {q : ℕ} (hq : 1 ≤ q) :
    q ^ (power q) ≤ pairItems q ∧ pairItems q ≤ (7 * q) ^ (power q + 1) := by
  let B := 1 + 2 * (q * 2 + 1)
  let S := slots B (q * 2 + 1) (2 * q)
  have size : S + 1 ≤ pairItems q ∧ pairItems q ≤ 2 * (S + 1) := by
    change S + 1 ≤ (3 * (S / 2)) ∧ 3 * (S / 2) ≤ 2 * (S + 1)
    unfold S
    rw [slots, Nat.mul_assoc 2 q]
    have aux (r : ℕ) (hr : 1 ≤ r) :
        2 * r + 1 ≤ 3 * (2 * r / 2) ∧ 3 * (2 * r / 2) ≤ 2 * (2 * r + 1) := by omega
    exact aux _ (Nat.mul_pos hq (Nat.succ_pos _))
  have ex : exponent (q * 2 + 1) 0 = power q := by
    have := twice_exponent (q * 2 + 1) 0
    unfold power
    nlinarith
  have Bq : q ≤ B := by unfold B; omega
  have Bpos : 0 < B := by omega
  have lo := lower Bq (q * 2 + 1) 0 (2 * q) (by simp; omega)
  have hi := slot_bound (b := 2 * q) Bpos (q * 2 + 1) 0 (by unfold B; simp; omega)
  rw [ex] at lo hi
  refine ⟨lo.trans size.1, size.2.trans ?_⟩
  rw [pow_succ, mul_comm 2]
  exact Nat.mul_le_mul (hi.trans (Nat.pow_le_pow_left (by unfold B; omega) _)) (by omega)

theorem grows : Tendsto pairItems atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id : Tendsto (fun q : ℕ => q) atTop atTop)
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hp : 1 ≤ power q := Nat.mul_pos (by omega) (by omega)
  exact (show q ≤ q ^ power q by simpa using Nat.pow_le_pow_right hq hp).trans (sandwich hq).1

private theorem log_q : Tendsto (fun q : ℕ => log q) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem exp_ratio :
    Tendsto (fun q : ℕ => (power q : ℝ) / (q : ℝ) ^ 2) atTop (𝓝 2) := by
  have inv : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have lim := ((tendsto_const_nhds (x := (2 : ℝ))).add inv).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add inv)
  norm_num at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  unfold power
  push_cast
  field_simp

/-- Equation (10), normalized by q² log q rather than h² log h. -/
theorem first_log :
    Tendsto (fun q : ℕ => log (pairItems q) / ((q : ℝ) ^ 2 * log q)) atTop (𝓝 2) := by
  have inv : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have small := (tendsto_const_nhds (x := log 7)).div_atTop log_q
  have upper := (exp_ratio.add (inv.pow 2)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add small)
  norm_num at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' exp_ratio upper
  · filter_upwards [eventually_gt_atTop 1] with q hq
    have big : (1 : ℝ) < q := by exact_mod_cast hq
    have l := log_pos big
    have lo : (q : ℝ) ^ power q ≤ pairItems q := by exact_mod_cast (sandwich hq.le).1
    have H := log_le_log (by positivity) lo
    rw [log_pow] at H
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 1, grows.eventually (eventually_gt_atTop 0)]
      with q hq hp
    have big : (1 : ℝ) < q := by exact_mod_cast hq
    have l := log_pos big
    have hi : (pairItems q : ℝ) ≤ (7 * (q : ℝ)) ^ (power q + 1) := by
      exact_mod_cast (sandwich hq.le).2
    have H := log_le_log (by exact_mod_cast hp) hi
    rw [log_pow, log_mul (by norm_num) (by positivity)] at H
    push_cast at H
    field_simp
    linarith

/-- Taking another logarithm introduces log log q and the logarithm
of a factor tending to two. Both are negligible against log q. -/
theorem second_log :
    Tendsto (fun q : ℕ => log (log (pairItems q)) / log q) atTop (𝓝 2) := by
  have residual := (first_log.log (by norm_num)).div_atTop log_q
  have small : Tendsto (fun q : ℕ => log (log q) / log q) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_q
  have lim := ((tendsto_const_nhds (x := (2 : ℝ))).add small).add residual
  rw [add_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 1, grows.eventually (eventually_gt_atTop 1)]
    with q hq hp
  have big : (1 : ℝ) < q := by exact_mod_cast hq
  have l := log_pos big
  have lp : 0 < log (pairItems q) := log_pos (by exact_mod_cast hp)
  rw [log_div lp.ne' (by positivity), log_mul (by positivity) l.ne', log_pow]
  push_cast
  field_simp
  ring

/-- Equation (11) in terms of q = (h-1)/2. -/
theorem scale_ratio : Tendsto (fun q : ℕ => F (pairItems q) / q) atTop (𝓝 1) := by
  have lim := (first_log.div second_log (by norm_num)).sqrt
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_one] at lim
  refine lim.congr' ?_
  have ll : Tendsto (fun q => log (log (pairItems q))) atTop atTop :=
    tendsto_log_atTop.comp (log_q.comp grows)
  filter_upwards [eventually_gt_atTop 1, grows.eventually (eventually_gt_atTop 1),
      ll.eventually (eventually_gt_atTop 0)] with q hq hp hll
  have big : (1 : ℝ) < q := by exact_mod_cast hq
  have l := log_pos big
  have lp : 0 < log (pairItems q) := log_pos (by exact_mod_cast hp)
  have eq : log (pairItems q) / ((q : ℝ) ^ 2 * log q) / (log (log (pairItems q)) / log q) =
      log (pairItems q) / log (log (pairItems q)) / (q : ℝ) ^ 2 := by field_simp
  simp only [Pi.div_apply]
  rw [eq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity : 0 ≤ (q : ℝ))]
  rfl

private theorem ceil_ratio :
    Tendsto (fun q : ℕ => (↑((q + 7) / 8 : ℕ) : ℝ) / q) atTop (𝓝 (1 / 8)) := by
  have inv : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have upper := (tendsto_const_nhds (x := (1 / 8 : ℝ))).add inv
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have low : (q : ℝ) ≤ 8 * ↑((q + 7) / 8 : ℕ) := by
      exact_mod_cast (show q ≤ 8 * ((q + 7) / 8) by omega)
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have hi : 8 * (↑((q + 7) / 8 : ℕ) : ℝ) ≤ (q : ℝ) + 8 := by
      exact_mod_cast (show 8 * ((q + 7) / 8) ≤ q + 8 by omega)
    field_simp
    linarith

theorem gap_limit :
    Tendsto (fun q : ℕ => (↑((q + 7) / 8 : ℕ) : ℝ) / F (pairItems q)) atTop (𝓝 (1 / 8)) := by
  have lim := ceil_ratio.div scale_ratio (by norm_num)
  rw [div_one] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (by positivity : (q : ℝ) ≠ 0) _ _

end PairGrowth

/-- Proposition 6, for the explicit sequence of (9), without padding.
The integer optimum in HalfWitness is k + ⌈q/8⌉, and both LP optima are k. -/
theorem half_integral :
    (∀ q : ℕ, 0 < q → HalfWitness q) ∧ Tendsto pairItems atTop atTop ∧
    Tendsto (fun q : ℕ => (↑((q + 7) / 8 : ℕ) : ℝ) / F (pairItems q)) atTop (𝓝 (1 / 8)) :=
  ⟨half_finite, PairGrowth.grows, PairGrowth.gap_limit⟩

end
end SlotTree
