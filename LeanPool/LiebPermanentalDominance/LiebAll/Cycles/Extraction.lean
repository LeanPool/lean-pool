/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.RootProduct
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Interval
import Mathlib.Tactic.FieldSimp

/-! # Extracting a support bound on a uniform mesh

At support fraction between `p` and `q`, take a tableau moment at
`k = ⌈s*n⌉`, with `s > q`. Compare the growth factors with a mesh of
right endpoints. The same mesh works for the falling factorial.
-/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Tableau Finset Real

variable {n l k r : ℕ} {p q s N : ℝ}

/-- The real floor factor at position j in the cost product. -/
@[expose] noncomputable def floorRate (q s : ℝ) (r j : ℕ) : ℝ :=
  s - q * (j+1)/r

theorem floorRate_pos (hq : 0 ≤ q) (hs : q < s) {j : ℕ} (hj : j < r) :
    0 < floorRate q s r j := by
  have hr : 0 < r := by omega
  apply sub_pos.mpr (lt_of_le_of_lt _ hs)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hq

theorem desc_eq_prod (k l : ℕ) (hl : l ≤ k) :
    (k.descFactorial l:ℝ) = ∏ i ∈ range l, ((k:ℝ)-i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show l ≤ k by omega), ih (by omega),
      prod_range_succ, mul_comm]

theorem desc_ge_floor (hr : 0 < r) (hn : 0 < n) (hl : l ≤ k)
    (hq : (l : ℝ) ≤ q * n) (hq' : 0 ≤ q) (hs : q < s) (hk : s * n ≤ k) :
    (∏ j ∈ range r, floorRate q s r j)^l ≤
      ((k.descFactorial l:ℝ)/(n:ℝ)^l)^r := by
  rw [desc_eq_prod k l hl, ← show ∏ _ ∈ range l, (n:ℝ) = (n:ℝ)^l by simp,
    ← prod_div_distrib]
  apply compare_lower _ _ hr (fun _ hj => (floorRate_pos hq' hs hj).le)
  intro i _ j _ hij
  have h₁ : (i:ℝ)*r < (j+1:ℝ)*l := by exact_mod_cast hij
  have h₂ := h₁.le.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  unfold floorRate
  field_simp
  linarith only [h₂, mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg r)]

theorem moment_mesh (μ : Nat.Partition n) (hk : k ≤ n) (hr : 0 < r)
    {A U : ℝ} (hA : 0 ≤ A)
    (hcap : ∀ x ∈ (YoungDiagram.ofPartition μ).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hU : contentSq μ ≤ U * (n : ℝ) ^ 2)
    (G : ℕ → ℝ)
    (hg : ∀ i < k, ∀ j < r, i * r < (j + 1) * k → 1 + intervalRate n n A U 0 i ≤ G j) :
    (moment μ hk)^r ≤ (∏ j ∈ range r, G j)^k := by
  have hz : 0 * (n : ℝ) ^ 3 ≤ (contentSum μ : ℝ) ^ 2 := by rw [zero_mul]; exact sq_nonneg _
  apply le_trans (pow_le_pow_left₀ (moment_nonneg ..)
    (moment_le_interval_prod μ le_rfl le_rfl hk hA hcap hU hz) r)
  exact compare _ G hr (fun i hi => add_nonneg zero_le_one
    (intervalRate_nonneg μ le_rfl le_rfl (hi.trans_le hk) hA hU hz)) hg

theorem normalized_support (μ : Nat.Partition n) (hln : l ≤ n) (hl : 0 < l)
    (hk : k ≤ n) (hlk : l ≤ k) (hr : 0 < r)
    (hq : (l : ℝ) ≤ q * n) (hq' : 0 ≤ q) (hs : q < s) (hks : s * n ≤ k) :
    (supportMass μ hln * n^l)^r * (∏ j ∈ range r, floorRate q s r j)^l ≤
      (moment μ hk)^r := by
  have hn := hl.trans_le hln
  have hp : 0 < k.descFactorial l := Nat.descFactorial_pos.mpr hlk
  have hm : 0 ≤ supportMass μ hln := by
    rw [← energy_charNorm]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (desc_ge_floor hr hn hlk hq hq' hs hks)
    (by positivity))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show supportMass μ hln * (n:ℝ)^l * (k.descFactorial l / (n:ℝ)^l) =
      supportMass μ hln * k.descFactorial l by field_simp]
  exact ((le_div_iff₀ (Nat.cast_pos.mpr hp)).mp
    (supportMass_le μ hk hlk hl)).trans (sub_le_self _ zero_le_one)

theorem desc_exp (hl : l ≤ n) :
    (n:ℝ)^l / n.descFactorial l ≤ exp n := by
  have ha : (n-l).factorial ≤ n^(n-l) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have hb : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : (0:ℝ) < n.descFactorial l := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hl)
  apply le_trans _ (pow_div_factorial_le_exp n (Nat.cast_nonneg _) n)
  rw [div_le_div_iff₀ hd hb, ← Nat.factorial_mul_descFactorial hl, Nat.cast_mul,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd.le
  apply le_trans (mul_le_mul_of_nonneg_left (show ((n-l).factorial:ℝ) ≤ (n:ℝ)^(n-l) by
    exact_mod_cast ha) (by positivity))
  rw [← pow_add, Nat.add_sub_of_le hl]

theorem normalized_support_hook (μ : Nat.Partition n) (hln : l ≤ n) (hl : 0 < l)
    {Z : ℝ} (hz : moment μ le_rfl ≤ exp (Z * n)) :
    supportMass μ hln * (n:ℝ)^l ≤ exp ((Z+1)*n) := by
  have hm := (supportMass_le μ le_rfl hln hl).trans
    (div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans hz) (Nat.cast_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (Nat.cast_nonneg _) _))
  rw [div_mul_eq_mul_div, mul_div_assoc, add_mul, one_mul, exp_add]
  exact mul_le_mul_of_nonneg_left (desc_exp hln) (exp_pos _).le

end LiebAll.Cycles.Mesh
