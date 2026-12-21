/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import Mathlib.Tactic.IntervalCases
public import LeanPool.SparseCirculantTwists.Additive

/-!
# Overlap of a quarter interval with its dilates

For each of the small multipliers 3, 7, 11 and 15, count disjoint integer
intervals whose images lie in the initial interval modulo 4h − 1.
-/

@[expose] public section

namespace Twist.Slice

/-- The interval [0,h) contains strictly more than floor((h+1)/4) entries
whose multiple by 4j − 1, reduced modulo n, still belongs to [0, h). -/
theorem many_small {n h j : ℕ} (hn : n + 1 = 4 * h) (hh : h = 171 ∨ 683 ≤ h)
    (hj : 1 ≤ j) (hj' : j ≤ 4) :
    (h + 1) / 4 < ((Finset.range h).filter fun x => (4 * j - 1) * x % n < h).card := by
  let t := 4 * j - 1
  have width (a r : ℕ) (hr : r < h / t) :
      a ≤ t * ((a + t - 1) / t + r) ∧ t * ((a + t - 1) / t + r) < a + h := by
    unfold t at *
    interval_cases j <;> norm_num at * <;> omega
  have stop : (j - 1) * n + h ≤ t * h := by
    unfold t
    interval_cases j <;> norm_num <;> omega
  have total : (h + 1) / 4 < j * (h / t) := by
    unfold t
    interval_cases j <;> norm_num <;> omega
  let S := (Finset.range h).filter fun x => t * x % n < h
  let f (z : Fin j × Fin (h / t)) : ℕ := (z.1.val * n + t - 1) / t + z.2.val
  have band (z : Fin j × Fin (h / t)) :
      z.1.val * n ≤ t * f z ∧ t * f z < z.1.val * n + h :=
    width _ _ z.2.isLt
  have mem (z : Fin j × Fin (h / t)) : f z ∈ S := by
    have hz := band z
    have hzn := Nat.mul_le_mul_right n (show z.1.val ≤ j - 1 from Nat.le_sub_one_of_lt z.1.isLt)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · by_contra hx
      have := Nat.mul_le_mul_left t (show h ≤ f z by omega)
      omega
    · have he : t * f z = t * f z - z.1.val * n + n * z.1.val := by rw [Nat.mul_comm n]; omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
  have ordered (x y : Fin j × Fin (h / t)) (he : f x = f y) : x.1.val ≤ y.1.val := by
    by_contra hx
    have hk := Nat.mul_le_mul_right n (show y.1.val + 1 ≤ x.1.val by omega)
    rw [Nat.add_mul, one_mul] at hk
    have hl := band x
    rw [he] at hl
    have hu := band y
    omega
  let g (z : Fin j × Fin (h / t)) : ↥S := ⟨f z, mem z⟩
  have inj : Function.Injective g := by
    intro x y hxy
    have he : f x = f y := congrArg Subtype.val hxy
    have hi := le_antisymm (ordered x y he) (ordered y x he.symm)
    apply Prod.ext (Fin.ext hi)
    apply Fin.ext
    unfold f at he
    rw [hi] at he
    exact Nat.add_left_cancel he
  have count := Fintype.card_le_of_injective g inj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at count
  exact total.trans_le count

end Twist.Slice
