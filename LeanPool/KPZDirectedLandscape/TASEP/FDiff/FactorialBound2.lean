/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.NegativeMode
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.PositiveTail2
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.FactorialBound
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.Time
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-! Compact-time domination of all spatial tails by shifted factorial series. -/

public section

open Set
open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

private theorem poissonCoeff_nat_nonneg (t : ℝ≥0) (m : ℕ) :
    0 ≤ poissonCoeff t m := by
  rw [poissonCoeff_nat_eq_schutzFactorialTerm]
  exact mul_nonneg (Real.exp_pos _).le (schutzFactorialTerm_nonneg t.coe_nonneg _)

private theorem poissonCoeff_nat_le_schutzFactorialTerm {T t : ℝ≥0} (ht : t ≤ T) (m : ℕ) :
    poissonCoeff t m ≤ schutzFactorialTerm T m := by
  rw [poissonCoeff_nat_eq_schutzFactorialTerm]
  have he : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
  have h : schutzFactorialTerm t m ≤ schutzFactorialTerm T m := by
    have habs : |(t : ℝ)| ≤ T := (abs_of_nonneg t.coe_nonneg).trans_le ht
    simpa only [abs_of_nonneg (schutzFactorialTerm_nonneg t.coe_nonneg m)] using
      abs_schutzFactorialTerm_le habs m
  exact (mul_le_of_le_one_left (schutzFactorialTerm_nonneg t.coe_nonneg m) he).trans h

private theorem schutzF_neg_nat_bound (k a : ℕ) {T t : ℝ≥0} (ht : t ≤ T) :
    |schutzF (-(k : ℤ)) t a| ≤
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * schutzFactorialTerm T j) *
        schutzFactorialTerm T a := by
  rw [schutzF_neg_nat, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Int.natCast_add, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (poissonCoeff_nat_nonneg t (a + j)),
    mul_assoc, mul_comm (schutzFactorialTerm (T : ℝ) j)]
  exact mul_le_mul_of_nonneg_left
    ((poissonCoeff_nat_le_schutzFactorialTerm ht _).trans
      (schutzFactorialTerm_add_le T.coe_nonneg a j))
    (Nat.cast_nonneg _)

private theorem hasSum_schutzF_pos_nat_shift (n : ℕ+) (t : ℝ≥0) (a : ℕ) :
    HasSum (fun j : ℕ => poissonCoeff t (↑(j + a) : ℤ) * schutzPositiveWeight n 0 j)
      (schutzF (n.val : ℤ) t a) := by
  let f : ℕ → ℝ := fun m => poissonCoeff t m * schutzPositiveWeight n a m
  have hf : HasSum f (schutzF (n.val : ℤ) t a) :=
    (hasSum_schutzF_pos n t a).congr_fun fun m => by
      dsimp [f, schutzPositiveWeight]
      split <;> simp only [mul_zero]
  have hz : (∑ m ∈ Finset.range a, f m) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hma : ¬ (a : ℤ) ≤ (m : ℤ) := by
      have := Finset.mem_range.mp hm
      omega
    dsimp only [f]
    rw [schutzPositiveWeight, ite_eq_right hma, mul_zero]
  rw [← hasSum_nat_add_iff' a, hz, sub_zero] at hf
  apply hf.congr_fun
  intro j
  have h : (↑(j + a) : ℤ) - a = (j : ℤ) - 0 := by omega
  have ha : (a : ℤ) ≤ (↑(j + a) : ℤ) := by omega
  simp only [f, schutzPositiveWeight, ite_eq_left ha, ite_eq_left (Int.natCast_nonneg j), h]

private theorem schutzF_pos_nat_bound (n : ℕ+) (a : ℕ) {T t : ℝ≥0} (ht : t ≤ T) :
    |schutzF (n.val : ℤ) t a| ≤
      (∑' j : ℕ, (1 + (j : ℝ)) ^ (n.val - 1) * schutzFactorialTerm T j) *
        schutzFactorialTerm T a := by
  let b := fun j : ℕ => (1 + (j : ℝ)) ^ (n.val - 1) * schutzFactorialTerm T j
  have hb : Summable b := summable_schutzFactorialTerm_weighted T.coe_nonneg _
  have hs := hasSum_schutzF_pos_nat_shift n t a
  have hnonneg : ∀ j : ℕ, 0 ≤ poissonCoeff t (↑(j + a) : ℤ) * schutzPositiveWeight n 0 j :=
    fun j => mul_nonneg (poissonCoeff_nat_nonneg t (j + a)) (schutzPositiveWeight_nonneg n 0 j)
  rw [← hs.tsum_eq, abs_of_nonneg (tsum_nonneg hnonneg), ← hb.tsum_mul_right]
  refine hs.summable.tsum_le_tsum (fun j => ?_) (hb.mul_right _)
  have hweight : schutzPositiveWeight n 0 j ≤ (1 + (j : ℝ)) ^ (n.val - 1) := by
    simpa only [Int.natAbs_zero, add_zero, Nat.cast_one, one_pow, one_mul] using
      schutzPositiveWeight_le n 0 j
  calc
    _ ≤ (schutzFactorialTerm T j * schutzFactorialTerm T a) * (1 + (j : ℝ)) ^ (n.val - 1) :=
      mul_le_mul ((poissonCoeff_nat_le_schutzFactorialTerm ht _).trans
        (schutzFactorialTerm_add_le T.coe_nonneg j a)) hweight
        (schutzPositiveWeight_nonneg n 0 j)
        (mul_nonneg (schutzFactorialTerm_nonneg T.coe_nonneg _)
          (schutzFactorialTerm_nonneg T.coe_nonneg _))
    _ = _ := by dsimp [b]; ring

private theorem schutzF_nat_bound (n : ℤ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), t ≤ T → ∀ a : ℕ,
      |schutzF n t a| ≤ C * schutzFactorialTerm T a := by
  by_cases hn : n ≤ 0
  · let k := (-n).toNat
    have hk : -(k : ℤ) = n := by dsimp [k]; omega
    refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * schutzFactorialTerm T j,
      Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _)
        (schutzFactorialTerm_nonneg T.coe_nonneg j)), fun t ht a => ?_⟩
    rw [← hk]
    exact schutzF_neg_nat_bound k a ht
  · let p : ℕ+ := ⟨n.toNat, by omega⟩
    have hp : (p.val : ℤ) = n := by dsimp [p]; omega
    refine ⟨∑' j : ℕ, (1 + (j : ℝ)) ^ (p.val - 1) * schutzFactorialTerm T j,
      tsum_nonneg (fun j => mul_nonneg (by positivity)
        (schutzFactorialTerm_nonneg T.coe_nonneg j)), fun t ht a => ?_⟩
    rw [← hp]
    exact schutzF_pos_nat_bound p a ht

private theorem schutzF_bounded_time (n d : ℤ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ T → |schutzF n t d| ≤ C := by
  have hc : Continuous (fun t : ℝ≥0 => |schutzF n t d|) := (continuous_schutzF n d).abs
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ T from zero_le)) hc.continuousOn
  exact ⟨|schutzF n s d|, abs_nonneg _, fun t ht => hs ⟨zero_le, ht⟩⟩

theorem schutzF_tail_majorant (n d : ℤ) (T : ℝ≥0) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      (∀ k : ℕ, Summable (fun m : ℕ => (1 + (m : ℝ)) ^ k * B m)) ∧
      ∀ (t : ℝ≥0), t ≤ T → ∀ m : ℕ, |schutzF n t (d + m)| ≤ B m := by
  let L := (-d).toNat
  have hdnonneg (m : ℕ) (hm : L ≤ m) : 0 ≤ d + (m : ℤ) := by dsimp [L] at hm; omega
  have hdshift (m : ℕ) : (d + ((m + L : ℕ) : ℤ)).toNat = m + d.toNat := by
    dsimp [L]
    omega
  obtain ⟨C, hC, hbound⟩ := schutzF_nat_bound n T
  choose D hD hD' using fun m : ℕ => schutzF_bounded_time n (d + m) T
  let B : ℕ → ℝ := fun m =>
    if L ≤ m then C * schutzFactorialTerm T (d + m).toNat else D m
  refine ⟨B, fun m => ?_, fun k => ?_, fun t ht m => ?_⟩
  · dsimp only [B]
    by_cases hm : L ≤ m
    · rw [ite_eq_left hm]
      exact mul_nonneg hC (schutzFactorialTerm_nonneg T.coe_nonneg _)
    · rw [ite_eq_right hm]
      exact hD m
  · apply (summable_nat_add_iff L).mp
    refine ((summable_schutzFactorialTerm_weighted T.coe_nonneg k).mul_left
      ((1 + (L : ℝ)) ^ k * C * schutzFactorialTerm T d.toNat)).of_norm_bounded fun j => ?_
    dsimp only [B]
    rw [ite_eq_left (by omega : L ≤ j + L), hdshift, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg hC (schutzFactorialTerm_nonneg T.coe_nonneg _)))]
    have hj : 1 + ((j + L : ℕ) : ℝ) ≤ (1 + (L : ℝ)) * (1 + (j : ℝ)) := by
      push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg j)]
    calc
      _ ≤ ((1 + (L : ℝ)) * (1 + (j : ℝ))) ^ k *
          (C * (schutzFactorialTerm T j * schutzFactorialTerm T d.toNat)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hj _)
          (mul_le_mul_of_nonneg_left (schutzFactorialTerm_add_le T.coe_nonneg _ _) hC)
          (mul_nonneg hC (schutzFactorialTerm_nonneg T.coe_nonneg _)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · dsimp only [B]
    by_cases hm : L ≤ m
    · rw [ite_eq_left hm]
      have hd' := Int.toNat_of_nonneg (hdnonneg m hm)
      simpa only [hd'] using hbound t ht (d + (m : ℤ)).toNat
    · rw [ite_eq_right hm]
      exact hD' m t ht

end KPZDirectedLandscape.TASEP
