/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.NegativeMode
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.PositiveTail2
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import Mathlib.Tactic.Ring

/-! The spatial difference of the Schütz coefficient, including the seam between
the binomial Poisson tail and the finite forward differences. See BFPS (3.4). -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

theorem schutzF_zero_mode (t : ℝ≥0) (d : ℤ) :
    schutzF 0 t d = poissonCoeff t d := by
  simpa using schutzF_neg_nat 0 t d

private theorem schutzF_binomial_diff (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f j) -
      (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (j + 1)) =
      ∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * f j := by
  rw [Finset.sum_range_succ' (n := k) (f := fun j =>
    (-1 : ℝ) ^ j * (k.choose j : ℝ) * f j)]
  rw [Finset.sum_range_succ (n := k) (f := fun j =>
    (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (j + 1))]
  rw [Finset.sum_range_succ' (n := k + 1) (f := fun j =>
    (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * f j)]
  rw [Finset.sum_range_succ (n := k) (f := fun j =>
    (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) * f (j + 1))]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self]
  have h (j : ℕ) :
      (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) * f (j + 1) =
        (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) * f (j + 1) -
          (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (j + 1) := by
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  simp_rw [h, Finset.sum_sub_distrib]
  rw [pow_succ]
  ring

private theorem schutzF_nonpos_sub_succ {n : ℤ} (hn : n ≤ 0) (t : ℝ≥0) (d : ℤ) :
    schutzF n t d - schutzF n t (d + 1) = schutzF (n - 1) t d := by
  let k := (-n).toNat
  have hn' : n = -(k : ℤ) := by dsimp [k]; omega
  have hn'' : n - 1 = -((k + 1 : ℕ) : ℤ) := by rw [hn']; omega
  rw [hn'', hn', schutzF_neg_nat, schutzF_neg_nat, schutzF_neg_nat]
  have hshift (j : ℕ) : d + 1 + (j : ℤ) = d + ((j + 1 : ℕ) : ℤ) := by omega
  simp_rw [hshift]
  exact schutzF_binomial_diff k (fun j => poissonCoeff t (d + (j : ℤ)))

private theorem schutzF_pos_summand_diff (k : ℕ) (d : ℤ) (m : ℕ) (a : ℝ) :
    (if d ≤ (m : ℤ) then a * polyChoose ((m : ℤ) - d + (k + 2 : ℕ) - 1) (k + 1) else 0) -
      (if d + 1 ≤ (m : ℤ) then
        a * polyChoose ((m : ℤ) - (d + 1) + (k + 2 : ℕ) - 1) (k + 1) else 0) =
      if d ≤ (m : ℤ) then a * polyChoose ((m : ℤ) - d + (k + 1 : ℕ) - 1) k else 0 := by
  by_cases hm : d ≤ (m : ℤ)
  · rw [ite_eq_left hm, ite_eq_left hm]
    by_cases hm' : d + 1 ≤ (m : ℤ)
    · rw [ite_eq_left hm']
      have h₁ : (m : ℤ) - d + (k + 2 : ℕ) - 1 =
          ((m : ℤ) - d + (k + 1 : ℕ) - 1) + 1 := by omega
      have h₂ : (m : ℤ) - (d + 1) + (k + 2 : ℕ) - 1 =
          (m : ℤ) - d + (k + 1 : ℕ) - 1 := by omega
      rw [h₁, h₂, polyChoose_pascal, mul_add, add_sub_cancel_left]
    · rw [ite_eq_right hm', sub_zero]
      have h₁ : (m : ℤ) - d + (k + 2 : ℕ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
      have h₂ : (m : ℤ) - d + (k + 1 : ℕ) - 1 = (k : ℤ) := by omega
      rw [h₁, h₂, polyChoose_natCast, polyChoose_natCast,
        Nat.choose_self, Nat.choose_self]
  · have hm' : ¬ d + 1 ≤ (m : ℤ) := by omega
    rw [ite_eq_right hm, ite_eq_right hm', ite_eq_right hm, sub_zero]

private theorem schutzF_pos_succ_sub_succ (k : ℕ) (t : ℝ≥0) (d : ℤ) :
    schutzF ((k + 2 : ℕ) : ℤ) t d - schutzF ((k + 2 : ℕ) : ℤ) t (d + 1) =
      schutzF ((k + 1 : ℕ) : ℤ) t d := by
  let p : ℕ+ := ⟨k + 2, by omega⟩
  let q : ℕ+ := ⟨k + 1, by omega⟩
  have h := (hasSum_schutzF_pos p t d).sub (hasSum_schutzF_pos p t (d + 1))
  refine HasSum.unique (h.congr_fun ?_) (hasSum_schutzF_pos q t d)
  intro m
  exact (schutzF_pos_summand_diff k d m (poissonCoeff t m)).symm

private theorem schutzF_one_sub_succ (t : ℝ≥0) (d : ℤ) :
    schutzF 1 t d - schutzF 1 t (d + 1) = schutzF 0 t d := by
  rw [schutzF_zero_mode]
  let p : ℕ+ := ⟨1, Nat.one_pos⟩
  have h := (hasSum_schutzF_pos p t d).sub (hasSum_schutzF_pos p t (d + 1))
  have hs : HasSum (fun m : ℕ => if (m : ℤ) = d then poissonCoeff t m else 0)
      (schutzF 1 t d - schutzF 1 t (d + 1)) := by
    apply h.congr_fun
    intro m
    change (if (m : ℤ) = d then poissonCoeff t m else 0) =
      (if d ≤ (m : ℤ) then poissonCoeff t m * polyChoose _ 0 else 0) -
        (if d + 1 ≤ (m : ℤ) then poissonCoeff t m * polyChoose _ 0 else 0)
    simp only [polyChoose, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    obtain hlt | heq | hgt := lt_trichotomy (m : ℤ) d
    · rw [ite_eq_right hlt.ne, ite_eq_right (by omega : ¬ d ≤ (m : ℤ)),
        ite_eq_right (by omega : ¬ d + 1 ≤ (m : ℤ)), sub_zero]
    · rw [ite_eq_left heq, ite_eq_left (by omega : d ≤ (m : ℤ)),
        ite_eq_right (by omega : ¬ d + 1 ≤ (m : ℤ)), sub_zero]
    · rw [ite_eq_right hgt.ne', ite_eq_left (by omega : d ≤ (m : ℤ)),
        ite_eq_left (by omega : d + 1 ≤ (m : ℤ)), sub_self]
  by_cases hd : 0 ≤ d
  · have heq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    have hsingle : HasSum (fun m : ℕ => if (m : ℤ) = d then poissonCoeff t m else 0)
        (if (d.toNat : ℤ) = d then poissonCoeff t (d.toNat : ℤ) else 0) :=
      hasSum_single d.toNat (fun m hm => ite_eq_right (by omega : (m : ℤ) ≠ d))
    simpa only [heq, ite_true] using hs.unique hsingle
  · rw [poissonCoeff, ite_eq_right hd]
    refine hs.unique ((hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0).congr_fun ?_)
    intro m
    exact ite_eq_right (by omega : (m : ℤ) ≠ d)

theorem schutzF_sub_succ (n : ℤ) (t : ℝ≥0) (d : ℤ) :
    schutzF n t d - schutzF n t (d + 1) = schutzF (n - 1) t d := by
  by_cases hn : n ≤ 0
  · exact schutzF_nonpos_sub_succ hn t d
  by_cases h : n = 1
  · simpa only [h, sub_self] using schutzF_one_sub_succ t d
  let k := (n - 2).toNat
  have hk : ((k + 2 : ℕ) : ℤ) = n := by dsimp [k]; omega
  have hk' : ((k + 1 : ℕ) : ℤ) = n - 1 := by omega
  simpa only [hk, hk'] using schutzF_pos_succ_sub_succ k t d

end KPZDirectedLandscape.TASEP
