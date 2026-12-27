/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Hölder's inequality for the common - apex moment over all nine base labels. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

variable {n : ℕ}

open scoped Classical in
private theorem holder_cube {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, f i * g i) ^ 3 ≤ (∑ i, f i ^ 3) * (∑ i, g i ^ (3 / 2 : ℝ)) ^ 2 := by
  have hp : Real.HolderConjugate 3 (3 / 2) := by rw [Real.holderConjugate_iff]; norm_num
  have hs := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f := f) (g := g) hp
    (fun i _ => hf i) (fun i _ => hg i)
  have h := pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (hf i) (hg i)) hs 3
  have h1 : 0 ≤ ∑ i, f i ^ (3 : ℝ) := sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
  have h2 : 0 ≤ ∑ i, g i ^ (3 / 2 : ℝ) := sum_nonneg fun i _ => Real.rpow_nonneg (hg i) _
  rw [mul_pow, ← Real.rpow_mul_natCast h1, ← Real.rpow_mul_natCast h2] at h
  norm_num [Real.rpow_ofNat] at h
  exact h

open scoped Classical in
private theorem assignments (F : (Fin 9 → Fin n) → ℝ) :
    (∑ f, F f) = ∑ x, ∑ y, ∑ z, ∑ p : Pair n, ∑ q : Pair n, ∑ r : Pair n,
      F ![x, y, z, p.1, p.2, q.1, q.2, r.1, r.2] := by
  let e : (Fin n × Fin n × Fin n × Pair n × Pair n × Pair n) ≃ (Fin 9 → Fin n) :=
    { toFun := fun ⟨x, y, z, p, q, r⟩ => ![x, y, z, p.1, p.2, q.1, q.2, r.1, r.2]
      invFun := fun f => (f 0, f 1, f 2, (f 3, f 4), (f 5, f 6), (f 7, f 8))
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

open scoped Classical in
private def baseWt (G : Host n) (f : Fin 9 → Fin n) : ℝ :=
  rootWt G (f 0) (f 1) (f 3, f 4) *
    (rootWt G (f 0) (f 2) (f 5, f 6) * rootWt G (f 1) (f 2) (f 7, f 8))

open scoped Classical in
private theorem base_cube (G : Host n) : (∑ f, baseWt G f ^ 3) ≤ (n : ℝ) ^ 3 := by
  rw [assignments]
  calc
    _ ≤ ∑ _x : Fin n, ∑ _y : Fin n, ∑ _z : Fin n, (1 : ℝ) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
      change (∑ p, ∑ q, ∑ r, (rootWt G x y p * (rootWt G x z q * rootWt G y z r)) ^ 3) ≤ 1
      simp only [mul_pow, rootWt_cube, ← mul_sum, ← sum_mul]
      have hw (i j : Fin n) : 0 ≤ ∑ p, wt G i j p := sum_nonneg fun _ _ => wt_nonneg ..
      exact (mul_le_of_le_one_right (hw x y)
        ((mul_le_of_le_one_right (hw x z) (weight_upper G y z)).trans
          (weight_upper G x z))).trans (weight_upper G x y)
    _ = _ := by simp; ring

open scoped Classical in
private theorem move_sum {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → κ → κ → ℝ) :
    ∑ a, ∑ x, ∑ y, ∑ z, f a x y z = ∑ x, ∑ y, ∑ z, ∑ a, f a x y z := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

open scoped Classical in
private theorem total_eq (G : Host n) (j : ℕ) :
    total G j = ∑ f, baseWt G f * ((apices G j f).card : ℝ) := by
  rw [assignments, total, move_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [score, mul_sum]
  rw [move_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  change _ = (rootWt G x y p * (rootWt G x z q * rootWt G y z r)) *
    ((univ.filter (fun a => Fits G j a x y z p q r)).card : ℝ)
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases hp : E G a x y p ∧ Fresh (veto j {z}) p
  · by_cases hq : E G a x z q ∧ Fresh (veto j {y, p.1, p.2}) q
    · simp [Fits, leaf, hp, hq, mul_ite]
    · simp [Fits, leaf, hq]
  · simp [Fits, leaf, hp]

open scoped Classical in
theorem holder (G : Host n) (j : ℕ) :
    (total G j) ^ 3 ≤ (n : ℝ) ^ 3 * (moment G j) ^ 2 := by
  rw [total_eq]
  refine le_trans (holder_cube (baseWt G) (fun f => ((apices G j f).card : ℝ))
    ?_ (fun _ => Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right (base_cube G) (sq_nonneg _))
  exact fun _ => mul_nonneg (rootWt_nonneg ..) (mul_nonneg (rootWt_nonneg ..) (rootWt_nonneg ..))

end Apex
