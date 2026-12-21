/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZHWeightedBranches

/-! Actual oriented ring edges, including seams, and actual phase-start floors.
Neither a positive reverse edge nor its logarithm is a hypothesis. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Flow A62U12.Mark A62U12.Work A62U12.Physical A62U12.Stopped
theorem undo_step (s : ℕ → ℕ) {k : ℕ} (i : Fin (k + 1)) (p : Vec s k) (b : Bool) :
    stepAt s i (stepAt s i p b) (!b)=p := by
  funext t;by_cases h : t=i
  · subst t;cases b <;> simp [stepAt]
  · simp [stepAt,Function.update_of_ne h]
theorem edge_reverse_ratio (s : ℕ → ℕ) {k : ℕ} (p z : Vec s k) :
    edge s p z≤2*edge s z p := by
  rw [edge,edge,Finset.mul_sum];apply Finset.sum_le_sum;intro i _
  have flip (b : Bool) : z=stepAt s i p b ↔ p=stepAt s i z (!b) := by
    constructor
    · rintro rfl;exact (undo_step ..).symm
    · intro h;rw [h];exact (by simpa only [Bool.not_not] using (undo_step s i z (!b)).symm)
  have a := flip true;have b := flip false;simp only [Bool.not_true,Bool.not_false] at a b
  have h : 0≤scale i := by simp [scale]
  simp only [a,b];split_ifs <;> linarith only [h]
theorem genuine_reverse_ratio (B J l : ℕ) (p z : states B l) :
    q (baseClock B J l) p z≤2*q (baseClock B J l) z p := by
  by_cases h : z=p
  · subst z;simp [q]
  · simp only [q,h,Ne.symm h,ite_false,baseClock,concrete]
    rw [mul_div_cancel₀ _ (prefix_pos l).ne',mul_div_cancel₀ _ (prefix_pos l).ne']
    exact edge_reverse_ratio _ _ _
theorem start_lower (B J k C : ℕ) (hB : B ≤ 2 ^ (4 * J) + C) (hC : 2 * (1 + C) + 1 ≤ 2 ^ k)
    (l : Fin (J + 1)) (x : states B l) :
    d ((10*J+k)*(J+1))≤alpha B l J x := by
  apply product_floor (show l.val+1≤J+1 by omega)
  intro i
  let N := widthN B i+1
  have hi : i.val≤J := by omega
  have hs : 4^i.val≤2^(2*J) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN : N≤2^(6*J+k) := (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul hB hs)) 1).trans
    (by simpa only [Nat.mul_assoc] using width_control J C k hC)
  have v := start_factor_floor J k N (by dsimp [N];omega) hN
    (if x i=center B i then (1:ℝ) else 0) (by split <;> norm_num)
  simpa [Flow.initial,mix,N,div_eq_mul_inv] using v
end A62U12.Family
