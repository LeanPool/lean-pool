/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Tail

/-! # A Gaussian rate for the entire annular tail -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section

/-- A minimum annular separation with room for the logarithmic volume growth. -/
def tailScale (c : ℝ) := max (8*(1+logb 2 c)) 16

theorem tailScale_pos (c : ℝ) : 0 < tailScale c :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

private theorem tail_split {a D : ℝ} (p : 0 < a) (q : 2 * a ≤ D)
    {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (u : ℝ) :
    exp (u - (((j+n:ℕ):ℝ)-1)^2 / a) ≤ exp (-((n:ℝ)-1)^2 / D) *
      exp (u - (((j+n:ℕ):ℝ)-1)^2 / (2*a)) := by
  have i : (2:ℝ) ≤ n := by exact_mod_cast hn
  have b : ((n:ℝ)-1)^2 / D ≤ (((j+n:ℕ):ℝ)-1)^2 / (2*a) := by
    apply le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) q)
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast; gcongr <;> linarith
  rw [← exp_add,exp_le_exp,neg_div]
  rw [show (((j+n:ℕ):ℝ)-1)^2 / a = 2 * ((((j+n:ℕ):ℝ)-1)^2 / (2*a)) by ring]
  linarith

theorem tail_rate {c C : ℝ} (hc : 1 ≤ c) (hC : 0 ≤ C) :
    ∃ B ≥ 1, ∀ n : ℕ, 2 ≤ n →
      (∑' j : ℕ, ENNReal.ofReal (tailb c C (j+n))) ≤
        ENNReal.ofReal (B * exp (-((n:ℝ)-1)^2 / tailScale c)) := by
  let a := 4*(1+logb 2 c)
  have p : 0 < a := by
    have := logb_nonneg (b := 2) (by norm_num) hc
    unfold a; positivity
  let f := fun j : ℕ => C * exp (0 - ((j:ℝ)-1)^2 / (2*a)) +
    √(c^3) * exp (2*log c*((j:ℝ)+1) - ((j:ℝ)-1)^2 / (2*8))
  have b (j) : 0 ≤ f j := by unfold f; positivity
  have l : Summable f := by
    apply (((summable_linear_gaussian (show 0 < 2*a by positivity) 0 0).mul_left C).add
      ((summable_linear_gaussian (show (0:ℝ) < 2*8 by norm_num) (2*log c) (2*log c)).mul_left
        (√(c^3)))).congr
    intro n
    simp [f,mul_add]
  refine ⟨max 1 (∑' j, f j),le_max_left _ _,?_⟩
  intro n hn
  let e := exp (-((n:ℝ)-1)^2 / tailScale c)
  have r : ∀ j, tailb c C (j+n) ≤ f (j+n) * e := by
    intro j
    have i := tail_split p (show 2*a ≤ tailScale c by
      unfold a tailScale; exact le_trans (by linarith) (le_max_left _ _)) hn j 0
    have k := tail_split (by norm_num : (0:ℝ)<8)
      (show 2*8 ≤ tailScale c by exact le_trans (by norm_num) (le_max_right _ _)) hn j
      (2*log c*(((j+n:ℕ):ℝ)+1))
    rw [zero_sub,neg_div] at i
    unfold e
    unfold f tailb
    convert add_le_add (mul_le_mul_of_nonneg_left i hC)
      (mul_le_mul_of_nonneg_left k (sqrt_nonneg (c ^ 3))) using 1 <;> unfold a <;> ring_nf
  have ep : 0 ≤ e := (exp_pos _).le
  apply le_trans (tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal (r j)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (b _) ep)
    (((summable_nat_add_iff n).mpr l).mul_right e),tsum_mul_right]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ ep
  apply le_trans _ (le_max_right _ _)
  have h := l.sum_add_tsum_nat_add n
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => b j)).trans_eq h

end
end LiYau
