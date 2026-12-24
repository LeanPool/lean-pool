/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Nash

/-! # Choice of radii and contraction factors for the Nash iteration -/

@[expose] public section

open Real
namespace LiYau.FormData.IsDirichlet.Kernel
noncomputable section

variable {c C l ε : ℝ} {n : ℕ}

theorem nash_parameters (hc : 1 ≤ c) (hC : 0 ≤ C) (hl : 1 ≤ l) :
    ∃ (n : ℕ) (ε : ℝ), 1 ≤ n ∧ 0 < ε ∧ ε ≤ 1 ∧
      (exp (2*l*n)*(4*C*ε^2*c^3) + exp (8*l^2 - 2*l*((n:ℝ)-1)))*c ≤ 1/2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8*l^2+4*c+1)
  have f : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by nlinarith)
  have j : exp (8*l^2 - 2*l*((n:ℝ)-1))*c ≤ 1/4 := by
    rw [← neg_sub,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    have b := add_one_le_exp (2*l*((n:ℝ)-1)-8*l^2)
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (n:ℝ)-1 by nlinarith)]
  let A := exp (2*l*n)*4*C*c^3*c
  have a : 0 ≤ A := by unfold A; positivity
  let ε := 1/(4*A+1)
  have p : 0 < ε := by unfold ε; positivity
  have e : ε ≤ 1 := by unfold ε; rw [div_le_one (by positivity)]; linarith
  refine ⟨n,ε,f,p,e,?_⟩
  have u : A*ε ≤ 1/4 := by
    unfold ε
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have v := (mul_le_mul_of_nonneg_left (pow_le_of_le_one p.le e (by decide : (2:ℕ) ≠ 0)) a).trans u
  unfold A at v
  linarith

/-- The constant balancing exponential weights and the covering bound in the Nash estimate. -/
def nashBase (c l ε : ℝ) (n : ℕ) := exp (2*l^2) + 2*(exp (2*l*n)*2*netCost c ε n*c^3)

theorem nashBase_pos (hc : 1 ≤ c) (p : 0 < ε) (l : ℝ) (n : ℕ) :
    0 < nashBase c l ε n := by unfold nashBase netCost; positivity

theorem nash_unroll (hc : 1 ≤ c) (hC : 0 ≤ C) (p : 0 < ε)
    (q : (exp (2 * l * n) * (4 * C * ε ^ 2 * c ^ 3) +
      exp (8 * l ^ 2 - 2 * l * ((n : ℝ) - 1))) * c ≤ 1 / 2)
    {r v w M A B E Y : ℝ} (hv : 0 < v) (hw : 0 < w)
    (d : v ≤ c * w) (z : 0 ≤ Y) (y : Y ≤ nashBase c l ε n * M ^ 2 / w)
    (g : r ^ 2 * E ≤ 2 * Y)
    (h : B ≤ 2 * (C * (ε * r) ^ 2) * (c ^ 3 * E) +
      (2 * M * netCost c ε n / v) * (c ^ 3 * M))
    (i : A ≤ exp (2 * l * n) * B + exp (8 * l ^ 2 - 2 * l * ((n : ℝ) - 1)) * Y) :
    A ≤ nashBase c l ε n * M ^ 2 / v := by
  let a := exp (2*l*n)*(4*C*ε^2*c^3) + exp (8*l^2 - 2*l*((n:ℝ)-1))
  have p₀ : 0 ≤ a := by unfold a; positivity
  have V : a*Y*v ≤ nashBase c l ε n * M^2 / 2 := by
    calc
      _ ≤ a*Y*(c*w) := by gcongr
      _ = a*c*(Y*w) := by ring
      _ ≤ 1/2*(nashBase c l ε n*M^2) :=
        mul_le_mul q ((le_div_iff₀ hw).mp y) (by positivity) (by norm_num)
      _ = _ := by ring
  have e := mul_le_mul_of_nonneg_left g
    (by positivity : 0 ≤ 2*C*ε^2*c^3)
  have H : B*v ≤ 4*C*ε^2*c^3*Y*v + 2*M*netCost c ε n*(c^3*M) := by
    refine (mul_le_mul_of_nonneg_right h hv.le).trans ?_
    rw [add_mul,mul_right_comm (_/v),div_mul_cancel₀ _ hv.ne']
    linarith [mul_le_mul_of_nonneg_right e hv.le]
  rw [le_div_iff₀ hv]
  have F := mul_le_mul_of_nonneg_left H (exp_pos (2*l*n)).le
  unfold a nashBase at V
  unfold nashBase
  linarith [mul_le_mul_of_nonneg_right i hv.le,mul_nonneg (exp_pos (2*l^2)).le (sq_nonneg M)]

end
end LiYau.FormData.IsDirichlet.Kernel
