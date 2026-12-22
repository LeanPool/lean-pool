/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Form

/-! # Near-identity square roots preserve invariant forms -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {ι : Type*} {A : ι → E →L[ℝ] E} {B : ι → F →L[ℝ] F}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : CompleteSpace F := FiniteDimensional.completeSpace ℝ F

local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ

open ContinuousLinearMap
omit [FiniteDimensional ℝ E]

/-- Pull back a bilinear form along M in both arguments. -/
def pull (M : Op) (P : Form) : Form := P.bilinearComp M M

theorem pull_apply (M : Op) (P : Form) (x y : E) : pull M P x y = P (M x) (M y) := rfl
theorem pull_one (P : Form) : pull (1:Op) P = P := rfl
theorem pull_mul (M N : Op) (P : Form) : pull (M*N) P = pull N (pull M P) := rfl

theorem pull_bound {P : Form} (p : ∀ x, ‖x‖ ^ 2 ≤ P x x) {M : Op} (i : pull M P = P) :
    ‖M‖ ≤ ‖P‖+1 := by
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have e : P (M x) (M x) = P x x := DFunLike.congr_fun (DFunLike.congr_fun i x) x
  have b := p (M x)
  rw [e] at b
  have k := b.trans ((le_abs_self _).trans ((P x).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _))))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (‖P‖+1)*‖x‖)).mp
  rw [mul_pow]
  apply k.trans
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg P]) (sq_nonneg _)

private theorem neg_double {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V)
  (b : ‖-(v + v)‖ ≤ 1 * ‖v‖) : v = 0 := by
    rw [norm_neg,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at b
    exact norm_le_zero_iff.mp (by linarith)

theorem pull_square (P : Form) :
    ∀ᶠ M : Op in 𝓝 1, pull (M*M) P = P → pull M P = P := by
  have c : Continuous (fun M : Op => ‖M-1‖*(‖M‖+1)) := by fun_prop
  have b : ‖(1:Op) - 1‖ * (‖(1:Op)‖+1) < 1 := by simp
  filter_upwards [(c.tendsto 1).eventually (gt_mem_nhds b)] with M i h
  let D := pull M P - P
  have a : pull M D - D = -(D+D) := by
    have e : pull M D = pull (M*M) P - pull M P := rfl
    rw [e,h]
    unfold D
    abel
  have g : ‖pull M D - D‖ ≤ ‖M-1‖*(‖M‖+1)*‖D‖ := by
    refine opNorm_le_bound _ (by positivity) (fun x => opNorm_le_bound _ (by positivity)
      (fun y => ?_))
    change ‖D (M x) (M y) - D x y‖ ≤ _
    have e : D (M x) (M y) - D x y = D ((M-1) x) (M y) + D x ((M-1) y) := by
      change _ = D (M x-x) (M y) + D x (M y-y)
      rw [map_sub,map_sub]
      change _ = D (M x) (M y) - D x (M y) + _
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have f (x y) : ‖D x y‖ ≤ ‖D‖*‖x‖*‖y‖ := ((D x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _))
    apply (add_le_add (f _ _) (f _ _)).trans
    calc
      _ ≤ ‖D‖*(‖M-1‖*‖x‖)*(‖M‖*‖y‖) + ‖D‖*‖x‖*(‖M-1‖*‖y‖) := by
        gcongr <;> apply le_opNorm
      _ = _ := by ring
  have z := g.trans (mul_le_mul_of_nonneg_right i.le (norm_nonneg D))
  rw [a] at z
  exact sub_eq_zero.mp (neg_double D z)

end
end LiYau.Levi
