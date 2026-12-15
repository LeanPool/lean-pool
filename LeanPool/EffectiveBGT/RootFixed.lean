/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootBox

/-! Solving both regularized equations at the same time as choosing
the laws. No assumption on the least probability of a letter is needed. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem coord_le (v : ι → ℝ) (i : ι) : |v i| ≤ len v := by
  apply le_of_sq_le_sq _ (len_nn v)
  rw [sq_abs, len_sq]
  exact single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

namespace Box

theorem jump_cont (s : Perm ι) : Continuous (fun x : Params ι => jump (vec x) s) :=
  (shift_cont vec_cont s).sub vec_cont

theorem turn_cont (d : ℝ) (s : Perm ι) : Continuous (fun x : Params ι => turn (mat d x) s) := by
  simp only [turn, shift_diff]
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    ((mat_cont d i j).sub (mat_cont d (s i) (s j))).pow 2))

theorem active_cont (a τ d : ℝ) (s : Perm ι) :
    Continuous (fun x : Params ι => activeScore a τ (vec x) (mat d x) s) := by
  have c (i) := val_cont (jump_cont s) i
  have q : Continuous (fun x : Params ι => form (mat d x) (jump (vec x) s)) := by
    simp only [form, dotProduct, mulVec]
    exact continuous_finsetSum _ (fun i _ => (c i).mul (continuous_finsetSum _
      (fun j _ => (mat_cont d i j).mul (c j))))
  exact continuous_const.mul ((((len_cont (jump_cont s)).pow 2).sub (q.div_const _)).add
    ((continuous_const.mul (turn_cont d s)).div_const _))

theorem base_cont (b τ d : ℝ) (s : Perm ι) :
    Continuous (fun x : Params ι => baseScore b τ (vec x) (mat d x) s) :=
  continuous_const.mul (((len_cont (jump_cont s)).pow 2).add
    ((continuous_const.mul (turn_cont d s)).div_const _))

theorem jump_bound (x : Params ι) (s : Perm ι) (i : ι) :
    |jump (vec x) s i| ≤ 2 := by
  rw [jump, Pi.sub_apply, Local.Paths.shift_apply]
  exact (abs_sub _ _).trans ((add_le_add (vec_bound x _) (vec_bound x _)).trans (by norm_num))

variable (v : ι → ℝ) (a b τ : ℝ) (R S : Params ι → Law (Perm ι))

/-- The vector component of the fixed-point map for the two-speed model. -/
def V (x : Params ι) (i : ι) :=
  (v i + 2 * a ^ 2 * (R x).avg (fun s => (shift s *ᵥ vec x) i) +
    2 * b ^ 2 * (S x).avg (fun s => (shift s *ᵥ vec x) i)) / (1 + 2 * a ^ 2 + 2 * b ^ 2)

/-- The matrix component of the fixed-point map for the two-speed model. -/
def W (x : Params ι) : Matrix ι ι ℝ := Matrix.of fun i j =>
  (a ^ 2 * (R x).avg (fun s => jump (vec x) s i * jump (vec x) s j) +
    τ * a ^ 2 * (R x).avg (fun s => rot (mat (4 * a ^ 2) x) s i j) +
    τ * b ^ 2 * (S x).avg (fun s => rot (mat (4 * a ^ 2) x) s i j)) / (1 + τ * a ^ 2 + τ * b ^ 2)

theorem W_sym (x : Params ι) (i j : ι) : W a b τ R S x i j = W a b τ R S x j i := by
  have e (s : Perm ι) : rot (mat (4 * a ^ 2) x) s i j = rot (mat (4 * a ^ 2) x) s j i :=
    mat_sym _ _ _ _
  simp only [W, Matrix.of_apply, e, mul_comm (jump (vec x) _ i) (jump (vec x) _ j)]

variable {R S}

theorem V_cont (r : Law.Family R) (s : Law.Family S) : Continuous (V v a b R S) := by
  apply continuous_pi
  intro i
  have h (u : Perm ι) := val_cont (shift_cont vec_cont u) i
  exact ((continuous_const.add (continuous_const.mul (r _ h))).add
    (continuous_const.mul (s _ h))).div_const _

theorem W_cont (r : Law.Family R) (s : Law.Family S) (i j : ι) :
    Continuous (fun x => W a b τ R S x i j) := by
  have c (y : Perm ι) := (val_cont (jump_cont y) i).mul (val_cont (jump_cont y) j)
  have m (y : Perm ι) : Continuous (fun x : Params ι => rot (mat (4 * a ^ 2) x) y i j) :=
    mat_cont _ _ _
  exact (((continuous_const.mul (r _ c)).add (continuous_const.mul (r _ m))).add
    (continuous_const.mul (s _ m))).div_const _

theorem V_bound (unit : len v = 1) (x : Params ι) (i : ι) : |V v a b R S x i| ≤ 1 := by
  have u (P : Law (Perm ι)) : |P.avg (fun s => (shift s *ᵥ vec x) i)| ≤ 1 :=
    (P.abs_le _).trans (P.le fun s _ => by rw [Local.Paths.shift_apply]; exact vec_bound _ _)
  exact bary_bound ((coord_le v i).trans_eq unit) (u _) (u _) (by positivity) (by positivity)

theorem W_bound (tp : 0 ≤ τ) (x : Params ι) (i j : ι) : |W a b τ R S x i j| ≤ 4 * a ^ 2 := by
  have u (P : Law (Perm ι)) :
      |P.avg (fun s => rot (mat (4 * a ^ 2) x) s i j)| ≤ 4 * a ^ 2 :=
    (P.abs_le _).trans (P.le fun _ _ => mat_bound (by positivity) _ _ _)
  refine bary_bound ?_ (u _) (u _) (by positivity) (by positivity)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine ((R x).abs_le _).trans ((R x).le ?_)
  intro s _
  rw [abs_mul]
  exact (mul_le_mul (jump_bound x s i) (jump_bound x s j) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

end Box

open Box

theorem simultaneous {H T : Finset (Perm ι)} (h : Alphabet H) (t : Alphabet T)
    {v : ι → ℝ} (unit : len v = 1) {a b τ ε : ℝ} (ap : 0 < a) (tp : 0 < τ) (ep : 0 < ε) :
    ∃ M : System v a b τ, M.R.dom = H ∧ M.S.dom = T ∧ M.Balanced ε := by
  let d := 4 * a ^ 2
  let R := fun x : Params ι => respond h (activeScore a τ (vec x) (mat d x)) ep
  let S := fun x : Params ι => respond t (baseScore b τ (vec x) (mat d x)) ep
  have r : Law.Family (fun x => (R x).law) := respond_cont h ep (active_cont a τ d)
  have s : Law.Family (fun x => (S x).law) := respond_cont t ep (base_cont b τ d)
  obtain ⟨x, xe, xq⟩ := Box.fixed (show 0 < d by unfold d; positivity) _ _
    (V_cont v a b r s) (W_cont a b τ r s) (V_bound v a b unit) (W_bound a b τ tp.le)
    (W_sym a b τ _ _)
  have force (i) : vec x i - v i =
      2 * (a ^ 2 * (R x).law.avg (fun y => jump (vec x) y i) +
        b ^ 2 * (S x).law.avg (fun y => jump (vec x) y i)) := by
    have e := congrFun xe i
    simp only [V] at e
    have p := bary_eq (by positivity) (by positivity) e
    simp only [jump, Pi.sub_apply, Law.sub, Law.const]
    linarith only [p]
  have matEq (i j) : mat d x i j =
      a ^ 2 * (R x).law.avg (fun y => jump (vec x) y i * jump (vec x) y j) +
        τ * (a ^ 2 * (R x).law.avg (fun y => rot (mat d x) y i j - mat d x i j) +
        b ^ 2 * (S x).law.avg (fun y => rot (mat d x) y i j - mat d x i j)) := by
    have e := congrFun (congrFun xq i) j
    simp only [W, Matrix.of_apply] at e
    have p := bary_eq (by positivity) (by positivity) e
    simp only [Law.sub, Law.const, d]
    linarith only [p]
  have herm : (mat d x).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, mat_sym]
  refine ⟨⟨(R x).law, (S x).law, (R x).sym, (S x).sym, vec x, mat d x, herm, force, matEq⟩,
    (R x).dom, (S x).dom,?_,?_⟩
  · exact fun _ hy => respond_bound h _ ep hy
  exact fun _ hy => respond_bound t _ ep hy

end BGT.Root
