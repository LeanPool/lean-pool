/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootMotion

/-! A cubical parameter for a vector and a symmetric matrix at once. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks

namespace Box
variable {ι : Type}

/-- The unit cube parametrizing both a vector and a matrix. -/
abbrev Params (ι : Type) := Cube.Box (ι ⊕ ι × ι)

/-- The vector coordinates of a cube point, rescaled to the interval from minus one to one. -/
def vec (x : Params ι) (i : ι) := 2 * x.val (.inl i) - 1

/-- The symmetric matrix obtained from the matrix coordinates of the cube point. -/
def mat (d : ℝ) (x : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => d * (x.val (.inr (i, j)) + x.val (.inr (j, i)) - 1)

theorem vec_cont : Continuous (vec (ι := ι)) := by
  apply continuous_pi
  intro i
  exact (continuous_const.mul
    ((continuous_apply _).comp continuous_subtype_val)).sub continuous_const

theorem mat_cont (d : ℝ) (i j : ι) : Continuous (fun x : Params ι => mat d x i j) :=
  by
    have c (z : ι ⊕ ι × ι) : Continuous (fun x : Params ι => x.val z) :=
      (continuous_apply z).comp continuous_subtype_val
    exact continuous_const.mul (((c (.inr (i, j))).add (c (.inr (j, i)))).sub continuous_const)

theorem vec_bound (x : Params ι) (i : ι) : |vec x i| ≤ 1 := by
  obtain ⟨a, b⟩ := Cube.coord x (.inl i)
  rw [vec, abs_le]
  constructor <;> linarith

theorem mat_bound {d : ℝ} (p : 0 ≤ d) (x : Params ι) (i j : ι) : |mat d x i j| ≤ d := by
  obtain ⟨a, b⟩ := Cube.coord x (.inr (i, j))
  obtain ⟨c, e⟩ := Cube.coord x (.inr (j, i))
  rw [mat, Matrix.of_apply, abs_mul, abs_of_nonneg p]
  exact mul_le_of_le_one_right p (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem mat_sym (d : ℝ) (x : Params ι) (i j : ι) : mat d x i j = mat d x j i := by
  simp only [mat, Matrix.of_apply, add_comm]

variable [Finite ι]

theorem fixed {d : ℝ} (p : 0 < d)
    (F : Params ι → ι → ℝ) (Q : Params ι → Matrix ι ι ℝ)
    (cf : Continuous F) (cq : ∀ i j, Continuous fun x => Q x i j)
    (bf : ∀ x i, |F x i| ≤ 1) (bq : ∀ x i j, |Q x i j| ≤ d)
    (sym : ∀ x i j, Q x i j = Q x j i) :
    ∃ x, vec x = F x ∧ mat d x = Q x := by
  let G : Params ι → (ι ⊕ ι × ι) → ℝ := fun x => Sum.elim
    (fun i => (F x i + 1) / 2) (fun ij => (Q x ij.1 ij.2 + d) / (2 * d))
  have cont : Continuous G := by
    apply continuous_pi
    rintro (i|⟨i, j⟩)
    · exact ((val_cont cf i).add continuous_const).div_const _
    exact ((cq i j).add continuous_const).div_const _
  have into (x : Params ι) (i) : 0 ≤ G x i ∧ G x i ≤ 1 := by
    rcases i with i|⟨i, j⟩
    · have h := abs_le.mp (bf x i)
      change 0 ≤ (F x i + 1) / 2 ∧ (F x i + 1) / 2 ≤ 1
      constructor <;> linarith
    have h := abs_le.mp (bq x i j)
    change 0 ≤ (Q x i j + d) / (2 * d) ∧ (Q x i j + d) / (2 * d) ≤ 1
    rw [div_le_one (by positivity)]
    exact ⟨div_nonneg (by linarith) (by positivity), by linarith⟩
  obtain ⟨x, hx⟩ := Cube.fixed G cont (fun x => ⟨fun i => (into x i).1, fun i => (into x i).2⟩)
  refine ⟨x,?_,?_⟩
  · funext i
    rw [vec, ← hx]
    change 2 * ((F x i + 1) / 2) - 1 = F x i
    ring
  ext i j
  rw [mat, Matrix.of_apply, ← hx]
  change d * ((Q x i j + d) / (2 * d) + (Q x j i + d) / (2 * d) - 1) = Q x i j
  rw [sym x j i]
  field_simp
  ring

end Box

theorem bary_bound {v y z a b d : ℝ} (vd : |v| ≤ d) (yd : |y| ≤ d) (zd : |z| ≤ d)
    (ap : 0 ≤ a) (bp : 0 ≤ b) : |(v + a * y + b * z) / (1 + a + b)| ≤ d := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + a + b), div_le_iff₀ (by positivity)]
  have l := mul_le_mul_of_nonneg_left yd ap
  have r := mul_le_mul_of_nonneg_left zd bp
  have m := abs_add_le (v + a * y) (b * z)
  have n := abs_add_le v (a * y)
  rw [abs_mul, abs_of_nonneg bp] at m
  rw [abs_mul, abs_of_nonneg ap] at n
  linarith only [m, n, l, r, vd]

theorem bary_eq {v y z a b w : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (e : w = (v + a * y + b * z) / (1 + a + b)) : w = v + a * (y - w) + b * (z - w) := by
  rw [eq_div_iff (by positivity)] at e
  linarith

end BGT.Root
