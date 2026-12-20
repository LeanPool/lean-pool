/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtMixGrid

/-! # Sqrt Mix Draw -/

@[expose] public section

noncomputable section
namespace Twist.RootGap.Mixer
open Finset

/-- Bound on the size of the multipliers produced after `i` mixing steps. -/
def height (M i : ℕ) := (16 * M ^ 2) ^ i

theorem height_succ (M i : ℕ) :
    height M (i + 1) = (16 * M * height M i) * M := by
  unfold height
  rw [pow_succ]
  ring

theorem height_pos {M : ℕ} (hm : 0 < M) (i : ℕ) : 0 < height M i := by
  unfold height
  positivity

/-- Expectation after i stages. At each stage choose a direct draw with
probability 1 / 5, or multiply an independent smaller draw by a uniform factor. -/
def draw (M : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 1
  | i + 1, f =>
      ((∑ j ∈ range (height M (i + 1)), f (j + 1)) / (height M (i + 1): ℝ)) / 5 +
      (4 / 5) * ((∑ j ∈ range M, draw M i (fun q => f ((j + 1) * q))) / (M : ℝ))

theorem draw_const {M : ℕ} (hm : 0 < M) (i : ℕ) (c : ℝ) :
    draw M i (fun _ => c) = c := by
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh : (0 : ℝ) < height M (i + 1) := by exact_mod_cast height_pos hm (i + 1)
    rw [draw]
    simp only [ih, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hh.ne',
      mul_div_cancel_left₀ _ hm'.ne']
    ring

theorem draw_mono {M i : ℕ} (hm : 0 < M) {f g : ℕ → ℝ}
    (h : ∀ q ∈ Icc 1 (height M i), f q ≤ g q) :
    draw M i f ≤ draw M i g := by
  induction i generalizing f g with
  | zero =>
    exact h 1 (by simp [height])
  | succ i ih =>
    rw [draw, draw]
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun j hj => h _ (mem_Icc.mpr ⟨by omega, mem_range.mp hj⟩)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine sum_le_sum fun j hj => ih ?_
      intro q hq
      obtain ⟨hl, hu⟩ := mem_Icc.mp hq
      have hj' : j + 1 ≤ M := mem_range.mp hj
      apply h
      rw [height_succ]
      apply mem_Icc.mpr
      constructor
      · exact Nat.mul_pos (by omega) hl
      · rw [mul_comm (j + 1)]
        exact Nat.mul_le_mul (hu.trans (Nat.le_mul_of_pos_left _ (by omega))) hj'

theorem draw_congr {M i : ℕ} (hm : 0 < M) {f g : ℕ → ℝ}
    (h : ∀ q ∈ Icc 1 (height M i), f q = g q) :
    draw M i f = draw M i g :=
  le_antisymm (draw_mono hm (fun q hq => (h q hq).le))
    (draw_mono hm (fun q hq => (h q hq).ge))

theorem draw_sum (M i : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    draw M i (fun u => ∑ q ∈ S, f q u) = ∑ q ∈ S, draw M i (f q) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    rw [draw]
    simp_rw [show ∀ j, draw M i (fun u => ∑ q ∈ S, f q ((j + 1) * u)) =
        ∑ q ∈ S, draw M i (fun u => f q ((j + 1) * u)) from
      fun j => ih (fun q u => f q ((j + 1) * u))]
    rw [sum_comm, sum_comm (s := range M)]
    simp only [draw, sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Weight assigned to the multiplier `q` after `i` mixing steps. -/
def mass (M i q : ℕ) : ℝ := draw M i (fun u => if u = q then 1 else 0)

theorem mass_nonneg {M : ℕ} (hm : 0 < M) (i q : ℕ) : 0 ≤ mass M i q := by
  rw [← draw_const hm i 0]
  exact draw_mono hm fun u _ => by split <;> norm_num

theorem mass_sum {M : ℕ} (hm : 0 < M) (i : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ q ∈ Icc 1 (height M i), if p q then mass M i q else 0) =
    draw M i (fun u => if p u then 1 else 0) := by
  let f (q u : ℕ) : ℝ := if u = q then (if p q then 1 else 0) else 0
  have h : ∀ q, (if p q then mass M i q else 0) = draw M i (f q) := by
    intro q
    by_cases hp : p q
    · simp [mass, f, hp]
    · simp [f, hp, draw_const hm]
  simp_rw [h]
  rw [← draw_sum]
  refine draw_congr hm (fun u hu => ?_)
  simp [f, hu]

theorem mass_one {M : ℕ} (hm : 0 < M) (i : ℕ) :
    (∑ q ∈ Icc 1 (height M i), mass M i q) = 1 := by
  simpa [draw_const hm] using mass_sum hm i (fun _ => True)

end Twist.RootGap.Mixer
