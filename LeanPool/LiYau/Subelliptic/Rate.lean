/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Monotonicity.Lemmas
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Polynomial bounds at frequency scale r ≥ 1 -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {a b : ℝ → ℝ} {s t : ℝ}

/-- A power growth bound holding for every radius of at least one. -/
def Rate (s : ℝ) (a : ℝ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → |a r| ≤ C * r ^ s

theorem Rate.mono (h : Rate s a) (l : s ≤ t) : Rate t a := by
  obtain ⟨C,p,k⟩ := h
  exact ⟨C,p,fun r j => (k r j).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le j l) p)⟩

theorem Rate.zero (s : ℝ) : Rate s (fun _ => 0) := ⟨0,le_rfl,by simp⟩

theorem Rate.le (h : Rate s a) (l : ∀ r, |b r| ≤ a r) : Rate s b := by
  obtain ⟨C,p,k⟩ := h
  exact ⟨C,p,fun r j => (l r).trans ((le_abs_self _).trans (k r j))⟩

theorem Rate.add (h : Rate s a) (k : Rate s b) : Rate s (fun r => a r + b r) := by
  obtain ⟨C,p,l⟩ := h
  obtain ⟨B,q,m⟩ := k
  refine ⟨C+B,by positivity,fun r i => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (l r i) (m r i))

theorem Rate.neg (h : Rate s a) : Rate s (fun r => -a r) := by simpa [Rate] using h

theorem Rate.sub (h : Rate s a) (k : Rate s b) : Rate s (fun r => a r - b r) :=
  h.add k.neg

theorem Rate.mul (h : Rate s a) (k : Rate t b) : Rate (s+t) (fun r => a r * b r) := by
  obtain ⟨C,p,l⟩ := h
  obtain ⟨B,q,m⟩ := k
  refine ⟨C*B,by positivity,fun r i => ?_⟩
  rw [abs_mul,Real.rpow_add (by linarith : 0 < r),mul_mul_mul_comm C]
  exact mul_le_mul (l r i) (m r i) (abs_nonneg _) ((abs_nonneg _).trans (l r i))

theorem Rate.const_mul (h : Rate s a) (c : ℝ) : Rate s (fun r => c * a r) := by
  have d : Rate 0 (fun _ => c) := ⟨|c|,abs_nonneg _,by simp⟩
  simpa only [zero_add] using d.mul h

theorem Rate.sum {ι : Type*} [Fintype ι] {g : ι → ℝ → ℝ} (h : ∀ i, Rate s (g i)) :
    Rate s (fun r => ∑ i, g i r) := by
  choose C p l using h
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => p i,fun r j => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => l i r j)

theorem Rate.sq (h : Rate s a) : Rate (s+s) (fun r => a r ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem Rate.of_sq (h : Rate t (fun r => a r ^ 2)) (l : t ≤ s + s) : Rate s a := by
  obtain ⟨C,p,b⟩ := h.mono l
  refine ⟨√C,by positivity,fun r j => ?_⟩
  have z : 0 < r := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt p, pow_two (r ^ s),← Real.rpow_add z]
  exact (le_abs_self _).trans (b r j)

end
end LiYau.Subelliptic
