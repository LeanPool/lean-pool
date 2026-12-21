/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.BinaryMovieApproximation.A62U12.VContinuousPhase
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Unit-kill occupation from a convergent, nonnegative geometric series. -/

@[expose] public section
noncomputable section
namespace A62U12.Palm
variable {X : Type*} [Fintype X]
/-- Push a row of masses forward by one step of the finite kernel. -/
def push (K : X → X → ℝ) (a : X → ℝ) (j : X) := ∑ i, a i * K i j
/-- Distribution after `n` kernel steps from the initial weights `a`. -/
def walk (K : X → X → ℝ) (a : X → ℝ) : ℕ → X → ℝ
  | 0 => a
  | n+1 => push K (walk K a n)
theorem walk_probability (K : X → X → ℝ) (a : X → ℝ)
    (hk : ∀ i, ∑ j, K i j = 1) (hk0 : ∀ i j, 0 ≤ K i j)
    (ha : ∑ i, a i = 1) (ha0 : ∀ i, 0 ≤ a i) (n : ℕ) :
    (∑ i, walk K a n i = 1) ∧ ∀ i, 0 ≤ walk K a n i := by
  induction n with
  | zero => exact ⟨ha,ha0⟩
  | succ n ih =>
    constructor
    · simp only [walk,push]
      rw [Finset.sum_comm]
      simpa only [← Finset.mul_sum,hk,mul_one] using ih.1
    · intro j
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ih.2 i) (hk0 i j)
/-- Geometrically weighted sum of visit masses at state `j`. -/
def work (K : X → X → ℝ) (a : X → ℝ) (d : ℝ) (j : X) :=
  ∑' n : ℕ, d^n * walk K a n j
private theorem summable_work (K : X → X → ℝ) (a : X → ℝ)
    (hk : ∀ i, ∑ j, K i j = 1) (hk0 : ∀ i j, 0 ≤ K i j)
    (ha : ∑ i, a i = 1) (ha0 : ∀ i, 0 ≤ a i)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) (j : X) :
    Summable (fun n : ℕ => d^n * walk K a n j) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hd0 n)
    ((walk_probability K a hk hk0 ha ha0 n).2 j)) (fun n => ?_)
      (summable_geometric_of_lt_one hd0 hd)
  have h := walk_probability K a hk hk0 ha ha0 n
  exact mul_le_of_le_one_right (pow_nonneg hd0 n)
    ((Finset.single_le_sum (s:=Finset.univ) (fun i _ => h.2 i) (Finset.mem_univ j)).trans_eq h.1)
theorem work_balance (K : X → X → ℝ) (a : X → ℝ)
    (hk : ∀ i, ∑ j, K i j = 1) (hk0 : ∀ i j, 0 ≤ K i j)
    (ha : ∑ i, a i = 1) (ha0 : ∀ i, 0 ≤ a i)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) (j : X) :
    work K a d j = a j + d * push K (work K a d) j := by
  have hS := summable_work K a hk hk0 ha ha0 hd0 hd
  rw [work,← (hS j).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,pow_zero,one_mul,walk]
  congr 1
  have ht := hasSum_sum (s:=Finset.univ) (fun (i : X) _ => ((hS i).hasSum.mul_right (K i
    j)).mul_left d)
  have he (n : ℕ) : d^(n+1) * push K (walk K a n) j =
      ∑ i, d * ((d^n * walk K a n i) * K i j) := by
    simp only [push, Finset.mul_sum,pow_succ]; apply Finset.sum_congr rfl
    intro i _; ring
  simp only [he]; rw [ht.tsum_eq]
  simp only [push,work,Finset.mul_sum]
/-- Occupation weights obtained from the walk at discount `r/(1+r)`, normalized by `1+r`. -/
def green (K : X → X → ℝ) (a : X → ℝ) (r : ℝ) (i : X) :=
  work K a (r/(1+r)) i / (1+r)
theorem green_balance (K : X → X → ℝ) (a : X → ℝ)
    (hk : ∀ i, ∑ j, K i j = 1) (hk0 : ∀ i j, 0 ≤ K i j)
    (ha : ∑ i, a i = 1) (ha0 : ∀ i, 0 ≤ a i)
    {r : ℝ} (hr : 0 ≤ r) (j : X) :
    (1+r)*green K a r j = a j + r*push K (green K a r) j := by
  have h : 0 < 1+r := by linarith
  have hB := work_balance K a hk hk0 ha ha0 (div_nonneg hr h.le)
    ((div_lt_one h).mpr (by linarith)) j
  have hscale : push K (green K a r) j = push K (work K a (r/(1+r))) j / (1+r) := by
    simp only [push,green,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hscale,green]; field_simp [h.ne'] at hB ⊢; linarith
theorem green_law (K : X → X → ℝ) (a : X → ℝ)
    (hk : ∀ i, ∑ j, K i j = 1) (hk0 : ∀ i j, 0 ≤ K i j)
    (ha : ∑ i, a i = 1) (ha0 : ∀ i, 0 ≤ a i)
    {r : ℝ} (hr : 0 ≤ r) : (∑ i, green K a r i = 1) ∧ ∀ i, 0 ≤ green K a r i := by
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => green_balance K a hk hk0 ha ha0 hr j)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,ha,push] at h
  rw [Finset.sum_comm (f:=fun j i => green K a r i*K i j)] at h
  simp only [← Finset.mul_sum,hk,mul_one] at h
  constructor
  · linarith
  · intro i
    apply div_nonneg _ (by linarith)
    apply tsum_nonneg; intro n
    exact mul_nonneg (pow_nonneg (div_nonneg hr (by linarith)) n)
      ((walk_probability K a hk hk0 ha ha0 n).2 i)
end A62U12.Palm
