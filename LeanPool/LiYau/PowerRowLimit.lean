/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LeanPool.LiYau.PowerControl

/-! # Local uniform convergence by repeated improvement of power growth -/

@[expose] public section

open Set Filter Topology
namespace LiYau
noncomputable section
namespace PowerControl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {r s α C : ℝ}

variable {X : Type*} (q : ℝ → ℝ → X → E) (U : Set X)


theorem root_bound (l : Step q U) {n : ℕ} (b : Growth q U n) : Growth q U 0 := by
  induction n with
  | zero => exact b
  | succ n ih => exact ih (descend q U l b)

theorem increment (l : Step q U) (b : Growth q U 0) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ U, ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ 1 →
      dist (q t r x) (q t s x) ≤ B * s ^ (1/2:ℝ) := by
  obtain ⟨C,c,k⟩ := b (t/2) (half_pos ht)
  obtain ⟨M,m,h⟩ := l t ht
  have p := div_nonneg (mul_nonneg m c) (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨_,p,fun x hx r s hr a j => ?_⟩
  rw [dist_comm,dist_eq_norm]
  refine le_trans (difference (f := fun u => q t u x) hr a
    (by norm_num : (1/2:ℝ) ≠ 0) (C := M*C) ?_)
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hr.le _)) p)
  intro u hu
  have i : u ∈ Ioc (0:ℝ) 1 := ⟨hr.trans_le hu.1,hu.2.trans j⟩
  obtain ⟨v,e,g⟩ := h x hx u i
  exact ⟨v,e,(g.trans (mul_le_mul_of_nonneg_left (k x hx u i) m)).trans_eq (by
    rw [← mul_assoc,Nat.cast_zero,sub_zero,show -(1/2:ℝ) = 1/2-1 by norm_num])⟩

/-- The decreasing dyadic times used in the approximation. -/
def times (n : ℕ) := (1/2:ℝ)^n

theorem times_mem (n : ℕ) : times n ∈ Ioc (0:ℝ) 1 :=
  ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem times_zero : Tendsto times atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem convergence [CompleteSpace E] (l : Step q U) {n : ℕ} (b : Growth q U n)
    {t : ℝ} (ht : 0 < t) :
    TendstoUniformlyOn (fun k => q t (times k))
      (fun x => limUnder atTop (fun k => q t (times k) x)) atTop U := by
  obtain ⟨B,_,h⟩ := increment q U l (root_bound q U l b) ht
  have a : UniformCauchySeqOn (fun k => q t (times k)) atTop U := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have r := (((Real.continuousAt_rpow_const 0 (1/2) (Or.inr (by norm_num))).tendsto).comp
      times_zero).const_mul B
    rw [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),mul_zero] at r
    obtain ⟨N,g⟩ := eventually_atTop.1 (r.eventually (gt_mem_nhds hε))
    refine ⟨N,fun j hj k hk x hx => ?_⟩
    rcases le_total (times j) (times k) with i|i
    · exact (h x hx _ _ (times_mem j).1 i (times_mem k).2).trans_lt (g k hk)
    rw [dist_comm]
    exact (h x hx _ _ (times_mem k).1 i (times_mem j).2).trans_lt (g j hj)
  apply a.tendstoUniformlyOn_of_tendsto
  intro x hx
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (a.cauchySeq hx))

end PowerControl
end
end LiYau
