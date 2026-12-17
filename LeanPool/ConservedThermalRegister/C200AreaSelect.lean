/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.RateLedger
public import Mathlib.Topology.Algebra.Order.Field

/-! # A constant report count via the finite-area identity, before quantitative tails -/

@[expose] public section

namespace C200.Physical
open U3 Finset Filter
open scoped Topology
noncomputable section

/-- Coarsening finitely many atoms cannot increase their bit entropy. The
inequality is for arbitrary nonnegative masses, not only normalized rows. -/
private theorem mass_log_merge {X : Type*} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    bitTerm (∑ x, p x) ≤ ∑ x, bitTerm (p x) := by
  have logp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bitTerm Real.negMulLog
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ logp.le
  calc
    -(∑ x, p x) * Real.log (∑ x, p x) = ∑ x, p x * (-Real.log (∑ x, p x)) := by rw [←sum_mul]; ring
    _ ≤ ∑ x, -(p x) * Real.log (p x) := by
      apply sum_le_sum; intro x _
      by_cases h : p x = 0
      · simp [h]
      have l := Real.log_le_log ((hp x).lt_of_ne (Ne.symm h)) (single_le_sum (fun i _ => hp i)
        (mem_univ x))
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hp x) (sub_nonpos.mpr l)]

/-- The remainder in the area formula is genuine conditional entropy, hence is
nonnegative at every finite depth and for every number of previous emissions. -/
theorem posterior_nonneg {d : ℕ} (p : G d → ℝ) (hp : ∀ x, 0 ≤ p x) (K : ℕ) :
    0 ≤ posteriorRate p K := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  unfold blockH latentH Hfin
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_le_sum; intro y _
  apply mass_log_merge
  intro x
  unfold latentJoint like haarMass
  exact mul_nonneg (by positivity) (prod_nonneg (fun i _ => hp _))

/-- The average deficit of the first M report counts costs at most one bit/site.
Consequently their fixed-count spatial limits contain an R-beating count for
every R<C. No exchange of the d and K limits and no exponential tail assumed. -/
theorem area_select (p : (d : ℕ) → G d → ℝ) (hp : ∀ d x, 0 ≤ p d x) (pn : ∀ d, ∑ x, p d x = 1)
    (C : ℝ) (c : ℕ → ℝ) (limit : Tendsto (fun d => ceilRate (p d)) atTop (𝓝 C))
    (limk : ∀ k, Tendsto (fun d => siteRate (p d) k) atTop (𝓝 (c k)))
    {R : ℝ} (hR : R < C) : ∃ k, R < c k := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (C - R))
  have bM : 1 < (M : ℝ) * (C - R) := (div_lt_iff₀ (sub_pos.mpr hR)).mp hM
  have sl (m : ℕ) : Tendsto (fun d => ∑ k ∈ range m, (ceilRate (p d) - siteRate (p d) k)) atTop (𝓝
    (∑ k ∈ range m, (C - c k))) := by
    induction m with
    | zero => simp
    | succ m ih => simpa only [sum_range_succ] using ih.add (limit.sub (limk m))
  have le : (∑ k ∈ range M, (C - c k)) ≤ 1 := by
    apply le_of_tendsto (sl M)
    filter_upwards [eventually_gt_atTop 0] with d hd
    have a := finite_area_remainder (p d) (pn d) hd M
    linarith only [a, posterior_nonneg (p d) (hp d) M]
  by_contra! bad
  have ss := sum_le_sum (s := range M) (fun k _ => sub_le_sub_left (bad k) C)
  simp only [sum_const, card_range, nsmul_eq_mul] at ss
  linarith

end
end C200.Physical
