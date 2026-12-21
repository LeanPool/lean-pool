/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.HPoly
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The kernels `∂^{−m}`, `bar(∂)^{(−m)}` and NQR's `G_{0,n}`

NQR §5.1: `∂^{−m}(x, y) = (x − y)^{m−1}/(m−1)! 1_{x > y}` is the kernel of `(∂^{−1})^m`,
`∂^{−1} f(x) = ∫_{−∞}^x f`. NQR (5.9): `bar(∂)^{(−m)}(x, y) = (x − y)^{m−1}/(m−1)!`.
NQR §5.4: `G_{0,n}(x₁, x₂) = ∑_{k=0}^{n−1} ∂^{−(n−k)} δ_{X₀(n−k)}(x₁) h^n_k(0, x₂)`.
We prove the recursion of `G_{0,n}` in `n` obtained by peeling off one `∂^{−1}`.
-/

@[expose] public section

open MeasureTheory Set Polynomial
open scoped BigOperators

namespace KPZIdentification.RBM.Formula

/-- NQR §5.1: `∂^{−m}(x, y) = (x − y)^{m−1}/(m−1)! 1_{x > y}` (meaningful for `m ≥ 1`). -/
noncomputable def rbmInvDeriv (m : ℕ) (x y : ℝ) : ℝ :=
  if y < x then (x - y) ^ (m - 1) / ((m - 1).factorial : ℝ) else 0

/-- NQR (5.9): `bar(∂)^{(−m)}(x, y) = (x − y)^{m−1}/(m−1)!` (meaningful for `m ≥ 1`). -/
noncomputable def rbmInvDerivExt (m : ℕ) (x y : ℝ) : ℝ :=
  (x - y) ^ (m - 1) / ((m - 1).factorial : ℝ)

/-- NQR §5.4: `G_{0,n}(x₁, x₂) = ∑_{k<n} ∂^{−(n−k)}(x₁, X₀(n−k)) h^n_k(0, x₂)`. -/
noncomputable def rbmG (X0 : ℕ → ℝ) (n : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, rbmInvDeriv (n - k) x₁ (X0 (n - k)) * (rbmH X0 n k 0).eval x₂

/-- `s ↦ ∂^{−(j+1)}(x − s, b)` on `s > 0` is the polynomial `(x − b − s)^j / j!` cut at
`s = x − b`. -/
private theorem rbmInvDeriv_sub_eq (j : ℕ) (x b s : ℝ) :
    rbmInvDeriv (j + 1) (x - s) b =
      Set.indicator (Iio (x - b)) (fun s => (x - b - s) ^ j / (j.factorial : ℝ)) s := by
  unfold rbmInvDeriv
  simp only [Nat.add_sub_cancel, indicator, mem_Iio]
  by_cases h : s < x - b
  · rw [ite_eq_left (by linarith), ite_eq_left h]
    ring_nf
  · rw [ite_eq_right (by linarith), ite_eq_right h]

theorem integrableOn_rbmInvDeriv_sub (j : ℕ) (x b : ℝ) :
    IntegrableOn (fun s => rbmInvDeriv (j + 1) (x - s) b) (Ioi 0) := by
  simp_rw [rbmInvDeriv_sub_eq]
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio]
  have hc : Continuous fun s : ℝ => (x - b - s) ^ j / (j.factorial : ℝ) := by fun_prop
  refine (hc.integrableOn_Icc (a := 0) (b := max 0 (x - b))).mono_set ?_
  intro s hs
  exact ⟨le_of_lt hs.2, (le_of_lt hs.1).trans (le_max_right _ _)⟩

/-- `∫_0^∞ ∂^{−(j+1)}(x − s, b) ds = ∂^{−(j+2)}(x, b)`, i.e. `∂^{−1} ∂^{−(j+1)} = ∂^{−(j+2)}`. -/
theorem integral_rbmInvDeriv_sub (j : ℕ) (x b : ℝ) :
    ∫ s in Ioi 0, rbmInvDeriv (j + 1) (x - s) b = rbmInvDeriv (j + 2) x b := by
  simp_rw [rbmInvDeriv_sub_eq]
  rw [setIntegral_indicator measurableSet_Iio]
  by_cases hxb : b < x
  · have hset : Ioi (0 : ℝ) ∩ Iio (x - b) = Ioo 0 (x - b) := Ioi_inter_Iio
    rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (x - b), HasDerivAt
        (fun s : ℝ => -((x - b - s) ^ (j + 1) / ((j + 1).factorial : ℝ)))
        ((x - b - s) ^ j / (j.factorial : ℝ)) s := by
      intro s _
      have h := HasDerivAt.neg (HasDerivAt.div_const
        (HasDerivAt.pow (HasDerivAt.const_sub (x - b) (hasDerivAt_id s)) (j + 1))
        ((j + 1).factorial : ℝ))
      convert h using 1
      · ext y; simp
      · rw [Nat.factorial_succ]
        push_cast
        simp only [id_eq]
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [sub_self, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div, neg_zero, rbmInvDeriv, ite_eq_left hxb]
    simp
  · have hset : Ioi (0 : ℝ) ∩ Iio (x - b) = ∅ := by
      ext s; simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2]
    rw [hset, Measure.restrict_empty, integral_zero_measure, rbmInvDeriv, ite_eq_right hxb]

/-- Peeling off one `∂^{−1}`: `G_{0,m+1}[X₀](x, z) = 1_{x > X₀(1)} h^{m+1}_m(0, z) +
∫_0^∞ G_{0,m}[X₀(· + 1)](x − s, z) ds`. -/
theorem rbmG_succ (X0 : ℕ → ℝ) (m : ℕ) (x z : ℝ) :
    rbmG X0 (m + 1) x z = rbmInvDeriv 1 x (X0 1) * (rbmH X0 (m + 1) m 0).eval z +
      ∫ s in Ioi 0, rbmG (fun i => X0 (i + 1)) m (x - s) z := by
  unfold rbmG
  rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, add_comm, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < m := Finset.mem_range.mp hk
    obtain ⟨j, hj⟩ : ∃ j, m - k = j + 1 := ⟨m - k - 1, by omega⟩
    rw [integral_mul_const, hj, integral_rbmInvDeriv_sub, rbmH_shift X0 m k hk'.le _ 0 rfl]
    congr 2
    · omega
    · congr 1; omega
  · intro k hk
    obtain ⟨j, hj⟩ : ∃ j, m - k = j + 1 := ⟨m - k - 1, by have := Finset.mem_range.mp hk; omega⟩
    rw [hj]
    exact (integrableOn_rbmInvDeriv_sub j x _).mul_const _

end KPZIdentification.RBM.Formula

end
