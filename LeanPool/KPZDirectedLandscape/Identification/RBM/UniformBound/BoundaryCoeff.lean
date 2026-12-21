/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.Charlier
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.HPoly
public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Degree
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals2
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Uniqueness
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton coefficients of the rescaled boundary polynomials

The host's `boundaryPolynomial centers c` is expanded in the binomial basis,
`2^c r^{−ℓ} boundaryPolynomial centers c z = ∑_{j ≤ ℓ} f_j r^{−j} C(z, j)`, `ℓ` the number of
centers. If the centers are `r·X_i + o(r)`, the coefficients `f_j` converge, and the limit
polynomial `∑ φ_j X^j/j!` is NQR's `h^n_k(0, ·)` (iterated integrals with barriers `X_i`)
(`exists_boundary_coeff`, `ubIterated_eq_rbmH`).
-/

public section

open Filter Polynomial
open scoped BigOperators Topology

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape KPZIdentification.RBM.Formula

/-- NQR's iterated integrals with barriers the entries of the list (the first entry is the last
integration). -/
@[expose] noncomputable def ubIterated : List ℝ → ℝ[X]
  | [] => 1
  | a :: l => C ((rbmAntideriv (ubIterated l)).eval a) - rbmAntideriv (ubIterated l)

theorem ubIterated_eq_rbmH (X0 : ℕ → ℝ) (n k : ℕ) :
    ∀ j ℓ, k - ℓ = j →
      rbmH X0 n k ℓ = ubIterated ((List.range' ℓ j).map fun i => X0 (n - i)) := by
  intro j
  induction j with
  | zero => intro ℓ h; rw [rbmH_of_le (by omega)]; rfl
  | succ j ih =>
    intro ℓ h
    rw [rbmH_of_lt (by omega), ih (ℓ + 1) (by omega), List.range'_succ, List.map_cons, ubIterated]

/-- The polynomial `∑_{j < N} φ_j X^j/j!`. -/
@[expose] noncomputable def ubTaylor (N : ℕ) (φ : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range N, C (φ j) * (C ((j.factorial : ℝ)⁻¹) * X ^ j)

private theorem ub_antideriv_eval_zero (p : ℝ[X]) : (rbmAntideriv p).eval 0 = 0 := by
  simp [rbmAntideriv, eval_finsetSum]

private theorem ub_eq_antideriv {p q : ℝ[X]} (hd : derivative q = p) (h0 : q.eval 0 = 0) :
    rbmAntideriv p = q := by
  have h1 : derivative (rbmAntideriv p - q) = 0 := by
    rw [derivative_sub, derivative_rbmAntideriv, hd, sub_self]
  have h2 := eq_C_of_derivative_eq_zero h1
  have h3 : (rbmAntideriv p - q).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, ub_antideriv_eval_zero, h0, sub_zero]
  rw [h3, C_0] at h2
  exact sub_eq_zero.mp h2

private theorem ub_antideriv_taylor (N : ℕ) (φ : ℕ → ℝ) :
    rbmAntideriv (ubTaylor N φ) =
      ∑ j ∈ Finset.range N, C (φ j) * (C (((j + 1).factorial : ℝ)⁻¹) * X ^ (j + 1)) := by
  refine ub_eq_antideriv ?_ (by simp [eval_finsetSum])
  rw [derivative_sum, ubTaylor]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul, derivative_C_mul_X_pow]
  congr 3
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- `r^{−j} C(z, j)`. -/
@[expose] noncomputable def ubBasis (r : ℝ) (j : ℕ) (z : ℤ) : ℝ :=
  (r ^ j)⁻¹ * TASEP.polyChoose z j

theorem tendsto_ubBasis {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {a : ℕ → ℤ} {A : ℝ}
    (ha : Tendsto (fun n => (a n : ℝ) / r n) atTop (𝓝 A)) (j : ℕ) :
    Tendsto (fun n => ubBasis (r n) j (a n)) atTop (𝓝 ((j.factorial : ℝ)⁻¹ * A ^ j)) := by
  induction j with
  | zero => simp [ubBasis, ubPolyChoose_zero]
  | succ j ih =>
    have hj : Tendsto (fun n => (j : ℝ) / r n) atTop (𝓝 0) := hr.const_div_atTop _
    have h := ((ha.sub hj).mul ih).const_mul ((j : ℝ) + 1)⁻¹
    have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hl : ((j : ℝ) + 1)⁻¹ * ((A - 0) * ((j.factorial : ℝ)⁻¹ * A ^ j)) =
        ((j + 1).factorial : ℝ)⁻¹ * A ^ (j + 1) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hl] at h
    refine h.congr' ((hr.eventually_gt_atTop 0).mono fun n hn => ?_)
    have hs := ubPolyChoose_succ (a n) j
    dsimp only [ubBasis]
    field_simp
    linear_combination -(r n * r n ^ j) * hs

private theorem ub_basis_succ {r : ℝ} (hr : 0 < r) (j : ℕ) (z : ℤ) :
    r⁻¹ * ubBasis r j z = ubBasis r (j + 1) (z + 1) - ubBasis r (j + 1) z := by
  unfold ubBasis
  rw [TASEP.polyChoose_pascal]
  field_simp
  ring

/-- One anchored antidifference in the binomial basis. -/
private theorem ub_anchored_step {r : ℝ} (hr : 0 < r) (N : ℕ) (f : ℕ → ℝ) (hf : f N = 0) (a : ℤ)
    (g : ℤ → ℝ) (hg : ∀ z, g z = ∑ j ∈ Finset.range N, f j * ubBasis r j z) (z : ℤ) :
    r⁻¹ * TASEP.anchoredDifferenceInverse a g z =
      ∑ j ∈ Finset.range (N + 1), (match j with
        | 0 => ∑ i ∈ Finset.range N, f i * ubBasis r (i + 1) (a + 1) - r⁻¹ * f 0
        | i + 1 => -f i - r⁻¹ * f (i + 1)) * ubBasis r j z := by
  have h1 : (fun z => r⁻¹ * TASEP.anchoredDifferenceInverse a g z) = fun z : ℤ =>
      ∑ i ∈ Finset.range N, f i * (ubBasis r (i + 1) (a + 1) - ubBasis r (i + 1) (z + 1)) := by
    refine TASEP.anchoredDifference_ext (a := a) ?_ fun w => ?_
    · simp [TASEP.anchoredDifferenceInverse_apply_anchor]
    · rw [← mul_sub, TASEP.anchoredDifferenceInverse_sub, hg, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_add_cancel]
      linear_combination f i * ub_basis_succ hr i w
  rw [congrFun h1 z, Finset.sum_range_succ']
  have h0 : ubBasis r 0 z = 1 := by simp [ubBasis, ubPolyChoose_zero]
  have hS : ∑ i ∈ Finset.range N, f i * ubBasis r i z =
      ∑ i ∈ Finset.range N, f (i + 1) * ubBasis r (i + 1) z + f 0 * ubBasis r 0 z := by
    have e1 := Finset.sum_range_succ' (fun i => f i * ubBasis r i z) N
    have e2 := Finset.sum_range_succ (fun i => f i * ubBasis r i z) N
    rw [hf, zero_mul, add_zero] at e2
    exact e2.symm.trans e1
  have h2 : ∑ i ∈ Finset.range N, f i * (ubBasis r (i + 1) (a + 1) - ubBasis r (i + 1) (z + 1)) =
      ∑ i ∈ Finset.range N, f i * ubBasis r (i + 1) (a + 1) -
        (∑ i ∈ Finset.range N, f i * ubBasis r (i + 1) z +
          r⁻¹ * ∑ i ∈ Finset.range N, f i * ubBasis r i z) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination f i * ub_basis_succ hr i z
  rw [h2, hS, h0]
  simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_assoc,
    ← Finset.mul_sum, mul_one]
  ring

/-- **Coefficients of the boundary polynomials.** For centers `a_i(n)` with `a_i(n)/r_n → X_i`, the
rescaled boundary polynomial has convergent coefficients in the basis `r^{−j} C(·, j)`, and the
limit is the iterated integral with barriers `X_i`. -/
theorem exists_boundary_coeff {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hr0 : ∀ n, 0 < r n)
    (c : ℕ → ℤ) (L : List ((ℕ → ℤ) × ℝ))
    (hL : ∀ p ∈ L, Tendsto (fun n => (p.1 n : ℝ) / r n) atTop (𝓝 p.2)) :
    ∃ (f : ℕ → ℕ → ℝ) (φ : ℕ → ℝ),
      (∀ n z, (2 : ℝ) ^ c n * (r n ^ L.length)⁻¹ *
        TASEP.boundaryPolynomial (L.map fun p => p.1 n) (c n) z =
          ∑ j ∈ Finset.range (L.length + 1), f n j * ubBasis (r n) j z) ∧
      (∀ n, f n (L.length + 1) = 0) ∧
      (∀ j, Tendsto (fun n => f n j) atTop (𝓝 (φ j))) ∧
      ubTaylor (L.length + 1) φ = ubIterated (L.map Prod.snd) := by
  induction L with
  | nil =>
    refine ⟨fun _ j => if j = 0 then 1 else 0, fun j => if j = 0 then 1 else 0, fun n z => ?_,
      fun n => by simp, fun j => tendsto_const_nhds, by simp [ubTaylor, ubIterated]⟩
    simp [TASEP.boundaryPolynomial, ubBasis, ubPolyChoose_zero,
      mul_inv_cancel₀ (zpow_ne_zero (c n) (two_ne_zero : (2 : ℝ) ≠ 0))]
  | cons p L ih =>
    obtain ⟨f, φ, h1, h2, h3, h4⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    set N := L.length + 1
    let F : ℕ → ℕ → ℝ := fun n j => match j with
      | 0 => ∑ i ∈ Finset.range N, f n i * ubBasis (r n) (i + 1) (p.1 n + 1) - (r n)⁻¹ * f n 0
      | i + 1 => if i < N then -f n i - (r n)⁻¹ * f n (i + 1) else 0
    let Φ : ℕ → ℝ := fun j => match j with
      | 0 => ∑ i ∈ Finset.range N, φ i * (((i + 1).factorial : ℝ)⁻¹ * p.2 ^ (i + 1))
      | i + 1 => if i < N then -φ i else 0
    have hinv : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
    have hp : Tendsto (fun n => ((p.1 n + 1 : ℤ) : ℝ) / r n) atTop (𝓝 p.2) := by
      have h := (hL p List.mem_cons_self).add hinv
      rw [add_zero] at h
      refine h.congr fun n => ?_
      push_cast
      ring
    refine ⟨F, Φ, fun n z => ?_, fun n => by simp [F, N], fun j => ?_, ?_⟩
    · have hs := ub_anchored_step (hr0 n) N (f n) (h2 n) (p.1 n)
        (fun z => (2 : ℝ) ^ c n * (r n ^ L.length)⁻¹ *
          TASEP.boundaryPolynomial (L.map fun p => p.1 n) (c n) z) (h1 n) z
      have hlin : TASEP.anchoredDifferenceInverse (p.1 n)
          (fun z => (2 : ℝ) ^ c n * (r n ^ L.length)⁻¹ *
            TASEP.boundaryPolynomial (L.map fun p => p.1 n) (c n) z) z =
          (2 : ℝ) ^ c n * (r n ^ L.length)⁻¹ *
            TASEP.boundaryPolynomial ((p :: L).map fun p => p.1 n) (c n) z := by
        rw [List.map_cons]
        change _ = _ * TASEP.anchoredDifferenceInverse (p.1 n)
          (TASEP.boundaryPolynomial (L.map fun p => p.1 n) (c n)) z
        unfold TASEP.anchoredDifferenceInverse
        split_ifs
        · rw [← Finset.mul_sum, mul_neg]
        · rw [← Finset.mul_sum]
      rw [hlin] at hs
      rw [List.length_cons, pow_succ, mul_inv, show (2 : ℝ) ^ c n * ((r n ^ L.length)⁻¹ * (r n)⁻¹) *
        TASEP.boundaryPolynomial ((p :: L).map fun p => p.1 n) (c n) z = (r n)⁻¹ *
          ((2 : ℝ) ^ c n * (r n ^ L.length)⁻¹ *
            TASEP.boundaryPolynomial ((p :: L).map fun p => p.1 n) (c n) z) by ring, hs]
      refine Finset.sum_congr rfl fun j hj => ?_
      cases j with
      | zero => rfl
      | succ i =>
        have hi : i < N := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj)
        simp only [F, hi, ite_true]
    · cases j with
      | zero =>
        have h := (tendsto_finsetSum (Finset.range N) fun i _ =>
          (h3 i).mul (tendsto_ubBasis hr hp (i + 1))).sub (hinv.mul (h3 0))
        simpa only [zero_mul, sub_zero] using h
      | succ i =>
        by_cases hi : i < N
        · simp only [F, Φ, hi, ite_true]
          simpa only [zero_mul, sub_zero] using (h3 i).neg.sub (hinv.mul (h3 (i + 1)))
        · simp only [F, Φ, hi, ite_false]
          exact tendsto_const_nhds
    · rw [List.map_cons, ubIterated, ← h4, ub_antideriv_taylor, List.length_cons, ubTaylor,
        Finset.sum_range_succ', sub_eq_neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Φ, Finset.mem_range.mp hi, ite_true, C_neg, neg_mul]
      · simp [Φ, eval_finsetSum]

end KPZIdentification.RBM.UniformBound

end
