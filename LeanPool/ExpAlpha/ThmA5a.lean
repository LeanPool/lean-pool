/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmA4

/-!
# Theorem A, part 5a: n(α), the final arithmetic, facts on the conjugates.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha

open Classical in
/-- the coefficient vector of `E_k`: `β ↦ #{k-subsets of the conjugates with sum β}` -/
noncomputable def cvec (p : ℚ[X]) (k : ℕ) : BK p → ℚ :=
  fun β => (Multiset.count (β : p.SplittingField) (Mk p k) : ℚ)

/-- `n(α)`: the rank over `ℚ` of the coefficient vectors of `E_0, …, E_d` -/
noncomputable def nA (α : ℝ) : ℕ :=
  finrank ℚ (Submodule.span ℚ (Set.range
    (fun k : Fin ((minpoly ℚ α).natDegree + 1) => cvec (minpoly ℚ α) k)))

theorem card_aroots_complex (p : ℚ[X]) : Multiset.card (p.aroots ℂ) = p.natDegree := by
  classical
  rw [aroots_def, splits_iff_card_roots.mp (IsAlgClosed.splits _), natDegree_map]

theorem card_rootsK (p : ℚ[X]) : Multiset.card (rootsK p) = p.natDegree := by
  classical
  unfold rootsK
  rw [aroots_def, splits_iff_card_roots.mp (SplittingField.splits p), natDegree_map]

theorem sum_cvec (p : ℚ[X]) (k : ℕ) :
    ∑ β : BK p, cvec p k β = ((p.natDegree.choose k : ℕ) : ℚ) := by
  classical
  unfold cvec
  rw [← Nat.cast_sum, sum_count_eq_card (Mk p k) (BK p) (Mk_sub p k), card_Mk, card_rootsK]

theorem mem_aroots_complex (α : ℝ) (hα : IsIntegral ℚ α) :
    (α : ℂ) ∈ (minpoly ℚ α).aroots ℂ := by
  classical
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero hα, ?_⟩
  change aeval (algebraMap ℝ ℂ α) (minpoly ℚ α) = 0
  rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]

theorem le_sum_of_mem (m : Multiset ℝ) : (∀ x ∈ m, 0 ≤ x) → ∀ x ∈ m, x ≤ m.sum := by
  classical
  refine Multiset.induction_on m ?_ ?_
  · intro _ x hx
    exact absurd hx (Multiset.notMem_zero x)
  · intro a s ih h0 x hx
    rw [Multiset.sum_cons]
    have ha : 0 ≤ a := h0 a (Multiset.mem_cons_self a s)
    have hs : 0 ≤ s.sum := Multiset.sum_nonneg (fun y hy => h0 y (Multiset.mem_cons_of_mem hy))
    rcases Multiset.mem_cons.mp hx with h | h
    · rw [h]
      linarith
    · have := ih (fun y hy => h0 y (Multiset.mem_cons_of_mem hy)) x h
      linarith

/-- the final arithmetic: from the measure of the linear form to the exponent `d n + ε` -/
theorem final_arith (d n : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (hn : 1 ≤ n)
    (C Cz Lr U1 C3 : ℝ) (hC : 0 < C) (hCz : 1 ≤ Cz) (hL : 1 ≤ Lr) (hU1 : 1 ≤ U1) (hC3 : 1 ≤ C3) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ Q X G : ℝ, 1 ≤ Q → 1 ≤ X → X ≤ C3 * Q → 0 ≤ G →
      C * (Cz * X ^ d) ^ (-((n : ℝ) - 1 + ε / d)) ≤ Lr * (G * (X * U1) ^ (d - 1)) →
      c2 / Q ^ ((((d * n : ℕ)) : ℝ) + ε) ≤ G / Q := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (n : ℝ) - 1 + ε / d := ⟨_, rfl⟩
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd0' : (d : ℝ) ≠ 0 := hd0.ne'
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : 0 ≤ s := by
    rw [hs]
    have := div_pos hε hd0
    linarith
  have hC30 : 0 < C3 := by linarith
  have hCz0 : 0 < Cz := by linarith
  have hU10 : 0 < U1 := by linarith
  have hL0 : 0 < Lr := by linarith
  have hm1 : 0 < (Cz * C3 ^ d) ^ (-s) :=
    Real.rpow_pos_of_pos (mul_pos hCz0 (pow_pos hC30 d)) _
  have hm2 : 0 < (C3 * U1) ^ (d - 1) := pow_pos (mul_pos hC30 hU10) _
  refine ⟨C * (Cz * C3 ^ d) ^ (-s) / (Lr * (C3 * U1) ^ (d - 1)),
    div_pos (mul_pos hC hm1) (mul_pos hL0 hm2), ?_⟩
  intro Q X G hQ hX hXQ hG hyp
  rw [← hs] at hyp
  have hQ0 : 0 < Q := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Q ^ ((d : ℝ) * s) := ⟨_, rfl⟩
  have hapos : 0 < a := by
    rw [ha]
    exact Real.rpow_pos_of_pos hQ0 _
  obtain ⟨bq, hbq⟩ : ∃ bq : ℝ, bq = Q ^ (d - 1) := ⟨_, rfl⟩
  have hbqpos : 0 < bq := by
    rw [hbq]
    exact pow_pos hQ0 _
  have F1 : (Cz * (C3 * Q) ^ d) ^ (-s) = (Cz * C3 ^ d) ^ (-s) * a⁻¹ := by
    have e1 : Cz * (C3 * Q) ^ d = (Cz * C3 ^ d) * Q ^ d := by
      rw [mul_pow]
      ring
    have e2 : (Q ^ d) ^ (-s) = a⁻¹ := by
      rw [ha, ← Real.rpow_natCast Q d, ← Real.rpow_mul hQ0.le, ← Real.rpow_neg hQ0.le]
      congr 1
      ring
    rw [e1, Real.mul_rpow (mul_nonneg hCz0.le (pow_nonneg hC30.le d)) (pow_nonneg hQ0.le d), e2]
  have F2 : (C3 * Q * U1) ^ (d - 1) = (C3 * U1) ^ (d - 1) * bq := by
    rw [hbq, ← mul_pow]
    congr 1
    ring
  have F3 : Q ^ ((((d * n : ℕ)) : ℝ) + ε) = a * (bq * Q) := by
    have e3 : (((d * n : ℕ)) : ℝ) + ε = (d : ℝ) * s + ((d : ℕ) : ℝ) := by
      rw [hs]
      push_cast
      field_simp
      ring
    have e4 : bq * Q = Q ^ d := by
      rw [hbq, ← pow_succ]
      congr 1
      omega
    rw [e3, Real.rpow_add hQ0, Real.rpow_natCast, ← ha, e4]
  have hXd : Cz * X ^ d ≤ Cz * (C3 * Q) ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0.le hXQ d) hCz0.le
  have I1 : (Cz * (C3 * Q) ^ d) ^ (-s) ≤ (Cz * X ^ d) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hCz0 (pow_pos hX0 d)) hXd (by linarith)
  have I2 : (X * U1) ^ (d - 1) ≤ (C3 * Q * U1) ^ (d - 1) :=
    pow_le_pow_left₀ (mul_nonneg hX0.le hU10.le) (mul_le_mul_of_nonneg_right hXQ hU10.le) _
  have h1 : C * ((Cz * C3 ^ d) ^ (-s) * a⁻¹) ≤ Lr * (G * ((C3 * U1) ^ (d - 1) * bq)) := by
    rw [← F1, ← F2]
    calc C * (Cz * (C3 * Q) ^ d) ^ (-s) ≤ C * (Cz * X ^ d) ^ (-s) :=
          mul_le_mul_of_nonneg_left I1 hC.le
      _ ≤ Lr * (G * (X * U1) ^ (d - 1)) := hyp
      _ ≤ Lr * (G * (C3 * Q * U1) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left I2 hG) hL0.le
  obtain ⟨m1, hm1d⟩ : ∃ m1 : ℝ, m1 = (Cz * C3 ^ d) ^ (-s) := ⟨_, rfl⟩
  obtain ⟨m2, hm2d⟩ : ∃ m2 : ℝ, m2 = (C3 * U1) ^ (d - 1) := ⟨_, rfl⟩
  rw [← hm1d, ← hm2d] at h1
  rw [← hm1d] at hm1
  rw [← hm2d] at hm2
  rw [← hm1d, ← hm2d]
  have hZ : 0 < Lr * m2 * (a * bq) := mul_pos (mul_pos hL0 hm2) (mul_pos hapos hbqpos)
  have key : C * m1 ≤ G * (Lr * m2 * (a * bq)) := by
    have h2 := mul_le_mul_of_nonneg_right h1 hapos.le
    have e5 : C * (m1 * a⁻¹) * a = C * m1 := by
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hapos.ne', mul_one]
    rw [e5] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  rw [F3]
  calc C * m1 / (Lr * m2) / (a * (bq * Q)) = C * m1 / (Lr * m2 * (a * bq)) / Q := by
        rw [div_div, div_div]
        congr 1
        ring
    _ ≤ G * (Lr * m2 * (a * bq)) / (Lr * m2 * (a * bq)) / Q :=
        div_le_div₀ (div_nonneg (mul_nonneg hG hZ.le) hZ.le)
          (div_le_div₀ (mul_nonneg hG hZ.le) key hZ le_rfl) hQ0 le_rfl
    _ = G / Q := by rw [mul_div_assoc, div_self hZ.ne', mul_one]

end ExpAlpha
