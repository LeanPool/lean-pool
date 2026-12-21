/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import LeanPool.BBLWealth.FiniteChain
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# The spectral radius of `P D` and the strict Jensen inequality (proof of Theorem 2)

Let `P` be an irreducible stochastic matrix, `G ≫ 0`, `D = diag(G)` and `λ = ρ(P D)`.

* `exists_pos_eigenvector_mul_diagonal`: there is `v ≫ 0` with `P D v = λ v` (Perron–Frobenius).
* `sum_log_lt_log_specRad`: if `P` has positive diagonal entries and `G` is nonconstant, then
  `∑_z ϖ(z) log G(z) < log λ`.
-/

@[expose] public section

open Matrix Finset Real

namespace BBL

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma mul_diagonal_nonneg {P : Matrix Z Z ℝ} (hP : ∀ i j, 0 ≤ P i j) {G : Z → ℝ}
    (hG : ∀ j, 0 < G j) (i j : Z) : 0 ≤ (P * diagonal G) i j := by
  rw [mul_diagonal]; exact mul_nonneg (hP i j) (hG j).le

lemma pow_mul_diagonal_ge {P : Matrix Z Z ℝ} (hP : ∀ i j, 0 ≤ P i j) {G : Z → ℝ} {m : ℝ}
    (hm : 0 < m) (hG : ∀ j, m ≤ G j) (k : ℕ) (i j : Z) :
    m ^ k * (P ^ k) i j ≤ ((P * diagonal G) ^ k) i j := by
  have hG0 : ∀ j, 0 < G j := fun j => lt_of_lt_of_le hm (hG j)
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ m, pow_succ P, pow_succ (P * diagonal G),
      Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [mul_diagonal]
    calc m ^ k * m * ((P ^ k) i l * P l j) = (m ^ k * (P ^ k) i l) * (P l j * m) := by ring
      _ ≤ ((P * diagonal G) ^ k) i l * (P l j * G j) :=
          mul_le_mul (ih l) (mul_le_mul_of_nonneg_left (hG j) (hP l j))
            (mul_nonneg (hP l j) hm.le)
            (pow_apply_nonneg (mul_diagonal_nonneg hP hG0) k i l)

lemma isIrreducible_mul_diagonal [Nonempty Z] {P : Matrix Z Z ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hirr : P.IsIrreducible) {G : Z → ℝ} (hG : ∀ j, 0 < G j) :
    (P * diagonal G).IsIrreducible := by
  set m := univ.inf' univ_nonempty G
  have hm : 0 < m := (lt_inf'_iff univ_nonempty).2 fun j _ => hG j
  have hmG : ∀ j, m ≤ G j := fun j => inf'_le _ (mem_univ j)
  rw [isIrreducible_iff_exists_pow_pos (mul_diagonal_nonneg hP hG)]
  intro i j
  obtain ⟨k, hk, hpos⟩ := (isIrreducible_iff_exists_pow_pos hP).1 hirr i j
  exact ⟨k, hk, lt_of_lt_of_le (mul_pos (pow_pos hm k) hpos)
    (pow_mul_diagonal_ge hP hm hmG k i j)⟩

/-- **Perron–Frobenius** for `P D`: a positive right eigenvector with eigenvalue `λ = ρ(P D)`. -/
theorem exists_pos_eigenvector_mul_diagonal [Nonempty Z] {P : Matrix Z Z ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hirr : P.IsIrreducible) {G : Z → ℝ} (hG : ∀ j, 0 < G j) :
    ∃ v : Z → ℝ, (∀ i, 0 < v i) ∧ (P * diagonal G) *ᵥ v = specRad (P * diagonal G) • v := by
  have hA := isIrreducible_mul_diagonal hP hirr hG
  obtain ⟨r, hr, v, hv, heig⟩ := hA.exists_mulVec_eq_smul
  have hrad := Matrix.spectralRadius_eq_of_mulVec_eq_smul hA.nonneg hv heig
  have h : specRad (P * diagonal G) = r := by
    unfold specRad
    rw [hrad, ENNReal.toReal_ofReal hr.le]
  exact ⟨v, hv, by simpa only [h] using heig⟩

/-- **Strict Jensen** step of Theorem 2: `∑ ϖ log G < log ρ(P D)` when `P` has positive diagonal
and `G` is nonconstant. -/
theorem sum_log_lt_log_specRad [Nonempty Z] {P : Matrix Z Z ℝ} (hP : IsStochastic P)
    (hirr : P.IsIrreducible) (hdiag : ∀ i, 0 < P i i) {G : Z → ℝ} (hG : ∀ j, 0 < G j)
    (hnc : ∃ i j, G i ≠ G j) {ϖ : Z → ℝ} (hϖ : IsStationaryDist P ϖ) :
    ∑ i, ϖ i * log (G i) < log (specRad (P * diagonal G)) := by
  obtain ⟨v, hv, heig⟩ := exists_pos_eigenvector_mul_diagonal hP.nonneg hirr hG
  set lam := specRad (P * diagonal G)
  have hrow : ∀ i, lam * v i = ∑ j, P i j * (G j * v j) := by
    intro i
    have := congrFun heig i
    simp only [mulVec, dotProduct, mul_diagonal, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact sum_congr rfl fun j _ => by ring
  have hGv : ∀ j, 0 < G j * v j := fun j => mul_pos (hG j) (hv j)
  have hlam : 0 < lam := by
    obtain ⟨i⟩ := ‹Nonempty Z›
    have h1 : P i i * (G i * v i) ≤ lam * v i := by
      rw [hrow i]
      exact single_le_sum (f := fun j => P i j * (G j * v j))
        (fun j _ => mul_nonneg (hP.nonneg i j) (hGv j).le) (mem_univ i)
    have h2 : 0 < P i i * (G i * v i) := mul_pos (hdiag i) (hGv i)
    by_contra h
    have : lam * v i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hv i).le
    linarith
  have hlog := strictConcaveOn_log_Ioi
  -- Jensen in each row
  have hmem : ∀ j ∈ (univ : Finset Z), G j * v j ∈ Set.Ioi (0 : ℝ) := fun j _ => hGv j
  have hweak : ∀ i, ∑ j, P i j * log (G j * v j) ≤ log (lam * v i) := by
    intro i
    have := hlog.concaveOn.le_map_sum (t := univ) (w := fun j => P i j) (p := fun j => G j * v j)
      (fun j _ => hP.nonneg i j) (hP.rowsum i) hmem
    simp only [smul_eq_mul] at this
    rw [hrow i]
    exact this
  -- strict inequality in some row
  have hstrict : ∃ i, ∑ j, P i j * log (G j * v j) < log (lam * v i) := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have hconst : ∀ i j, P i j ≠ 0 → G j * v j = G i * v i := by
      intro i j hij
      by_contra hne
      have := (hlog.lt_map_sum_iff_of_nonneg (t := univ) (w := fun j => P i j)
        (p := fun j => G j * v j) (fun j _ => hP.nonneg i j) (hP.rowsum i) hmem).2
        ⟨j, mem_univ j, i, mem_univ i, hij, (hdiag i).ne', hne⟩
      simp only [smul_eq_mul] at this
      rw [← hrow i] at this
      exact absurd (hcon i) (not_le.2 this)
    have hG_eq : ∀ i, G i = lam := by
      intro i
      have : lam * v i = G i * v i := by
        rw [hrow i]
        calc ∑ j, P i j * (G j * v j) = ∑ j, P i j * (G i * v i) := by
              refine sum_congr rfl fun j _ => ?_
              by_cases hij : P i j = 0
              · rw [hij, zero_mul, zero_mul]
              · rw [hconst i j hij]
          _ = G i * v i := by rw [← sum_mul, hP.rowsum i, one_mul]
      exact (mul_right_cancel₀ (hv i).ne' this).symm
    obtain ⟨i, j, hij⟩ := hnc
    exact hij ((hG_eq i).trans (hG_eq j).symm)
  obtain ⟨i0, hi0⟩ := hstrict
  have hϖpos := hϖ.pos hP hirr
  have hsum : ∑ i, ϖ i * ∑ j, P i j * log (G j * v j) < ∑ i, ϖ i * log (lam * v i) :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hweak i) (hϖ.nonneg i))
      ⟨i0, mem_univ i0, mul_lt_mul_of_pos_left hi0 (hϖpos i0)⟩
  have hL : ∑ i, ϖ i * ∑ j, P i j * log (G j * v j) =
      ∑ j, ϖ j * log (G j) + ∑ j, ϖ j * log (v j) := by
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ j, ∑ i, ϖ i * (P i j * log (G j * v j)) = ϖ j * log (G j * v j) := by
      intro j
      have h := congrFun hϖ.stationary j
      simp only [vecMul, dotProduct] at h
      rw [← h, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    simp only [this]
    simp only [Real.log_mul (hG _).ne' (hv _).ne', mul_add, sum_add_distrib]
  have hR : ∑ i, ϖ i * log (lam * v i) = log lam + ∑ j, ϖ j * log (v j) := by
    simp only [Real.log_mul hlam.ne' (hv _).ne', mul_add, sum_add_distrib, ← sum_mul,
      hϖ.sum_eq, one_mul]
  linarith

end BBL
