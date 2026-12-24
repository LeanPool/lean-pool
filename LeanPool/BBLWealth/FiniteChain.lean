/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import LeanPool.BBLWealth.SpectralRadius
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# Finite irreducible stochastic matrices: stationary distribution and the Poisson equation

For an irreducible stochastic matrix `P` on a finite set `Z`:

* `exists_stationaryDist`: there is a stationary distribution `ϖ` with `ϖ ≫ 0`
  (from the Perron–Frobenius theorem).
* `eq_const_of_mulVec_eq`: the only solutions of `P φ = φ` are constants.
* `exists_poisson`: for every `f`, the Poisson equation `f - (ϖ·f) 1 = (I - P) φ` has a
  solution.
* `IsStationaryDist.unique`: the stationary distribution is unique.
-/

@[expose] public section

open Matrix Finset Module

namespace BBL

variable {Z : Type*} [Fintype Z]

/-- A stochastic matrix. -/
structure IsStochastic (P : Matrix Z Z ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  rowsum : ∀ i, ∑ j, P i j = 1

/-- `ϖ` is a stationary distribution of `P`. -/
structure IsStationaryDist (P : Matrix Z Z ℝ) (ϖ : Z → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ϖ i
  sum_eq : ∑ i, ϖ i = 1
  stationary : ϖ ᵥ* P = ϖ

namespace IsStochastic

variable {P : Matrix Z Z ℝ} (hP : IsStochastic P)
include hP

lemma mulVec_one : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext i; simp [mulVec, dotProduct, hP.rowsum i]

/-- **Stationary distribution.** An irreducible stochastic matrix has a stationary distribution
with positive entries. -/
theorem exists_stationaryDist [Nonempty Z] (hirr : P.IsIrreducible) :
    ∃ ϖ, IsStationaryDist P ϖ ∧ ∀ i, 0 < ϖ i := by
  obtain ⟨r, -, y, hy, heig⟩ := hirr.transpose.exists_mulVec_eq_smul
  rw [← vecMul_transpose, transpose_transpose] at heig
  have hS : 0 < ∑ i, y i := sum_pos (fun i _ => hy i) univ_nonempty
  -- `r = 1`, by summing the eigenvector equation
  have hr : r = 1 := by
    have h1 : ∑ j, (y ᵥ* P) j = ∑ i, y i := by
      simp only [vecMul, dotProduct]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, hP.rowsum i, mul_one]
    rw [heig] at h1
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h1
    have := mul_right_cancel₀ hS.ne' (h1.trans (one_mul _).symm)
    exact this
  refine ⟨fun i => y i / ∑ k, y k, ⟨fun i => (div_pos (hy i) hS).le, ?_, ?_⟩,
    fun i => div_pos (hy i) hS⟩
  · rw [← sum_div, div_self hS.ne']
  · have : (fun i => y i / ∑ k, y k) = (∑ k, y k)⁻¹ • y := by
      funext i; simp [div_eq_inv_mul]
    rw [this, smul_vecMul, heig, hr, one_smul]

/-- The only solutions of `P φ = φ` are constants. -/
theorem eq_const_of_mulVec_eq [Nonempty Z] (hirr : P.IsIrreducible) {φ : Z → ℝ}
    (hφ : P *ᵥ φ = φ) : ∃ c, φ = fun _ => c := by
  classical
  obtain ⟨i0, -, hmax⟩ := exists_max_image univ φ univ_nonempty
  refine ⟨φ i0, funext fun j => ?_⟩
  -- the set of maximizers is closed under transitions
  have hstep : ∀ i k, φ i = φ i0 → 0 < P i k → φ k = φ i0 := by
    intro i k hi hik
    have hrow : ∑ l, P i l * (φ i0 - φ l) = 0 := by
      have h := congrFun hφ i
      simp only [mulVec, dotProduct] at h
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP.rowsum i, one_mul, h, hi, sub_self]
    have hnn : ∀ l ∈ univ, 0 ≤ P i l * (φ i0 - φ l) := fun l _ =>
      mul_nonneg (hP.nonneg i l) (sub_nonneg.2 (hmax l (mem_univ l)))
    have := (sum_eq_zero_iff_of_nonneg hnn).1 hrow k (mem_univ k)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hik.ne'
    · linarith
  have hpow : ∀ n i k, φ i = φ i0 → 0 < (P ^ n) i k → φ k = φ i0 := by
    intro n
    induction n with
    | zero =>
      intro i k hi hik
      rw [pow_zero, Matrix.one_apply] at hik
      split_ifs at hik with h
      · rw [← h]; exact hi
      · exact absurd hik (lt_irrefl 0)
    | succ n ih =>
      intro i k hi hik
      rw [pow_succ, Matrix.mul_apply] at hik
      obtain ⟨l, -, hl⟩ : ∃ l ∈ univ, 0 < (P ^ n) i l * P l k := by
        by_contra hcon
        simp only [not_exists, not_and, not_lt] at hcon
        exact absurd hik (not_lt.2 (sum_nonpos hcon))
      have hl1 : 0 < (P ^ n) i l := lt_of_le_of_ne (pow_apply_nonneg hP.nonneg n i l)
        fun h => by rw [← h, zero_mul] at hl; exact lt_irrefl 0 hl
      have hl2 : 0 < P l k := lt_of_le_of_ne (hP.nonneg l k)
        fun h => by rw [← h, mul_zero] at hl; exact lt_irrefl 0 hl
      exact hstep l k (ih i l hi hl1) hl2
  obtain ⟨n, -, hn⟩ := (isIrreducible_iff_exists_pow_pos hP.nonneg).1 hirr i0 j
  exact hpow n i0 j rfl hn

end IsStochastic

/-- The linear functional `f ↦ ϖ · f`. -/
def dotL (ϖ : Z → ℝ) : (Z → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ϖ ⬝ᵥ f
  map_add' f g := dotProduct_add ϖ f g
  map_smul' c f := by simp [dotProduct_smul]

namespace IsStationaryDist

variable {P : Matrix Z Z ℝ} {ϖ : Z → ℝ} (hϖ : IsStationaryDist P ϖ)
include hϖ

lemma dotProduct_one : ϖ ⬝ᵥ (fun _ => (1 : ℝ)) = 1 := by
  simp [dotProduct, hϖ.sum_eq]

lemma dotProduct_sub_mulVec [DecidableEq Z] (φ : Z → ℝ) : ϖ ⬝ᵥ ((1 - P) *ᵥ φ) = 0 := by
  rw [dotProduct_mulVec, vecMul_sub, vecMul_one, hϖ.stationary, sub_self, zero_dotProduct]

/-- **Poisson equation.** For every `f` there is `φ` with `f i - ϖ·f = φ i - (P φ) i`. -/
theorem exists_poisson [Nonempty Z] (hP : IsStochastic P) (hirr : P.IsIrreducible)
    (f : Z → ℝ) : ∃ φ : Z → ℝ, ∀ i, f i - ϖ ⬝ᵥ f = φ i - (P *ᵥ φ) i := by
  classical
  set A := Matrix.mulVecLin (1 - P)
  -- the kernel of `I - P` is the line of constants
  have hker : LinearMap.ker A = Submodule.span ℝ {fun _ => (1 : ℝ)} := by
    ext φ
    simp only [LinearMap.mem_ker, A, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero,
      Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨c, rfl⟩ := hP.eq_const_of_mulVec_eq hirr h.symm
      exact ⟨c, funext fun _ => by simp⟩
    · rintro ⟨c, rfl⟩
      rw [mulVec_smul, hP.mulVec_one]
  have hone : (fun _ => (1 : ℝ)) ≠ 0 := fun h => by simpa using congrFun h (Classical.arbitrary Z)
  have hrank := LinearMap.finrank_range_add_finrank_ker A
  rw [hker, finrank_span_singleton hone, finrank_fintype_fun_eq_card] at hrank
  -- the range of `I - P` is the kernel of `ϖ`
  have hle : LinearMap.range A ≤ LinearMap.ker (dotL ϖ) := by
    rintro _ ⟨φ, rfl⟩
    exact hϖ.dotProduct_sub_mulVec φ
  have hne : LinearMap.ker (dotL ϖ) ≠ ⊤ := fun h => by
    have : (fun _ => (1 : ℝ)) ∈ LinearMap.ker (dotL ϖ) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    have h1 : dotL ϖ (fun _ => (1 : ℝ)) = 1 := hϖ.dotProduct_one
    rw [h1] at this
    exact one_ne_zero this
  have hlt := Submodule.finrank_lt hne
  rw [finrank_fintype_fun_eq_card] at hlt
  have hmono := Submodule.finrank_mono hle
  have heq : LinearMap.range A = LinearMap.ker (dotL ϖ) :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hmem : (fun i => f i - ϖ ⬝ᵥ f) ∈ LinearMap.ker (dotL ϖ) := by
    rw [LinearMap.mem_ker]
    change ϖ ⬝ᵥ (fun i => f i - ϖ ⬝ᵥ f) = 0
    have : (fun i => f i - ϖ ⬝ᵥ f) = f - (ϖ ⬝ᵥ f) • (fun _ => (1 : ℝ)) := by
      funext i; simp
    rw [this, dotProduct_sub, dotProduct_smul, hϖ.dotProduct_one, smul_eq_mul, mul_one, sub_self]
  rw [← heq] at hmem
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨φ, fun i => ?_⟩
  have := congrFun hφ i
  simp only [A, mulVecLin_apply, sub_mulVec, one_mulVec, Pi.sub_apply] at this
  exact this.symm

/-- **Uniqueness** of the stationary distribution of an irreducible stochastic matrix. -/
theorem unique [Nonempty Z] (hP : IsStochastic P) (hirr : P.IsIrreducible) {ϖ' : Z → ℝ}
    (hϖ' : IsStationaryDist P ϖ') : ϖ' = ϖ := by
  classical
  funext k
  set e : Z → ℝ := Pi.single k 1 with he
  obtain ⟨φ, hφ⟩ := hϖ.exists_poisson hP hirr e
  have h : (fun i => e i - ϖ ⬝ᵥ e) = (1 - P) *ᵥ φ := by
    funext i; rw [hφ i, sub_mulVec, one_mulVec, Pi.sub_apply]
  have h2 := hϖ'.dotProduct_sub_mulVec φ
  rw [← h] at h2
  have h3 : ϖ' ⬝ᵥ (fun i => e i - ϖ ⬝ᵥ e) =
      ϖ' k - ϖ k := by
    have : (fun i => e i - ϖ ⬝ᵥ e) =
        e - (ϖ ⬝ᵥ e) • (fun _ => (1 : ℝ)) := by
      funext i; simp
    rw [this, dotProduct_sub, dotProduct_smul, hϖ'.dotProduct_one, smul_eq_mul, mul_one,
      he, dotProduct_single, dotProduct_single, mul_one, mul_one]
  rw [h3] at h2
  linarith

/-- A stationary distribution of an irreducible stochastic matrix has positive entries. -/
theorem pos [Nonempty Z] (hP : IsStochastic P) (hirr : P.IsIrreducible) (i : Z) : 0 < ϖ i := by
  obtain ⟨ϖ', hϖ', hpos⟩ := hP.exists_stationaryDist hirr
  rw [hϖ'.unique hP hirr hϖ]
  exact hpos i

end IsStationaryDist

end BBL
