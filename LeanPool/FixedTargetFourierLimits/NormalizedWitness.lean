/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteSampleResidual
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-! Mahler normalization of the entire characteristic polynomial in Appendix A.2. -/

@[expose] public section

namespace C153.NormalizedWitness

open Matrix Polynomial

/-- The two root-product estimates in (A4), including all root multiplicities. -/
theorem monic_root_product_le (p : ℂ[X]) (hp : p.Monic) (B : ℝ)
    (hB : p.sum (fun _ a ↦ ‖a‖) ≤ B) :
    (p.roots.map (fun a ↦ max 1 ‖a‖)).prod ≤ B ∧
      (p.roots.map (fun a ↦ 1 + ‖a‖)).prod ≤ 2 ^ p.natDegree * B := by
  have hmax : (p.roots.map (fun a ↦ max 1 ‖a‖)).prod ≤ B :=
    (Polynomial.prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff
      (by simp [hp.leadingCoeff])).trans (p.mahlerMeasure_le_sum_norm_coeff.trans hB)
  have hcard : p.roots.card = p.natDegree :=
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  refine ⟨hmax, ?_⟩
  calc
    (p.roots.map (fun a ↦ 1 + ‖a‖)).prod ≤
        (p.roots.map (fun a ↦ 2 * max 1 ‖a‖)).prod := by
      apply Multiset.prod_map_le_prod_map₀
      · intro a _
        positivity
      · intro a _
        linarith [le_max_left 1 ‖a‖, le_max_right 1 ‖a‖]
    _ = 2 ^ p.natDegree * (p.roots.map (fun a ↦ max 1 ‖a‖)).prod := by
      rw [Multiset.prod_map_mul]
      simp [hcard]
    _ ≤ 2 ^ p.natDegree * B := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Shifting a generator by a scalar shifts every characteristic root by the
same amount, preserving multiplicities. -/
theorem charpoly_sub_scalar_roots {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (a : ℂ) :
    (A - Matrix.scalar (Fin q) a).charpoly.roots = A.charpoly.roots.map (· - a) := by
  rw [Matrix.charpoly_sub_scalar]
  simpa using Polynomial.roots_comp_C_mul_X_add_C A.charpoly 1 a isUnit_one

/-- Root normalization for the actual shifted matrix characteristic
polynomial, with the evident bound on its evaluated coefficient norm. -/
theorem shifted_root_product_le {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (a : ℂ) (B : ℝ)
    (hB : (A - Matrix.scalar (Fin q) a).charpoly.sum (fun _ c ↦ ‖c‖) ≤ B) :
    (A.charpoly.roots.map (fun lam ↦ max 1 ‖lam - a‖)).prod ≤ B ∧
      (A.charpoly.roots.map (fun lam ↦ 1 + ‖lam - a‖)).prod ≤ 2 ^ q * B := by
  have hprod := monic_root_product_le _ (Matrix.charpoly_monic _) B hB
  simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    charpoly_sub_scalar_roots, Multiset.map_map, Function.comp_def] using hprod

/-- The normalized determinant estimate once matrix exponential spectral
mapping is known for the entire root multiset, with multiplicities. -/
theorem normalized_eval_le_of_exp_roots {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
    (a v : ℂ) (B K : ℝ) (hB_pos : 0 < B) (hK : 0 ≤ K)
    (hB : (A - Matrix.scalar (Fin q) a).charpoly.sum (fun _ c ↦ ‖c‖) ≤ B)
    (hroot : ∀ lam ∈ A.charpoly.roots,
      ‖a + v - lam‖ ≤ K * ‖Complex.exp (a + v) - Complex.exp lam‖ * (1 + ‖lam - a‖))
    (hexp : (NormedSpace.exp A).charpoly.roots = A.charpoly.roots.map Complex.exp) :
    ‖(A - Matrix.scalar (Fin q) a).charpoly.eval v‖ / B ≤
      (2 * K) ^ q * ‖(Matrix.scalar (Fin q) (Complex.exp (a + v)) -
        NormedSpace.exp A).det‖ := by
  let M := NormedSpace.exp A
  let ell := a + v
  have hcard : A.charpoly.roots.card = q := by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots]
    simp
  have hshift :
      ‖(A - Matrix.scalar (Fin q) a).charpoly.eval v‖ =
        (A.charpoly.roots.map (fun lam ↦ ‖ell - lam‖)).prod := by
    rw [Matrix.charpoly_sub_scalar, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_comm v a]
    rw [(IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic
      (Matrix.charpoly_monic _) (a + v), Multiset.norm_prod, Multiset.map_map]
    rfl
  have heval :
      ‖(Matrix.scalar (Fin q) (Complex.exp ell) - M).det‖ =
        (A.charpoly.roots.map (fun lam ↦ ‖Complex.exp ell - Complex.exp lam‖)).prod := by
    rw [← Matrix.eval_charpoly,
      (IsAlgClosed.splits M.charpoly).eval_eq_prod_roots_of_monic
        (Matrix.charpoly_monic _) (Complex.exp ell),
      show M.charpoly.roots = _ from hexp, Multiset.norm_prod]
    simp only [Multiset.map_map, Function.comp_def]
  have hprod := (shifted_root_product_le A a B hB).2
  apply (div_le_iff₀ hB_pos).mpr
  rw [hshift, heval]
  calc
    (A.charpoly.roots.map (fun lam ↦ ‖ell - lam‖)).prod ≤
        (A.charpoly.roots.map (fun lam ↦
          K * ‖Complex.exp ell - Complex.exp lam‖ * (1 + ‖lam - a‖))).prod :=
      Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) hroot
    _ = K ^ q * (A.charpoly.roots.map (fun lam ↦
        ‖Complex.exp ell - Complex.exp lam‖)).prod *
        (A.charpoly.roots.map (fun lam ↦ 1 + ‖lam - a‖)).prod := by
      rw [Multiset.prod_map_mul, Multiset.prod_map_mul]
      simp [hcard]
    _ ≤ K ^ q * (A.charpoly.roots.map (fun lam ↦
        ‖Complex.exp ell - Complex.exp lam‖)).prod * (2 ^ q * B) :=
      mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (pow_nonneg hK _) (Multiset.prod_nonneg (by
          simp only [Multiset.mem_map, forall_exists_index, and_imp]
          rintro _ lam _ rfl
          exact norm_nonneg _)))
    _ = (2 * K) ^ q * (A.charpoly.roots.map (fun lam ↦
        ‖Complex.exp ell - Complex.exp lam‖)).prod * B := by
      rw [mul_pow]
      ring

end C153.NormalizedWitness
