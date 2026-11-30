/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import LeanPool.Hilbert16.Algebra.MvPolynomial.UnivariateLiftDegree
public import LeanPool.Hilbert16.Algebra.MvPolynomial.CoordinateProductDegree

/-! Exact concentration degrees, source §2.3 lines 219–227.
DAG node `G04D_ConcentrationDegrees`. -/

@[expose] public section

namespace Hilbert16.SamplingData

/-- The exact degrees of the source height products and concentration polynomial.
The height products are monic in the vertical coordinate with s and s + 1
linear factors, so their total degrees are s and s+1. For s≥2, the Chebyshev recurrence
gives degree s and leading coefficient 2^(s-1) for T_s; thus f=T_s/2 has leading
coefficient c=2^(s-2)≠0. A and B have total degree 2s, with the same x^(2s) term c²;
the added polynomial epsilon*R(Y) cannot cancel it. Each of A²+U_A² and B²+U_B²
has degree at most 4s (using 2s+2≤4s), and C²+X² has degree two. The product has
degree at most 8s+2. Specializing Y=0 gives first and second factors of univariate
degree 4s and leading coefficient c⁴, and a last factor X²+c₀². Their product has
degree 8s+2 and nonzero leading coefficient c⁸. Specialization cannot increase total
degree, proving the reverse inequality. Neither distinct heights nor positivity of
epsilon is needed for this calculation; the standing s≥2 suffices.
-/
theorem samplingConcentrationDegrees (s : ℕ) (hs : 2 ≤ s) :
    (Z s).totalDegree = 8 * s + 2 ∧ (heightProductA s).totalDegree = s ∧
      (heightProductB s).totalDegree = s + 1 := by
  classical
  have hUA : (heightProductA s).totalDegree = s := by
    simpa [heightProductA] using
      MvPolynomial.totalDegree_prod_X_sub_C (Finset.univ : Finset (Fin s))
      (1 : Fin 2) (d s)
  have hUB : (heightProductB s).totalDegree = s + 1 := by
    simpa [heightProductB] using
      MvPolynomial.totalDegree_prod_X_sub_C (Finset.univ : Finset (Fin (s + 1)))
      (1 : Fin 2) (e s)
  refine ⟨?_, hUA, hUB⟩
  have hT : (ChebyshevData.T s).natDegree = s := by
    simp [ChebyshevData.T, Polynomial.Chebyshev.natDegree_T]
  have hR : (ChebyshevData.R s).natDegree = 2 * s := by
    simp [ChebyshevData.R, Polynomial.natDegree_prod_of_monic,
      Polynomial.monic_X_sub_C]
  have hq : (qPolynomial s).totalDegree ≤ 2 * s := by
    apply (MvPolynomial.totalDegree_pow _ _).trans
    apply Nat.mul_le_mul_left
    apply (MvPolynomial.totalDegree_mul _ _).trans
    simpa [hT] using MvPolynomial.totalDegree_univariateLift_le (ChebyshevData.T s)
      (0 : Fin 2)
  have hA : (APolynomial s).totalDegree ≤ 2 * s := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_add _ _).trans
      exact max_le hq (by simp; omega)
    · simp
  have hB : (BPolynomial s).totalDegree ≤ 2 * s := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le hq
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · simp; omega
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        simpa [hR] using MvPolynomial.totalDegree_univariateLift_le (ChebyshevData.R s)
          (1 : Fin 2)
    · simp
  have hC : CPolynomial.totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    simp
  have hF : (APolynomial s ^ 2 + heightProductA s ^ 2).totalDegree ≤ 4 * s := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hG : (BPolynomial s ^ 2 + heightProductB s ^ 2).totalDegree ≤ 4 * s := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hK : (CPolynomial ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 2).totalDegree ≤ 2 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    · simp
  apply le_antisymm
  · unfold Z PerturbationFamily.concentrationPolynomial
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hFG := MvPolynomial.totalDegree_mul
      (APolynomial s ^ 2 + heightProductA s ^ 2) (BPolynomial s ^ 2 + heightProductB s ^ 2)
    omega
  -- Keep X and specialize Y to zero to witness the top degree.
  · let v : Fin 2 → Polynomial ℝ := fun i ↦ if i = 0 then Polynomial.X else 0
    let H := MvPolynomial.eval₂Hom Polynomial.C v
    have hv : ∀ i, (v i).natDegree ≤ 1 := by
      intro i
      dsimp [v]
      split_ifs <;> simp
    have hc : H.comp MvPolynomial.C = Polynomial.C := by
      ext a
      simp [H]
    have heval (P : Polynomial ℝ) (i : Fin 2) :
        H (P.eval₂ MvPolynomial.C (MvPolynomial.X i)) = P.eval₂ Polynomial.C (v i) := by
      rw [Polynomial.hom_eval₂, hc]
      simp [H]
    let Q : Polynomial ℝ := (Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2
    have hQ : Q.natDegree = 2 * s := by
      dsimp [Q]
      rw [Polynomial.natDegree_pow,
        Polynomial.natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0), hT]
    have hHq : H (qPolynomial s) = Q := by
      simp only [qPolynomial, map_pow, map_mul, heval]
      simp [H, v, Q]
    have hHA : H (APolynomial s) = Q - 1 := by
      simp only [APolynomial, map_sub, map_add, map_pow, map_one, hHq]
      simp [H, v]
    have hHB : H (BPolynomial s) =
        Q + Polynomial.C (ChebyshevData.epsilon s * (ChebyshevData.R s).eval 0) - 1 := by
      simp only [BPolynomial, map_sub, map_add, map_mul, map_pow, map_one, heval, hHq]
      simp [H, v, Polynomial.coeff_zero_eq_eval_zero]
    have hHUA : H (heightProductA s) = Polynomial.C (∏ i : Fin s, -d s i) := by
      simp [heightProductA, H, v, ← map_neg, ← map_prod]
    have hHUB : H (heightProductB s) = Polynomial.C (∏ i : Fin (s + 1), -e s i) := by
      simp [heightProductB, H, v, ← map_neg, ← map_prod]
    have hHF : (H (APolynomial s ^ 2 + heightProductA s ^ 2)).natDegree = 4 * s := by
      simp only [map_add, map_pow, hHA, hHUA]
      simp only [← Polynomial.C_pow,
        Polynomial.natDegree_add_C, Polynomial.natDegree_pow, ← Polynomial.C_1,
        Polynomial.natDegree_sub_C, hQ]
      omega
    have hHG : (H (BPolynomial s ^ 2 + heightProductB s ^ 2)).natDegree = 4 * s := by
      simp only [map_add, map_pow, hHB, hHUB]
      simp only [← Polynomial.C_pow,
        Polynomial.natDegree_add_C, Polynomial.natDegree_pow, ← Polynomial.C_1,
        Polynomial.natDegree_sub_C, hQ]
      omega
    have hHK : (H (CPolynomial ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 2)).natDegree = 2 := by
      simp only [map_add, map_pow]
      simp only [CPolynomial, map_sub, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', H, v, ite_true, ite_false, one_ne_zero,
        sub_zero]
      rw [← Polynomial.C_pow]
      simp only [Polynomial.natDegree_C_add, Polynomial.natDegree_pow, Polynomial.natDegree_X,
        mul_one]
    have hFn : H (APolynomial s ^ 2 + heightProductA s ^ 2) ≠ 0 := by
      intro h
      simp [h] at hHF
      omega
    have hGn : H (BPolynomial s ^ 2 + heightProductB s ^ 2) ≠ 0 := by
      intro h
      simp [h] at hHG
      omega
    have hKn : H (CPolynomial ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 2) ≠ 0 := by
      intro h
      simp [h] at hHK
    have hHZ : (H (Z s)).natDegree = 8 * s + 2 := by
      simp only [Z, PerturbationFamily.concentrationPolynomial, map_mul,
        Polynomial.natDegree_mul (mul_ne_zero hFn hGn) hKn,
        Polynomial.natDegree_mul hFn hGn, hHF, hHG, hHK]
      omega
    rw [← hHZ]
    exact MvPolynomial.natDegree_eval₂_le_totalDegree (Z s) v hv

end Hilbert16.SamplingData
