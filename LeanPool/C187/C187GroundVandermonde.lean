/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AdditiveNodalCount
public import LeanPool.C187.C187HermiteBasis
public import LeanPool.C187.C187SignedOccupationWavefunction

/-! Exact ground determinants and the printed zero-coupling Slater formula. -/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped Nat

namespace C187.PassB

private def normalization (ω : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt ω) / Real.sqrt ((j ! : ℝ) * Real.sqrt Real.pi)

private theorem normalizedHermiteOrbital_formula (ω : ℝ) (j : ℕ) (x : ℝ) :
    normalizedHermiteOrbital ω j x = normalization ω j *
      (aeval (Real.sqrt (2 * ω) * x) (hermite j) * Real.exp (-ω / 2 * x ^ 2)) := rfl

private theorem normalizedHermiteOrbital_zero (ω : ℝ) (hω : 0 < ω) (x : ℝ) :
    normalizedHermiteOrbital ω 0 x = transverseOscillatorOrbital ω x := by
  rw [normalizedHermiteOrbital_formula, transverseOscillatorOrbital]
  simp only [hermite_zero, map_one, one_mul, normalization, Nat.factorial_zero,
    Nat.cast_one]
  have hs (z : ℝ) (hz : 0 ≤ z) :
      Real.sqrt (Real.sqrt z) = z ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hz]
    congr 1
    norm_num
  rw [hs ω hω.le, hs Real.pi Real.pi_pos.le, Real.div_rpow hω.le Real.pi_pos.le]
  congr 2
  ring

private def longitudinalScale (ω : ℝ) (n : ℕ) : ℝ :=
  (∏ j : Fin n, normalization ω j) * ∏ j : Fin n, (Real.sqrt (2 * ω)) ^ (j : ℕ)

private theorem longitudinalScale_pos (ω : ℝ) (hω : 0 < ω) (n : ℕ) :
    0 < longitudinalScale ω n := by
  unfold longitudinalScale
  refine mul_pos (Finset.prod_pos fun j _ ↦ ?_) (Finset.prod_pos fun j _ ↦ ?_)
  · unfold normalization
    positivity
  · positivity

private theorem vandermonde_scale_det {n : ℕ} (v : Fin n → ℝ) (a : ℝ) :
    (Matrix.vandermonde fun i ↦ a * v i).det =
      (Matrix.vandermonde v).det * ∏ j : Fin n, a ^ (j : ℕ) := by
  have hM : Matrix.vandermonde (fun i ↦ a * v i) =
      Matrix.vandermonde v * Matrix.diagonal (fun j : Fin n ↦ a ^ (j : ℕ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp [Matrix.vandermonde, mul_pow, mul_comm]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal]

private theorem det_realHermiteEvaluations {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ (aeval (v i) (hermite j) : ℝ)).det =
      (Matrix.vandermonde v).det := by
  let p (j : Fin n) : ℝ[X] := (hermite j).map (algebraMap ℤ ℝ)
  have hdeg (j : Fin n) : (p j).natDegree = j := by
    unfold p
    rw [natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℝ)),
      natDegree_hermite]
  have hm (j : Fin n) : (p j).Monic := (hermite_monic j).map _
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v p hdeg hm]
  congr 1
  ext i j
  exact (Polynomial.eval_map_algebraMap (hermite j) (v i)).symm

private theorem normalizedHermite_det {n : ℕ} (ω : ℝ) (v : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ normalizedHermiteOrbital ω j (v i)).det =
      longitudinalScale ω n * Real.exp (-ω * (∑ i, (v i) ^ 2) / 2) *
        (Matrix.vandermonde v).det := by
  let a := Real.sqrt (2 * ω)
  let D := Matrix.diagonal (fun i : Fin n ↦ Real.exp (-ω / 2 * (v i) ^ 2))
  let H := Matrix.of (fun i j : Fin n ↦ (aeval (a * v i) (hermite j) : ℝ))
  let K := Matrix.diagonal (fun i : Fin n ↦ normalization ω i)
  have hmat : (Matrix.of fun i j : Fin n ↦ normalizedHermiteOrbital ω j (v i)) =
      D * H * K := by
    ext i j
    rw [Matrix.of_apply, normalizedHermiteOrbital_formula]
    simp only [D, K, Matrix.mul_diagonal, Matrix.diagonal_mul, H, Matrix.of_apply, a]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul]
  change (Matrix.diagonal _).det * (Matrix.of _).det * (Matrix.diagonal _).det = _
  rw [Matrix.det_diagonal, Matrix.det_diagonal, det_realHermiteEvaluations, vandermonde_scale_det]
  have he : (∏ i : Fin n, Real.exp (-ω / 2 * (v i) ^ 2)) =
      Real.exp (-ω * (∑ i, (v i) ^ 2) / 2) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  rw [he]
  unfold longitudinalScale a
  ring

/-- Scalar Hermite orbitals placed in the actual longitudinal and transverse coordinates. -/
private def trapHermiteOrbital (ωx ωy : ℝ) (j : Fin 2) (n : ℕ) (x : ℝ) : ℝ :=
  normalizedHermiteOrbital (if j = 0 then ωx else ωy) n x

private theorem occupationTensor_ground_permute (ωx ωy : ℝ) {N M : ℕ}
    (p : SpeciesPermutations N M) (x : Configuration N M) :
    occupationTensor (trapHermiteOrbital ωx ωy) (groundOccupation N M ∘ particleRelabel p) x =
      ((∏ i : Fin N, normalizedHermiteOrbital ωx (p.1 i) (longitudinalFirst x i)) *
        ∏ i : Fin N, normalizedHermiteOrbital ωy 0 (x (Fin.castAdd M i, 1))) *
      ((∏ i : Fin M, normalizedHermiteOrbital ωx (p.2 i) (longitudinalSecond x i)) *
        ∏ i : Fin M, normalizedHermiteOrbital ωy 0 (x (Fin.natAdd N i, 1))) := by
  unfold occupationTensor coordinateProduct
  rw [Fintype.prod_prod_type, Fin.prod_univ_add]
  simp_rw [Fin.prod_univ_two]
  have hleft (i : Fin N) : particleRelabel p (Fin.castAdd M i) = Fin.castAdd M (p.1 i) := by
    simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
  have hright (i : Fin M) : particleRelabel p (Fin.natAdd N i) = Fin.natAdd N (p.2 i) := by
    simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hi := firstOccupation_ground N M (p.1 i)
    change groundOccupation N M (Fin.castAdd M (p.1 i)) = _ at hi
    change normalizedHermiteOrbital ωx ((groundOccupation N M (particleRelabel p
        (Fin.castAdd M i))).1) (x (Fin.castAdd M i, 0)) *
      normalizedHermiteOrbital ωy ((groundOccupation N M (particleRelabel p
        (Fin.castAdd M i))).2) (x (Fin.castAdd M i, 1)) = _
    rw [hleft, hi]
    rfl
  · apply Finset.prod_congr rfl
    intro i _
    have hi := secondOccupation_ground N M (p.2 i)
    change groundOccupation N M (Fin.natAdd N (p.2 i)) = _ at hi
    change normalizedHermiteOrbital ωx ((groundOccupation N M (particleRelabel p
        (Fin.natAdd N i))).1) (x (Fin.natAdd N i, 0)) *
      normalizedHermiteOrbital ωy ((groundOccupation N M (particleRelabel p
        (Fin.natAdd N i))).2) (x (Fin.natAdd N i, 1)) = _
    rw [hright, hi]
    rfl

private theorem signedOccupationWavefunction_ground_det (ωx ωy : ℝ) {N M : ℕ}
    (x : Configuration N M) :
    signedOccupationWavefunction (trapHermiteOrbital ωx ωy) (groundOccupation N M) x =
      ((Matrix.of fun i j : Fin N ↦ normalizedHermiteOrbital ωx j (longitudinalFirst x i)).det *
        ∏ i : Fin N, normalizedHermiteOrbital ωy 0 (x (Fin.castAdd M i, 1))) *
      ((Matrix.of fun i j : Fin M ↦ normalizedHermiteOrbital ωx j (longitudinalSecond x i)).det *
        ∏ i : Fin M, normalizedHermiteOrbital ωy 0 (x (Fin.natAdd N i, 1))) := by
  rw [signedOccupationWavefunction_eq_sum]
  simp_rw [occupationTensor_ground_permute]
  rw [Fintype.sum_prod_type]
  let A := Matrix.of fun i j : Fin N ↦ normalizedHermiteOrbital ωx j (longitudinalFirst x i)
  let B := Matrix.of fun i j : Fin M ↦ normalizedHermiteOrbital ωx j (longitudinalSecond x i)
  let T := ∏ i : Fin N, normalizedHermiteOrbital ωy 0 (x (Fin.castAdd M i, 1))
  let U := ∏ i : Fin M, normalizedHermiteOrbital ωy 0 (x (Fin.natAdd N i, 1))
  let D₁ (p : Equiv.Perm (Fin N)) :=
    ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ i : Fin N, A i (p i)
  let D₂ (q : Equiv.Perm (Fin M)) :=
    ((Equiv.Perm.sign q : ℤ) : ℝ) * ∏ i : Fin M, B i (q i)
  have h₁ : (∑ p, D₁ p) = A.det := by
    rw [Matrix.det_apply']
    apply Fintype.sum_equiv (Equiv.inv _)
    intro p
    rw [show ((Equiv.Perm.sign (Equiv.inv (Equiv.Perm (Fin N)) p) : ℤ) : ℝ) =
      ((Equiv.Perm.sign p : ℤ) : ℝ) by simp]
    unfold D₁
    congr 1
    exact Fintype.prod_equiv p _ _ (fun i ↦ by simp)
  have h₂ : (∑ q, D₂ q) = B.det := by
    rw [Matrix.det_apply']
    apply Fintype.sum_equiv (Equiv.inv _)
    intro q
    rw [show ((Equiv.Perm.sign (Equiv.inv (Equiv.Perm (Fin M)) q) : ℤ) : ℝ) =
      ((Equiv.Perm.sign q : ℤ) : ℝ) by simp]
    unfold D₂
    congr 1
    exact Fintype.prod_equiv q _ _ (fun i ↦ by simp)
  calc
    _ = ∑ p, ∑ q, (D₁ p * T) * (D₂ q * U) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      simp only [permutationSign, Units.val_mul, Int.cast_mul, D₁, D₂, A, B, T, U, Matrix.of_apply]
      ring
    _ = ((∑ p, D₁ p) * T) * ((∑ q, D₂ q) * U) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by rw [h₁, h₂]

private theorem longitudinalScale_eq_printed {n : ℕ} (hn : 1 ≤ n) (ω : ℝ) (hω : 0 < ω) :
    longitudinalScale ω n = Real.sqrt (n ! : ℝ) * oscillatorSlaterConstant ω n := by
  have h₁ (j : Fin n) : normalization ω j ^ 2 =
      Real.sqrt (ω / Real.pi) / ((j : ℕ)! : ℝ) := by
    unfold normalization
    rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg ω), Real.sq_sqrt (by positivity),
      Real.sqrt_div hω.le, div_div, mul_comm (Real.sqrt Real.pi)]
  have h₂ (j : Fin n) : ((Real.sqrt (2 * ω)) ^ (j : ℕ)) ^ 2 = (2 * ω) ^ (j : ℕ) := by
    rw [← pow_mul, Nat.mul_comm (j : ℕ) 2, pow_mul, Real.sq_sqrt (by positivity)]
  have hsum : ((∑ i : Fin n, (i : ℕ) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h := Finset.sum_range_id_mul_two n
    rw [← Fin.sum_univ_eq_sum_range] at h
    have hcast : ((∑ i : Fin n, (i : ℕ) : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
      have hr := congrArg (fun k : ℕ ↦ (k : ℝ)) h
      push_cast [Nat.cast_sub hn] at hr
      push_cast
      exact hr
    linarith
  have hp : Real.sqrt (ω / Real.pi) ^ n = (ω / Real.pi) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  have hwpos : 0 ≤ (ω / Real.pi) ^ ((n : ℝ) / 2) *
      (2 * ω) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) /
      ((n ! : ℝ) * ∏ j : Fin n, ((j : ℕ)! : ℝ)) := by positivity
  have hfact : (n ! : ℝ) ≠ 0 := by positivity
  have hprod : (∏ j : Fin n, ((j : ℕ)! : ℝ)) ≠ 0 := by positivity
  apply (sq_eq_sq₀ (longitudinalScale_pos ω hω n).le (by
    unfold oscillatorSlaterConstant
    positivity)).1
  rw [longitudinalScale, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  simp_rw [h₁, h₂]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp,
    Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast, hsum]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), oscillatorSlaterConstant, Real.sq_sqrt hwpos]
  field_simp [hfact, hprod]

/-- The native normalized Hermite Slater state has exactly the printed positive normalization. -/
theorem signedOccupationWavefunction_ground_eq {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (x : Configuration N M) :
    signedOccupationWavefunction
        (fun j n ↦ normalizedHermiteOrbital (if j = 0 then ωx else ωy) n)
        (groundOccupation N M) x =
      Real.sqrt (Fintype.card (SpeciesPermutations N M) : ℝ) * zeroCouplingWavefunction ωx ωy
          x := by
  change signedOccupationWavefunction (trapHermiteOrbital ωx ωy) (groundOccupation N M) x = _
  rw [signedOccupationWavefunction_ground_det, normalizedHermite_det, normalizedHermite_det,
    longitudinalScale_eq_printed hN ωx hx, longitudinalScale_eq_printed hM ωx hx]
  simp_rw [normalizedHermiteOrbital_zero ωy hy]
  rw [zeroCouplingWavefunction]
  have hcard : (Fintype.card (SpeciesPermutations N M) : ℝ) = (N ! : ℝ) * (M ! : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_perm]
  rw [hcard, Real.sqrt_mul (by positivity)]
  unfold oscillatorSlater trapAxis
  ring

/-- The printed wavefunction is the representative of the normalized occupation sum. -/
theorem normalizedGroundOccupationSum_ae {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (hc : ∀ j : Fin 2, ∀ n, Continuous (normalizedHermiteOrbital (if j = 0 then ωx else ωy) n))
    (hf : ∀ j : Fin 2, ∀ n, MemLp (normalizedHermiteOrbital (if j = 0 then ωx else ωy) n)
      2 volume) :
    (⇑((Real.sqrt (Fintype.card (SpeciesPermutations N M) : ℝ))⁻¹ •
      signedOccupationSum (N := N) (M := M) hc hf (groundOccupation N M))) =ᵐ[volume]
      zeroCouplingWavefunction ωx ωy := by
  let c := Real.sqrt (Fintype.card (SpeciesPermutations N M) : ℝ)
  let u := signedOccupationSum (N := N) (M := M) hc hf (groundOccupation N M)
  have hc₀ : c ≠ 0 := by unfold c; positivity
  filter_upwards [Lp.coeFn_smul c⁻¹ u, signedOccupationSum_ae hc hf (groundOccupation N M)]
    with x h₁ h₂
  change (c⁻¹ • u) x = c⁻¹ * u x at h₁
  change u x = _ at h₂
  change (c⁻¹ • u) x = _
  rw [h₁, h₂, signedOccupationWavefunction_ground_eq hN hM hx hy, ← mul_assoc,
    inv_mul_cancel₀ hc₀, one_mul]


end C187.PassB

namespace C187.PassB

/-- The one-population ground Slater factor as its exact normalized
matrix of occupied Hermite orbitals. Rows are particle slots. -/
theorem oscillatorSlater_eq_occupied_determinant {n : ℕ} (hn : 1 ≤ n)
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (x y : Fin n → ℝ) :
    oscillatorSlater ωx ωy x y =
      (Real.sqrt (n ! : ℝ))⁻¹ *
        (Matrix.of fun i j : Fin n =>
          normalizedHermiteOrbital ωx j (x i) * normalizedHermiteOrbital ωy 0 (y i)).det := by
  let D := Matrix.diagonal (fun i : Fin n => normalizedHermiteOrbital ωy 0 (y i))
  let H := Matrix.of (fun i j : Fin n => normalizedHermiteOrbital ωx j (x i))
  have hMat : (Matrix.of fun i j : Fin n =>
      normalizedHermiteOrbital ωx j (x i) * normalizedHermiteOrbital ωy 0 (y i)) = D * H := by
    ext i j
    simp only [D, H, Matrix.diagonal_mul, Matrix.of_apply]
    exact mul_comm _ _
  rw [hMat, Matrix.det_mul, normalizedHermite_det, longitudinalScale_eq_printed hn ωx hx]
  simp only [D, Matrix.det_diagonal, normalizedHermiteOrbital_zero ωy hy]
  unfold oscillatorSlater
  have h : Real.sqrt (n ! : ℝ) ≠ 0 := by positivity
  calc
    _ = Real.sqrt (n ! : ℝ) * (Real.sqrt (n ! : ℝ))⁻¹ *
        (oscillatorSlaterConstant ωx n * Real.exp (-ωx * (∑ i, (x i) ^ 2) / 2) *
          (Matrix.vandermonde x).det * ∏ i, transverseOscillatorOrbital ωy (y i)) := by
      rw [mul_inv_cancel₀ h, one_mul]
    _ = _ := by ring

theorem normalizedHermiteOrbital_ground_eq_transverse (ω : ℝ) (hω : 0 < ω) (x : ℝ) :
    normalizedHermiteOrbital ω 0 x = transverseOscillatorOrbital ω x :=
  normalizedHermiteOrbital_zero ω hω x

end C187.PassB


namespace C187.PassB

/-- The purely longitudinal occupied alternant with the manuscript's constant. -/
theorem normalizedHermite_det_eq_printed {n : ℕ} (hn : 1 ≤ n) {ω : ℝ} (hω : 0 < ω)
    (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n => normalizedHermiteOrbital ω j (x i)).det =
      (Real.sqrt (n ! : ℝ) * oscillatorSlaterConstant ω n) *
        Real.exp (-ω * (∑ i, (x i) ^ 2) / 2) * (Matrix.vandermonde x).det := by
  rw [normalizedHermite_det, longitudinalScale_eq_printed hn ω hω]

end C187.PassB
