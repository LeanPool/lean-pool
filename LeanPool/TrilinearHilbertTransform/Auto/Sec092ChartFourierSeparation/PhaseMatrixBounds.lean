/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

meta import LeanPool.TrilinearHilbertTransform.Auto.ProofTools -- shake: keep

public import LeanPool.TrilinearHilbertTransform.Auto.Sec092ChartFourierSeparation.SepOneAtomLattice

/-!
# Bounds for the separated phase matrix

Rational heights, orthogonal projection identities, and the effective phase in one variable.
-/

@[expose] public section

section
open scoped FourierTransform
namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform

theorem abs_rat_le_rationalHeight (q : ℚ) : |(q : ℝ)| ≤ rationalHeight q := by
  have h1 : (q : ℝ) = q.num / q.den := by rw [← Rat.cast_def]
  have hd1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [h1, abs_div, abs_of_pos (show (0 : ℝ) < q.den by linarith)]
  calc |(q.num : ℝ)| / q.den ≤ |(q.num : ℝ)| := div_le_self (abs_nonneg _) hd1
    _ = (q.num.natAbs : ℝ) := by simp [Nat.cast_natAbs]
    _ ≤ rationalHeight q := by exact_mod_cast le_max_left _ _

/-- Heights of products of rationals. -/
theorem rationalHeight_mul_le (q r : ℚ) :
    (rationalHeight (q * r) : ℝ) ≤ 2 * ((rationalHeight q : ℝ) * rationalHeight r) ^ 2 := by
  have hD : 0 < q.den * r.den := Nat.mul_pos q.den_pos r.den_pos
  have h := rationalHeight_le_of_mul_int (q * r) hD ⟨q.num * r.num, by
    push_cast
    rw [show (q.den : ℚ) * r.den * (q * r) = (q.den * q) * (r.den * r) by ring,
      Rat.den_mul_eq_num, Rat.den_mul_eq_num]⟩
  have hq := abs_rat_le_rationalHeight q
  have hr := abs_rat_le_rationalHeight r
  have hqd : (q.den : ℝ) ≤ rationalHeight q := by exact_mod_cast le_max_right _ _
  have hrd : (r.den : ℝ) ≤ rationalHeight r := by exact_mod_cast le_max_right _ _
  have hq1 : (1 : ℝ) ≤ rationalHeight q := by
    have : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    linarith
  have hr1 : (1 : ℝ) ≤ rationalHeight r := by
    have : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    linarith
  set P := (rationalHeight q : ℝ) * rationalHeight r
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hq1 hr1
  have hDP : ((q.den * r.den : ℕ) : ℝ) ≤ P := by
    push_cast; exact mul_le_mul hqd hrd (by positivity) (by linarith)
  have hqr : |((q * r : ℚ) : ℝ)| ≤ P := by
    push_cast; rw [abs_mul]; exact mul_le_mul hq hr (abs_nonneg _) (by linarith)
  calc (rationalHeight (q * r) : ℝ) ≤ ((q.den * r.den : ℕ) : ℝ) * (|((q * r : ℚ) : ℝ)| + 1) := h
    _ ≤ P * (P + 1) := mul_le_mul hDP (by linarith) (by positivity) (by linarith)
    _ ≤ 2 * P ^ 2 := by nlinarith only [hP1]

theorem inner_single_realMatrixOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (realMatrixOperator A (EuclideanSpace.single j 1)) =
      A i j := by
  rw [EuclideanSpace.inner_single_left]
  simp [realMatrixOperator, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A rational matrix acting as an orthogonal projection is symmetric. -/
theorem isSymm_of_realMatrixOperator_starProjection {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))} [U.HasOrthogonalProjection]
    (h : realMatrixOperator (Q.map (fun q => (q : ℝ))) = U.starProjection) : Q.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have e1 := inner_single_realMatrixOperator (Q.map (fun q => (q : ℝ))) i j
  have e2 := inner_single_realMatrixOperator (Q.map (fun q => (q : ℝ))) j i
  rw [h] at e1 e2
  rw [← Submodule.inner_starProjection_left_eq_right, real_inner_comm] at e1
  have := e2.symm.trans e1
  simp only [Matrix.map_apply] at this
  exact_mod_cast this

theorem inner_eq_sum_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]; apply Finset.sum_congr rfl; intro k _
  rw [real_inner_eq_re_inner, RCLike.inner_apply]; simp [mul_comm]

theorem one_sub_map_cast {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    (1 - Q).map (fun q => (q : ℝ)) = 1 - Q.map (fun q => (q : ℝ)) := by
  ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

/-- The isotropy of the fast subspace as a matrix identity. -/
theorem isotropy_matrix_of_starProjection {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {M : Matrix (Fin n) (Fin n) ℝ} {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    [U.HasOrthogonalProjection]
    (hP : realMatrixOperator ((1 - Q).map (fun q => (q : ℝ))) = U.starProjection)
    (hiso : ∀ x ∈ U, ∀ y ∈ U, inner ℝ y (realMatrixOperator M x) = 0) :
    (1 - Q.map (fun q => (q : ℝ))).transpose * M * (1 - Q.map (fun q => (q : ℝ))) = 0 := by
  have hPm := one_sub_map_cast Q
  set P := 1 - Q.map (fun q => (q : ℝ)) with hPdef
  rw [hPm] at hP
  have hcol (j : Fin n) : realMatrixOperator P (EuclideanSpace.single j 1) ∈ U := by
    rw [hP]; exact Submodule.starProjection_apply_mem U _
  have hcolv (j k : Fin n) : (realMatrixOperator P (EuclideanSpace.single j 1)) k = P k j := by
    simp [realMatrixOperator, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
  ext i j
  have h0 := hiso _ (hcol j) _ (hcol i)
  rw [inner_eq_sum_euclidean] at h0
  simp only [realMatrixOperator_apply, hcolv] at h0
  simp only [Matrix.zero_apply]
  rw [← h0]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  have hcol' : P.mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp = fun l => P l j := by
    funext l; simp [Matrix.mulVec, dotProduct]
  rw [hcol']
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  ring

/-- The Fourier transform on `ℝ¹` of a function of the single coordinate. -/
theorem fourier_euclidean_one (g : ℝ → ℂ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    𝓕 (fun z : EuclideanSpace ℝ (Fin 1) => g (z.ofLp 0)) ξ =
      ∫ u, (Real.fourierChar (-(u * ξ.ofLp 0)) : ℂ) * g u := by
  rw [Real.fourier_eq]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)
  have h := hmp.integral_comp' (fun u : ℝ => (Real.fourierChar (-(u * ξ.ofLp 0)) : ℂ) * g u)
  rw [← h]
  congr 1; funext z
  have hin : inner ℝ z ξ = z.ofLp 0 * ξ.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
  simp only [Circle.smul_def, smul_eq_mul, hin]
  rfl

theorem quadForm_entry {d : ℕ} (V : Matrix (Fin d) (Fin 1) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (V.transpose * M * V) 0 0 = ∑ i, ∑ j, V i 0 * M i j * V j 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- In one real variable the effective quadratic of lem:weyl is a single quadratic form. -/
theorem effectiveReturnQuadratic_one {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (Λ : Matrix (Fin 1) (Fin 1) ℝ) (V : Matrix (Fin d) (Fin 1) ℝ)
    (Qr : Matrix (Fin d) (Fin d) ℝ) :
    effectiveReturnQuadratic C Λ V ((1 - Qr) * V) (Qr * V) 0 0 =
      Λ 0 0 + ∑ i, ∑ j, V i 0 *
        (((1 / 2 : ℝ) • realSymmetricPart C + (1 - Qr).transpose * realSkewPart C * Qr) i j) *
          V j 0 := by
  have h1 : realSymmetricPart (((1 - Qr) * V).transpose * realSkewPart C * (Qr * V)) 0 0 =
      (V.transpose * ((1 - Qr).transpose * realSkewPart C * Qr) * V) 0 0 := by
    have e : ((1 - Qr) * V).transpose * realSkewPart C * (Qr * V) =
        V.transpose * ((1 - Qr).transpose * realSkewPart C * Qr) * V := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    simp only [realSymmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  unfold effectiveReturnQuadratic
  rw [Matrix.add_apply, Matrix.add_apply, h1, Matrix.smul_apply, smul_eq_mul, quadForm_entry,
    quadForm_entry]
  simp only [Finset.mul_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem abs_rat_le_of_height {q : ℚ} {B : ℝ} (h : (rationalHeight q : ℝ) ≤ B) :
    |(q : ℝ)| ≤ B := (abs_rat_le_rationalHeight q).trans h

/-- Height of the separated phase matrix: quasipolynomial in the heights of `C` and `Q`. -/
theorem separatedPhaseMatrix_height {d : ℕ} {H B : ℝ} (hH : 1 ≤ H) (hB : 1 ≤ B)
    (C Q : Matrix (Fin d) (Fin d) ℚ) (hC : ∀ i j, (rationalHeight (C i j) : ℝ) ≤ H)
    (hQ : ∀ i j, (rationalHeight (Q i j) : ℝ) ≤ B) (i j : Fin d) :
    (rationalHeight (separatedPhaseMatrix C Q i j) : ℝ) ≤
      4 * H ^ (d ^ 2) * (B ^ (d ^ 2)) ^ 2 * (H + (d : ℝ) ^ 2 * ((1 + B) * H * B) + 1) := by
  obtain ⟨P, Z, hP, hPH, hZ⟩ := chart_matrix_clear_denominators (by linarith) C (fun i j => hC i j)
  obtain ⟨q, W, hq, hqB, hW⟩ := chart_matrix_clear_denominators (by linarith) Q (fun i j => hQ i j)
  have! hZq : ∀ k l, (Z k l : ℚ) = (P : ℚ) * C k l := fun k l => by
    have! this := hZ k l; exact_mod_cast this
  have! hWq : ∀ k l, (W k l : ℚ) = (q : ℚ) * Q k l := fun k l => by
    have! this := hW k l; exact_mod_cast this
  have! hint : ∃ z : ℤ, ((4 * P * q ^ 2 : ℕ) : ℚ) * separatedPhaseMatrix C Q i j = z := by
    refine ⟨(q : ℤ) ^ 2 * (Z i j + Z j i) + ∑ l, ∑ k,
      2 * ((if k = i then (q : ℤ) else 0) - W k i) * (Z k l - Z l k) * W l j, ?_⟩
    simp only [separatedPhaseMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    push_cast
    simp only [hZq, hWq]
    rw [mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      split_ifs <;> ring
  have! hbound : |((separatedPhaseMatrix C Q i j : ℚ) : ℝ)| ≤
      H / 2 + (d : ℝ) ^ 2 * ((1 + B) * H * B) := by
    have! hCa : ∀ k l, |(C k l : ℝ)| ≤ H := fun k l => abs_rat_le_of_height (hC k l)
    have! hQa : ∀ k l, |(Q k l : ℝ)| ≤ B := fun k l => abs_rat_le_of_height (hQ k l)
    have! hcast := congrFun (congrFun (separatedPhaseMatrix_cast C Q) i) j
    simp only [Matrix.map_apply] at hcast
    rw [hcast]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      realSymmetricPart, realSkewPart, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply,
      smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have! this := abs_add_le (C i j : ℝ) (C j i)
      nlinarith only [hCa i j, hCa j i, this]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |(∑ k, ((if k = i then (1 : ℝ) else 0) - (Q k i : ℝ)) *
            (1 / 2 * ((C k l : ℝ) - C l k))) * (Q l j : ℝ)| ≤
          ∑ _l : Fin d, ∑ _k : Fin d, (1 + B) * H * B := by
            apply Finset.sum_le_sum; intro l _
            rw [abs_mul]
            have! hk : ∀ k : Fin d, |((if k = i then (1 : ℝ) else 0) - (Q k i : ℝ)) *
                (1 / 2 * ((C k l : ℝ) - C l k))| ≤ (1 + B) * H := by
              intro k
              rw [abs_mul]
              have! h1 : |(if k = i then (1 : ℝ) else 0) - (Q k i : ℝ)| ≤ 1 + B := by
                refine (abs_sub _ _).trans (add_le_add ?_ (hQa k i))
                split_ifs <;> simp
              have! h2 : |1 / 2 * ((C k l : ℝ) - C l k)| ≤ H := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                have! this := abs_sub (C k l : ℝ) (C l k)
                linarith [hCa k l, hCa l k]
              exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
            calc _ ≤ (∑ _k : Fin d, (1 + B) * H) * B :=
                  mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun k _ => hk k)) (hQa l j) (abs_nonneg _)
                    (Finset.sum_nonneg fun _ _ => by positivity)
              _ = _ := by rw [Finset.sum_mul]
        _ = (d : ℝ) ^ 2 * ((1 + B) * H * B) := by simp [Finset.card_univ]; ring
  have! hD : 0 < 4 * P * q ^ 2 := by positivity
  have! h := rationalHeight_le_of_mul_int (separatedPhaseMatrix C Q i j) hD hint
  refine h.trans ?_
  push_cast
  have! hP' : (P : ℝ) ≤ H ^ (d ^ 2) := hPH
  have! hq' : (q : ℝ) ≤ B ^ (d ^ 2) := hqB
  gcongr
  linarith

end TrilinearHT.Auto

end
