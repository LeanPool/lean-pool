/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProjectionPlaneResidual
public import LeanPool.C149.C149.ProjectionPlaneInterface

/-! Exact finite complex two-projection plane normal form. All normal-form
objects are constructed from the actual Hermitian idempotent. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder

namespace C149.ProjectionPlaneNormalForm

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem block_unitary (U V : Matrix.unitaryGroup n ℂ) :
    fromBlocks (U : Matrix n n ℂ) 0 0 (V : Matrix n n ℂ) ∈
      Matrix.unitaryGroup (n ⊕ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
    fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
  rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Unitary.coe_star_mul_self]
  exact fromBlocks_one

theorem conjugation_idempotent (P W : Matrix n n ℂ)
    (hP : P * P = P) (hW : W * Wᴴ = 1) :
    (Wᴴ * P * W) * (Wᴴ * P * W) = Wᴴ * P * W := by
  calc
    _ = Wᴴ * (P * (W * Wᴴ) * P) * W := by noncomm_ring
    _ = Wᴴ * P * W := by rw [hW, mul_one, hP]

theorem actual_block_normal_form
    (H L B : Matrix n n ℂ) (hH : H.IsHermitian) (hL : L.IsHermitian)
    (hid : fromBlocks H B Bᴴ L * fromBlocks H B Bᴴ L = fromBlocks H B Bᴴ L) :
    ∃ (U V : Matrix.unitaryGroup n ℂ) (h l r : n → ℝ),
      (∀ i, 0 ≤ h i ∧ h i ≤ 1) ∧
      (∀ i, 0 ≤ l i ∧ l i ≤ 1) ∧
      (∀ i, 0 ≤ r i) ∧
      (∀ i, (r i)^2 = h i * (1 - h i)) ∧
      (∀ i, (0 < h i ∧ h i < 1 ∧ l i = 1 - h i) ∨
        (r i = 0 ∧ (h i = 0 ∨ h i = 1) ∧ (l i = 0 ∨ l i = 1))) ∧
      (let W := fromBlocks (U : Matrix n n ℂ) 0 0 (V : Matrix n n ℂ)
       Wᴴ * fromBlocks H B Bᴴ L * W =
         fromBlocks (diagonal (fun i => (h i : ℂ)))
           (diagonal (fun i => (r i : ℂ))) (diagonal (fun i => (r i : ℂ)))
           (diagonal (fun i => (l i : ℂ)))) := by
  classical
  let U : Matrix.unitaryGroup n ℂ := hH.eigenvectorUnitary
  let h : n → ℝ := hH.eigenvalues
  let D : Matrix n n ℂ := diagonal (fun i => (h i : ℂ))
  let K : Matrix n n ℂ := Bᴴ * U
  obtain ⟨hGram, hLK⟩ := C149.ProjectionPlaneCoupling.spectral_coupling_equations H L B hH hid
  change Kᴴ * K = D - D * D at hGram
  change L * K = K * (1 - D) at hLK
  have hDiff : D - D * D = diagonal (fun i => ((h i * (1 - h i) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, diagonal_mul_diagonal]
      ring
    · simp [D, diagonal_mul_diagonal, hij]
  have hw (i : n) : 0 ≤ h i * (1 - h i) := by
    have hn := (Complex.nonneg_iff.mp
      ((Matrix.posSemidef_conjTranspose_mul_self K).diag_nonneg (i := i))).1
    rw [hGram, hDiff] at hn
    simpa using hn
  have hmem (i : n) : 0 ≤ h i ∧ h i ≤ 1 := by
    have ht := hw i
    constructor <;> nlinarith
  let r : n → ℝ := fun i => Real.sqrt (h i * (1 - h i))
  let R : Matrix n n ℂ := diagonal (fun i => (r i : ℂ))
  have hrsq (i : n) : (r i)^2 = h i * (1 - h i) := Real.sq_sqrt (hw i)
  have hGramr : Kᴴ * K = diagonal (fun i => (r i : ℂ)^2) := by
    rw [hGram, hDiff]
    congr 1
    funext i
    exact_mod_cast (hrsq i).symm
  obtain ⟨V0, hV0⟩ := C149.ProjectionPlaneBasis.exists_unitary_cross K r hGramr
  change (V0 : Matrix n n ℂ)ᴴ * K = R at hV0
  have hVV : (V0 : Matrix n n ℂ) * (V0 : Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self V0
  have hK : K = (V0 : Matrix n n ℂ) * R := by
    rw [← hV0, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  let L0 : Matrix n n ℂ := (V0 : Matrix n n ℂ)ᴴ * L * V0
  have hL0 : L0.IsHermitian := by
    simp only [L0, Matrix.IsHermitian, conjTranspose_mul,
      conjTranspose_conjTranspose, hL.eq, Matrix.mul_assoc]
  have hD : (U : Matrix n n ℂ)ᴴ * H * U = D := by
    simpa only [U, D, h, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hRherm : Rᴴ = R := by simp [R, diagonal_conjTranspose]
  have hupper : (U : Matrix n n ℂ)ᴴ * B * V0 = R := by
    have hh := congrArg Matrix.conjTranspose hV0
    simpa only [K, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, hRherm] using hh
  let W0 : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks (U : Matrix n n ℂ) 0 0 V0
  have hW0 : W0 * W0ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp (block_unitary U V0))
  have hnormal0 : W0ᴴ * fromBlocks H B Bᴴ L * W0 = fromBlocks D R R L0 := by
    simp only [W0, fromBlocks_conjTranspose, conjTranspose_zero,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hD, hupper, L0]
    congr 1
    simpa only [K, Matrix.mul_assoc] using hV0
  have hproj0 := conjugation_idempotent (fromBlocks H B Bᴴ L) W0 hid hW0
  rw [hnormal0] at hproj0
  have hlow0 : L0 * L0 + diagonal (fun i => (r i : ℂ)^2) = L0 := by
    have hp := congrArg Matrix.toBlocks₂₂ hproj0
    simpa [fromBlocks_multiply, R, diagonal_mul_diagonal, pow_two, add_comm] using hp
  have hinter : L0 * R = R * diagonal (fun i => ((1 - h i : ℝ) : ℂ)) := by
    calc
      L0 * R = (V0 : Matrix n n ℂ)ᴴ * (L * K) := by rw [hK]; simp [L0, Matrix.mul_assoc]
      _ = (V0 : Matrix n n ℂ)ᴴ * (K * (1 - D)) := by rw [hLK]
      _ = R * diagonal (fun i => ((1 - h i : ℝ) : ℂ)) := by
        rw [← Matrix.mul_assoc, hV0]
        congr 1
        ext i j
        by_cases hij : i = j <;> simp [D, hij]
  have hcol := C149.ProjectionPlaneResidual.active_column L0 r (fun i => 1 - h i) hinter
  obtain ⟨Q, l, hQl, hRQ, hlactive, hlzero⟩ :=
    C149.ProjectionPlaneResidual.exists_low_only_rotation L0 r (fun i => 1 - h i)
      hL0 hlow0 hcol
  change R * (Q : Matrix n n ℂ) = R at hRQ
  let V : Matrix.unitaryGroup n ℂ := V0 * Q
  have hlmem (i : n) : 0 ≤ l i ∧ l i ≤ 1 := by
    by_cases hi : r i = 0
    · rcases hlzero i hi with hz | ho
      · simp [hz]
      · simp [ho]
    · rw [hlactive i hi]
      constructor <;> linarith [(hmem i).1, (hmem i).2]
  have hclass (i : n) :
      (0 < h i ∧ h i < 1 ∧ l i = 1 - h i) ∨
        (r i = 0 ∧ (h i = 0 ∨ h i = 1) ∧ (l i = 0 ∨ l i = 1)) := by
    by_cases hi : r i = 0
    · right
      refine ⟨hi, ?_, hlzero i hi⟩
      have ht := hrsq i
      rw [hi, zero_pow (by decide : 2 ≠ 0)] at ht
      rcases mul_eq_zero.mp ht.symm with hz | hz
      · exact Or.inl hz
      · exact Or.inr (by linarith)
    · left
      have hp : 0 < h i * (1 - h i) := by
        rw [← hrsq]
        exact sq_pos_of_ne_zero hi
      exact ⟨by nlinarith [(hmem i).1, (hmem i).2],
        by nlinarith [(hmem i).1, (hmem i).2], hlactive i hi⟩
  refine ⟨U, V, h, l, r, hmem, hlmem, fun i => Real.sqrt_nonneg _, hrsq, hclass, ?_⟩
  dsimp only
  have hfinal : fromBlocks (U : Matrix n n ℂ) 0 0 (V : Matrix n n ℂ) =
      W0 * fromBlocks (1 : Matrix n n ℂ) 0 0 (Q : Matrix n n ℂ) := by
    simp [W0, V, fromBlocks_multiply]
  rw [hfinal, conjTranspose_mul]
  have hm : (W0 * fromBlocks 1 0 0 (Q : Matrix n n ℂ))ᴴ * fromBlocks H B Bᴴ L *
      (W0 * fromBlocks 1 0 0 (Q : Matrix n n ℂ)) =
      (fromBlocks 1 0 0 (Q : Matrix n n ℂ))ᴴ *
        (W0ᴴ * fromBlocks H B Bᴴ L * W0) * fromBlocks 1 0 0 Q := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [conjTranspose_mul] at hm
  rw [hm, hnormal0]
  simp only [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one, hRQ, hQl]
  congr 1
  have hh := congrArg Matrix.conjTranspose hRQ
  simpa only [conjTranspose_mul, hRherm] using hh

/-- The universal existence proposition from the preserved exact interface. -/
theorem actual_two_projection_decomposition :
    C149.ProjectionPlaneInterface.ActualTwoProjectionDecompositionClaim := by
  classical
  intro N P hP hid
  let H := P.toBlocks₁₁
  let B := P.toBlocks₁₂
  let L := P.toBlocks₂₂
  have hblock : P = fromBlocks H B Bᴴ L := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · exact (hP.apply (Sum.inr i) (Sum.inl j)).symm
    · rfl
  have hH : H.IsHermitian := hP.submatrix Sum.inl
  have hL : L.IsHermitian := hP.submatrix Sum.inr
  rw [hblock] at hid
  obtain ⟨U, V, h, l, r, hh, hl, hr, hrsq, hc, hn⟩ :=
    actual_block_normal_form H L B hH hL hid
  refine ⟨⟨U, V, h, l, r, hh, hl, hr, hrsq, hc, ?_⟩⟩
  simpa only [hblock] using hn


end C149.ProjectionPlaneNormalForm
