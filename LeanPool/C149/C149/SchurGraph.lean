/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic

/-!
# Schur graph factorization and kernel projection
-/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C149.SchurGraph
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Compression of `F` by `A`. -/
def C (F : Matrix m m ℂ) (A : Matrix m n ℂ) : Matrix n n ℂ := Aᴴ * F * A

/-- Frame for the graph of the scaled adjoint `h • Aᴴ`. -/
def G (A : Matrix m n ℂ) (h : ℝ) : Matrix (m ⊕ n) m ℂ :=
  fromRows 1 (h • Aᴴ)

/-- Frame normal to the graph, with upper block `-h • A`. -/
def N (A : Matrix m n ℂ) (h : ℝ) : Matrix (m ⊕ n) n ℂ :=
  fromRows (-h • A) 1

/-- Graph operator with cross blocks scaled by `h`. -/
def S (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks F (h • (F*A)) (h • (Aᴴ*F)) ((h^2) • C F A)

/-- Block-diagonal part of the graph operator `S`. -/
def R (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks F 0 0 ((h^2) • C F A)

/-- Gram matrix of the normal frame `N`. -/
def H (A : Matrix m n ℂ) (h : ℝ) : Matrix n n ℂ := 1 + (h^2) • (Aᴴ*A)

/-- Nonsingular matrix inverse of the normal Gram matrix `H`. -/
def M (A : Matrix m n ℂ) (h : ℝ) : Matrix n n ℂ := (H A h)⁻¹

/-- Inverse-Gram projection matrix constructed from the normal frame `N`. -/
def Q (A : Matrix m n ℂ) (h : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  N A h * M A h * (N A h)ᴴ

omit [DecidableEq n] [Fintype n] in
lemma graph_factorization (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) :
    S F A h = G A h * F * (G A h)ᴴ := by
  unfold G
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  simp [S, C, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two, Matrix.mul_assoc]

omit [DecidableEq m] in
lemma normal_gram (A : Matrix m n ℂ) (h : ℝ) :
    (N A h)ᴴ * N A h = H A h := by
  simp [N, H, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two, add_comm]

lemma graph_normal_orthogonal (A : Matrix m n ℂ) (h : ℝ) :
    (G A h)ᴴ * N A h = 0 := by
  simp [G, N, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]

omit [DecidableEq m] [Fintype n] in
lemma H_posDef (A : Matrix m n ℂ) (h : ℝ) : (H A h).PosDef := by
  apply Matrix.PosDef.one.add_posSemidef
  exact (posSemidef_conjTranspose_mul_self A).smul (sq_nonneg h)

omit [DecidableEq m] in
lemma M_posDef (A : Matrix m n ℂ) (h : ℝ) : (M A h).PosDef :=
  (H_posDef A h).inv

omit [DecidableEq m] in
lemma H_mul_M (A : Matrix m n ℂ) (h : ℝ) : H A h * M A h = 1 := by
  exact Matrix.mul_nonsing_inv _ ((H A h).isUnit_iff_isUnit_det.mp (H_posDef A h).isUnit)
omit [DecidableEq m] in
lemma M_mul_H (A : Matrix m n ℂ) (h : ℝ) : M A h * H A h = 1 := by
  exact Matrix.nonsing_inv_mul _ ((H A h).isUnit_iff_isUnit_det.mp (H_posDef A h).isUnit)

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
lemma S_posSemidef {F : Matrix m m ℂ} (hF : F.PosSemidef)
    (A : Matrix m n ℂ) (h : ℝ) : (S F A h).PosSemidef := by
  classical
  rw [graph_factorization]
  exact hF.mul_mul_conjTranspose_same (G A h)

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
lemma C_posSemidef {F : Matrix m m ℂ} (hF : F.PosSemidef)
    (A : Matrix m n ℂ) : (C F A).PosSemidef :=
  hF.conjTranspose_mul_mul_same A

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
lemma R_posSemidef [Finite n] {F : Matrix m m ℂ} (hF : F.PosSemidef)
    (A : Matrix m n ℂ) (h : ℝ) : (R F A h).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n
  have hC := (C_posSemidef hF A).smul (sq_nonneg h)
  have htop := hF.mul_mul_conjTranspose_same (fromRows (1 : Matrix m m ℂ) (0 : Matrix n m ℂ))
  have hbot := hC.mul_mul_conjTranspose_same (fromRows (0 : Matrix m n ℂ) (1 : Matrix n n ℂ))
  convert htop.add hbot using 1
  ext (_ | _) (_ | _) <;> simp [R, conjTranspose_fromRows_eq_fromCols_conjTranspose]

omit [DecidableEq m] [DecidableEq n] in
lemma trace_S (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) :
    trace (S F A h) = trace F + (h^2) • trace (C F A) := by
  simp [trace, S, diag, ← Finset.mul_sum]

omit [DecidableEq m] [DecidableEq n] in
lemma trace_R (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) :
    trace (R F A h) = trace F + (h^2) • trace (C F A) := by
  simp [trace, R, diag, ← Finset.mul_sum]

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
lemma rank_S [Finite n] (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) :
    (S F A h).rank = F.rank := by
  classical
  let _ := Fintype.ofFinite n
  apply le_antisymm
  · rw [graph_factorization]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have hi := rank_submatrix_le (S F A h) Sum.inl Sum.inl
    have he : (S F A h).submatrix Sum.inl Sum.inl = F := rfl
    rwa [he] at hi

omit [DecidableEq m] in
lemma Q_posSemidef (A : Matrix m n ℂ) (h : ℝ) : (Q A h).PosSemidef :=
  (M_posDef A h).posSemidef.mul_mul_conjTranspose_same (N A h)

omit [DecidableEq m] in
lemma Q_hermitian (A : Matrix m n ℂ) (h : ℝ) : (Q A h)ᴴ = Q A h :=
  (Q_posSemidef A h).isHermitian.eq

omit [DecidableEq m] in
lemma Q_idempotent (A : Matrix m n ℂ) (h : ℝ) : Q A h * Q A h = Q A h := by
  unfold Q
  calc
    _ = N A h * M A h * ((N A h)ᴴ * N A h) * M A h * (N A h)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [normal_gram, Matrix.mul_assoc (N A h) (M A h) (H A h),
      M_mul_H, Matrix.mul_one]

omit [DecidableEq m] in
lemma S_mul_Q (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) :
    S F A h * Q A h = 0 := by
  classical
  rw [graph_factorization]
  unfold Q
  calc
    _ = G A h * F * ((G A h)ᴴ * N A h) * M A h * (N A h)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [graph_normal_orthogonal]; simp

omit [DecidableEq m] in
lemma Q_mul_N (A : Matrix m n ℂ) (h : ℝ) : Q A h * N A h = N A h := by
  simp only [Q, Matrix.mul_assoc, normal_gram]
  rw [M_mul_H, Matrix.mul_one]

omit [DecidableEq m] in
lemma normal_diagonal_pairing (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) :
    (N A h)ᴴ * R F A h * N A h = (2*h^2) • C F A := by
  unfold N R
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.mul_assoc,
    fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [C, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two, Matrix.mul_assoc,
    ← add_smul]
  congr 1
  ring

omit [DecidableEq m] in
lemma exact_leakage (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) :
    trace (R F A h * Q A h) = (2*h^2) • trace (C F A * M A h) := by
  unfold Q
  rw [← Matrix.mul_assoc, trace_mul_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, normal_diagonal_pairing,
    Matrix.smul_mul, trace_smul]

omit [DecidableEq n] [Fintype n] in
lemma G_mulVec_injective (A : Matrix m n ℂ) (h : ℝ) :
    Function.Injective (G A h).mulVec := by
  intro x y hxy
  funext i
  have hi := congrFun hxy (Sum.inl i)
  simpa [G] using hi

omit [DecidableEq n] in
lemma S_kernel_iff {F : Matrix m m ℂ} (hF : F.PosDef)
    (A : Matrix m n ℂ) (h : ℝ) (x : m ⊕ n → ℂ) :
    S F A h *ᵥ x = 0 ↔ (G A h)ᴴ *ᵥ x = 0 := by
  classical
  rw [graph_factorization, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro hx
    apply hF.mulVec_injective
    apply G_mulVec_injective A h
    simpa using hx
  · intro hx
    simp [hx]

lemma normal_representation (A : Matrix m n ℂ) (h : ℝ) (x : m ⊕ n → ℂ)
    (hx : (G A h)ᴴ *ᵥ x = 0) :
    N A h *ᵥ (x ∘ Sum.inr) = x := by
  have he : x ∘ Sum.inl + h • (A *ᵥ (x ∘ Sum.inr)) = 0 := by
    simpa [G, conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.smul_mulVec] using hx
  funext i
  cases i with
  | inl i =>
    have hi := congrFun he i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply] at hi
    simpa [N, Matrix.neg_mulVec, Matrix.smul_mulVec, smul_eq_mul, neg_mul]
      using (eq_neg_of_add_eq_zero_left hi).symm
  | inr i => simp [N]

omit [DecidableEq m] in
lemma Q_fixes_kernel {F : Matrix m m ℂ} (hF : F.PosDef)
    (A : Matrix m n ℂ) (h : ℝ) (x : m ⊕ n → ℂ)
    (hx : S F A h *ᵥ x = 0) : Q A h *ᵥ x = x := by
  classical
  have hn := normal_representation A h x ((S_kernel_iff hF A h x).mp hx)
  calc
    _ = Q A h *ᵥ (N A h *ᵥ (x ∘ Sum.inr)) := by rw [hn]
    _ = N A h *ᵥ (x ∘ Sum.inr) := by rw [Matrix.mulVec_mulVec, Q_mul_N]
    _ = x := hn

omit [DecidableEq m] in
/-- Literal inverse-Gram matrix is the orthogonal projector onto the actual kernel.
The positive-definite guard on F is narrower than DRE21's supported PSD theorem. -/
theorem positiveDefinite_kernel_projection {F : Matrix m m ℂ} (hF : F.PosDef)
    (A : Matrix m n ℂ) (h : ℝ) :
    (Q A h)ᴴ = Q A h ∧ Q A h * Q A h = Q A h ∧
    S F A h * Q A h = 0 ∧
    ∀ x : m ⊕ n → ℂ, S F A h *ᵥ x = 0 ↔ Q A h *ᵥ x = x := by
  classical
  refine ⟨Q_hermitian A h, Q_idempotent A h, S_mul_Q F A h, ?_⟩
  intro x
  constructor
  · exact Q_fixes_kernel hF A h x
  · intro hx
    rw [← hx, Matrix.mulVec_mulVec, S_mul_Q]
    simp

end C149.SchurGraph
