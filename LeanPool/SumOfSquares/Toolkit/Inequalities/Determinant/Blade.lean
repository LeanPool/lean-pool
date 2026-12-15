/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Inequalities.Determinant.Clifford
public import LeanPool.SumOfSquares.CauchyBinet

/-!
# Blades

For vectors `v₀, …, v_{k-1} : κ → R`, the blade `v₀ ∧ ⋯ ∧ v_{k-1}` is the multivector whose
coefficient of `e_I` is the maximal minor on the columns `I` (`SoS.Clifford.blade`), and
`D(v) = det [vₐ · v_b]` is their Gram determinant (`SoS.Clifford.gramDet`).

* `SoS.Clifford.blade_apply_of_card_ne`, `SoS.Clifford.blade_fin_zero`: the blade of `k` vectors
  has grade `k`, and the blade of no vectors is the unit `e_∅`.
* `SoS.Clifford.normSq_blade`: `‖v₀ ∧ ⋯ ∧ v_{k-1}‖² = D(v)` (Cauchy–Binet).
* `SoS.Clifford.blade_cons_orth`, `SoS.Clifford.gramDet_orth`: for `λ = ‖u‖²` and
  `bₐ = λ vₐ - (u · vₐ) u`, `u ∧ b = λ^k u ∧ v` and `λ D(b) = λ^{2k} D(u, v)`.
Ring homomorphisms of the coefficients commute with both (`SoS.Clifford.map_blade`,
`SoS.Clifford.map_gramDet`).
-/

@[expose] public section

namespace SoS

open Finset

namespace Clifford

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {R : Type*} [CommRing R]

/-- The **blade** `v₀ ∧ ⋯ ∧ v_{k-1}`: the coefficient of `e_I` is the maximal minor of the rows
`vₐ` on the columns `I`. -/
noncomputable def blade {k : ℕ} (v : Fin k → κ → R) : Finset κ → R :=
  fun I ↦ (Matrix.of v).maxMinor I

/-- The **Gram determinant** `det [vₐ · v_b]`. -/
noncomputable def gramDet {k : ℕ} (v : Fin k → κ → R) : R :=
  (Matrix.of fun a b ↦ ∑ j, v a j * v b j).det

omit [Fintype κ] in
/-- The blade of `k` vectors has no component of grade other than `k`. -/
theorem blade_apply_of_card_ne {k : ℕ} (v : Fin k → κ → R) {I : Finset κ} (hI : I.card ≠ k) :
    blade v I = 0 :=
  dite_eq_right hI

omit [Fintype κ] in
/-- The blade of no vectors is the unit `e_∅`. -/
theorem blade_fin_zero (v : Fin 0 → κ → R) : blade v = one := by
  funext I
  simp [blade, Matrix.maxMinor, one, Matrix.det_isEmpty]

namespace BladeAux

omit [LinearOrder κ]

/-- The Gram matrix `[vₐ · v_b]` is `V Vᵀ` for the matrix `V` with rows `vₐ`. -/
private theorem gram_eq {k : ℕ} (v : Fin k → κ → R) :
    (Matrix.of fun a b ↦ ∑ j, v a j * v b j) = Matrix.of v * (Matrix.of v).transpose := by
  ext a b
  simp [Matrix.mul_apply]

/-- Expansion along row `0` when the rest of row `0` vanishes. -/
private theorem det_of_row_zero {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (h : ∀ c : Fin k, A 0 c.succ = 0) : A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h]

/-- The row operation `T = [[1, 0], [-f, λ I]]` with `λ = ‖u‖²` and `fₐ = u · vₐ`. -/
private noncomputable def orthMat {k : ℕ} (u : κ → R) (v : Fin k → κ → R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun a ↦
    Fin.cons (-∑ i, u i * v a i) (Pi.single a (∑ i, u i ^ 2)))

/-- `det T = λ^k`: `T` is lower triangular with diagonal `(1, λ, …, λ)`. -/
private theorem det_orthMat {k : ℕ} (u : κ → R) (v : Fin k → κ → R) :
    (orthMat u v).det = (∑ i, u i ^ 2) ^ k := by
  rw [det_of_row_zero _ fun c ↦ by simp [orthMat]]
  have : (orthMat u v).submatrix Fin.succ Fin.succ = Matrix.diagonal fun _ ↦ ∑ i, u i ^ 2 := by
    ext a c
    simp [orthMat, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  rw [this, Matrix.det_diagonal]
  simp [orthMat]

/-- `T` maps the rows `(u, v)` to `(u, b)` with `bₐ = λ vₐ - (u · vₐ) u`. -/
private theorem orthMat_mul {k : ℕ} (u : κ → R) (v : Fin k → κ → R) :
    orthMat u v * Matrix.of (Fin.cons u v : Fin (k + 1) → κ → R) =
      Matrix.of (Fin.cons u (fun a j ↦ (∑ i, u i ^ 2) * v a j - (∑ i, u i * v a i) * u j) :
        Fin (k + 1) → κ → R) := by
  ext a j
  refine Fin.cases ?_ (fun a ↦ ?_) a
  · simp [orthMat, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [orthMat, Matrix.mul_apply, Fin.sum_univ_succ, Pi.single_apply]
    ring

/-- `D(u, b) = λ^k D(u, v) λ^k`, from `Gram(T W) = T Gram(W) Tᵀ`. -/
private theorem gramDet_orthMat_mul {k : ℕ} (u : κ → R) (v : Fin k → κ → R) :
    gramDet (Fin.cons u (fun a j ↦ (∑ i, u i ^ 2) * v a j - (∑ i, u i * v a i) * u j) :
        Fin (k + 1) → κ → R) =
      (∑ i, u i ^ 2) ^ k * gramDet (Fin.cons u v : Fin (k + 1) → κ → R) *
        (∑ i, u i ^ 2) ^ k := by
  rw [gramDet, gram_eq, ← orthMat_mul, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.of _), ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_orthMat, gramDet, gram_eq]

/-- Row `0` of the Gram matrix of `(u, b)` is `(λ, 0, …, 0)`, since `u · bₐ = 0`. -/
private theorem gramDet_cons_orth {k : ℕ} (u : κ → R) (v : Fin k → κ → R) :
    gramDet (Fin.cons u (fun a j ↦ (∑ i, u i ^ 2) * v a j - (∑ i, u i * v a i) * u j) :
        Fin (k + 1) → κ → R) =
      (∑ i, u i ^ 2) *
        gramDet (fun a j ↦ (∑ i, u i ^ 2) * v a j - (∑ i, u i * v a i) * u j) := by
  rw [gramDet, det_of_row_zero]
  · simp only [Matrix.of_apply, Fin.cons_zero, ← sq]
    rfl
  · intro c
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_left_comm (u _), ← Finset.mul_sum, sq]
    ring

end BladeAux

/-- `‖v₀ ∧ ⋯ ∧ v_{k-1}‖² = det [vₐ · v_b]`. -/
theorem normSq_blade {k : ℕ} (v : Fin k → κ → R) : normSq (blade v) = gramDet v := by
  rw [gramDet, BladeAux.gram_eq, Matrix.det_mul_transpose_eq_sum_maxMinor]
  simp [normSq, blade, sq]

omit [Fintype κ] in
/-- Ring homomorphisms of the coefficients commute with blades. -/
theorem map_blade {S : Type*} [CommRing S] (f : R →+* S) {k : ℕ} (v : Fin k → κ → R) :
    (fun I ↦ f (blade v I)) = blade fun a j ↦ f (v a j) := by
  ext I
  simp only [blade, Matrix.maxMinor]
  split_ifs
  · rw [f.map_det]
    rfl
  · exact f.map_zero

omit [LinearOrder κ] in
/-- Ring homomorphisms of the coefficients commute with Gram determinants. -/
theorem map_gramDet {S : Type*} [CommRing S] (f : R →+* S) {k : ℕ} (v : Fin k → κ → R) :
    f (gramDet v) = gramDet fun a j ↦ f (v a j) := by
  rw [gramDet, f.map_det, gramDet]
  congr 1
  ext a b
  simp

/-- With `λ = ‖u‖²` and `bₐ = λ vₐ - (u · vₐ) u`: `u ∧ b = λ^k (u ∧ v)`. -/
theorem blade_cons_orth {k : ℕ} (u : κ → R) (v : Fin k → κ → R) :
    blade (Fin.cons u (fun a j ↦ (∑ i, u i ^ 2) * v a j - (∑ i, u i * v a i) * u j) :
        Fin (k + 1) → κ → R) =
      (∑ i, u i ^ 2) ^ k • blade (Fin.cons u v : Fin (k + 1) → κ → R) := by
  ext I
  simp only [blade, Matrix.maxMinor, Pi.smul_apply, smul_eq_mul]
  rw [← BladeAux.orthMat_mul]
  split_ifs with h
  · rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.det_mul, BladeAux.det_orthMat]
  · simp

omit [LinearOrder κ] in
/-- With `λ = ‖u‖²` and `bₐ = λ vₐ - (u · vₐ) u`: `λ D(b) = λ^{2k} D(u, v)`. -/
theorem gramDet_orth {k : ℕ} (u : κ → R) (v : Fin k → κ → R) :
    (∑ i, u i ^ 2) *
        gramDet (fun a j ↦ (∑ i, u i ^ 2) * v a j - (∑ i, u i * v a i) * u j) =
      (∑ i, u i ^ 2) ^ (2 * k) * gramDet (Fin.cons u v : Fin (k + 1) → κ → R) := by
  rw [← BladeAux.gramDet_cons_orth, BladeAux.gramDet_orthMat_mul]
  ring

end Clifford

end SoS
