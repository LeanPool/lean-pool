/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/LinearAlgebra/Matrix/CofactorMinor.lean`.
Modified for Lean Pool: module paths. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi

/-!
# Cofactor Matrices, Jacobi's Leading Minor Theorem, and Unit-Diagonal `4 × 4` Matrices

This module develops the classical cofactor matrix `Matrix.cofactor A := (adjugate A)ᵀ`,
Jacobi's leading cofactor minor identity over any commutative ring (by reduction to
`TauCeti`'s `Matrix.det_mul_det_submatrix_adjugate` and cancellation over the generic
multivariate polynomial ring `MvPolynomial (Fin n × Fin n) ℤ`), the exact field-level `zpow`
equivalence guarding against `0 ^ (-1 : ℤ) = 0` at `k = 0`, and the complete algebraic and
differential theory of unit-diagonal symmetric `4 × 4` matrices `Matrix.unitDiagSymm4`.

## Main declarations

* `Matrix.cofactor`, `Matrix.cofactor_def`, `Matrix.cofactor_apply`, `Matrix.cofactor_transpose`,
  `Matrix.cofactor_transpose_eq_adjugate`, `Matrix.cofactor_eq_adjugate_of_isSymm`,
  `Matrix.isSymm_cofactor`, `Matrix.IsSymm.cofactor_apply`, `Matrix.cofactor_map`,
  `Matrix.mul_cofactor_transpose`, `Matrix.cofactor_transpose_mul`,
  `Matrix.cofactor_submatrix_equiv_self`, `Matrix.cofactor_zero`, `Matrix.cofactor_one`,
  `Matrix.det_cofactor`, `Matrix.cofactor_eq_sign_mul_minor_det`: cofactor matrix API over any
  commutative ring.
* `Matrix.leadingCofactorSubmatrix`, `Matrix.trailingSubmatrix` (with `_def`, `_apply`, `_map`
  APIs), `Matrix.det_leadingCofactorSubmatrix_mul_det`,
  `Matrix.det_leadingCofactorSubmatrix_of_pos`, `Matrix.det_leadingCofactorSubmatrix_zero_zpow`,
  `Matrix.det_leadingCofactorSubmatrix_zpow_iff`: Jacobi's leading cofactor minor theorem over
  commutative rings and its exact `zpow` characterization over fields.
* `Matrix.not_det_leadingCofactorSubmatrix_zero_zpow_fin_two`,
  `Matrix.not_det_leadingCofactorSubmatrix_zero_nat_fin_two`,
  `Matrix.det_leadingCofactorSubmatrix_witness_int`: sharpness counterexamples at `k = 0` for
  singular `2 × 2` matrices and concrete positive witnesses over `ℤ`.
* `Matrix.unitDiagSymm4` (with `_def`, all 16 `@[simp, grind =]` entry lemmas,
  `Matrix.isSymm_unitDiagSymm4`, `Matrix.eq_unitDiagSymm4_of_isSymm`, `Matrix.unitDiagSymm4_map`),
  `Matrix.det_unitDiagSymm4`, and all 10 explicit upper-triangular cofactor formulas
  `Matrix.cofactor_unitDiagSymm4_*`.
* All 14 `2 × 2` Jacobi cofactor identities on `unitDiagSymm4`: 6 diagonal-pair identities
  (`Matrix.jacobi_unitDiagSymm4_zero_one`, ..., `_two_three`) and 8 cross-pair identities
  (`Matrix.jacobi_unitDiagSymm4_cross_*`).
* Quadratic Schur-complement expansions, discriminants, and completed-square identities in `x01`
  and `x23` (`Matrix.det_unitDiagSymm4_quadratic_*`, `_discriminant_*`, `_completed_square_*`).
* `HasDerivAt` formulas over `ℝ` for `det` with respect to `x23` and `x01`, and for all 10
  upper-triangular cofactors with respect to `x23` (`Matrix.hasDerivAt_det_unitDiagSymm4_*`,
  `Matrix.hasDerivAt_cofactor_unitDiagSymm4_*_x23`).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Cofactor matrix API -/

section Cofactor

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The classical cofactor matrix of a square matrix `A`, defined as `(adjugate A)ᵀ`. -/
def cofactor (A : Matrix n n R) : Matrix n n R := (adjugate A)ᵀ

/-- Definitional equation for `Matrix.cofactor`. -/
theorem cofactor_def (A : Matrix n n R) : A.cofactor = (adjugate A)ᵀ := rfl

@[simp, grind =]
theorem cofactor_apply (A : Matrix n n R) (i j : n) : A.cofactor i j = A.adjugate j i := rfl

/-- The transpose of the cofactor matrix is the adjugate matrix. -/
theorem cofactor_transpose_eq_adjugate (A : Matrix n n R) : A.cofactorᵀ = A.adjugate :=
  transpose_transpose _

/-- Taking the cofactor matrix commutes with transposition. -/
@[simp]
theorem cofactor_transpose (A : Matrix n n R) : Aᵀ.cofactor = A.cofactorᵀ := by
  rw [cofactor_def, ← adjugate_transpose, cofactor_def]

/-- For a symmetric matrix, the cofactor matrix coincides with the adjugate matrix. -/
theorem cofactor_eq_adjugate_of_isSymm {A : Matrix n n R} (hA : A.IsSymm) :
    A.cofactor = A.adjugate := by
  rw [cofactor_def, hA.adjugate.eq]

/-- The cofactor matrix of a symmetric matrix is symmetric. -/
theorem isSymm_cofactor {A : Matrix n n R} (hA : A.IsSymm) : A.cofactor.IsSymm := by
  rw [cofactor_eq_adjugate_of_isSymm hA]
  exact hA.adjugate

/-- Entries of the cofactor matrix of a symmetric matrix are symmetric in the indices. -/
theorem IsSymm.cofactor_apply {A : Matrix n n R} (hA : A.IsSymm) (i j : n) :
    A.cofactor j i = A.cofactor i j :=
  (isSymm_cofactor hA).apply i j

/-- Applying a ring homomorphism entrywise commutes with `Matrix.cofactor`. -/
theorem cofactor_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix n n R) :
    (A.map f).cofactor = A.cofactor.map f := by
  ext i j
  rw [cofactor_apply, map_apply, cofactor_apply, ← RingHom.mapMatrix_apply,
    ← f.map_adjugate, RingHom.mapMatrix_apply, map_apply]

/-- Multiplying a matrix on the right by the transpose of its cofactor matrix gives `A.det • 1`. -/
theorem mul_cofactor_transpose (A : Matrix n n R) :
    A * A.cofactorᵀ = A.det • (1 : Matrix n n R) := by
  rw [cofactor_transpose_eq_adjugate, mul_adjugate]

/-- Multiplying a matrix on the left by the transpose of its cofactor matrix gives `A.det • 1`. -/
theorem cofactor_transpose_mul (A : Matrix n n R) :
    A.cofactorᵀ * A = A.det • (1 : Matrix n n R) := by
  rw [cofactor_transpose_eq_adjugate, adjugate_mul]

/-- Reindexing rows and columns by the same equivalence commutes with `Matrix.cofactor`. -/
@[simp]
theorem cofactor_submatrix_equiv_self {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) (A : Matrix n n R) :
    (A.submatrix e e).cofactor = A.cofactor.submatrix e e := by
  ext i j
  rw [cofactor_apply, submatrix_apply, cofactor_apply, adjugate_submatrix_equiv_self,
    submatrix_apply]

/-- The cofactor matrix of the zero matrix is zero when the index type is nontrivial. -/
@[simp]
theorem cofactor_zero [Nontrivial n] : (0 : Matrix n n R).cofactor = 0 := by
  rw [cofactor_def, adjugate_zero, transpose_zero]

/-- The cofactor matrix of the identity matrix is the identity matrix. -/
@[simp]
theorem cofactor_one : (1 : Matrix n n R).cofactor = 1 := by
  rw [cofactor_def, adjugate_one, transpose_one]

/-- The determinant of the cofactor matrix equals `A.det ^ (Fintype.card n - 1)`. -/
@[simp]
theorem det_cofactor (A : Matrix n n R) : A.cofactor.det = A.det ^ (Fintype.card n - 1) := by
  rw [cofactor_def, det_transpose, det_adjugate]

/-- Laplace minor formula for entries of the cofactor matrix indexed by `Fin (m + 1)`. -/
theorem cofactor_eq_sign_mul_minor_det {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (i j : Fin (m + 1)) :
    A.cofactor i j = (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix i.succAbove j.succAbove).det :=
  adjugate_fin_succ_eq_det_submatrix A j i

end Cofactor

/-! ### 2. Jacobi's leading cofactor minor theorem -/

section TrailingSubmatrix

/-- The trailing `(n - k) × (n - k)` principal submatrix of `A : Matrix (Fin n) (Fin n) α`,
obtained by restricting rows and columns to indices `k, k + 1, ..., n - 1`. -/
def trailingSubmatrix {α : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) α) {k : ℕ} (hk : k ≤ n) :
    Matrix (Fin (n - k)) (Fin (n - k)) α :=
  fun i j ↦ A ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩

/-- Definitional equation for `Matrix.trailingSubmatrix`. -/
theorem trailingSubmatrix_def {α : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) α) {k : ℕ}
    (hk : k ≤ n) :
    trailingSubmatrix A hk = fun i j ↦ A ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ := rfl

@[simp, grind =]
theorem trailingSubmatrix_apply {α : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) α) {k : ℕ}
    (hk : k ≤ n) (i j : Fin (n - k)) :
    trailingSubmatrix A hk i j = A ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ := rfl

/-- Applying a function entrywise commutes with `Matrix.trailingSubmatrix`. -/
theorem trailingSubmatrix_map {α β : Type*} {n : ℕ} (f : α → β) (A : Matrix (Fin n) (Fin n) α)
    {k : ℕ} (hk : k ≤ n) :
    trailingSubmatrix (A.map f) hk = (trailingSubmatrix A hk).map f := rfl

end TrailingSubmatrix

section LeadingCofactorMinor

variable {R : Type*} [CommRing R]

/-- The leading `k × k` principal submatrix of the cofactor matrix `A.cofactor`, obtained by
restricting rows and columns to indices `0, 1, ..., k - 1`. -/
def leadingCofactorSubmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) R :=
  fun i j ↦ A.cofactor (Fin.castLE hk i) (Fin.castLE hk j)

/-- Definitional equation for `Matrix.leadingCofactorSubmatrix`. -/
theorem leadingCofactorSubmatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n) :
    leadingCofactorSubmatrix A hk =
      fun i j ↦ A.cofactor (Fin.castLE hk i) (Fin.castLE hk j) := rfl

@[simp, grind =]
theorem leadingCofactorSubmatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n)
    (i j : Fin k) :
    leadingCofactorSubmatrix A hk i j = A.cofactor (Fin.castLE hk i) (Fin.castLE hk j) := rfl

/-- Applying a ring homomorphism entrywise commutes with `Matrix.leadingCofactorSubmatrix`. -/
theorem leadingCofactorSubmatrix_map {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n) :
    leadingCofactorSubmatrix (A.map f) hk = (leadingCofactorSubmatrix A hk).map f := by
  ext i j
  rw [leadingCofactorSubmatrix_apply, map_apply, leadingCofactorSubmatrix_apply, cofactor_map,
    map_apply]

/-- **Jacobi's leading cofactor minor identity (multiplicative form).** Over any commutative ring
`R` and for any `k ≤ n`, `det A * det (leadingCofactorSubmatrix A hk) = det A ^ k * det
(trailingSubmatrix A hk)`. Derived directly from `TauCeti`'s
`Matrix.det_mul_det_submatrix_adjugate`. -/
theorem det_leadingCofactorSubmatrix_mul_det {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hk : k ≤ n) :
    A.det * (leadingCofactorSubmatrix A hk).det = A.det ^ k * (trailingSubmatrix A hk).det := by
  let I : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1)
  let embTail : Fin (n - k) → Fin n := fun i ↦ ⟨k + i.1, by omega⟩
  have hTailMono : StrictMono embTail := fun i j hij ↦ by
    change k + i.1 < k + j.1; omega
  have hI_eq : I = Finset.univ.image embTail := by
    ext x
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨⟨x.1 - k, by omega⟩, Fin.ext (by dsimp only [embTail]; omega)⟩
    · rintro ⟨y, rfl⟩
      exact Nat.le_add_right k y.1
  have hI : I.card = n - k := by
    rw [hI_eq, Finset.card_image_of_injective _ hTailMono.injective, Finset.card_univ,
      Fintype.card_fin]
  have hEmbTail : embTail = (I.orderEmbOfFin hI : Fin (n - k) → Fin n) :=
    Finset.orderEmbOfFin_unique hI (fun i ↦ by simp [I, embTail]) hTailMono
  have hk' : n - (n - k) = k := Nat.sub_sub_self hk
  have hIc : Iᶜ.card = n - (n - k) := by rw [Finset.card_compl, Fintype.card_fin, hI]
  let embLead : Fin (n - (n - k)) → Fin n := fun i ↦ Fin.castLE hk (Fin.cast hk' i)
  have hLeadMono : StrictMono embLead := fun i j hij ↦ by change (i : ℕ) < (j : ℕ); exact hij
  have hEmbLead : embLead = (Iᶜ.orderEmbOfFin hIc : Fin (n - (n - k)) → Fin n) :=
    Finset.orderEmbOfFin_unique hIc (fun i ↦ by
      simp only [I, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact (Fin.cast hk' i).2) hLeadMono
  have hJ := Matrix.det_mul_det_submatrix_adjugate (A := A) hI hI
  have hsign : (-1 : R) ^ (∑ i ∈ I, (i : ℕ) + ∑ i ∈ I, (i : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have htrail : A.submatrix (I.orderEmbOfFin hI) (I.orderEmbOfFin hI) =
      trailingSubmatrix A hk := by
    ext i j; simp [submatrix_apply, ← hEmbTail, embTail]
  have hlead_det :
      ((adjugate A).submatrix (Iᶜ.orderEmbOfFin hIc) (Iᶜ.orderEmbOfFin hIc)).det =
        (leadingCofactorSubmatrix A hk).det := by
    have heq : (adjugate A).submatrix (Iᶜ.orderEmbOfFin hIc) (Iᶜ.orderEmbOfFin hIc) =
        ((leadingCofactorSubmatrix A hk)ᵀ).submatrix (finCongr hk') (finCongr hk') := by
      ext i j; simp [submatrix_apply, ← hEmbLead, embLead, cofactor_apply]
    rw [heq, det_submatrix_equiv_self (finCongr hk'), det_transpose]
  rw [hsign, one_mul, hlead_det, htrail, hk'] at hJ
  exact hJ

/-- **Jacobi's leading cofactor minor theorem (positive-order form).** Over any commutative ring
`R`, whenever `1 ≤ k` and `k ≤ n`, `det (leadingCofactorSubmatrix A hk) = det A ^ (k - 1) * det
(trailingSubmatrix A hk)`. Proved by cancelling `det G ≠ 0` over `MvPolynomial (Fin n × Fin n) ℤ`
and specializing via `MvPolynomial.aeval`. -/
theorem det_leadingCofactorSubmatrix_of_pos {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hk0 : 1 ≤ k) (hk : k ≤ n) :
    (leadingCofactorSubmatrix A hk).det = A.det ^ (k - 1) * (trailingSubmatrix A hk).det := by
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := mvPolynomialX (Fin n) (Fin n) ℤ
  have hG : (leadingCofactorSubmatrix G hk).det =
      G.det ^ (k - 1) * (trailingSubmatrix G hk).det := by
    have hmul := det_leadingCofactorSubmatrix_mul_det G hk
    have hpow : G.det ^ k = G.det * G.det ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk0]
    rw [hpow, mul_assoc] at hmul
    exact mul_left_cancel₀ (det_mvPolynomialX_ne_zero (Fin n) ℤ) hmul
  let φ : MvPolynomial (Fin n × Fin n) ℤ →+* R :=
    (MvPolynomial.aeval (fun p : Fin n × Fin n ↦ A p.1 p.2)).toRingHom
  have hmap : G.map φ = A := by
    rw [← RingHom.mapMatrix_apply]
    exact mvPolynomialX_mapMatrix_aeval ℤ A
  have h := congrArg φ hG
  rw [map_mul, map_pow, RingHom.map_det, RingHom.map_det, RingHom.map_det,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    ← leadingCofactorSubmatrix_map φ G hk, ← trailingSubmatrix_map φ G hk, hmap] at h
  exact h

/-- Sharpness witness (`ℕ`-truncated exponent at `k = 0`): over any nontrivial commutative ring
`R`, `diagonal ![1, 0]` violates `det (leadingCofactorSubmatrix A _) = det A ^ (0 - 1) * det
(trailingSubmatrix A _)`. -/
theorem not_det_leadingCofactorSubmatrix_zero_nat_fin_two [Nontrivial R] :
    (leadingCofactorSubmatrix (diagonal ![(1 : R), 0]) (Nat.zero_le 2)).det ≠
      (diagonal ![(1 : R), 0]).det ^ ((0 : ℕ) - 1) *
        (trailingSubmatrix (diagonal ![(1 : R), 0]) (Nat.zero_le 2)).det := by
  have hlead : (leadingCofactorSubmatrix (diagonal ![(1 : R), 0]) (Nat.zero_le 2)).det = 1 :=
    det_isEmpty
  have htrail : (trailingSubmatrix (diagonal ![(1 : R), 0]) (Nat.zero_le 2)).det = 0 := by
    have heq : trailingSubmatrix (diagonal ![(1 : R), 0]) (Nat.zero_le 2) =
        (diagonal ![(1 : R), 0]).submatrix (finCongr (Nat.sub_zero 2))
          (finCongr (Nat.sub_zero 2)) := by
      ext i j; simp [trailingSubmatrix_apply]
    rw [heq, det_submatrix_equiv_self, det_diagonal]
    simp
  rw [hlead, htrail, mul_zero]
  exact one_ne_zero

end LeadingCofactorMinor

section LeadingCofactorField

variable {K : Type*} [Field K]

/-- At `k = 0`, the `zpow` form of Jacobi's leading cofactor minor identity over a field `K`
holds if and only if `A.det ≠ 0`, guarding against `0 ^ (-1 : ℤ) = 0`. -/
theorem det_leadingCofactorSubmatrix_zero_zpow {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (leadingCofactorSubmatrix A (Nat.zero_le n)).det =
      A.det ^ ((0 : ℤ) - 1) * (trailingSubmatrix A (Nat.zero_le n)).det ↔ A.det ≠ 0 := by
  have hlead : (leadingCofactorSubmatrix A (Nat.zero_le n)).det = 1 := det_isEmpty
  have htrail : (trailingSubmatrix A (Nat.zero_le n)).det = A.det := by
    have heq : trailingSubmatrix A (Nat.zero_le n) =
        A.submatrix (finCongr (Nat.sub_zero n)) (finCongr (Nat.sub_zero n)) := by
      ext i j; simp [trailingSubmatrix_apply]
    rw [heq, det_submatrix_equiv_self]
  rw [hlead, htrail, zero_sub, zpow_neg_one]
  by_cases hdet : A.det = 0 <;> simp [hdet]

/-- Over any field `K` and for any `k ≤ n`, the `zpow` form of Jacobi's leading cofactor minor
identity holds if and only if `1 ≤ k ∨ A.det ≠ 0`. -/
theorem det_leadingCofactorSubmatrix_zpow_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hk : k ≤ n) :
    (leadingCofactorSubmatrix A hk).det =
      A.det ^ ((k : ℤ) - 1) * (trailingSubmatrix A hk).det ↔ 1 ≤ k ∨ A.det ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.cast_zero]
    rw [det_leadingCofactorSubmatrix_zero_zpow]
    simp
  · have hcast : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hcast, zpow_natCast]
    exact iff_of_true (det_leadingCofactorSubmatrix_of_pos A hkpos hk) (Or.inl hkpos)

/-- Sharpness witness (`zpow` at `k = 0`): over any field `K`, the singular `2 × 2` matrix
`diagonal ![1, 0]` violates the `k = 0` `zpow` Jacobi identity because `0 ^ (-1 : ℤ) = 0`. -/
theorem not_det_leadingCofactorSubmatrix_zero_zpow_fin_two :
    (leadingCofactorSubmatrix (diagonal ![(1 : K), 0]) (Nat.zero_le 2)).det ≠
      (diagonal ![(1 : K), 0]).det ^ ((0 : ℤ) - 1) *
        (trailingSubmatrix (diagonal ![(1 : K), 0]) (Nat.zero_le 2)).det := by
  intro h
  have hne := (det_leadingCofactorSubmatrix_zero_zpow (diagonal ![(1 : K), 0])).mp h
  apply hne
  simp [det_diagonal]

end LeadingCofactorField

/-- Concrete positive witness over `ℤ` for `det_leadingCofactorSubmatrix_of_pos` on a non-diagonal
`3 × 3` matrix with determinant `13`, verified at orders `k = 1`, `k = 2`, and `k = 3`. -/
theorem det_leadingCofactorSubmatrix_witness_int :
    let A : Matrix (Fin 3) (Fin 3) ℤ := of ![![2, 1, 0], ![0, 3, 1], ![1, 0, 2]]
    A.det = 13 ∧
      (leadingCofactorSubmatrix A (by decide : 1 ≤ 3)).det = 6 ∧
      (leadingCofactorSubmatrix A (by decide : 2 ≤ 3)).det = 26 ∧
      (leadingCofactorSubmatrix A (by decide : 3 ≤ 3)).det = 169 := by
  intro A
  have hdet : A.det = 13 := by rw [det_fin_three]; decide
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rw [det_leadingCofactorSubmatrix_of_pos A (by decide) (by decide), hdet]
    have ht : (trailingSubmatrix A (by decide : 1 ≤ 3)).det = 6 := by rw [det_fin_two]; decide
    rw [ht]; norm_num
  · rw [det_leadingCofactorSubmatrix_of_pos A (by decide) (by decide), hdet]
    have ht : (trailingSubmatrix A (by decide : 2 ≤ 3)).det = 2 := by rw [det_fin_one]; decide
    rw [ht]; norm_num
  · rw [det_leadingCofactorSubmatrix_of_pos A (by decide) (by decide), hdet]
    have ht : (trailingSubmatrix A (by decide : 3 ≤ 3)).det = 1 := det_fin_zero
    rw [ht]; norm_num

/-! ### 3. Unit-diagonal symmetric `4 × 4` matrices -/

section UnitDiagSymm4Basic

variable {R : Type*} [One R]

/-- The symmetric `4 × 4` matrix with ones on the diagonal and off-diagonal entries
`x01, x02, x03, x12, x13, x23`. -/
def unitDiagSymm4 (x01 x02 x03 x12 x13 x23 : R) : Matrix (Fin 4) (Fin 4) R :=
  of ![![1, x01, x02, x03], ![x01, 1, x12, x13], ![x02, x12, 1, x23], ![x03, x13, x23, 1]]

/-- Definitional equation for `Matrix.unitDiagSymm4`. -/
theorem unitDiagSymm4_def (x01 x02 x03 x12 x13 x23 : R) :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 =
      of ![![1, x01, x02, x03], ![x01, 1, x12, x13],
           ![x02, x12, 1, x23], ![x03, x13, x23, 1]] := rfl

section Entries
variable (x01 x02 x03 x12 x13 x23 : R)

@[simp, grind =] theorem unitDiagSymm4_zero_zero :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 0 0 = 1 := rfl
@[simp, grind =] theorem unitDiagSymm4_zero_one :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 0 1 = x01 := rfl
@[simp, grind =] theorem unitDiagSymm4_zero_two :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 0 2 = x02 := rfl
@[simp, grind =] theorem unitDiagSymm4_zero_three :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 0 3 = x03 := rfl
@[simp, grind =] theorem unitDiagSymm4_one_zero :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 1 0 = x01 := rfl
@[simp, grind =] theorem unitDiagSymm4_one_one :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 1 1 = 1 := rfl
@[simp, grind =] theorem unitDiagSymm4_one_two :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 1 2 = x12 := rfl
@[simp, grind =] theorem unitDiagSymm4_one_three :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 1 3 = x13 := rfl
@[simp, grind =] theorem unitDiagSymm4_two_zero :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 2 0 = x02 := rfl
@[simp, grind =] theorem unitDiagSymm4_two_one :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 2 1 = x12 := rfl
@[simp, grind =] theorem unitDiagSymm4_two_two :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 2 2 = 1 := rfl
@[simp, grind =] theorem unitDiagSymm4_two_three :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 2 3 = x23 := rfl
@[simp, grind =] theorem unitDiagSymm4_three_zero :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 3 0 = x03 := rfl
@[simp, grind =] theorem unitDiagSymm4_three_one :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 3 1 = x13 := rfl
@[simp, grind =] theorem unitDiagSymm4_three_two :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 3 2 = x23 := rfl
@[simp, grind =] theorem unitDiagSymm4_three_three :
    unitDiagSymm4 x01 x02 x03 x12 x13 x23 3 3 = 1 := rfl

/-- `unitDiagSymm4` is symmetric. -/
theorem isSymm_unitDiagSymm4 : (unitDiagSymm4 x01 x02 x03 x12 x13 x23).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Mapping a function that preserves `1` entrywise over `unitDiagSymm4` maps each off-diagonal
parameter. -/
theorem unitDiagSymm4_map {S : Type*} [One S] (f : R → S) (hf : f 1 = 1) :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).map f =
      unitDiagSymm4 (f x01) (f x02) (f x03) (f x12) (f x13) (f x23) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hf]

end Entries

/-- Every symmetric `4 × 4` matrix with unit diagonal equals `unitDiagSymm4` evaluated on its
six strictly upper-triangular entries. -/
theorem eq_unitDiagSymm4_of_isSymm {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A.IsSymm) (hdiag : ∀ i : Fin 4, A i i = 1) :
    A = unitDiagSymm4 (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact hdiag _ | exact (hA.apply _ _).symm | rfl

end UnitDiagSymm4Basic

section UnitDiagSymm4Algebra

variable {R : Type*} [CommRing R]

private lemma cofactor_fin_four_eval {A : Matrix (Fin 4) (Fin 4) R} {i j : Fin 4}
    (r0 r1 r2 c0 c1 c2 : Fin 4) (s : R)
    (hs : (-1 : R) ^ ((i : ℕ) + (j : ℕ)) = s)
    (hr0 : i.succAbove 0 = r0) (hr1 : i.succAbove 1 = r1) (hr2 : i.succAbove 2 = r2)
    (hc0 : j.succAbove 0 = c0) (hc1 : j.succAbove 1 = c1) (hc2 : j.succAbove 2 = c2) :
    A.cofactor i j = s * (A r0 c0 * A r1 c1 * A r2 c2 - A r0 c0 * A r1 c2 * A r2 c1 -
      A r0 c1 * A r1 c0 * A r2 c2 + A r0 c1 * A r1 c2 * A r2 c0 +
      A r0 c2 * A r1 c0 * A r2 c1 - A r0 c2 * A r1 c1 * A r2 c0) := by
  rw [cofactor_eq_sign_mul_minor_det, hs, det_fin_three]
  simp only [submatrix_apply, hr0, hr1, hr2, hc0, hc1, hc2]

section SixVars
variable (x01 x02 x03 x12 x13 x23 : R)

/-- Expanded determinant polynomial of `unitDiagSymm4 x01 x02 x03 x12 x13 x23` over any
commutative ring `R`, derived from `TauCeti`'s `Matrix.det_fin_four`. -/
theorem det_unitDiagSymm4 :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).det =
      1 - x01 ^ 2 - x02 ^ 2 - x03 ^ 2 - x12 ^ 2 - x13 ^ 2 - x23 ^ 2
        + 2 * x01 * x02 * x12 + 2 * x01 * x03 * x13
        + 2 * x02 * x03 * x23 + 2 * x12 * x13 * x23
        + x01 ^ 2 * x23 ^ 2 + x02 ^ 2 * x13 ^ 2 + x03 ^ 2 * x12 ^ 2
        - 2 * x01 * x02 * x13 * x23 - 2 * x01 * x03 * x12 * x23
        - 2 * x02 * x03 * x12 * x13 := by
  rw [det_fin_four]
  simp only [unitDiagSymm4_zero_zero, unitDiagSymm4_zero_one, unitDiagSymm4_zero_two,
    unitDiagSymm4_zero_three, unitDiagSymm4_one_zero, unitDiagSymm4_one_one, unitDiagSymm4_one_two,
    unitDiagSymm4_one_three, unitDiagSymm4_two_zero, unitDiagSymm4_two_one, unitDiagSymm4_two_two,
    unitDiagSymm4_two_three, unitDiagSymm4_three_zero, unitDiagSymm4_three_one,
    unitDiagSymm4_three_two, unitDiagSymm4_three_three]
  ring

/-- Explicit formula for the `(0, 0)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_zero_zero :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 0 0 =
      1 - x12 ^ 2 - x13 ^ 2 - x23 ^ 2 + 2 * x12 * x13 * x23 := by
  rw [cofactor_fin_four_eval 1 2 3 1 2 3 1 (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_one_one, unitDiagSymm4_one_two, unitDiagSymm4_one_three,
    unitDiagSymm4_two_one, unitDiagSymm4_two_two, unitDiagSymm4_two_three,
    unitDiagSymm4_three_one, unitDiagSymm4_three_two, unitDiagSymm4_three_three]
  ring

/-- Explicit formula for the `(1, 1)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_one_one :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 1 1 =
      1 - x02 ^ 2 - x03 ^ 2 - x23 ^ 2 + 2 * x02 * x03 * x23 := by
  rw [cofactor_fin_four_eval 0 2 3 0 2 3 1 (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_zero_zero, unitDiagSymm4_zero_two, unitDiagSymm4_zero_three,
    unitDiagSymm4_two_zero, unitDiagSymm4_two_two, unitDiagSymm4_two_three,
    unitDiagSymm4_three_zero, unitDiagSymm4_three_two, unitDiagSymm4_three_three]
  ring

/-- Explicit formula for the `(2, 2)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_two_two :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 2 2 =
      1 - x01 ^ 2 - x03 ^ 2 - x13 ^ 2 + 2 * x01 * x03 * x13 := by
  rw [cofactor_fin_four_eval 0 1 3 0 1 3 1 (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_zero_zero, unitDiagSymm4_zero_one, unitDiagSymm4_zero_three,
    unitDiagSymm4_one_zero, unitDiagSymm4_one_one, unitDiagSymm4_one_three,
    unitDiagSymm4_three_zero, unitDiagSymm4_three_one, unitDiagSymm4_three_three]
  ring

/-- Explicit formula for the `(3, 3)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_three_three :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 3 3 =
      1 - x01 ^ 2 - x02 ^ 2 - x12 ^ 2 + 2 * x01 * x02 * x12 := by
  rw [cofactor_fin_four_eval 0 1 2 0 1 2 1 (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_zero_zero, unitDiagSymm4_zero_one, unitDiagSymm4_zero_two,
    unitDiagSymm4_one_zero, unitDiagSymm4_one_one, unitDiagSymm4_one_two,
    unitDiagSymm4_two_zero, unitDiagSymm4_two_one, unitDiagSymm4_two_two]
  ring

/-- Explicit formula for the `(0, 1)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_zero_one :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 0 1 =
      -x01 + x02 * x12 + x03 * x13 - x02 * x13 * x23 - x03 * x12 * x23 + x01 * x23 ^ 2 := by
  rw [cofactor_fin_four_eval 1 2 3 0 2 3 (-1) (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_one_zero, unitDiagSymm4_one_two, unitDiagSymm4_one_three,
    unitDiagSymm4_two_zero, unitDiagSymm4_two_two, unitDiagSymm4_two_three,
    unitDiagSymm4_three_zero, unitDiagSymm4_three_two, unitDiagSymm4_three_three]
  ring

/-- Explicit formula for the `(0, 2)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_zero_two :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 0 2 =
      -x02 + x01 * x12 + x03 * x23 - x01 * x13 * x23 - x03 * x12 * x13 + x02 * x13 ^ 2 := by
  rw [cofactor_fin_four_eval 1 2 3 0 1 3 1 (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_one_zero, unitDiagSymm4_one_one, unitDiagSymm4_one_three,
    unitDiagSymm4_two_zero, unitDiagSymm4_two_one, unitDiagSymm4_two_three,
    unitDiagSymm4_three_zero, unitDiagSymm4_three_one, unitDiagSymm4_three_three]
  ring

/-- Explicit formula for the `(0, 3)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_zero_three :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 0 3 =
      -x03 + x01 * x13 + x02 * x23 - x01 * x12 * x23 - x02 * x12 * x13 + x03 * x12 ^ 2 := by
  rw [cofactor_fin_four_eval 1 2 3 0 1 2 (-1) (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_one_zero, unitDiagSymm4_one_one, unitDiagSymm4_one_two,
    unitDiagSymm4_two_zero, unitDiagSymm4_two_one, unitDiagSymm4_two_two,
    unitDiagSymm4_three_zero, unitDiagSymm4_three_one, unitDiagSymm4_three_two]
  ring

/-- Explicit formula for the `(1, 2)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_one_two :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 1 2 =
      -x12 + x01 * x02 + x13 * x23 - x01 * x03 * x23 - x02 * x03 * x13 + x12 * x03 ^ 2 := by
  rw [cofactor_fin_four_eval 0 2 3 0 1 3 (-1) (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_zero_zero, unitDiagSymm4_zero_one, unitDiagSymm4_zero_three,
    unitDiagSymm4_two_zero, unitDiagSymm4_two_one, unitDiagSymm4_two_three,
    unitDiagSymm4_three_zero, unitDiagSymm4_three_one, unitDiagSymm4_three_three]
  ring

/-- Explicit formula for the `(1, 3)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_one_three :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 1 3 =
      -x13 + x01 * x03 + x12 * x23 - x01 * x02 * x23 - x02 * x03 * x12 + x13 * x02 ^ 2 := by
  rw [cofactor_fin_four_eval 0 2 3 0 1 2 1 (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_zero_zero, unitDiagSymm4_zero_one, unitDiagSymm4_zero_two,
    unitDiagSymm4_two_zero, unitDiagSymm4_two_one, unitDiagSymm4_two_two,
    unitDiagSymm4_three_zero, unitDiagSymm4_three_one, unitDiagSymm4_three_two]
  ring

/-- Explicit formula for the `(2, 3)` cofactor of `unitDiagSymm4`. -/
theorem cofactor_unitDiagSymm4_two_three :
    (unitDiagSymm4 x01 x02 x03 x12 x13 x23).cofactor 2 3 =
      -x23 + x02 * x03 + x12 * x13 - x01 * x02 * x13 - x01 * x03 * x12 + x23 * x01 ^ 2 := by
  rw [cofactor_fin_four_eval 0 1 3 0 1 2 (-1) (by norm_num) rfl rfl rfl rfl rfl rfl]
  simp only [unitDiagSymm4_zero_zero, unitDiagSymm4_zero_one, unitDiagSymm4_zero_two,
    unitDiagSymm4_one_zero, unitDiagSymm4_one_one, unitDiagSymm4_one_two,
    unitDiagSymm4_three_zero, unitDiagSymm4_three_one, unitDiagSymm4_three_two]
  ring

/-! #### 14 Jacobi `2 × 2` cofactor identities on `unitDiagSymm4` -/

/-- Diagonal-pair Jacobi identity for `(0, 1)`: `c₀₀ c₁₁ - c₀₁² = det · (1 - x₂₃²)`. -/
theorem jacobi_unitDiagSymm4_zero_one :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 0 0 * A.cofactor 1 1 - A.cofactor 0 1 ^ 2 = A.det * (1 - x23 ^ 2) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_zero_zero, cofactor_unitDiagSymm4_one_one,
    cofactor_unitDiagSymm4_zero_one, det_unitDiagSymm4]
  ring

/-- Diagonal-pair Jacobi identity for `(0, 2)`: `c₀₀ c₂₂ - c₀₂² = det · (1 - x₁₃²)`. -/
theorem jacobi_unitDiagSymm4_zero_two :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 0 0 * A.cofactor 2 2 - A.cofactor 0 2 ^ 2 = A.det * (1 - x13 ^ 2) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_zero_zero, cofactor_unitDiagSymm4_two_two,
    cofactor_unitDiagSymm4_zero_two, det_unitDiagSymm4]
  ring

/-- Diagonal-pair Jacobi identity for `(0, 3)`: `c₀₀ c₃₃ - c₀₃² = det · (1 - x₁₂²)`. -/
theorem jacobi_unitDiagSymm4_zero_three :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 0 0 * A.cofactor 3 3 - A.cofactor 0 3 ^ 2 = A.det * (1 - x12 ^ 2) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_zero_zero, cofactor_unitDiagSymm4_three_three,
    cofactor_unitDiagSymm4_zero_three, det_unitDiagSymm4]
  ring

/-- Diagonal-pair Jacobi identity for `(1, 2)`: `c₁₁ c₂₂ - c₁₂² = det · (1 - x₀₃²)`. -/
theorem jacobi_unitDiagSymm4_one_two :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 1 1 * A.cofactor 2 2 - A.cofactor 1 2 ^ 2 = A.det * (1 - x03 ^ 2) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_one_one, cofactor_unitDiagSymm4_two_two,
    cofactor_unitDiagSymm4_one_two, det_unitDiagSymm4]
  ring

/-- Diagonal-pair Jacobi identity for `(1, 3)`: `c₁₁ c₃₃ - c₁₃² = det · (1 - x₀₂²)`. -/
theorem jacobi_unitDiagSymm4_one_three :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 1 1 * A.cofactor 3 3 - A.cofactor 1 3 ^ 2 = A.det * (1 - x02 ^ 2) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_one_one, cofactor_unitDiagSymm4_three_three,
    cofactor_unitDiagSymm4_one_three, det_unitDiagSymm4]
  ring

/-- Diagonal-pair Jacobi identity for `(2, 3)`: `c₂₂ c₃₃ - c₂₃² = det · (1 - x₀₁²)`. -/
theorem jacobi_unitDiagSymm4_two_three :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 2 2 * A.cofactor 3 3 - A.cofactor 2 3 ^ 2 = A.det * (1 - x01 ^ 2) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_two_two, cofactor_unitDiagSymm4_three_three,
    cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

/-- Cross-pair Jacobi identity: `c₀₃ c₁₂ - c₀₁ c₂₃ = det · (x₀₃ x₁₂ - x₀₁ x₂₃)`. -/
theorem jacobi_unitDiagSymm4_cross_03_12 :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 0 3 * A.cofactor 1 2 - A.cofactor 0 1 * A.cofactor 2 3 =
      A.det * (x03 * x12 - x01 * x23) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_zero_three, cofactor_unitDiagSymm4_one_two,
    cofactor_unitDiagSymm4_zero_one, cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

/-- Cross-pair Jacobi identity: `c₀₂ c₁₃ - c₀₁ c₂₃ = det · (x₀₂ x₁₃ - x₀₁ x₂₃)`. -/
theorem jacobi_unitDiagSymm4_cross_02_13 :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 0 2 * A.cofactor 1 3 - A.cofactor 0 1 * A.cofactor 2 3 =
      A.det * (x02 * x13 - x01 * x23) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_zero_two, cofactor_unitDiagSymm4_one_three,
    cofactor_unitDiagSymm4_zero_one, cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

/-- Cross-pair Jacobi identity: `c₀₂ c₃₃ - c₀₃ c₂₃ = det · (x₀₁ x₁₂ - x₀₂)`. -/
theorem jacobi_unitDiagSymm4_cross_02_33 :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 0 2 * A.cofactor 3 3 - A.cofactor 0 3 * A.cofactor 2 3 =
      A.det * (x01 * x12 - x02) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_zero_two, cofactor_unitDiagSymm4_three_three,
    cofactor_unitDiagSymm4_zero_three, cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

/-- Cross-pair Jacobi identity: `c₀₂ c₀₃ - c₀₀ c₂₃ = det · (x₂₃ - x₁₂ x₁₃)`. -/
theorem jacobi_unitDiagSymm4_cross_02_03 :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 0 2 * A.cofactor 0 3 - A.cofactor 0 0 * A.cofactor 2 3 =
      A.det * (x23 - x12 * x13) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_zero_two, cofactor_unitDiagSymm4_zero_three,
    cofactor_unitDiagSymm4_zero_zero, cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

/-- Cross-pair Jacobi identity: `c₂₂ c₀₃ - c₀₂ c₂₃ = det · (x₀₁ x₁₃ - x₀₃)`. -/
theorem jacobi_unitDiagSymm4_cross_22_03 :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 2 2 * A.cofactor 0 3 - A.cofactor 0 2 * A.cofactor 2 3 =
      A.det * (x01 * x13 - x03) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_two_two, cofactor_unitDiagSymm4_zero_three,
    cofactor_unitDiagSymm4_zero_two, cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

/-- Cross-pair Jacobi identity: `c₁₂ c₁₃ - c₁₁ c₂₃ = det · (x₂₃ - x₀₂ x₀₃)`. -/
theorem jacobi_unitDiagSymm4_cross_12_13 :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 1 2 * A.cofactor 1 3 - A.cofactor 1 1 * A.cofactor 2 3 =
      A.det * (x23 - x02 * x03) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_one_two, cofactor_unitDiagSymm4_one_three,
    cofactor_unitDiagSymm4_one_one, cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

/-- Cross-pair Jacobi identity: `c₁₂ c₃₃ - c₁₃ c₂₃ = det · (x₀₁ x₀₂ - x₁₂)`. -/
theorem jacobi_unitDiagSymm4_cross_12_33 :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 1 2 * A.cofactor 3 3 - A.cofactor 1 3 * A.cofactor 2 3 =
      A.det * (x01 * x02 - x12) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_one_two, cofactor_unitDiagSymm4_three_three,
    cofactor_unitDiagSymm4_one_three, cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

/-- Cross-pair Jacobi identity: `c₂₂ c₁₃ - c₁₂ c₂₃ = det · (x₀₁ x₀₃ - x₁₃)`. -/
theorem jacobi_unitDiagSymm4_cross_22_13 :
    let A := unitDiagSymm4 x01 x02 x03 x12 x13 x23
    A.cofactor 2 2 * A.cofactor 1 3 - A.cofactor 1 2 * A.cofactor 2 3 =
      A.det * (x01 * x03 - x13) := by
  dsimp only
  rw [cofactor_unitDiagSymm4_two_two, cofactor_unitDiagSymm4_one_three,
    cofactor_unitDiagSymm4_one_two, cofactor_unitDiagSymm4_two_three, det_unitDiagSymm4]
  ring

end SixVars

/-! #### Quadratic Schur-complement identities in `x01` and `x23` -/

/-- Quadratic expansion of `det (unitDiagSymm4 t ...)` in `t = x01`, with leading coefficient
`-(1 - x23 ^ 2)`. -/
theorem det_unitDiagSymm4_quadratic_x01 (t x02 x03 x12 x13 x23 : R) :
    (unitDiagSymm4 t x02 x03 x12 x13 x23).det =
      -(1 - x23 ^ 2) * t ^ 2
        + 2 * (x02 * x12 + x03 * x13 - x02 * x13 * x23 - x03 * x12 * x23) * t
        + (unitDiagSymm4 0 x02 x03 x12 x13 x23).det := by
  rw [det_unitDiagSymm4, det_unitDiagSymm4]; ring

/-- Exact discriminant identity for `t ↦ det (unitDiagSymm4 t ...)`: `b² - 4ac = 4 * c00 * c11`
(independent of `t`). -/
theorem det_unitDiagSymm4_discriminant_x01 (t x02 x03 x12 x13 x23 : R) :
    (2 * (x02 * x12 + x03 * x13 - x02 * x13 * x23 - x03 * x12 * x23)) ^ 2 -
      4 * (-(1 - x23 ^ 2)) * (unitDiagSymm4 0 x02 x03 x12 x13 x23).det =
      4 * (unitDiagSymm4 t x02 x03 x12 x13 x23).cofactor 0 0 *
        (unitDiagSymm4 t x02 x03 x12 x13 x23).cofactor 1 1 := by
  rw [det_unitDiagSymm4, cofactor_unitDiagSymm4_zero_zero, cofactor_unitDiagSymm4_one_one]; ring

/-- Completed-square Schur-complement identity in `t = x01`:
`(1 - x23 ^ 2) * det = c00 * c11 - c01 ^ 2`, exposing the exact affine vertex expression. -/
theorem det_unitDiagSymm4_completed_square_x01 (t x02 x03 x12 x13 x23 : R) :
    (1 - x23 ^ 2) * (unitDiagSymm4 t x02 x03 x12 x13 x23).det =
      (unitDiagSymm4 t x02 x03 x12 x13 x23).cofactor 0 0 *
        (unitDiagSymm4 t x02 x03 x12 x13 x23).cofactor 1 1 -
      (-(1 - x23 ^ 2) * t + (x02 * x12 + x03 * x13 - x02 * x13 * x23 - x03 * x12 * x23)) ^ 2 := by
  rw [det_unitDiagSymm4, cofactor_unitDiagSymm4_zero_zero, cofactor_unitDiagSymm4_one_one]; ring

/-- Quadratic expansion of `det (unitDiagSymm4 ... t)` in `t = x23`, with leading coefficient
`-(1 - x01 ^ 2)`. -/
theorem det_unitDiagSymm4_quadratic_x23 (x01 x02 x03 x12 x13 t : R) :
    (unitDiagSymm4 x01 x02 x03 x12 x13 t).det =
      -(1 - x01 ^ 2) * t ^ 2
        + 2 * (x02 * x03 + x12 * x13 - x01 * x02 * x13 - x01 * x03 * x12) * t
        + (unitDiagSymm4 x01 x02 x03 x12 x13 0).det := by
  rw [det_unitDiagSymm4, det_unitDiagSymm4]; ring

/-- Exact discriminant identity for `t ↦ det (unitDiagSymm4 ... t)`: `b² - 4ac = 4 * c22 * c33`
(independent of `t`). -/
theorem det_unitDiagSymm4_discriminant_x23 (x01 x02 x03 x12 x13 t : R) :
    (2 * (x02 * x03 + x12 * x13 - x01 * x02 * x13 - x01 * x03 * x12)) ^ 2 -
      4 * (-(1 - x01 ^ 2)) * (unitDiagSymm4 x01 x02 x03 x12 x13 0).det =
      4 * (unitDiagSymm4 x01 x02 x03 x12 x13 t).cofactor 2 2 *
        (unitDiagSymm4 x01 x02 x03 x12 x13 t).cofactor 3 3 := by
  rw [det_unitDiagSymm4, cofactor_unitDiagSymm4_two_two, cofactor_unitDiagSymm4_three_three]; ring

/-- Completed-square Schur-complement identity in `t = x23`:
`(1 - x01 ^ 2) * det = c22 * c33 - c23 ^ 2`, exposing the exact affine vertex expression. -/
theorem det_unitDiagSymm4_completed_square_x23 (x01 x02 x03 x12 x13 t : R) :
    (1 - x01 ^ 2) * (unitDiagSymm4 x01 x02 x03 x12 x13 t).det =
      (unitDiagSymm4 x01 x02 x03 x12 x13 t).cofactor 2 2 *
        (unitDiagSymm4 x01 x02 x03 x12 x13 t).cofactor 3 3 -
      (-(1 - x01 ^ 2) * t + (x02 * x03 + x12 * x13 - x01 * x02 * x13 - x01 * x03 * x12)) ^ 2 := by
  rw [det_unitDiagSymm4, cofactor_unitDiagSymm4_two_two, cofactor_unitDiagSymm4_three_three]; ring

end UnitDiagSymm4Algebra

/-! ### 4. Derivative formulas over `ℝ` -/

section UnitDiagSymm4Deriv

private lemma hasDerivAt_quad (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * t + b) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t := by
    have hm := HasDerivAt.mul (hasDerivAt_id t) (hasDerivAt_id t)
    exact (by funext s; exact (sq s).symm : (fun s : ℝ ↦ s * s) = fun s ↦ s ^ 2) ▸ hm
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s ^ 2) (a * (1 * t + t * 1)) t :=
    HasDerivAt.const_mul a hsq
  have h2 : HasDerivAt (fun s : ℝ ↦ b * s) (b * 1) t :=
    HasDerivAt.const_mul b (hasDerivAt_id t)
  have h12 : HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c)
      (a * (1 * t + t * 1) + b * 1 + 0) t :=
    HasDerivAt.add (HasDerivAt.add h1 h2) (hasDerivAt_const t c)
  have hd : a * (1 * t + t * 1) + b * 1 + 0 = 2 * a * t + b := by ring
  exact hd ▸ h12

private lemma hasDerivAt_of_eq_quad {f : ℝ → ℝ} {a b c d t : ℝ}
    (hf : ∀ s, f s = a * s ^ 2 + b * s + c) (hd : 2 * a * t + b = d) :
    HasDerivAt f d t := by
  have hfun : f = fun s ↦ a * s ^ 2 + b * s + c := funext hf
  rw [hfun, ← hd]
  exact hasDerivAt_quad a b c t

/-- Derivative of `det (unitDiagSymm4 s x02 x03 x12 x13 x23)` w.r.t. `s = x01` equals `2 * c01`. -/
theorem hasDerivAt_det_unitDiagSymm4_x01 (t x02 x03 x12 x13 x23 : ℝ) :
    HasDerivAt (fun s ↦ (unitDiagSymm4 s x02 x03 x12 x13 x23).det)
      (2 * (unitDiagSymm4 t x02 x03 x12 x13 x23).cofactor 0 1) t :=
  hasDerivAt_of_eq_quad
    (fun s ↦ by rw [det_unitDiagSymm4_quadratic_x01])
    (by rw [cofactor_unitDiagSymm4_zero_one]; ring)

section DerivX23
variable (x01 x02 x03 x12 x13 t : ℝ)

/-- Derivative of `det (unitDiagSymm4 x01 x02 x03 x12 x13 s)` w.r.t. `s = x23` equals `2 * c23`. -/
theorem hasDerivAt_det_unitDiagSymm4_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).det)
      (2 * (unitDiagSymm4 x01 x02 x03 x12 x13 t).cofactor 2 3) t :=
  hasDerivAt_of_eq_quad
    (fun s ↦ by rw [det_unitDiagSymm4_quadratic_x23])
    (by rw [cofactor_unitDiagSymm4_two_three]; ring)

/-- Derivative of the `(0, 0)` cofactor of `unitDiagSymm4` with respect to `x23`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_zero_zero_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 0 0)
      (2 * (x12 * x13 - t)) t :=
  hasDerivAt_of_eq_quad (a := -1) (b := 2 * x12 * x13) (c := 1 - x12 ^ 2 - x13 ^ 2)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_zero_zero]; ring) (by ring)

/-- Derivative of the `(1, 1)` cofactor of `unitDiagSymm4` with respect to `x23`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_one_one_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 1 1)
      (2 * (x02 * x03 - t)) t :=
  hasDerivAt_of_eq_quad (a := -1) (b := 2 * x02 * x03) (c := 1 - x02 ^ 2 - x03 ^ 2)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_one_one]; ring) (by ring)

/-- Derivative of the `(2, 2)` cofactor of `unitDiagSymm4` with respect to `x23` is `0`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_two_two_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 2 2) 0 t :=
  hasDerivAt_of_eq_quad (a := 0) (b := 0)
    (c := 1 - x01 ^ 2 - x03 ^ 2 - x13 ^ 2 + 2 * x01 * x03 * x13)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_two_two]; ring) (by ring)

/-- Derivative of the `(3, 3)` cofactor of `unitDiagSymm4` with respect to `x23` is `0`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_three_three_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 3 3) 0 t :=
  hasDerivAt_of_eq_quad (a := 0) (b := 0)
    (c := 1 - x01 ^ 2 - x02 ^ 2 - x12 ^ 2 + 2 * x01 * x02 * x12)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_three_three]; ring) (by ring)

/-- Derivative of the `(0, 1)` cofactor of `unitDiagSymm4` with respect to `x23`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_zero_one_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 0 1)
      (2 * x01 * t - x02 * x13 - x03 * x12) t :=
  hasDerivAt_of_eq_quad (a := x01) (b := -(x02 * x13 + x03 * x12))
    (c := -x01 + x02 * x12 + x03 * x13)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_zero_one]; ring) (by ring)

/-- Derivative of the `(0, 2)` cofactor of `unitDiagSymm4` with respect to `x23`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_zero_two_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 0 2)
      (x03 - x01 * x13) t :=
  hasDerivAt_of_eq_quad (a := 0) (b := x03 - x01 * x13)
    (c := -x02 + x01 * x12 - x03 * x12 * x13 + x02 * x13 ^ 2)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_zero_two]; ring) (by ring)

/-- Derivative of the `(0, 3)` cofactor of `unitDiagSymm4` with respect to `x23`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_zero_three_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 0 3)
      (x02 - x01 * x12) t :=
  hasDerivAt_of_eq_quad (a := 0) (b := x02 - x01 * x12)
    (c := -x03 + x01 * x13 - x02 * x12 * x13 + x03 * x12 ^ 2)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_zero_three]; ring) (by ring)

/-- Derivative of the `(1, 2)` cofactor of `unitDiagSymm4` with respect to `x23`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_one_two_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 1 2)
      (x13 - x01 * x03) t :=
  hasDerivAt_of_eq_quad (a := 0) (b := x13 - x01 * x03)
    (c := -x12 + x01 * x02 - x02 * x03 * x13 + x12 * x03 ^ 2)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_one_two]; ring) (by ring)

/-- Derivative of the `(1, 3)` cofactor of `unitDiagSymm4` with respect to `x23`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_one_three_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 1 3)
      (x12 - x01 * x02) t :=
  hasDerivAt_of_eq_quad (a := 0) (b := x12 - x01 * x02)
    (c := -x13 + x01 * x03 - x02 * x03 * x12 + x13 * x02 ^ 2)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_one_three]; ring) (by ring)

/-- Derivative of the `(2, 3)` cofactor of `unitDiagSymm4` with respect to `x23`. -/
theorem hasDerivAt_cofactor_unitDiagSymm4_two_three_x23 :
    HasDerivAt (fun s ↦ (unitDiagSymm4 x01 x02 x03 x12 x13 s).cofactor 2 3)
      (x01 ^ 2 - 1) t :=
  hasDerivAt_of_eq_quad (a := 0) (b := x01 ^ 2 - 1)
    (c := x02 * x03 + x12 * x13 - x01 * x02 * x13 - x01 * x03 * x12)
    (fun s ↦ by rw [cofactor_unitDiagSymm4_two_three]; ring) (by ring)

end DerivX23

end UnitDiagSymm4Deriv

end Matrix
