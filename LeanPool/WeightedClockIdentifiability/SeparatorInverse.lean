/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
Nonsymmetric two-clique separator inverse identity for finite matrices.
The source is DRE9 §4. This is established matrix-completion mathematics.
There is no symmetry, positivity, stochasticity, or physicality assumption.
-/

@[expose] public section

open Matrix

namespace SeparatorInverse

variable {a b s 𝕜 : Type*}
variable [Fintype a] [Fintype b] [Fintype s]
variable [DecidableEq a] [DecidableEq b] [DecidableEq s] [Field 𝕜]

/-- Mathlib's Schur formula, written with the actual nonsingular inverse. -/
theorem inverse_fromBlocks22
    (X : Matrix a a 𝕜) (U : Matrix a s 𝕜) (V : Matrix s a 𝕜)
    (S : Matrix s s 𝕜) [Invertible S] [Invertible (X - U * S⁻¹ * V)]
    [Invertible (fromBlocks X U V S)] :
    (fromBlocks X U V S)⁻¹ =
      fromBlocks (X - U * S⁻¹ * V)⁻¹
        (-((X - U * S⁻¹ * V)⁻¹ * U * S⁻¹))
        (-(S⁻¹ * V * (X - U * S⁻¹ * V)⁻¹))
        (S⁻¹ + S⁻¹ * V * (X - U * S⁻¹ * V)⁻¹ * U * S⁻¹) := by
  let : Invertible (X - U * ⅟S * V) :=
    Invertible.copy ‹Invertible (X - U * S⁻¹ * V)› _ (by rw [invOf_eq_nonsing_inv])
  simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₂₂_eq X U V S

/-- An invertible matrix whose inverse has zero cross blocks also has zero cross blocks. -/
theorem inverse_zero_cross
    (T : Matrix (a ⊕ b) (a ⊕ b) 𝕜) [Invertible T]
    (h12 : T⁻¹.toBlocks₁₂ = 0) (h21 : T⁻¹.toBlocks₂₁ = 0) :
    T.toBlocks₁₂ = 0 ∧ T.toBlocks₂₁ = 0 := by
  have hdiag : T⁻¹ = fromBlocks T⁻¹.toBlocks₁₁ 0 0 T⁻¹.toBlocks₂₂ := by
    calc
      T⁻¹ = fromBlocks T⁻¹.toBlocks₁₁ T⁻¹.toBlocks₁₂ T⁻¹.toBlocks₂₁ T⁻¹.toBlocks₂₂ :=
        (fromBlocks_toBlocks T⁻¹).symm
      _ = _ := by rw [h12, h21]
  have hu : IsUnit (fromBlocks T⁻¹.toBlocks₁₁ 0 0 T⁻¹.toBlocks₂₂) := by
    rw [← hdiag]
    exact isUnit_of_invertible T⁻¹
  have hd := isUnit_fromBlocks_zero₂₁.mp hu
  have hi := inv_fromBlocks_zero₂₁_of_isUnit_iff
    T⁻¹.toBlocks₁₁ (0 : Matrix a b 𝕜) T⁻¹.toBlocks₂₂
    (by exact ⟨fun _ => hd.2, fun _ => hd.1⟩)
  have ht : T = fromBlocks (T⁻¹.toBlocks₁₁)⁻¹ 0 0 (T⁻¹.toBlocks₂₂)⁻¹ := by
    calc
      T = T⁻¹⁻¹ := (inv_inv_of_invertible T).symm
      _ = (fromBlocks T⁻¹.toBlocks₁₁ 0 0 T⁻¹.toBlocks₂₂)⁻¹ :=
        congrArg (fun M => M⁻¹) hdiag
      _ = _ := by simpa using hi
  rw [ht]
  simp

/-- A three-part matrix, ordered `(A ⊕ B) ⊕ S`. -/
def assemble (P : Matrix a a 𝕜) (Q : Matrix b b 𝕜)
    (R : Matrix a b 𝕜) (T : Matrix b a 𝕜)
    (U : Matrix a s 𝕜) (W : Matrix b s 𝕜)
    (V : Matrix s a 𝕜) (Z : Matrix s b 𝕜) (S : Matrix s s 𝕜) :
    Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) 𝕜 :=
  fromBlocks (fromBlocks P R T Q) (fromRows U W) (fromCols V Z) S

/-- Inverse-zero separation implies both directional separator completion equations.
Only the global and separator blocks are assumed invertible; the full residual
Schur complement is obtained from those hypotheses. -/
theorem inverse_zero_implies_completion
    (P : Matrix a a 𝕜) (Q : Matrix b b 𝕜)
    (R : Matrix a b 𝕜) (T : Matrix b a 𝕜)
    (U : Matrix a s 𝕜) (W : Matrix b s 𝕜)
    (V : Matrix s a 𝕜) (Z : Matrix s b 𝕜) (S : Matrix s s 𝕜)
    [Invertible S] [Invertible (assemble P Q R T U W V Z S)]
    (hAB : (assemble P Q R T U W V Z S)⁻¹.toBlocks₁₁.toBlocks₁₂ = 0)
    (hBA : (assemble P Q R T U W V Z S)⁻¹.toBlocks₁₁.toBlocks₂₁ = 0) :
    R = U * S⁻¹ * Z ∧ T = W * S⁻¹ * V := by
  let X := fromBlocks P R T Q
  let F := fromRows U W
  let E := fromCols V Z
  let C := X - F * S⁻¹ * E
  let : Invertible (fromBlocks X F E S) := ‹Invertible (assemble P Q R T U W V Z S)›
  let : Invertible (X - F * ⅟S * E) := invertibleOfFromBlocks₂₂Invertible X F E S
  let : Invertible C :=
    Invertible.copy ‹Invertible (X - F * ⅟S * E)› _ (by dsimp [C]; rw [invOf_eq_nonsing_inv])
  have hi := inverse_fromBlocks22 X F E S
  have hC12 : C⁻¹.toBlocks₁₂ = 0 := by
    change (fromBlocks X F E S)⁻¹.toBlocks₁₁.toBlocks₁₂ = 0 at hAB
    rw [hi, toBlocks_fromBlocks₁₁] at hAB
    exact hAB
  have hC21 : C⁻¹.toBlocks₂₁ = 0 := by
    change (fromBlocks X F E S)⁻¹.toBlocks₁₁.toBlocks₂₁ = 0 at hBA
    rw [hi, toBlocks_fromBlocks₁₁] at hBA
    exact hBA
  have hc := inverse_zero_cross C hC12 hC21
  have hform : C = fromBlocks (P - U * S⁻¹ * V) (R - U * S⁻¹ * Z)
      (T - W * S⁻¹ * V) (Q - W * S⁻¹ * Z) := by
    dsimp [C, X, F, E]
    simp only [fromRows_mul]
    ext i j
    cases i <;> cases j <;> simp [fromBlocks, Matrix.sub_apply]
  rw [hform] at hc
  simpa only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, sub_eq_zero] using hc

/-- Construct invertibility from an invertible separator and residual Schur block. -/
@[instance_reducible]
noncomputable def invertibleFromBlocks22
    (X : Matrix a a 𝕜) (U : Matrix a s 𝕜) (V : Matrix s a 𝕜)
    (S : Matrix s s 𝕜) [Invertible S] [Invertible (X - U * S⁻¹ * V)] :
    Invertible (fromBlocks X U V S) := by
  let : Invertible (X - U * ⅟S * V) :=
    Invertible.copy ‹Invertible (X - U * S⁻¹ * V)› _ (by rw [invOf_eq_nonsing_inv])
  exact fromBlocks₂₂Invertible X U V S

/-- Zero extension of an `A ∪ S` matrix into `(A ⊕ B) ⊕ S`. -/
def embedA (C : Matrix (a ⊕ s) (a ⊕ s) 𝕜) :
    Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) 𝕜 :=
  fromBlocks (fromBlocks C.toBlocks₁₁ 0 0 0)
    (fromRows C.toBlocks₁₂ 0) (fromCols C.toBlocks₂₁ 0) C.toBlocks₂₂

/-- Zero extension of a `B ∪ S` matrix into `(A ⊕ B) ⊕ S`. -/
def embedB (C : Matrix (b ⊕ s) (b ⊕ s) 𝕜) :
    Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) 𝕜 :=
  fromBlocks (fromBlocks 0 0 0 C.toBlocks₁₁)
    (fromRows 0 C.toBlocks₁₂) (fromCols 0 C.toBlocks₂₁) C.toBlocks₂₂

/-- Zero extension of the separator block. -/
def embedS (S : Matrix s s 𝕜) :
    Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) 𝕜 := fromBlocks 0 0 0 S

/-- Inverse of a block diagonal matrix, expressed with actual matrix inverses. -/
theorem inverse_block_diagonal (A : Matrix a a 𝕜) (B : Matrix b b 𝕜)
    [Invertible A] [Invertible B] :
    (fromBlocks A (0 : Matrix a b 𝕜) 0 B)⁻¹ = fromBlocks A⁻¹ 0 0 B⁻¹ := by
  simpa using inv_fromBlocks_zero₂₁_of_isUnit_iff A (0 : Matrix a b 𝕜) B
    (by exact ⟨fun _ => isUnit_of_invertible B, fun _ => isUnit_of_invertible A⟩)

/-- The nonsymmetric two-clique-minus-separator formula under the two directional
completion equations and explicit invertibility of the separator and residual
Schur blocks. Global invertibility is retained explicitly. -/
theorem separator_inverse_of_completion
    (P : Matrix a a 𝕜) (Q : Matrix b b 𝕜)
    (R : Matrix a b 𝕜) (T : Matrix b a 𝕜)
    (U : Matrix a s 𝕜) (W : Matrix b s 𝕜)
    (V : Matrix s a 𝕜) (Z : Matrix s b 𝕜) (S : Matrix s s 𝕜)
    [Invertible S]
    [Invertible (P - U * S⁻¹ * V)] [Invertible (Q - W * S⁻¹ * Z)]
    [Invertible (assemble P Q R T U W V Z S)]
    (hR : R = U * S⁻¹ * Z) (hT : T = W * S⁻¹ * V) :
    (assemble P Q R T U W V Z S)⁻¹ =
      embedA ((fromBlocks P U V S)⁻¹) + embedB ((fromBlocks Q W Z S)⁻¹) - embedS S⁻¹ := by
  let A := P - U * S⁻¹ * V
  let B := Q - W * S⁻¹ * Z
  let X := fromBlocks P R T Q
  let F := fromRows U W
  let E := fromCols V Z
  let C := X - F * S⁻¹ * E
  let : Invertible (fromBlocks X F E S) := ‹Invertible (assemble P Q R T U W V Z S)›
  let : Invertible (X - F * ⅟S * E) := invertibleOfFromBlocks₂₂Invertible X F E S
  let : Invertible C :=
    Invertible.copy ‹Invertible (X - F * ⅟S * E)› _ (by dsimp [C]; rw [invOf_eq_nonsing_inv])
  let : Invertible (fromBlocks P U V S) := invertibleFromBlocks22 P U V S
  let : Invertible (fromBlocks Q W Z S) := invertibleFromBlocks22 Q W Z S
  have hC : C = fromBlocks A 0 0 B := by
    dsimp [C, X, F, E, A, B]
    rw [hR, hT]
    simp only [fromRows_mul]
    ext i j
    cases i <;> cases j <;> simp [fromBlocks, Matrix.sub_apply]
  have hCi : C⁻¹ = fromBlocks A⁻¹ 0 0 B⁻¹ := by
    rw [hC]
    exact inverse_block_diagonal A B
  have hi := inverse_fromBlocks22 X F E S
  have hia := inverse_fromBlocks22 P U V S
  have hib := inverse_fromBlocks22 Q W Z S
  change (fromBlocks X F E S)⁻¹ = _
  rw [hi, hCi, hia, hib]
  dsimp [embedA, embedB, embedS]
  simp only [F, E, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul,
    mul_fromCols, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.add_mul]
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j)
  · cases i <;> cases j <;> simp [fromBlocks, A, B]
  · cases i <;> simp [fromBlocks, fromRows, Sum.elim, A, B]
  · cases j <;> simp [fromBlocks, fromCols, Sum.elim, A, B]
  · simp only [fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply]
    abel

/-- Under completion, global and separator invertibility force each residual
Schur block to be invertible. These are not extra physical assumptions. -/
theorem schur_blocks_isUnit_of_completion
    (P : Matrix a a 𝕜) (Q : Matrix b b 𝕜)
    (R : Matrix a b 𝕜) (T : Matrix b a 𝕜)
    (U : Matrix a s 𝕜) (W : Matrix b s 𝕜)
    (V : Matrix s a 𝕜) (Z : Matrix s b 𝕜) (S : Matrix s s 𝕜)
    [Invertible S] [Invertible (assemble P Q R T U W V Z S)]
    (hR : R = U * S⁻¹ * Z) (hT : T = W * S⁻¹ * V) :
    IsUnit (P - U * S⁻¹ * V) ∧ IsUnit (Q - W * S⁻¹ * Z) := by
  let X := fromBlocks P R T Q
  let F := fromRows U W
  let E := fromCols V Z
  let C := X - F * S⁻¹ * E
  let : Invertible (fromBlocks X F E S) := ‹Invertible (assemble P Q R T U W V Z S)›
  let : Invertible (X - F * ⅟S * E) := invertibleOfFromBlocks₂₂Invertible X F E S
  let : Invertible C :=
    Invertible.copy ‹Invertible (X - F * ⅟S * E)› _ (by dsimp [C]; rw [invOf_eq_nonsing_inv])
  have hC : C = fromBlocks (P - U * S⁻¹ * V) 0 0 (Q - W * S⁻¹ * Z) := by
    dsimp [C, X, F, E]
    rw [hR, hT]
    simp only [fromRows_mul]
    ext i j
    cases i <;> cases j <;> simp [fromBlocks, Matrix.sub_apply]
  have hu := isUnit_of_invertible C
  rw [hC] at hu
  exact isUnit_fromBlocks_zero₂₁.mp hu

/-- FULL TWO-CLIQUE THEOREM. Global and separator invertibility plus
`K_AB = K_BA = 0` imply the sum of the two principal clique inverses minus
the separator inverse. The needed clique and Schur inverses are derived.
All indices are arbitrary finite types. No symmetry hypothesis is used. -/
theorem separator_inverse_of_inverse_zero
    (P : Matrix a a 𝕜) (Q : Matrix b b 𝕜)
    (R : Matrix a b 𝕜) (T : Matrix b a 𝕜)
    (U : Matrix a s 𝕜) (W : Matrix b s 𝕜)
    (V : Matrix s a 𝕜) (Z : Matrix s b 𝕜) (S : Matrix s s 𝕜)
    [Invertible S] [Invertible (assemble P Q R T U W V Z S)]
    (hAB : (assemble P Q R T U W V Z S)⁻¹.toBlocks₁₁.toBlocks₁₂ = 0)
    (hBA : (assemble P Q R T U W V Z S)⁻¹.toBlocks₁₁.toBlocks₂₁ = 0) :
    (assemble P Q R T U W V Z S)⁻¹ =
      embedA ((fromBlocks P U V S)⁻¹) + embedB ((fromBlocks Q W Z S)⁻¹) - embedS S⁻¹ := by
  have hc := inverse_zero_implies_completion P Q R T U W V Z S hAB hBA
  have hu := schur_blocks_isUnit_of_completion P Q R T U W V Z S hc.1 hc.2
  cases hu.1.nonempty_invertible
  cases hu.2.nonempty_invertible
  exact separator_inverse_of_completion P Q R T U W V Z S hc.1 hc.2

/-- Propositional form of the full theorem, with invertibility explicit in the
argument list rather than supplied by typeclass instances. -/
theorem two_clique_minus_separator
    (P : Matrix a a 𝕜) (Q : Matrix b b 𝕜)
    (R : Matrix a b 𝕜) (T : Matrix b a 𝕜)
    (U : Matrix a s 𝕜) (W : Matrix b s 𝕜)
    (V : Matrix s a 𝕜) (Z : Matrix s b 𝕜) (S : Matrix s s 𝕜)
    (hS : IsUnit S) (hG : IsUnit (assemble P Q R T U W V Z S))
    (hAB : (assemble P Q R T U W V Z S)⁻¹.toBlocks₁₁.toBlocks₁₂ = 0)
    (hBA : (assemble P Q R T U W V Z S)⁻¹.toBlocks₁₁.toBlocks₂₁ = 0) :
    (assemble P Q R T U W V Z S)⁻¹ =
      embedA ((fromBlocks P U V S)⁻¹) + embedB ((fromBlocks Q W Z S)⁻¹) - embedS S⁻¹ := by
  cases hS.nonempty_invertible
  cases hG.nonempty_invertible
  exact separator_inverse_of_inverse_zero P Q R T U W V Z S hAB hBA

/-- Inclusion of `A ∪ S` into the full partition. -/
def inclA : a ⊕ s → (a ⊕ b) ⊕ s := Sum.map Sum.inl id

/-- Inclusion of `B ∪ S` into the full partition. -/
def inclB : b ⊕ s → (a ⊕ b) ⊕ s := Sum.map Sum.inr id

omit [Fintype a] [Fintype b] [Fintype s]
  [DecidableEq a] [DecidableEq b] [DecidableEq s] [Field 𝕜]

/-- The first matrix inverted in the formula is exactly a principal submatrix. -/
theorem principal_A
    (P : Matrix a a 𝕜) (Q : Matrix b b 𝕜)
    (R : Matrix a b 𝕜) (T : Matrix b a 𝕜)
    (U : Matrix a s 𝕜) (W : Matrix b s 𝕜)
    (V : Matrix s a 𝕜) (Z : Matrix s b 𝕜) (S : Matrix s s 𝕜) :
    (assemble P Q R T U W V Z S).submatrix inclA inclA = fromBlocks P U V S := by
  ext i j
  cases i <;> cases j <;> rfl

/-- The second matrix inverted in the formula is exactly a principal submatrix. -/
theorem principal_B
    (P : Matrix a a 𝕜) (Q : Matrix b b 𝕜)
    (R : Matrix a b 𝕜) (T : Matrix b a 𝕜)
    (U : Matrix a s 𝕜) (W : Matrix b s 𝕜)
    (V : Matrix s a 𝕜) (Z : Matrix s b 𝕜) (S : Matrix s s 𝕜) :
    (assemble P Q R T U W V Z S).submatrix inclB inclB = fromBlocks Q W Z S := by
  ext i j
  cases i <;> cases j <;> rfl



end SeparatorInverse
