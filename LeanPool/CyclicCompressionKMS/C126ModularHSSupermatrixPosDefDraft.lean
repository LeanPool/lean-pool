/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order

/-!
C126 / 017a: strict positivity for the literal modular supermatrix.

This focused module uses only Mathlib and makes no vectorization, isometry,
compression, functional-calculus logarithm, or mutual-information claim.
The right-action inverse occurs in the first Kronecker factor with the PLAIN
transpose required by coordinates (b,a).
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Matrix

namespace C126ModularHSSupermatrixPosDefDraft

variable {N C : Type*} [Fintype N] [DecidableEq N]
    [Fintype C] [DecidableEq C]

/-- Strict positivity of the literal matrix for `T ↦ S * T * R⁻¹`.
No commutativity of `S` and `R` is assumed. -/
theorem modular_posDef (S R : Matrix N N ℂ)
    (hS : S.PosDef) (hR : R.PosDef) :
    ((R⁻¹)ᵀ ⊗ₖ S).PosDef := by
  exact (hR.inv.transpose).kronecker hS

/-- A literal block matrix, indexed with the block label first. -/
def twoBlock (B : Fin 2 → Matrix C C ℂ) :
    Matrix (Fin 2 × C) (Fin 2 × C) ℂ :=
  fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0

omit [DecidableEq C] in
/-- The action on a block slice is exactly the action of its diagonal block. -/
theorem twoBlock_mulVec (B : Fin 2 → Matrix C C ℂ)
    (x : Fin 2 × C → ℂ) (i : Fin 2) (c : C) :
    (twoBlock B *ᵥ x) (i, c) =
      (B i *ᵥ fun d => x (i, d)) c := by
  classical
  change (∑ p : Fin 2 × C,
    (if i = p.1 then B i c p.2 else 0) * x p) = _
  rw [Fintype.sum_prod_type]
  calc
    (∑ j : Fin 2, ∑ d : C,
        (if i = j then B i c d else 0) * x (j, d)) =
        ∑ j : Fin 2, if i = j then
          ∑ d : C, B i c d * x (j, d) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j <;> simp [hij]
    _ = _ := by simp [Matrix.mulVec, dotProduct]

omit [DecidableEq C] in
/-- The literal block quadratic form splits as the sum of the slice forms. -/
theorem twoBlock_quadratic (B : Fin 2 → Matrix C C ℂ)
    (x : Fin 2 × C → ℂ) :
    star x ⬝ᵥ (twoBlock B *ᵥ x) =
      ∑ i : Fin 2,
        star (fun c => x (i, c)) ⬝ᵥ
          (B i *ᵥ fun c => x (i, c)) := by
  classical
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  rw [twoBlock_mulVec]

omit [Fintype C] [DecidableEq C] in
/-- Strict block positivity retains the nonzero-slice argument explicitly. -/
theorem twoBlock_posDef [Finite C] (B : Fin 2 → Matrix C C ℂ)
    (hB : ∀ i, (B i).PosDef) : (twoBlock B).PosDef := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    rintro ⟨i, c⟩ ⟨j, d⟩
    by_cases hij : i = j
    · subst j
      simpa [twoBlock] using
        (hB i).isHermitian.apply c d
    · simp [twoBlock, hij, Ne.symm hij]
  · intro x hx
    rw [twoBlock_quadratic]
    have hnonneg (i : Fin 2) :
        0 ≤ star (fun c => x (i, c)) ⬝ᵥ
          (B i *ᵥ fun c => x (i, c)) :=
      (hB i).posSemidef.dotProduct_mulVec_nonneg _
    have hex : ∃ i : Fin 2, (fun c => x (i, c)) ≠ 0 := by
      by_contra h
      apply hx
      funext p
      have hs : (fun c => x (p.1, c)) = 0 := by
        by_contra hn
        exact h ⟨p.1, hn⟩
      exact congrFun hs p.2
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => hnonneg j)
      ⟨i, Finset.mem_univ i, (hB i).dotProduct_mulVec_pos hi⟩

/-- The original literal two-block coefficient formula in coordinates
`(i,(b,a))`, `(j,(d,c))`. Its diagonal block is `(Ri i)⁻¹ᵀ ⊗ₖ Si i`. -/
def blockModularMatrix (Si Ri : Fin 2 → Matrix N N ℂ) :
    Matrix (Fin 2 × (N × N)) (Fin 2 × (N × N)) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      ((Ri p.1)⁻¹) q.2.1 p.2.1 * (Si p.1) p.2.2 q.2.2
    else 0

/-- Literal equality identifies the inverse-transpose orientation exactly. -/
theorem blockModularMatrix_eq_twoBlock
    (Si Ri : Fin 2 → Matrix N N ℂ) :
    blockModularMatrix Si Ri =
      twoBlock (fun i => ((Ri i)⁻¹)ᵀ ⊗ₖ Si i) := by
  rfl

/-- Both right and left block families must be strictly positive definite. -/
theorem blockModularMatrix_posDef
    (Si Ri : Fin 2 → Matrix N N ℂ)
    (hSi : ∀ i, (Si i).PosDef)
    (hRi : ∀ i, (Ri i).PosDef) :
    (blockModularMatrix Si Ri).PosDef := by
  rw [blockModularMatrix_eq_twoBlock]
  exact twoBlock_posDef _ (fun i => modular_posDef _ _ (hSi i) (hRi i))


end C126ModularHSSupermatrixPosDefDraft
