/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.EulerOfficers.Orthogonality
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Complete families of orthogonal Latin squares of prime power order

A finite field with `n` elements gives `n - 1` mutually orthogonal Latin squares of order `n`.

Adapted from `PaperLib/Combinatorics/Configuration/MOLS.lean` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), release v4.36.0
(commit 73c76b4). Only the declarations used by the main theorem are kept, in the namespace
`EulerOfficers`; their proofs are unchanged.
-/

@[expose] public section

namespace EulerOfficers

/-! ### Latin square equivalence transport and complete MOLS existence -/

namespace LatinSquare

section TransportAndCompleteMOLS

variable {α β ι ι' : Type*}

/-- Transport a bundled Latin square `L` along a bijection `e : α ≃ β` by conjugating rows,
columns, and symbols simultaneously. -/
def congr (L : LatinSquare α) (e : α ≃ β) : LatinSquare β where
  toFun x y := e (L (e.symm x) (e.symm y))
  row_bijective x := e.bijective.comp ((L.row_bijective (e.symm x)).comp e.symm.bijective)
  col_bijective y := e.bijective.comp ((L.col_bijective (e.symm y)).comp e.symm.bijective)

@[simp, grind =] lemma congr_apply (L : LatinSquare α) (e : α ≃ β) (x y : β) :
    L.congr e x y = e (L (e.symm x) (e.symm y)) := rfl

/-- Transporting two orthogonal Latin squares along a common bijection preserves orthogonality. -/
theorem Orthogonal.congr {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) (e : α ≃ β) :
    (L₁.congr e).Orthogonal (L₂.congr e) := by
  have hcomp :
      (fun p : β × β ↦ (L₁.congr e p.1 p.2, L₂.congr e p.1 p.2)) =
        (e.prodCongr e) ∘ (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) ∘
          (e.symm.prodCongr e.symm) := by
    ext ⟨x, y⟩ <;> rfl
  rw [orthogonal_iff, hcomp]
  exact (e.prodCongr e).bijective.comp (h.comp (e.symm.prodCongr e.symm).bijective)

/-- Reindexing and transporting a mutually orthogonal family along bijections preserves mutual
orthogonality. -/
theorem AreMutuallyOrthogonal.congr {F : ι → LatinSquare α} (hF : AreMutuallyOrthogonal F)
    (eι : ι' ≃ ι) (eα : α ≃ β) :
    AreMutuallyOrthogonal (fun k ↦ (F (eι k)).congr eα) :=
  fun _ _ hne ↦ (hF (eι.injective.ne hne)).congr eα

/-- Existence of a complete set of `n - 1` mutually orthogonal Latin squares of order `n` on
`Fin n`. -/
def ExistsCompleteMOLS (n : ℕ) : Prop :=
  ∃ F : Fin (n - 1) → LatinSquare (Fin n), AreMutuallyOrthogonal F

/-- Any finite mutually orthogonal family of `|α| - 1` Latin squares on a finite carrier `α` yields
`LatinSquare.ExistsCompleteMOLS (Fintype.card α)`. -/
theorem existsCompleteMOLS_of_card_eq [Fintype α] [Fintype ι] {F : ι → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) (hcard : Fintype.card ι + 1 = Fintype.card α) :
    ExistsCompleteMOLS (Fintype.card α) := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eι : Fin (Fintype.card α - 1) ≃ ι :=
    (Fintype.equivFinOfCardEq (by omega : Fintype.card ι = Fintype.card α - 1)).symm
  exact ⟨fun k ↦ (F (eι k)).congr eα, hF.congr eι eα⟩

/-- Every finite field `K` of cardinality `n` yields a complete set of `n - 1` mutually orthogonal
Latin squares of order `n`. -/
theorem existsCompleteMOLS_of_card_field {n : ℕ} (K : Type*) [Field K] [Finite K]
    (hcard : Nat.card K = n) : ExistsCompleteMOLS n := by
  classical
  cases nonempty_fintype K
  have hfn : Fintype.card K = n := Nat.card_eq_fintype_card.symm.trans hcard
  rw [← hfn]
  exact existsCompleteMOLS_of_card_eq (areMutuallyOrthogonal_linearField K)
    (Fintype.card_eq_card_units_add_one K).symm

/-- Every nontrivial prime-power order `p ^ k` (`k ≠ 0`) admits a complete set of `p ^ k - 1`
mutually orthogonal Latin squares. -/
theorem existsCompleteMOLS_of_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ExistsCompleteMOLS (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  exact existsCompleteMOLS_of_card_field (GaloisField p k) (GaloisField.card p k hk)

end TransportAndCompleteMOLS

end LatinSquare

end EulerOfficers
