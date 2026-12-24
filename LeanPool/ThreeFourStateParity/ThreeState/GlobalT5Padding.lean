/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.GlobalT5Relabel

public import Mathlib.Data.Matrix.Block

/-! # Unreachable-state padding of the actual range-one rate model -/

@[expose] public section

noncomputable section
open Matrix Finset
open scoped BigOperators Matrix.Norms.Operator

namespace C153.GlobalT5
open C153.FiniteSampleCH C153.ThreeStateC1

/-- The algebra homomorphism embedding a pair of matrices as diagonal blocks. -/
def blockSumHom (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    (Matrix α α ℂ × Matrix β β ℂ) →ₐ[ℂ] Matrix (α ⊕ β) (α ⊕ β) ℂ where
  toFun P := Matrix.fromBlocks P.1 0 0 P.2
  map_one' := by ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  map_zero' := by simp
  map_mul' P Q := by simp [Matrix.fromBlocks_multiply]
  map_add' P Q := by simp [Matrix.fromBlocks_add]
  commutes' c := by
    ext (i | i) (j | j) <;> simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply]

theorem exp_fromBlocks_inactive {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) :
    NormedSpace.exp (Matrix.fromBlocks A 0 0 (0 : Matrix β β ℂ)) =
      Matrix.fromBlocks (NormedSpace.exp A) 0 0 1 := by
  let f := blockSumHom α β
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  let P : Matrix α α ℂ × Matrix β β ℂ := (A,0)
  have hP : NormedSpace.exp P = (NormedSpace.exp A, 1) := by
    apply Prod.ext
    · exact Prod.fst_exp P
    · calc
        _ = NormedSpace.exp P.2 := Prod.snd_exp P
        _ = _ := NormedSpace.exp_zero
  exact (NormedSpace.map_exp f hf P).symm.trans (congrArg f hP)

/-- The indexing equivalence between split active/isolated phases and the enlarged finite set. -/
def padIndex (q p : ℕ) : Fin q ⊕ Fin p ≃ Fin (q+p) := finSumFinEquiv

theorem sum_padIndex {T : Type*} [AddCommMonoid T] {q p : ℕ} (g : Fin (q + p) → T) :
    (∑ i, g i) = (∑ i : Fin q, g (padIndex q p (.inl i))) +
      (∑ j : Fin p, g (padIndex q p (.inr j))) := by
  rw [← (padIndex q p).sum_comp g, Fintype.sum_sum_type]

/-- The original marked rate between active phases, and zero on any isolated phase. -/
def padRate {q R p : ℕ} (m : Model q R) (a b : Fin q ⊕ Fin p) (r : ℤ) : ℝ :=
  match a, b with
  | .inl i, .inl j => m.rates i j r
  | _, _ => 0

/-- The initial mass on active phases and zero mass on isolated phases. -/
def padPreparation {q R p : ℕ} (m : Model q R) (b : Fin q ⊕ Fin p) : ℝ :=
  match b with
  | .inl i => m.preparation i
  | .inr _ => 0

/-- The padding adds no jumps into or out of the new states, and puts
zero initial mass there. It makes no change to any actual marked rate
or preparation coordinate of the original model. -/
def padModel {q R : ℕ} (m : Model q R) (p : ℕ) : Model (q+p) R where
  rates := fun a b => padRate m ((padIndex q p).symm a) ((padIndex q p).symm b)
  rates_nonneg := by
    intro a b r
    cases (padIndex q p).symm a <;> cases (padIndex q p).symm b <;>
      simp [padRate, m.rates_nonneg]
  rates_support := by
    intro a b r hr
    cases (padIndex q p).symm a <;> cases (padIndex q p).symm b <;>
      simp [padRate, m.rates_support _ _ r hr]
  preparation := fun b => padPreparation m ((padIndex q p).symm b)
  preparation_nonneg := by
    intro b
    cases (padIndex q p).symm b <;> simp [padPreparation, m.preparation_nonneg]
  preparation_sum := by
    rw [sum_padIndex]
    simpa only [Equiv.symm_apply_apply, padPreparation, Finset.sum_const_zero, add_zero] using
      m.preparation_sum

@[simp] theorem padded_rates {q R p : ℕ} (m : Model q R) (i j : Fin q ⊕ Fin p) (r : ℤ) :
    (padModel m p).rates (padIndex q p i) (padIndex q p j) r = padRate m i j r := by
  simp only [padModel, Equiv.symm_apply_apply]

@[simp] theorem padded_preparation {q R p : ℕ} (m : Model q R) (j : Fin q ⊕ Fin p) :
    (padModel m p).preparation (padIndex q p j) = padPreparation m j := by
  simp only [padModel, Equiv.symm_apply_apply]

@[simp] theorem padded_exit_active {q R p : ℕ} (m : Model q R) (j : Fin q) :
    (padModel m p).exitRate (padIndex q p (.inl j)) = m.exitRate j := by
  rw [Model.exitRate, sum_padIndex (q:=q) (p:=p)]
  simp [padded_rates, padRate, Model.exitRate]

@[simp] theorem padded_exit_inactive {q R p : ℕ} (m : Model q R) (j : Fin p) :
    (padModel m p).exitRate (padIndex q p (.inr j)) = 0 := by
  rw [Model.exitRate, sum_padIndex (q:=q) (p:=p)]
  simp [padded_rates, padRate]

theorem padded_tilted {q R : ℕ} (m : Model q R) (p : ℕ) (z : ℂ) :
    (padModel m p).tilted z =
      Matrix.reindex (padIndex q p) (padIndex q p)
        (Matrix.fromBlocks (m.tilted z) 0 0 (0 : Matrix (Fin p) (Fin p) ℂ)) := by
  ext a b
  obtain ⟨i,rfl⟩ := (padIndex q p).surjective a
  obtain ⟨j,rfl⟩ := (padIndex q p).surjective b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i <;> cases j <;>
    simp [Model.tilted, padRate, (padIndex q p).injective.eq_iff]

theorem padded_visible {q R p : ℕ} (m : Model q R)
    (A : Matrix (Fin q) (Fin q) ℂ) (D : Matrix (Fin p) (Fin p) ℂ) :
    visible (Matrix.reindex (padIndex q p) (padIndex q p) (Matrix.fromBlocks A 0 0 D))
      (fun b => ((padModel m p).preparation b : ℂ)) =
      visible A (fun b => (m.preparation b : ℂ)) := by
  unfold visible
  simp_rw [sum_padIndex (q:=q) (p:=p)]
  simp [padPreparation, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem padded_endpoint {q R : ℕ} (m : Model q R) (p : ℕ) (z : ℂ) (n : ℕ) :
    (padModel m p).endpoint z n = m.endpoint z n := by
  rw [Model.endpoint, Model.endpoint, padded_tilted]
  have hs :
      n • Matrix.reindex (padIndex q p) (padIndex q p)
          (Matrix.fromBlocks (m.tilted z) 0 0 (0 : Matrix (Fin p) (Fin p) ℂ)) =
        Matrix.reindex (padIndex q p) (padIndex q p)
          (Matrix.fromBlocks (n • m.tilted z) 0 0 (0 : Matrix (Fin p) (Fin p) ℂ)) := by
    change Matrix.reindex (padIndex q p) (padIndex q p)
          (n • Matrix.fromBlocks (m.tilted z) 0 0 (0 : Matrix (Fin p) (Fin p) ℂ)) = _
    rw [Matrix.fromBlocks_smul]
    simp
  rw [hs, reindex_exp, exp_fromBlocks_inactive, padded_visible]

/-- Extend a model to exactly three phases using only unreachable phases. -/
def padToThree {q : ℕ} (m : Model q 1) (hq : q ≤ 3) : PhysicalThree :=
  relabelModel (padModel m (3-q)) (finCongr (by omega))

theorem padToThree_endpoint {q : ℕ} (m : Model q 1) (hq : q ≤ 3) (z : ℂ) (n : ℕ) :
    (padToThree m hq).endpoint z n = m.endpoint z n := by
  rw [padToThree, relabel_endpoint, padded_endpoint]

end C153.GlobalT5
