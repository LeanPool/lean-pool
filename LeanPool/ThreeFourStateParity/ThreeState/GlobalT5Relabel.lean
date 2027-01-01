/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.ThreeStateRatePartition

public import Mathlib.Data.Fin.Tuple.Sort

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Exact state relabeling, including the original preparation and readout -/

@[expose] public section

noncomputable section
open Matrix Finset
open scoped BigOperators Matrix.Norms.Operator

namespace C153.GlobalT5

open C153.FiniteSampleCH C153.ThreeStateC1

theorem reindex_exp {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have h : Continuous f := f.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact (NormedSpace.map_exp f h A).symm

/-- Rearrange both indices of every marked rate and the one-time
preparation. The observation stays the sum of all phases. -/
def relabelModel {q k R : ℕ} (m : Model q R) (e : Fin q ≃ Fin k) : Model k R where
  rates := fun a b r => m.rates (e.symm a) (e.symm b) r
  rates_nonneg := fun _ _ _ => m.rates_nonneg _ _ _
  rates_support := fun _ _ _ => m.rates_support _ _ _
  preparation := fun b => m.preparation (e.symm b)
  preparation_nonneg := fun _ => m.preparation_nonneg _
  preparation_sum := (e.symm.sum_comp m.preparation).trans m.preparation_sum

theorem relabel_exitRate {q k R : ℕ} (m : Model q R) (e : Fin q ≃ Fin k) (b : Fin k) :
    (relabelModel m e).exitRate b = m.exitRate (e.symm b) := by
  exact e.symm.sum_comp (fun a => ∑ r ∈ Finset.Icc (-(R:ℤ)) (R:ℤ), m.rates a (e.symm b) r)

theorem relabel_tilted {q k R : ℕ} (m : Model q R) (e : Fin q ≃ Fin k) (z : ℂ) :
    (relabelModel m e).tilted z = Matrix.reindex e e (m.tilted z) := by
  ext a b
  change (relabelModel m e).tilted z a b = m.tilted z (e.symm a) (e.symm b)
  simp only [Model.tilted, relabel_exitRate, e.symm.injective.eq_iff]
  rfl

theorem visible_reindex {q k : ℕ} (e : Fin q ≃ Fin k)
    (A : Matrix (Fin q) (Fin q) ℂ) (π : Fin q → ℂ) :
    visible (Matrix.reindex e e A) (π ∘ e.symm) = visible A π := by
  unfold visible
  calc
    _ = ∑ a : Fin k, ∑ b : Fin q, A (e.symm a) b * π b := by
      apply Finset.sum_congr rfl
      intro a _
      exact e.symm.sum_comp (fun b => A (e.symm a) b * π b)
    _ = _ := e.symm.sum_comp (fun a => ∑ b : Fin q, A a b * π b)

theorem relabel_endpoint {q k R : ℕ} (m : Model q R) (e : Fin q ≃ Fin k) (z : ℂ) (n : ℕ) :
    (relabelModel m e).endpoint z n = m.endpoint z n := by
  have hs : n • (relabelModel m e).tilted z = Matrix.reindex e e (n • m.tilted z) := by
    rw [relabel_tilted]
    rfl
  rw [Model.endpoint, Model.endpoint, hs, reindex_exp]
  exact visible_reindex e (NormedSpace.exp (n • m.tilted z)) (fun b => (m.preparation b : ℂ))

theorem relabel_diagonalRate (m : PhysicalThree) (e : Equiv.Perm (Fin 3)) (j : Fin 3) :
    diagonalRate (relabelModel m e) j = diagonalRate m (e.symm j) := by
  have h := congrArg (fun M : MatThree => M j j) (relabel_tilted m e (-1))
  change parityGenerator (relabelModel m e) j j = parityGenerator m (e.symm j) (e.symm j) at h
  simp only [parityGenerator_diag_rates, neg_inj] at h
  exact_mod_cast h

/-- Relabel the physical phases in decreasing signed-diagonal order. -/
def sortedModel (m : PhysicalThree) : PhysicalThree :=
  relabelModel m (Tuple.sortDesc (diagonalRate m)).symm

theorem sortedModel_diagonalRate {m : PhysicalThree} {i j : Fin 3} (h : i ≤ j) :
    diagonalRate (sortedModel m) j ≤ diagonalRate (sortedModel m) i := by
  simpa only [sortedModel, relabel_diagonalRate, Equiv.symm_symm, Function.comp_apply] using
    (Tuple.antitone_sortDesc (diagonalRate m)) h

theorem sortedModel_endpoint (m : PhysicalThree) (z : ℂ) (n : ℕ) :
    (sortedModel m).endpoint z n = m.endpoint z n :=
  relabel_endpoint m _ z n

end C153.GlobalT5
