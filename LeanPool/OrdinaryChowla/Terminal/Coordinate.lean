/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Pair.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Projecting the two factors of a polynomial comparison -/

@[expose] public section
noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

/-- Single finite index encoding a pair of coordinate indices. -/
def slot (d : ℕ) (i : Bool) (j : Fin d) :
    Fin (Fintype.card (Σ _ : Bool, Fin d)) :=
  Fintype.equivFin _ ⟨i, j⟩

theorem proj_rat (G : Geometry s d) (x : Bool → G.L) (i : Bool) (j : Fin d) :
    (square G).basis.repr x (slot d i j) = G.model.basis.repr (x i) j := by
  change (productFinBasis (fun _ : Bool => G.model)).repr x (slot d i j) = _
  rw [productFinBasis, Basis.repr_reindex_apply, slot, Equiv.symm_apply_apply, Pi.basis_repr]

theorem proj_real (G : Geometry s d) (x : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) (j : Fin d) :
    ((square G).basis.baseChange ℝ).repr x (slot d i j) =
      (G.model.basis.baseChange ℝ).repr
        (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) j := by
  induction x using TensorProduct.inductionOn with
  | tmul t x =>
    rw [realificationLieHom_tmul, Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul,
      proj_rat]
    rfl
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem proj_slow {E : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) (i : Bool) (j : Fin d) (n : ℕ) :
    |(G.model.basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
        (coefficients E.coord.val (Finsupp.single () n))) j| * H ^ n ≤ exp p := by
  have ht := hE (Finsupp.single () n) (slot d i j)
  have hs : monomialScale (fun _ : Unit => H) (Finsupp.single () n) = H ^ n := by
    simp [monomialScale, Finsupp.prod_single_index]
  rw [proj_real, hs] at ht
  exact (le_div_iff₀ (pow_pos hH n)).mp ht

theorem proj_grid {V : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (i : Bool) (j : Fin d) (n : ℕ) :
    ∃ a : ℤ, (G.model.basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
        (coefficients V.coord.val (Finsupp.single () n))) j = (a : ℝ) / m := by
  obtain ⟨z, hz⟩ := hV
  let t := (Finsupp.single () n, slot d i j)
  refine ⟨z t, (eq_div_iff (by positivity : (m : ℝ) ≠ 0)).mpr ?_⟩
  rw [mul_comm, ← proj_real]
  exact (congrFun hz t).symm

end Chowla.Terminal
