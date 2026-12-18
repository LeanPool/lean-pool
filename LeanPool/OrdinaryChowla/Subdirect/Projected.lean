/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Raw
public import LeanPool.OrdinaryChowla.OrbitNet.Coefficient
public import LeanPool.OrdinaryChowla.PrimeTwist.ChartCoordinates
public import LeanPool.OrdinaryChowla.StepDrop.Statement
public import LeanPool.OrdinaryChowla.Subdirect.Projection
public import LeanPool.OrdinaryChowla.Subdirect.RealQuotient
public import LeanPool.OrdinaryChowla.Terminal.Coordinate

/-! # Projected two-step edge before choosing a common automorphism -/

@[expose] public section
noncomputable section

/-! ## The projected logarithm of a polynomial orbit -/

section

open scoped TensorProduct
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open Chowla.StepDrop Chowla.PrimeTwist.Spectrum
namespace Chowla.Subdirect

variable {M : Type*} [AddCommGroup M] [Module ℚ M] [Module ℝ M]
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m N : ℕ}

theorem coeffEval_apply (χ : M →ₗ[ℝ] ℝ) (g : VectorPolynomial Unit ℚ M)
    (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (fun n => χ (coefficients g (Finsupp.single () n))) t =
      χ (eval (fun _ => t) g) := by
  conv_rhs => rw [Chowla.OrbitNet.univariate_sum _ hd]
  rw [coeffEval, ← Fin.sum_univ_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_single_index (by simp), map_rat_smul,
    Rat.smul_def, Rat.cast_pow, mul_comm]

variable (F : Frame L m) (φ : L ≃ₗ⁅ℚ⁆ L) (g : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

/-- Horizontal projection of the mapped coefficient of an orbit logarithm. -/
def orbitV (n : ℕ) : Fin F.k → ℝ :=
  F.realHorizontal (realificationLieHom φ.toLieHom (coefficients g (Finsupp.single () n)))

/-- Central projection of the mapped coefficient of an orbit logarithm. -/
def orbitZ (n : ℕ) : ℝ :=
  F.realScalar (realificationLieHom φ.toLieHom (coefficients g (Finsupp.single () n)))

theorem orbitV_eval (hd : DegreeLE wt N g) (t : ℚ) :
    vectorEval N (orbitV F φ g) t =
      F.realHorizontal (realificationLieHom φ.toLieHom (eval (fun _ => t) g)) := by
  funext i
  exact coeffEval_apply
    (((LinearMap.proj i).comp F.realHorizontal).comp (realificationLieHom φ.toLieHom).toLinearMap)
    g hd t

theorem orbitZ_eval (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (orbitZ F φ g) t =
      F.realScalar (realificationLieHom φ.toLieHom (eval (fun _ => t) g)) :=
  coeffEval_apply (F.realScalar.comp (realificationLieHom φ.toLieHom).toLinearMap) g hd t

end Chowla.Subdirect

end

namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Subdirect
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d}

/-- Horizontal coefficient data of the given niltest orbit. -/
def horiz (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (A : Nil G) : ℕ → Fin F.k → ℝ :=
  orbitV F φ A.orbit.log

/-- Central coefficient data of the given niltest orbit. -/
def vertical (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (A : Nil G) : ℕ → ℝ :=
  orbitZ F φ A.orbit.log

/-- This is a single edge. The frame is fixed before selecting the edge. -/
def Projected (F : Frame G.L d) (h u p q : ℕ) (A T : Nil G) (Q r : ℝ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r + 2) ^ 8) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (r + 2) ^ 8) ∧
    ∃ b₀ : ℕ, 0 < b₀ ∧ (b₀ : ℝ) ≤ exp ((r + 2) ^ 120) ∧ ∃ c D,
      Nonempty (Lift.Poly.RawEdge F.bracket (2 * s) b₀ (horiz F .refl A) (horiz F φ T)
        (vertical F .refl A) (vertical F φ T) p q c D
        (exp ((r + 2) ^ 120)) ((u : ℝ) / q) ((h : ℝ) / Q))

end Chowla.Terminal
