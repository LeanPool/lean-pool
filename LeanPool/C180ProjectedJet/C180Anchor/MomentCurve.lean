/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180ReviewModel.ProjectedJet
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Ring

/-! The original deterministic lattice anchor search against finite
proper affine subspaces. The product polynomial retains the explicit
d times N bound without any rationality premise on the constraints. -/

@[expose] public section

noncomputable section
open Set Finset Polynomial LinearMap Submodule
open scoped BigOperators

namespace C180.Anchor

/-- Integer moment curve at a natural-number trial parameter. -/
def latticeMoment (d t : ℕ) : Lattice d := fun i => (t : ℤ) ^ (i.val + 1)

/-- Real moment curve used for affine avoidance. -/
def moment (d : ℕ) (t : ℝ) : Space d := fun i => t ^ (i.val + 1)

theorem physical_moment (d t : ℕ) : physical (latticeMoment d t) = moment d t := by
  funext i
  simp [physical, latticeMoment, moment]

theorem basis_coordinate_sum {d : ℕ} (v : Space d) :
    (∑ i : Fin d, v i • Pi.single i (1 : ℝ)) = v := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp

/-- Polynomial testing whether the moment curve meets an affine constraint. -/
def blockingPolynomial {d : ℕ} (f : Space d →ₗ[ℝ] ℝ) (b : Space d) : ℝ[X] :=
  C (f (-b)) + ∑ i : Fin d, C (f (Pi.single i 1)) * X ^ (i.val + 1)

theorem blocking_evaluation {d : ℕ} (f : Space d →ₗ[ℝ] ℝ) (b : Space d) (t : ℝ) :
    (blockingPolynomial f b).eval t = f (moment d t - b) := by
  rw [sub_eq_add_neg, map_add, ←basis_coordinate_sum (moment d t), map_sum]
  simp only [blockingPolynomial, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
    map_smul, smul_eq_mul, moment]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem blocking_coefficient {d : ℕ} (f : Space d →ₗ[ℝ] ℝ) (b : Space d) (j : Fin d) :
    (blockingPolynomial f b).coeff (j.val + 1) = f (Pi.single j 1) := by
  classical
  unfold blockingPolynomial
  rw [coeff_add, coeff_C, ite_eq_right (Nat.succ_ne_zero _), zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
  · intro i hi ij
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (show j.val + 1 ≠ i.val + 1 from
      fun h => ij (Fin.ext (Nat.succ.inj h).symm)), mul_zero]
  · simp

theorem blocking_nonzero {d : ℕ} {f : Space d →ₗ[ℝ] ℝ} (nf : f ≠ 0) (b : Space d) :
    blockingPolynomial f b ≠ 0 := by
  intro eq
  apply nf
  apply LinearMap.ext
  intro v
  have h (i : Fin d) : f (Pi.single i 1) = 0 := by
    rw [←blocking_coefficient f b i, eq, coeff_zero]
  rw [←basis_coordinate_sum v, map_sum]
  simp [h]

theorem blocking_degree {d : ℕ} (f : Space d →ₗ[ℝ] ℝ) (b : Space d) :
    (blockingPolynomial f b).natDegree ≤ d := by
  unfold blockingPolynomial
  apply (natDegree_add_le _ _).trans
  rw [max_le_iff, natDegree_C]
  refine ⟨Nat.zero_le _, natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)⟩
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_of_lt i.isLt)

theorem lattice_moment_avoids_affine {d : ℕ} {I : Type*} [Fintype I]
    (P : I → Submodule ℝ (Space d)) (b : I → Space d) (prop : ∀ i, P i < ⊤) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ d * Fintype.card I + 1 ∧
      ∀ i, physical (latticeMoment d t) - b i ∉ P i := by
  classical
  choose f f0 fk using (fun i => Submodule.exists_le_ker_of_lt_top (P i) (prop i))
  let F (i : I) := blockingPolynomial (f i) (b i)
  let G := ∏ i, F i
  have nz : G ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => blocking_nonzero (f0 i) _)
  have degree : G.natDegree ≤ d * Fintype.card I := by
    calc
      _ ≤ ∑ i, (F i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : I, d := Finset.sum_le_sum (fun i _ => blocking_degree _ _)
      _ = _ := by simp [Nat.mul_comm]
  let N := d * Fintype.card I + 1
  let ticks : Finset ℝ := (Finset.range N).image (fun n : ℕ => ((n + 1 : ℕ) : ℝ))
  have inj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := by
    intro a b h
    change ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) at h
    exact Nat.succ.inj (by exact_mod_cast h)
  have num : ticks.card = N := by
    unfold ticks
    rw [Finset.card_image_of_injective _ inj, Finset.card_range]
  have short : G.roots.toFinset.card < N :=
    lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (G.card_roots'.trans degree))
      (Nat.lt_succ_self _)
  have outside : ∃ r ∈ ticks, r ∉ G.roots.toFinset := by
    by_contra no
    push Not at no
    have cc := Finset.card_le_card no
    rw [num] at cc
    omega
  obtain ⟨r, ri, ro⟩ := outside
  obtain ⟨t, tm, rfl⟩ := Finset.mem_image.1 ri
  refine ⟨t + 1, by omega, Nat.succ_le_of_lt (Finset.mem_range.1 tm), ?_⟩
  intro i hi
  have z := fk i hi
  change f i (physical (latticeMoment d (t + 1)) - b i) = 0 at z
  rw [physical_moment, ←blocking_evaluation] at z
  apply ro
  rw [Multiset.mem_toFinset, mem_roots nz, IsRoot.def]
  rw [show G=∏ j, F j from rfl, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) z

end C180.Anchor
