/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Geometry
public import LeanPool.OrdinaryChowla.Direct.Projection
public import LeanPool.OrdinaryChowla.Direct.Target
public import LeanPool.OrdinaryChowla.Progressions.Estimates.ProductOrbitCongruence
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealificationModuleTopology
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.CyclicNiltestApproximation

/-! # Product manifold for a finite tuple of tracks

The product lifts tuples of polynomial trajectories simultaneously.
Each coordinate projection is a filtered Lie map and its value agrees
before as well as after passage to the lattice quotient.
-/

@[expose] public section
noncomputable section

/-! ## The filtered product manifold and its projections -/

section

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Joint

open NilpotentLieFiltration (piRealOrbit piRealOrbit_project_log)

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

/-- Rational nilmanifold in each factor of the product. -/
abbrev factors (i : ι) := (D i).model

/-- Joint geometry on the product of the underlying Lie algebras. -/
def space : Geometry s (Fintype.card (Σ i, Fin (d i))) := by
  let : FiniteDimensional ℚ (∀ i, (D i).L) :=
    (productFinBasis (factors D)).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    realification_moduleTopology_t2 (productFinBasis (factors D))
  exact { L := ∀ i, (D i).L, model := pi (factors D) }

/-- Lie algebra homomorphism evaluating at the chosen factor. -/
def projection (i : ι) : (space D).L →ₗ⁅ℚ⁆ (D i).L :=
  liePiEval (M := fun j => (D j).L) i

theorem layers (i : ι) (j : ℕ) (x : (space D).L)
    (hx : x ∈ (space D).model.filtration.layer j) :
    projection D i x ∈ (D i).model.filtration.layer j :=
  (NilpotentLieFiltration.mem_pi_layer (fun a => (D a).model.filtration) j x).mp hx i

/-- Projection of a polynomial orbit to one factor. -/
def project (i : ι) : (space D).Orbit →* (D i).Orbit :=
  projectOrbit (space D).model.filtration (D i).model.filtration (projection D i) (layers D i)

/-- Product orbit associated to a family of polynomial orbits. -/
def combine (g : ∀ i, (D i).Orbit) : (space D).Orbit :=
  piRealOrbit (fun i => (D i).model.filtration) g

theorem project_combine (i : ι) (g : ∀ i, (D i).Orbit) :
    project D i (combine D g) = g i := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact piRealOrbit_project_log (fun a => (D a).model.filtration) g i

end Joint
end Chowla.Direct

end

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Real (exp)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (track)
open NilpotentLieFiltration (piRealOrbit_eval)

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Joint

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

theorem bound {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hD : ∀ i, (D i).model.GeometryComplexityLE p) :
    (space D).model.GeometryComplexityLE ((p + 2) ^ 2) :=
  pi_geometry (factors D) hp hι hD

/-- Map from the product nilmanifold to a single factor. -/
def view (i : ι) : (space D).model.Space → (D i).model.Space :=
  productProjection (factors D) i

theorem height (i : ι) {p : ℝ} (hp : 0 ≤ p) (k : Fin (d i))
    (j : Fin (Fintype.card (Σ i, Fin (d i)))) :
    rationalLogHeight ((D i).model.basis.repr (projection D i ((space D).model.basis j)) k) ≤ p :=
  rationalLogHeight_le_of_height (productProjection_matrix_height (factors D) i j k)
    (by simpa using Real.one_le_exp_iff.mpr hp)

theorem view_read (i : ι) (g : (space D).Orbit) (n : ℕ) :
    view D i ((track (space D)).read g n) = (track (D i)).read (project D i g) n :=
  congrArg (QuotientGroup.mk : (D i).model.RealGroup → (D i).model.Space)
    (projectOrbit_eval (space D).model.filtration (D i).model.filtration
      (projection D i) (layers D i) g (fun _ => n)).symm

theorem view_combine (i : ι) (g : ∀ i, (D i).Orbit) (n : ℕ) :
    view D i ((track (space D)).read (combine D g) n) = (track (D i)).read (g i) n := by
  rw [view_read, project_combine]

theorem lip {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hD : ∀ i, (D i).model.GeometryComplexityLE p) (i : ι)
    (x y : (space D).model.Space) :
    (track (D i)).d (view D i x) (view D i y) ≤
      exp ((p ^ 2 + p + 3) ^ 2) * (track (space D)).d x y := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).hausdorff
  let := (pi (factors D)).metricSpace
  let := (D i).model.metricSpace
  exact ((productProjection_lipschitz (factors D) i).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (productProjection_lipschitz_bound (factors D) hp hι hD i)
      ((track (space D)).nonneg x y))

/-- Product observable evaluated along the simultaneous trajectory. -/
def test {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) : (space D).Observable (productNiltestBudget p) := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).hausdorff
  let T := fun i => (a i).val
  have hc (i : ι) : (T i).ComplexityLE p := (a i).property.1
  have hb (i : ι) : (T i).normBound ≤ 1 := (a i).property.2
  exact ⟨unitBoundedPiNiltest (factors D) T hp hι hc hb,
    unitBoundedPiNiltest_complexity (factors D) T hp hι hc hb, le_rfl⟩

theorem test_orbit {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) :
    (test D hp hι a).val.orbit = combine D (fun i => (a i).val.orbit) := rfl

theorem test_observable {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) (z : (space D).model.Space) :
    (test D hp hι a).val.observable z = ∏ i, (a i).val.observable (view D i z) := rfl

theorem test_eval {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) (x : Unit → ℤ) :
    (test D hp hι a).val.eval x = ∏ i, (a i).val.eval x := by
  rw [Niltest.eval, test_observable, test_orbit]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (a i).val.observable
    (congrArg (QuotientGroup.mk : (D i).model.RealGroup → (D i).model.Space)
      (piRealOrbit_eval (fun j => (D j).model.filtration) (fun j => (a j).val.orbit) x i))

end Joint
end Chowla.Direct
