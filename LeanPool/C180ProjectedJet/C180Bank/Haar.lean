/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180ReviewModel.ProjectedJet
public import LeanPool.C180ProjectedJet.C180Bank.Cubic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi

/-! The actual continuous reference multipliers on the marked torus.
The two - coordinate normal form is injected into the ambient reciprocal
lattice; the cubic coefficient is its actual Haar integral. -/

@[expose] public section

noncomputable section
open Finset MeasureTheory AddMonoidAlgebra Complex
open scoped ComplexConjugate
namespace C180.Bank

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem one_coordinate_integral (k : ℤ) :
    (∫ x : AddCircle (1 : ℝ), AddCircle.fourier k x ∂AddCircle.haarAddCircle) =
      if k = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (AddCircle.fourier_add_half_inv_index h zero_lt_one)

theorem monomial_integral {ι : Type*} [Fintype ι] (k : Lattice ι) :
    (∫ x, monomial k x ∂haar ι) = if k = 0 then 1 else 0 := by
  classical
  change (∫ x : Torus ι, ∏ j, AddCircle.fourier (k j) (x j) ∂haar ι) = _
  rw [haar, integral_fintype_prod_eq_prod]
  simp_rw [one_coordinate_integral]
  split_ifs with h
  · simp [h]
  · have hh : ∃ j, k j ≠ 0 := by
      by_contra! e
      exact h (funext e)
    obtain ⟨j, hj⟩ := hh
    exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])

theorem physical_single {G ι : Type*} [AddMonoid G] [Fintype ι] (L : G →+ Lattice ι)
    (k : G) (c : ℂ) : physical L (single k c) = c • monomial (L k) := by
  simp [physical, monomialHom]

theorem physical_mean {G ι : Type*} [AddMonoid G] [Fintype ι] (L : G →+ Lattice ι)
    (h : Function.Injective L) (P : FourierPoly G) :
    average (physical L P) = meanTerm P := by
  classical
  induction P using AddMonoidAlgebra.induction_on with
  | of k =>
    change average (physical L (single k 1)) = (single k (1 : ℂ)).coeff 0
    rw [physical_single, one_smul]
    change (∫ x, monomial (L k) x ∂haar ι) = _
    rw [monomial_integral, coeff_single, Finsupp.single_apply]
    simp only [map_eq_zero_iff _ h, eq_comm]
  | add P Q p q => rw [map_add, map_add, map_add, p, q]
  | smul c P p =>
    rw [map_smul, map_smul, p]
    rfl

/-- Map two integer plane coordinates to the target and anchor lattice directions. -/
def planeLattice {ι : Type*} (h a : Lattice ι) : Freq →+ Lattice ι where
  toFun k := k.1 • h + k.2 • a
  map_zero' := by simp
  map_add' x y := by
    change (x.1 + y.1) • h + (x.2 + y.2) • a = _
    simp only [add_zsmul]
    abel

/-- Cubic Haar moment after mapping a plane polynomial into the ambient torus. -/
def ambientCube {ι : Type*} [Fintype ι] (h a : Lattice ι) (P : PlanePoly) : ℂ :=
  average ((physical (planeLattice h a) P) ^ 3)

theorem actual_mixed_integral {ι : Type*} [Fintype ι] (h a : Lattice ι)
    (indep : Function.Injective (planeLattice h a))
    (P : PlanePoly) (m : ℤ) (A B : ℂ) (p : degree 0 P)
    (p0 : P.coeff 0 = 0) (realMode : P.coeff (-m, 0) = conj (P.coeff (m, 0))) :
    ambientCube h a (P + tone (0, 1) A + tone (m, 1) B) - ambientCube h a P -
      ambientCube h a (tone (0, 1) A) - ambientCube h a (tone (m, 1) B) =
      ((12 * (P.coeff (m, 0) * A * conj B).re : ℝ) : ℂ) := by
  simp only [ambientCube, ← map_pow, physical_mean _ indep]
  rw [tone_no_cubic _ _ rfl, tone_no_cubic _ _ rfl, sub_zero, sub_zero]
  exact compared_cubic P m A B p p0 realMode

end C180.Bank
