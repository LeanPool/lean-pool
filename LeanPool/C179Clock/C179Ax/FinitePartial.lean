/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-! # Finite Partial

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.FinitePartial
open Polynomial
variable {C A E F : Type*} [Field C] [Field A] [Field E] [Field F] [CharZero A]
    [Algebra C A] [Algebra A E] [Algebra C E] [IsScalarTower C A E]

/-- A base-linear derivation on A extends through a finite separable field E,
retaining the original base C as constants, not merely a Z-linear structure. -/
theorem exists_extension [FiniteDimensional A E] (d : Derivation C A A) :
    ∃ D : Derivation C E E, ∀ a : A, D (algebraMap A E a)=algebraMap A E (d a) := by
  let : Differential A := ⟨d.restrictScalars ℤ⟩
  let : Differential E := Differential.differentialFiniteDimensional A E
  let : DifferentialAlgebra A E := Differential.differentialAlgebraFiniteDimensional
  let e : Derivation ℤ E E := Differential.deriv
  have extA a : e (algebraMap A E a)=algebraMap A E (d a) := deriv_algebraMap a
  have extC c : e (algebraMap C E c)=0 := by
    rw [IsScalarTower.algebraMap_apply C A E,extA,d.map_algebraMap,map_zero]
  let D : Derivation C E E := {
    toFun := e
    map_add' := map_add e
    map_smul' := fun c z => by
      simp only
        [RingHom.id_apply,Algebra.smul_def,e.leibniz,extC,Algebra.algebraMap_self_apply,
          mul_zero,add_zero]
    map_one_eq_zero' := e.map_one_eq_zero
    leibniz' := e.leibniz }
  exact ⟨D,extA⟩

variable [Algebra E F] [Algebra C F] [Algebra A F] [IsScalarTower A E F]

omit [CharZero A] in
/-- Uniqueness also for ambient-valued derivations (an ambient derivative of
a generated field need not land in that generated field). -/
theorem ambient_unique (d e : Derivation C E F)
    (h : ∀ a : A,d (algebraMap A E a)=e (algebraMap A E a)) (x : E)
    (ha : IsSeparable A x) : d x=e x := by
  have r : d.compAlgebraMap A=e.compAlgebraMap A := Derivation.ext h
  have hd := Derivation.apply_aeval_eq (A:=A) d x (minpoly A x)
  have he := Derivation.apply_aeval_eq (A:=A) e x (minpoly A x)
  rw [minpoly.aeval,map_zero,r] at hd
  rw [minpoly.aeval,map_zero] at he
  have m := add_left_cancel (hd.symm.trans he)
  simp only [Algebra.smul_def] at m
  exact mul_left_cancel₀ ((map_ne_zero_iff (algebraMap E F) (algebraMap E F).injective).mpr
    (ha.aeval_derivative_ne_zero (minpoly.aeval A x))) m

end C179Ax.FinitePartial
