/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Transcendence.AffineSol
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Punctured lines and finite covers

We routinely work with restriction and base change; to avoid confusion between
maps on rings and points we use lowercase `a` etc. for ring elements, `p` for points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

/-- A line in the relative curve construction. -/
structure Line (k : Type) [Field k] where
  /-- The `d` parameter of `Line`, of type `k[X]`. -/
  d : k[X]
  ne : d ≠ 0

variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

/-- Coordinate ring (`Localization.Away`, with a short type name and instances). -/
def R : Type := Localization.Away L.d

instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away
  L.d))
instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))

instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d

instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance

/-- The parameter for the change-of-base and affine solution constructions, given by
  `algebraMap k[X] L.R X`. -/
def t : L.R := algebraMap k[X] L.R X

variable {M : Type*} [CommRing M] (ι : k →+* M)

/-- Evaluation at a point where the denominator doesn't vanish. -/
def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩

@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X)
    = z
  erw [IsLocalization.Away.lift_eq]
  simp

variable {ι}

theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f

theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this

theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p

/-- The poles for the change-of-base and affine solution constructions, given by `(L.d.map
  ι).roots.toFinset`. -/
def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset

theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]

/-- Base change by an arbitrary field map. -/
def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩

/-- Puncture at a finite set. -/
def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩

end Line

/-- Finite étale cover (given by its affine coordinate ring) of a punctured line.
We keep the k[X]- and k-actions explicit, for convenience when restricting scalars. -/
structure Cover (L : Line k) where
  /-- The carrier of `Cover`, of type `Type`. -/
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]

namespace Cover
variable {L : Line k}

attribute [instance] ring alg poly base towerPoly tower finite etale
instance : CoeSort (Cover L) Type := ⟨carrier⟩

variable (A : Cover L)

instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]

instance : Module.Free L.R A := by infer_instance

/-- The deg for the change-of-base and affine solution constructions, given by `Module.finrank
  L.R A`. -/
def deg : ℕ := Module.finrank L.R A

/-- The basis for the change-of-base and affine solution constructions, given by
  `Module.finBasis _ _`. -/
def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _

/-- The parameter for the change-of-base and affine solution constructions, given by
  `algebraMap L.R A L.t`. -/
def t : A := algebraMap L.R A L.t

theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm

variable {M : Type*} [CommRing M]

/-- The pt for the change-of-base and affine solution constructions, given by `Sol ι A`. -/
abbrev Pt (ι : k →+* M) := Sol ι A

/-- The parameter for the change-of-base and affine solution constructions, given by `p A.t`. -/
def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t

/-- The points of the cover above a fixed base coordinate. -/
abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}

/-- The res for the change-of-base and affine solution constructions, given by `p.comp
  (IsScalarTower.toAlgHom k L.R A)`. -/
def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)

theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)

theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero

@[fun_prop] theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _

variable {A} {B : Cover L}

/-- Map on points induced by an algebra hom. -/
def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)

@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl

@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]

@[fun_prop] theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _

/-- Identity cover. -/
def unit (L : Line k) : Cover L where carrier := L.R

/-- The unit pt for the change-of-base and affine solution constructions, given by `L.eval ι z
  hz`. -/
def unitPt {ι : k →+* M} (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : (unit L).Pt ι :=
  L.eval ι z hz

/-- Bundle a finite étale algebra over the coordinate ring; the k- and
polynomial actions are by composition. -/
def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }

variable (A) {ι : k →+* M}

/-- The fiber equiv of type `A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where toFun p` used
  in the change-of-base and affine solution constructions. -/
def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p := ⟨p.val.toRingHom, fun r => by
    have e : A.res p.val = L.eval ι z hz := L.sol_ext (p.property.trans (L.eval_t ..).symm)
    have := DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom, fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A, p.commutes']
      exact (L.eval ι z hz).commutes a⟩, by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cover

end OAI.NumberTheory.Transcendence.Curves
