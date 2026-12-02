/-
Copyright (c) 2026 The Formal Conjectures Authors, Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Ext and the cohomology ring of a bialgebra

The graded Yoneda product makes the direct sum of self-Ext groups into an algebra.
The bialgebra counit supplies the action on its trivial module.

Eonwoo Yoo adapted definitions from four modules of `FormalConjecturesForMathlib` at
revision `f606af160664c5a10952e9a957b100a1cd45bbeb`:

* `Algebra/GradedMonoid.lean`
* `Algebra/Homology/DerivedCategory/Ext/GradedAlgebra.lean`
* `RingTheory/Bialgebra/TrivialModule.lean`
* `RingTheory/Bialgebra/Cohomology.lean`

At that revision, `FormalConjectures/Arxiv/math.0301027/FiniteGenerationOfCohomology.lean`
supplies the target statement.
-/

@[expose] public noncomputable section

namespace GradedMonoid

variable {ι : Type*} {A : ι → Type*}

lemma mk_eq_mk {i j : ι} {a : A i} {b : A j} (h : i = j) (h' : HEq a b) :
    GradedMonoid.mk i a = GradedMonoid.mk j b :=
  Sigma.ext h h'

end GradedMonoid

namespace CategoryTheory.Abelian.Ext

universe w t v u

open DirectSum

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

section

variable {X Y Z : C}

lemma comp_heq {a b c c' : ℕ} (α : Ext X Y a) (β : Ext Y Z b) (h : a + b = c)
    (h' : a + b = c') : HEq (α.comp β h) (α.comp β h') := by
  subst h h'
  rfl

end

variable (X Y : C)

instance instGOne : GradedMonoid.GOne (fun n ↦ Ext X X n) where
  one := mk₀ (𝟙 X)

instance instGMul : GradedMonoid.GMul (fun n ↦ Ext X X n) where
  mul α β := α.comp β rfl

instance instGSMul : GradedMonoid.GSMul (fun n ↦ Ext X X n) (fun n ↦ Ext X Y n) where
  smul α β := α.comp β rfl

variable {X Y}

@[simp]
lemma gOne_eq : (GradedMonoid.GOne.one : Ext X X 0) = mk₀ (𝟙 X) := rfl

@[simp]
lemma gMul_eq {a b : ℕ} (α : Ext X X a) (β : Ext X X b) :
    GradedMonoid.GMul.mul α β = α.comp β rfl := rfl

@[simp]
lemma gSMul_eq {a b : ℕ} (α : Ext X X a) (β : Ext X Y b) :
    GradedMonoid.GSMul.smul α β = α.comp β rfl := rfl

variable (X Y)

instance instGMonoid : GradedMonoid.GMonoid (fun n ↦ Ext X X n) where
  one_mul := fun ⟨n, α⟩ ↦ Sigma.ext (zero_add n)
    ((comp_heq _ _ rfl (zero_add n)).trans (heq_of_eq (mk₀_id_comp α)))
  mul_one := fun ⟨n, α⟩ ↦ Sigma.ext (add_zero n)
    ((comp_heq _ _ rfl (add_zero n)).trans (heq_of_eq (comp_mk₀_id α)))
  mul_assoc := fun ⟨a, α⟩ ⟨b, β⟩ ⟨c, γ⟩ ↦ Sigma.ext (add_assoc a b c)
    ((heq_of_eq (comp_assoc α β γ rfl rfl rfl)).trans (comp_heq _ _ _ rfl))

instance instGRing : DirectSum.GRing (fun n ↦ Ext X X n) where
  mul_zero α := comp_zero α X _ _ rfl
  zero_mul β := zero_comp _ _ β _ rfl
  mul_add α β γ := comp_add α β γ rfl
  add_mul α β γ := add_comp α β γ rfl
  natCast n := n • mk₀ (𝟙 X)
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul (mk₀ (𝟙 X)) n
  intCast n := n • mk₀ (𝟙 X)
  intCast_ofNat n := natCast_zsmul (mk₀ (𝟙 X)) n
  intCast_negSucc_ofNat n := negSucc_zsmul (mk₀ (𝟙 X)) n

instance instGmodule : DirectSum.Gmodule (fun n ↦ Ext X X n) (fun n ↦ Ext X Y n) where
  one_smul := fun ⟨n, β⟩ ↦ Sigma.ext (zero_add n)
    ((comp_heq _ _ rfl (zero_add n)).trans (heq_of_eq (mk₀_id_comp β)))
  mul_smul := fun ⟨a, α⟩ ⟨b, α'⟩ ⟨c, β⟩ ↦ Sigma.ext (add_assoc a b c)
    ((heq_of_eq (comp_assoc α α' β rfl rfl rfl)).trans (comp_heq _ _ _ rfl))
  smul_add α β β' := comp_add α β β' rfl
  smul_zero α := comp_zero α Y _ _ rfl
  add_smul α α' β := add_comp α α' β rfl
  zero_smul β := zero_comp _ _ β _ rfl

variable (R : Type t) [CommRing R] [Linear R C]

instance instGAlgebra : DirectSum.GAlgebra R (fun n ↦ Ext X X n) where
  toFun :=
    { toFun r := mk₀ (r • 𝟙 X)
      map_zero' := by simp
      map_add' r s := by simp [mk₀_smul, mk₀_add, add_smul] }
  map_one := by simp
  map_mul r s := GradedMonoid.mk_eq_mk rfl (heq_of_eq (by
    change mk₀ ((r * s) • 𝟙 X) = (mk₀ (r • 𝟙 X)).comp (mk₀ (s • 𝟙 X)) (zero_add 0)
    simp [smul_smul, mul_comm]))
  commutes r := fun ⟨n, α⟩ ↦ by
    change GradedMonoid.mk (0 + n) ((mk₀ (r • 𝟙 X)).comp α rfl) =
      GradedMonoid.mk (n + 0) (α.comp (mk₀ (r • 𝟙 X)) rfl)
    refine GradedMonoid.mk_eq_mk (by simp) ((comp_heq _ _ rfl (zero_add n)).trans
      ((heq_of_eq ?_).trans (comp_heq _ _ (add_zero n) rfl)))
    simp [mk₀_smul]
  smul_def r := fun ⟨n, α⟩ ↦ by
    change GradedMonoid.mk n (r • α) = GradedMonoid.mk (0 + n) ((mk₀ (r • 𝟙 X)).comp α rfl)
    exact GradedMonoid.mk_eq_mk (zero_add n).symm
      ((heq_of_eq (by simp [mk₀_smul])).trans (comp_heq _ _ (zero_add n) rfl))

end CategoryTheory.Abelian.Ext

namespace Bialgebra

universe u v

open CategoryTheory Abelian
open scoped DirectSum ModuleCat.Algebra

variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Bialgebra R A]

/-- The coefficient ring as a module over the bialgebra through its counit. -/
def trivialModuleCat : ModuleCat.{u} A :=
  letI := Module.compHom R (counitAlgHom R A).toRingHom
  ModuleCat.of A R

variable {R A}

lemma trivialModuleCat_smul (a : A) (r : trivialModuleCat R A) :
    a • r = HMul.hMul (α := R) (β := R) (counitAlgHom R A a) r :=
  rfl

section Field

variable {k : Type u} {B : Type v} [Field k] [Ring B] [Bialgebra k B]

lemma trivialModuleCat_smul_base (c : k) (r : trivialModuleCat k B) :
    c • r = HMul.hMul (α := k) (β := k) c r := by
  rw [show c • r = (algebraMap k B c) • r from rfl, trivialModuleCat_smul,
    AlgHom.commutes]
  rfl

variable (k B) in
/-- The underlying scalar-linear equivalence from the counit module to its field. -/
def trivialModuleCatLinearEquiv : trivialModuleCat k B ≃ₗ[k] k where
  toFun r := r
  map_add' _ _ := rfl
  map_smul' := trivialModuleCat_smul_base
  invFun r := r
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional k (trivialModuleCat k B) :=
  Module.Finite.equiv (trivialModuleCatLinearEquiv k B).symm

end Field

section Cohomology

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Bialgebra k A]

/-- The direct sum of self-Ext groups of the counit module, with Yoneda multiplication. -/
abbrev cohomologyRing : Type u :=
  ⨁ n, Ext (trivialModuleCat k A) (trivialModuleCat k A) n

/-- The graded Ext module from the counit module to the chosen coefficient module. -/
abbrev cohomology (M : ModuleCat.{u} A) : Type u :=
  ⨁ n, Ext (trivialModuleCat k A) M n

instance : Algebra k (cohomologyRing k A) :=
  inferInstance

instance (M : ModuleCat.{u} A) : Module (cohomologyRing k A) (cohomology k A M) :=
  inferInstance

variable {k A}

lemma cohomologyRing_of_mul_of {a b : ℕ}
    (x : Ext (trivialModuleCat k A) (trivialModuleCat k A) a)
    (y : Ext (trivialModuleCat k A) (trivialModuleCat k A) b) :
    (DirectSum.of _ a x : cohomologyRing k A) * DirectSum.of _ b y =
      DirectSum.of _ (a + b) (x.comp y rfl) :=
  DirectSum.of_mul_of x y

variable (k A) in
lemma cohomologyRing_algebraMap_apply (c : k) :
    algebraMap k (cohomologyRing k A) c =
      DirectSum.of _ 0 (Ext.mk₀ (c • 𝟙 (trivialModuleCat k A))) :=
  rfl

lemma cohomology_of_smul_of {M : ModuleCat.{u} A} {a b : ℕ}
    (x : Ext (trivialModuleCat k A) (trivialModuleCat k A) a)
    (y : Ext (trivialModuleCat k A) M b) :
    (DirectSum.of _ a x : cohomologyRing k A) • (DirectSum.of _ b y : cohomology k A M) =
      DirectSum.of _ (a + b) (x.comp y rfl) :=
  DirectSum.Gmodule.of_smul_of (A := fun n ↦ Ext (trivialModuleCat k A) (trivialModuleCat k A) n)
    (M := fun n ↦ Ext (trivialModuleCat k A) M n) x y

end Cohomology

end Bialgebra
