/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # The `R` / `R ⧸ J` module bridge

For a two-sided ideal `J` of a ring `R`, a module over the quotient ring `Q = R ⧸ J` is the same
thing as an `R`-module killed by `J`, *with the same submodule lattice and the same linear maps*.
Mathlib has all the instances (`Module R Q`, `IsScalarTower R Q Q`, `Submodule.module'`,
`Submodule.Quotient.module'`) but none of the transfer statements, which are exactly what the
Osofsky counting argument in `DartLean/Slop/QuasiFrobenius/PFRing.lean` needs to move between
    minimal left ideals
of `R ⧸ J(R)` and simple left `R`-modules.

Everything here is stated for an arbitrary `Q`-module `M` which is simultaneously an `R`-module
with `IsScalarTower R Q M`; the surjectivity of `R → Q` is what makes the two structures
interchangeable, and it is available because `Q` is literally a quotient of `R`.

* `smul_eq_quotient_smul` — `r • m = π r • m`, the only computation involved;
* `Submodule.ofRestrictScalars` / `submoduleOrderIso` — the two submodule lattices agree;
* `isSimpleModule_quotient_iff` — simplicity over `R` and over `Q` agree;
* `LinearEquiv.quotientOfRestrictScalars` — an `R`-linear equivalence of `Q`-modules is `Q`-linear.
-/

@[expose] public section

namespace DartLean

universe u v



variable {R : Type u} [Ring R] {J : Ideal R} [J.IsTwoSided]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module (R ⧸ J) M] [IsScalarTower R (R ⧸ J) M]

/-- `r` acts on a `R ⧸ J`-module exactly as its residue class does. -/
theorem smul_eq_quotient_smul (r : R) (m : M) : r • m = (Ideal.Quotient.mk J r) • m := by
  conv_lhs => rw [← one_smul (R ⧸ J) m]
  rw [← smul_assoc]
  congr 1
  have h : ∀ y : R, r • (Ideal.Quotient.mk J y) = Ideal.Quotient.mk J (r * y) := fun _ => rfl
  simpa using h 1

/-- An `R`-submodule of an `R ⧸ J`-module is automatically an `R ⧸ J`-submodule. -/
def Submodule.ofRestrictScalars (N : Submodule R M) : Submodule (R ⧸ J) M where
  carrier := N
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' q x hx := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← smul_eq_quotient_smul]
    exact N.smul_mem r hx

@[simp] theorem Submodule.coe_ofRestrictScalars (N : Submodule R M) :
    ((Submodule.ofRestrictScalars N : Submodule (R ⧸ J) M) : Set M) = (N : Set M) := rfl

@[simp] theorem Submodule.mem_ofRestrictScalars {N : Submodule R M} {x : M} :
    x ∈ (Submodule.ofRestrictScalars N : Submodule (R ⧸ J) M) ↔ x ∈ N := Iff.rfl

/-- **The submodule lattices of a `R ⧸ J`-module over `R` and over `R ⧸ J` agree.** -/
def submoduleOrderIso : Submodule (R ⧸ J) M ≃o Submodule R M where
  toFun N := N.restrictScalars R
  invFun N := Submodule.ofRestrictScalars N
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Simplicity does not depend on whether one works over `R` or over `R ⧸ J`.** -/
theorem isSimpleModule_quotient_iff : IsSimpleModule (R ⧸ J) M ↔ IsSimpleModule R M := by
  constructor
  · intro h
    have : IsSimpleOrder (Submodule (R ⧸ J) M) := h.toIsSimpleOrder
    have : IsSimpleOrder (Submodule R M) :=
      (submoduleOrderIso (R := R) (J := J) (M := M)).symm.isSimpleOrder
    exact ⟨⟩
  · intro h
    have : IsSimpleOrder (Submodule R M) := h.toIsSimpleOrder
    have : IsSimpleOrder (Submodule (R ⧸ J) M) :=
      (submoduleOrderIso (R := R) (J := J) (M := M)).isSimpleOrder
    exact ⟨⟩

/-- **Semisimplicity does not depend on whether one works over `R` or over `R ⧸ J`** either: it is
a property of the (common) submodule lattice. -/
theorem isSemisimpleModule_quotient_iff :
    IsSemisimpleModule (R ⧸ J) M ↔ IsSemisimpleModule R M := by
  constructor
  · intro h
    have : ComplementedLattice (Submodule (R ⧸ J) M) := h.toComplementedLattice
    have : ComplementedLattice (Submodule R M) :=
      (submoduleOrderIso (R := R) (J := J) (M := M)).complementedLattice
    exact ⟨⟩
  · intro h
    have : ComplementedLattice (Submodule R M) := h.toComplementedLattice
    have : ComplementedLattice (Submodule (R ⧸ J) M) :=
      (submoduleOrderIso (R := R) (J := J) (M := M)).symm.complementedLattice
    exact ⟨⟩

variable {N : Type v} [AddCommGroup N] [Module R N] [Module (R ⧸ J) N] [IsScalarTower R (R ⧸ J) N]

/-- **An `R`-linear map between `R ⧸ J`-modules is `R ⧸ J`-linear.** -/
def LinearMap.quotientOfRestrictScalars (f : M →ₗ[R] N) : M →ₗ[R ⧸ J] N where
  toFun := f
  map_add' := f.map_add
  map_smul' q x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [RingHom.id_apply, ← smul_eq_quotient_smul, map_smul]

/-- **An `R`-linear equivalence between `R ⧸ J`-modules is `R ⧸ J`-linear.** -/
def LinearEquiv.quotientOfRestrictScalars (f : M ≃ₗ[R] N) : M ≃ₗ[R ⧸ J] N :=
  { LinearMap.quotientOfRestrictScalars (f : M →ₗ[R] N) with
    invFun := f.symm
    left_inv := f.left_inv
    right_inv := f.right_inv }

end DartLean
