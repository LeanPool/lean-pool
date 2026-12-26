/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Fraction Transport

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.FractionTransport
variable {k A K : Type*} [CommRing k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [IsFractionRing A K]

/-- On the source integral domain, put the derivative in the square-zero component. -/
private def pairMap (d : Derivation k A A) : A →+* TrivSqZeroExt K K where
  toFun x := (algebraMap A K x,algebraMap A K (d x))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add (algebraMap A K) x y
    · change algebraMap A K (d (x+y))=algebraMap A K (d x)+algebraMap A K (d y)
      rw [map_add,map_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap A K) x y
    · change algebraMap A K (d (x*y))=
        algebraMap A K x * algebraMap A K (d y) + algebraMap A K (d x) * algebraMap A K y
      rw [d.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mul_comm (algebraMap A K (d x))]

private theorem sends_units (d : Derivation k A A) (y : nonZeroDivisors A) :
    IsUnit (pairMap (K:=K) d y) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  exact isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.property)

private def lifted (d : Derivation k A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (sends_units (K:=K) d)

private theorem lifted_base (d : Derivation k A A) (x : A) :
    lifted (K:=K) d (algebraMap A K x) = pairMap d x :=
  IsLocalization.lift_eq (sends_units (K:=K) d) x

private theorem fst_eq (d : Derivation k A A) (x : K) : (lifted d x).fst = x := by
  let φ := (TrivSqZeroExt.fstHom K K K).toRingHom.comp (lifted d)
  have h : φ = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change (lifted d (algebraMap A K a)).fst = algebraMap A K a
    rw [lifted_base]; rfl
  exact RingHom.congr_fun h x

variable [Algebra k K] [IsScalarTower k A K]

/-- Extension to the actual fraction field. This construction doesn't assume a
derivative on fractions or pick unrelated analytic representatives. -/
def extend (d : Derivation k A A) : Derivation k K K where
  toFun x := (lifted d x).snd
  map_add' x y := by rw [map_add,TrivSqZeroExt.snd_add]
  map_smul' r x := by
    change (lifted d (r • x)).snd = r • (lifted d x).snd
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply k A K r,map_mul,lifted_base]
    change algebraMap A K (algebraMap k A r) * (lifted d x).snd +
      algebraMap A K (d (algebraMap k A r)) * (lifted d x).fst = r • (lifted d x).snd
    rw [Derivation.map_algebraMap,map_zero,zero_mul,add_zero,Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := by change (lifted d (1 : K)).snd=0; rw [map_one]; rfl
  leibniz' x y := by
    change (lifted d (x*y)).snd = x*(lifted d y).snd + y*(lifted d x).snd
    rw [map_mul]
    change (lifted d x).fst*(lifted d y).snd + (lifted d x).snd*(lifted d y).fst=_
    rw [fst_eq,fst_eq,mul_comm (lifted d x).snd]

theorem extends_base (d : Derivation k A A) (x : A) :
    extend d (algebraMap A K x) = algebraMap A K (d x) := by
  change (lifted d (algebraMap A K x)).snd=_
  rw [lifted_base]; rfl
end C179Winding.FractionTransport
