/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Matrix.CornerMorita
public import LeanPool.Dart.Proofs.Modules.Hereditary
public import LeanPool.Dart.Proofs.Modules.Semihereditary

/-! # `Mₙ(R)` is (semi)hereditary when `R` is

This file runs the corner equivalence of `DartLean/Slop/Matrix/CornerMorita.lean` **backwards**,
    for the
full idempotent `E_{i₀i₀}` of `A = Mₙ(R)` whose corner is `R` (`Corner.matrixCornerEquiv`), exactly
as `Corner.injective_matrix` does for self-injectivity.  The new ingredients are:

* `Corner.projective_of_functor_obj` / `Corner.projective_of_projective_sub` — an equivalence
  *reflects* projective objects, the projective mirror of `Corner.injective_of_functor_obj`;
* `Corner.matrixSubEquiv` — `E_{i₀i₀} · Mₙ(R) ≅ (E_{i₀i₀} Mₙ(R) E_{i₀i₀})ⁿ`: the `e`-part of
  `Mₙ(R)` is its `i₀`-th row, a *free* module of rank `n` over the corner ring;
* `Corner.subMap_injective` — `sub e` preserves injections (it is `f` on underlying elements),
  so `e • I` really is a copy of a submodule of `e • Mₙ(R)`.

Given those, a left ideal `I` of `Mₙ(R)` has `e • I` an `eAe`-submodule of the free module
`(eAe)ⁿ ≅ Rⁿ`, hence projective by `subProjective_pi` (`DartLean/Slop/Modules/Hereditary.lean`)
    resp.
`fgProjective_pi` (`DartLean/Slop/Modules/Semihereditary.lean`), and projectivity of `I` itself
    follows by
reflection.  This is `MP2` for `P70`/`P71`, which unlocks `MP1` for both through
`MP1_of_MP2_and_MP8`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

namespace Corner



/-! ## Reflecting projectivity along the corner equivalence -/

section Reflect

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)
  (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)

/-- `subMap he f` is injective whenever `f` is: it is just `f` on underlying elements. -/
theorem subMap_injective {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective (subMap he f) :=
  fun _ _ hxy => Subtype.ext (hf (congrArg Subtype.val hxy))

include hfull

/-- An equivalence **reflects** projective objects: if `e • M` is projective then so is `M`.  The
mirror of `Corner.injective_of_functor_obj`. -/
theorem projective_of_functor_obj {X : ModuleCat.{u} R}
    (h : CategoryTheory.Projective ((functor he).obj X)) : CategoryTheory.Projective X := by
  have := functor_isEquivalence he hfull
  have h2 : CategoryTheory.Projective ((functor he).asEquivalence.inverse.obj
      ((functor he).obj X)) :=
    (functor he).asEquivalence.inverse.projective_obj_of_projective h
  exact CategoryTheory.Projective.of_iso ((functor he).asEquivalence.unitIso.app X).symm h2

/-- **Reverse transfer of projectivity**: if `e • M` is a projective `eRe`-module then `M` is a
projective `R`-module. -/
theorem projective_of_projective_sub (M : Type u) [AddCommGroup M] [Module R M]
    (h : Module.Projective he.Corner ↥(sub e M)) : Module.Projective R M := by
  have hP : CategoryTheory.Projective ((functor he).obj (ModuleCat.of R M)) :=
    (IsProjective.iff_projective _).1 h
  exact (IsProjective.iff_projective (R := R) M).2 (projective_of_functor_obj he hfull hP)

end Reflect

/-! ## `e • Mₙ(R)` is free of rank `n` over the corner -/

section MatrixSub

open Matrix

variable {R : Type u} [Ring R] {n : ℕ} (i₀ : Fin n)

/-- **`E_{i₀i₀} · Mₙ(R) ≅ (E_{i₀i₀} Mₙ(R) E_{i₀i₀})ⁿ`** as left corner-modules: a matrix supported
on row `i₀` is the list of its entries in that row.  (The mirror of `Corner.matrixColEquiv`, which
decomposes `Mₙ(R)` itself into columns.) -/
def matrixSubEquiv :
    ↥(sub (Matrix.single i₀ i₀ (1 : R)) (Matrix (Fin n) (Fin n) R))
      ≃ₗ[(matrixUnit_idem (R := R) i₀).Corner]
      (Fin n → (matrixUnit_idem (R := R) i₀).Corner) where
  toFun x j := ⟨x.val * single j i₀ 1,
    (Subsemigroup.mem_corner_iff (matrixUnit_idem i₀)).2
      ⟨by
        have hx : single i₀ i₀ (1 : R) * x.val = x.val := x.property
        rw [← mul_assoc, hx], by
        rw [mul_assoc, single_mul_single_same, mul_one]⟩⟩
  map_add' x x' := by
    funext j
    exact Subtype.ext (by change (x.val + x'.val) * _ = x.val * _ + x'.val * _; rw [add_mul])
  map_smul' q x := by
    funext j
    exact Subtype.ext (by change (q.val * x.val) * _ = q.val * (x.val * _); rw [mul_assoc])
  invFun w := ⟨∑ j, (w j).val * single i₀ j 1, by
    change single i₀ i₀ (1 : R) * ∑ j, (w j).val * single i₀ j 1 = ∑ j, (w j).val * single i₀ j 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← mul_assoc, mul_val (matrixUnit_idem i₀) (w j)]⟩
  left_inv x := by
    refine Subtype.ext ?_
    change ∑ j, (x.val * single j i₀ 1) * single i₀ j 1 = x.val
    calc ∑ j, (x.val * single j i₀ (1 : R)) * single i₀ j 1
        = ∑ j, x.val * single j j (1 : R) :=
          Finset.sum_congr rfl fun j _ => by rw [mul_assoc, single_mul_single_same, mul_one]
      _ = x.val * ∑ j : Fin n, single j j (1 : R) := (Finset.mul_sum _ _ _).symm
      _ = x.val := by rw [sum_single_one, mul_one]
  right_inv w := by
    classical
    funext k
    refine Subtype.ext ?_
    change (∑ j, (w j).val * single i₀ j 1) * single k i₀ 1 = (w k).val
    rw [Finset.sum_mul, Finset.sum_eq_single k]
    · rw [mul_assoc, single_mul_single_same, mul_one,
        val_mul (matrixUnit_idem i₀) (w k)]
    · intro j _ hj
      rw [mul_assoc, single_mul_single_of_ne (h := hj), mul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ k) hcon

end MatrixSub

/-! ## The two payoffs -/

section MatrixPayoff

open Matrix

variable {R : Type u} [Ring R] {n : ℕ}

/-- **`MP2` for hereditary-ness (`P70`)**: `Mₙ(R)` is left hereditary whenever `R` is.

`E_{i₀i₀}` is a full idempotent of `A = Mₙ(R)` with corner `R`, so `M ↦ E_{i₀i₀} • M` is an
equivalence `ModuleCat A ≌ ModuleCat R` which *reflects* projective objects.  For a left ideal `I`
of `A`, `E_{i₀i₀} • I` is (a copy of) a submodule of `E_{i₀i₀} • A`, which is free of rank `n` over
the corner (`matrixSubEquiv`); over the hereditary corner every submodule of a free module of rank
`n` is projective (`subProjective_pi`), so `E_{i₀i₀} • I` is projective and hence so is `I`. -/
theorem projective_matrix_ideal (i₀ : Fin n) (h : ∀ I : Ideal R, Module.Projective R ↥I)
    (I : Ideal (Matrix (Fin n) (Fin n) R)) :
    Module.Projective (Matrix (Fin n) (Fin n) R) ↥I := by
  classical
  have hS : ∀ J : Ideal (matrixUnit_idem (R := R) i₀).Corner,
      Module.Projective (matrixUnit_idem (R := R) i₀).Corner ↥J :=
    P70.well_defined (matrixCornerEquiv i₀).symm h
  have hA : SubProjective (matrixUnit_idem (R := R) i₀).Corner
      ↥(sub (Matrix.single i₀ i₀ (1 : R)) (Matrix (Fin n) (Fin n) R)) :=
    SubProjective.congr (matrixSubEquiv i₀).symm (subProjective_pi hS n)
  refine projective_of_projective_sub (matrixUnit_idem (R := R) i₀) (matrixUnit_full i₀) ↥I ?_
  have hinj := subMap_injective (matrixUnit_idem (R := R) i₀) I.subtype I.injective_subtype
  have := hA (LinearMap.range (subMap (matrixUnit_idem (R := R) i₀) I.subtype))
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective _ hinj).symm

/-- **`MP2` for semihereditary-ness (`P71`)**: `Mₙ(R)` is left semihereditary whenever `R` is.
Same argument as `projective_matrix_ideal`, with `fgProjective_pi` in place of `subProjective_pi`;
finite generation of `E_{i₀i₀} • I` over the corner is `Corner.sub_finite_of_finite`. -/
theorem projective_matrix_ideal_fg (i₀ : Fin n)
    (h : ∀ I : Ideal R, I.FG → Module.Projective R ↥I)
    (I : Ideal (Matrix (Fin n) (Fin n) R)) (hI : I.FG) :
    Module.Projective (Matrix (Fin n) (Fin n) R) ↥I := by
  classical
  have hS : ∀ J : Ideal (matrixUnit_idem (R := R) i₀).Corner, J.FG →
      Module.Projective (matrixUnit_idem (R := R) i₀).Corner ↥J :=
    P71.well_defined (matrixCornerEquiv i₀).symm h
  have hA : FGProjective (matrixUnit_idem (R := R) i₀).Corner
      ↥(sub (Matrix.single i₀ i₀ (1 : R)) (Matrix (Fin n) (Fin n) R)) :=
    FGProjective.congr (matrixSubEquiv i₀).symm (fgProjective_pi hS n)
  have hIfin : Module.Finite (Matrix (Fin n) (Fin n) R) ↥I := Module.Finite.iff_fg.2 hI
  have hfin : Module.Finite (matrixUnit_idem (R := R) i₀).Corner
      ↥(sub (Matrix.single i₀ i₀ (1 : R)) ↥I) :=
    sub_finite_of_finite (matrixUnit_idem (R := R) i₀) (matrixUnit_full i₀)
  refine projective_of_projective_sub (matrixUnit_idem (R := R) i₀) (matrixUnit_full i₀) ↥I ?_
  have hinj := subMap_injective (matrixUnit_idem (R := R) i₀) I.subtype I.injective_subtype
  have hrange : (LinearMap.range (subMap (matrixUnit_idem (R := R) i₀) I.subtype)).FG :=
    Module.Finite.iff_fg.1 (Module.Finite.range _)
  have := hA (LinearMap.range (subMap (matrixUnit_idem (R := R) i₀) I.subtype)) hrange
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective _ hinj).symm

end MatrixPayoff

end Corner

end DartLean
