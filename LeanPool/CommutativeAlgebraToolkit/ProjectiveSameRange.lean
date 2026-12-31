/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Prod
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Maps from a projective module with the same range

The four-block calculation for finite free modules comes from the proof of Lemma 2.1 in
hexagon:2612.00979v1, contributed by Floris Alderliefste. GrothendieckArchivesProofs proves the
projective-module form over commutative rings as `exists_equiv_of_range_eq`. The calculation
here works over semirings when the source module has additive inverses.

Let `P` be a projective module and `g, h : P → X` two linear maps with the same range. Lifting `h`
through `g` and `g` through `h` gives endomorphisms `B, C` of `P` with `g B = h` and `h C = g`.
Then four elementary operations on the padded row `(g, 0) : P × P → X`, written as automorphisms
of `P × P`,

`(x, y) ↦ (x − y, y) ↦ (x − y, x) ↦ (x − y, x − C (x − y)) ↦ (x − y + B (x − C (x − y)), …)`,

carry `(g, 0)` to `(h, 0)`. The range equivalence uses the stabilization theorem
`TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp` and the surjectivity of the first projection.

## Main definitions

* `LinearEquiv.prodShearFst f`: the automorphism `(x, y) ↦ (x + f y, y)` of `M × N`.
* `LinearEquiv.prodShearSnd f`: the automorphism `(x, y) ↦ (x, y + f x)` of `M × N`, Mathlib's
  `LinearEquiv.skewProd` with identity diagonal blocks.
* `LinearEquiv.prodShearSwap B C`: the composite of the four shears above for `B, C : P → P`.

## Main result

* `LinearMap.exists_comp_fst_comp_prodShearSwap_eq_of_range_eq`: for `P` projective and
  `range g = range h`, there are `B, C` with `(g ∘ fst) ∘ prodShearSwap B C = h ∘ fst`.

## Supporting results

* `LinearMap.comp_fst_comp_prodShearSwap`: if `g B = h` and `h C = g` then
  `(g ∘ fst) ∘ prodShearSwap B C = h ∘ fst`.
* `LinearMap.range_eq_range_iff_exists_linearEquiv_prod`: for `P` projective,
  `range g = range h` if and only if `(g ∘ fst) ∘ e = h ∘ fst` for some automorphism `e` of
  `P × P`.
-/

@[expose] public section

open LinearMap

namespace LinearEquiv

variable {R M N : Type*} [Semiring R]

section First

variable [AddCommGroup M] [AddCommMonoid N] [Module R M] [Module R N]

/-- The shear `(x, y) ↦ (x + f y, y)` of `M × N`, for `f : N →ₗ[R] M`: the block upper
unitriangular matrix `[[1, f], [0, 1]]`. -/
def prodShearFst (f : N →ₗ[R] M) : (M × N) ≃ₗ[R] (M × N) :=
  ((prodComm R M N).trans ((refl R N).skewProd (refl R M) f)).trans (prodComm R N M)

@[simp]
theorem prodShearFst_apply (f : N →ₗ[R] M) (v : M × N) :
    prodShearFst f v = (v.1 + f v.2, v.2) :=
  rfl

end First

section Second

variable [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N]

/-- The shear `(x, y) ↦ (x, y + f x)` of `M × N`, for `f : M →ₗ[R] N`: the block lower
unitriangular matrix `[[1, 0], [f, 1]]`. -/
def prodShearSnd (f : M →ₗ[R] N) : (M × N) ≃ₗ[R] (M × N) :=
  (refl R M).skewProd (refl R N) f

@[simp]
theorem prodShearSnd_apply (f : M →ₗ[R] N) (v : M × N) :
    prodShearSnd f v = (v.1, v.2 + f v.1) :=
  rfl

end Second

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- The composite of four shears of `P × P`,
`(x, y) ↦ (x − y, y) ↦ (x − y, x) ↦ (x − y, x − C (x − y)) ↦ (x − y + B (x − C (x − y)), …)`,
which carries `(g, 0)` to `(h, 0)` whenever `g B = h` and `h C = g`
(`LinearMap.comp_fst_comp_prodShearSwap`). -/
def prodShearSwap (B C : P →ₗ[R] P) : (P × P) ≃ₗ[R] (P × P) :=
  (prodShearFst (-LinearMap.id)).trans
    ((prodShearSnd LinearMap.id).trans ((prodShearSnd (-C)).trans (prodShearFst B)))

theorem prodShearSwap_apply (B C : P →ₗ[R] P) (v : P × P) :
    prodShearSwap B C v =
      (v.1 - v.2 + B (v.1 - C (v.1 - v.2)), v.1 - C (v.1 - v.2)) := by
  simp [prodShearSwap, sub_eq_add_neg, add_assoc]

end LinearEquiv

namespace LinearMap

variable {R P X : Type*} [Semiring R] [AddCommGroup P] [Module R P] [AddCommMonoid X] [Module R X]

/-- If `g B = h` and `h C = g`, the four shears `LinearEquiv.prodShearSwap B C` carry the padded
map `(g, 0) : P × P → X` to `(h, 0)`. -/
theorem comp_fst_comp_prodShearSwap {g h : P →ₗ[R] X} {B C : P →ₗ[R] P} (hB : g ∘ₗ B = h)
    (hC : h ∘ₗ C = g) :
    (g ∘ₗ LinearMap.fst R P P) ∘ₗ (LinearEquiv.prodShearSwap B C).toLinearMap =
      h ∘ₗ LinearMap.fst R P P := by
  have hB' : ∀ z, g (B z) = h z := fun z => LinearMap.congr_fun hB z
  have hC' : ∀ z, h (C z) = g z := fun z => LinearMap.congr_fun hC z
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.prodShearSwap_apply, LinearMap.fst_apply, map_add, hB']
  rw [← hC', ← map_add, add_comm (C (v.1 - v.2)), sub_add_cancel]

/-- **Maps from a projective module with the same range.** If `P` is projective and
`g, h : P → X` have the same range, then `(g, 0)` and `(h, 0)` differ by the composite of four
shears of `P × P`. -/
theorem exists_comp_fst_comp_prodShearSwap_eq_of_range_eq [Module.Projective R P]
    {g h : P →ₗ[R] X} (hgh : range g = range h) :
    ∃ B C : P →ₗ[R] P,
      (g ∘ₗ LinearMap.fst R P P) ∘ₗ (LinearEquiv.prodShearSwap B C).toLinearMap =
        h ∘ₗ LinearMap.fst R P P := by
  obtain ⟨B, hB⟩ := TauCeti.exists_comp_eq_of_range_le hgh.ge
  obtain ⟨C, hC⟩ := TauCeti.exists_comp_eq_of_range_le hgh.le
  exact ⟨B, C, comp_fst_comp_prodShearSwap hB hC⟩

/-- **Maps from a projective module with the same range differ by an automorphism after
padding.** For `P` projective, two linear maps `g, h : P → X` have the same range if and only if
`(g, 0) ∘ e = (h, 0)` for some automorphism `e` of `P × P`. -/
theorem range_eq_range_iff_exists_linearEquiv_prod [Module.Projective R P]
    {g h : P →ₗ[R] X} :
    range g = range h ↔ ∃ e : (P × P) ≃ₗ[R] (P × P),
      (g ∘ₗ LinearMap.fst R P P) ∘ₗ e.toLinearMap = h ∘ₗ LinearMap.fst R P P := by
  refine ⟨fun hgh => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp hgh.symm
    exact ⟨e.trans (LinearEquiv.prodComm R P P), LinearMap.ext fun v =>
      (LinearMap.congr_fun he v).symm⟩
  · have hfst : range (LinearMap.fst R P P) = ⊤ := Submodule.range_fst
    simpa only [LinearEquiv.range_comp, range_comp_of_range_eq_top _ hfst] using congrArg range he

end LinearMap
