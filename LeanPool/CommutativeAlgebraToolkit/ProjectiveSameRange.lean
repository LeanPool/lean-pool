/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Prod

/-!
# Maps from a projective module with the same range

Adapted and generalized from GrothendieckArchivesProofs.

Let `P` be a projective module and `g, h : P → X` two linear maps with the same range. Lifting `h`
through `g` and `g` through `h` gives endomorphisms `B, C` of `P` with `g B = h` and `h C = g`.
Then four elementary operations on the padded row `(g, 0) : P × P → X`, written as automorphisms
of `P × P`,

`(x, y) ↦ (x − y, y) ↦ (x − y, x) ↦ (x − y, x − C (x − y)) ↦ (x − y + B (x − C (x − y)), …)`,

carry `(g, 0)` to `(h, 0)`. Hence `g` and `h` differ, after padding by `P`, by an automorphism of
`P × P` which is a product of four block unitriangular automorphisms, and conversely maps that
differ in this way have the same range. This is the stabilization step behind Schanuel's lemma,
and the elementary-matrix argument of Lemma 2.1 of Alderliefste, hexagon:2612.00979.

## Main definitions

* `LinearEquiv.prodShearFst f`: the automorphism `(x, y) ↦ (x + f y, y)` of `M × N`.
* `LinearEquiv.prodShearSnd f`: the automorphism `(x, y) ↦ (x, y + f x)` of `M × N`, Mathlib's
  `LinearEquiv.skewProd` with identity diagonal blocks.
* `LinearEquiv.prodShearSwap B C`: the composite of the four shears above for `B, C : P → P`.

## Main statements

* `LinearMap.comp_fst_comp_prodShearSwap`: if `g B = h` and `h C = g` then
  `(g ∘ fst) ∘ prodShearSwap B C = h ∘ fst`.
* `LinearMap.exists_comp_fst_comp_prodShearSwap_eq_of_range_eq`: for `P` projective and
  `range g = range h`, there are `B, C` with `(g ∘ fst) ∘ prodShearSwap B C = h ∘ fst`.
* `LinearMap.range_eq_range_iff_exists_linearEquiv_prod`: for `P` projective,
  `range g = range h` if and only if `(g ∘ fst) ∘ e = h ∘ fst` for some automorphism `e` of
  `P × P`.
-/

@[expose] public section

open LinearMap

namespace LinearEquiv

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- The shear `(x, y) ↦ (x + f y, y)` of `M × N`, for `f : N →ₗ[R] M`: the block upper
unitriangular matrix `[[1, f], [0, 1]]`. -/
def prodShearFst (f : N →ₗ[R] M) : (M × N) ≃ₗ[R] (M × N) :=
  ofLinearMap ((LinearMap.fst R M N + f ∘ₗ LinearMap.snd R M N).prod (LinearMap.snd R M N))
    ((LinearMap.fst R M N - f ∘ₗ LinearMap.snd R M N).prod (LinearMap.snd R M N))
    (LinearMap.ext fun v => by simp) (LinearMap.ext fun v => by simp)

/-- The shear `(x, y) ↦ (x, y + f x)` of `M × N`, for `f : M →ₗ[R] N`: the block lower
unitriangular matrix `[[1, 0], [f, 1]]`. -/
def prodShearSnd (f : M →ₗ[R] N) : (M × N) ≃ₗ[R] (M × N) :=
  (refl R M).skewProd (refl R N) f

@[simp]
theorem prodShearFst_apply (f : N →ₗ[R] M) (v : M × N) :
    prodShearFst f v = (v.1 + f v.2, v.2) :=
  rfl

@[simp]
theorem prodShearSnd_apply (f : M →ₗ[R] N) (v : M × N) :
    prodShearSnd f v = (v.1, v.2 + f v.1) :=
  rfl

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

variable {R P X : Type*} [Ring R] [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]

/-- If `g B = h` and `h C = g`, the four shears `LinearEquiv.prodShearSwap B C` carry the padded
map `(g, 0) : P × P → X` to `(h, 0)`. -/
theorem comp_fst_comp_prodShearSwap {g h : P →ₗ[R] X} {B C : P →ₗ[R] P} (hB : g ∘ₗ B = h)
    (hC : h ∘ₗ C = g) :
    (g ∘ₗ LinearMap.fst R P P) ∘ₗ (LinearEquiv.prodShearSwap B C).toLinearMap =
      h ∘ₗ LinearMap.fst R P P := by
  have hB' : ∀ z, g (B z) = h z := fun z => LinearMap.congr_fun hB z
  have hC' : ∀ z, h (C z) = g z := fun z => LinearMap.congr_fun hC z
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.prodShearSwap_apply, LinearMap.fst_apply, map_add, map_sub, hB', hC']
  abel

/-- **Maps from a projective module with the same range.** If `P` is projective and
`g, h : P → X` have the same range, then `(g, 0)` and `(h, 0)` differ by the composite of four
shears of `P × P`. -/
theorem exists_comp_fst_comp_prodShearSwap_eq_of_range_eq [Module.Projective R P]
    {g h : P →ₗ[R] X} (hgh : range g = range h) :
    ∃ B C : P →ₗ[R] P,
      (g ∘ₗ LinearMap.fst R P P) ∘ₗ (LinearEquiv.prodShearSwap B C).toLinearMap =
        h ∘ₗ LinearMap.fst R P P := by
  obtain ⟨B, hB⟩ := Module.projective_lifting_property g.rangeRestrict
    (h.codRestrict (range g) fun x => hgh ▸ mem_range_self h x) g.surjective_rangeRestrict
  obtain ⟨C, hC⟩ := Module.projective_lifting_property h.rangeRestrict
    (g.codRestrict (range h) fun x => hgh ▸ mem_range_self g x) h.surjective_rangeRestrict
  refine ⟨B, C, comp_fst_comp_prodShearSwap (LinearMap.ext fun x => ?_)
    (LinearMap.ext fun x => ?_)⟩
  · simpa using congrArg Subtype.val (LinearMap.congr_fun hB x)
  · simpa using congrArg Subtype.val (LinearMap.congr_fun hC x)

/-- **Maps from a projective module with the same range differ by an automorphism after
padding.** For `P` projective, two linear maps `g, h : P → X` have the same range if and only if
`(g, 0) ∘ e = (h, 0)` for some automorphism `e` of `P × P`. -/
theorem range_eq_range_iff_exists_linearEquiv_prod [Module.Projective R P]
    {g h : P →ₗ[R] X} :
    range g = range h ↔ ∃ e : (P × P) ≃ₗ[R] (P × P),
      (g ∘ₗ LinearMap.fst R P P) ∘ₗ e.toLinearMap = h ∘ₗ LinearMap.fst R P P := by
  refine ⟨fun hgh => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨B, C, hBC⟩ := exists_comp_fst_comp_prodShearSwap_eq_of_range_eq hgh
    exact ⟨_, hBC⟩
  · have hfst : range (LinearMap.fst R P P) = ⊤ := range_eq_top.2 LinearMap.fst_surjective
    have key := congrArg range he
    rwa [range_comp, LinearEquiv.range, Submodule.map_top, range_comp, hfst,
      Submodule.map_top, range_comp, hfst, Submodule.map_top] at key

end LinearMap
