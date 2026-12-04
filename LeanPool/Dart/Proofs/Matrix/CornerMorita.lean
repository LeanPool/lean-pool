/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.Algebra.Module.FinitePresentation
public import LeanPool.Dart.Proofs.Matrix.Corner
public import LeanPool.Dart.Proofs.Matrix.CornerMetaProperty
public import TauCeti.Algebra.Module.Injective.SelfInjective
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-! # Morita II: a full idempotent corner is Morita equivalent to the ring

This file is the **converse** of `DartLean/Slop/Matrix/Morita.lean`.  There,
`Morita.exists_fullIdempotent_corner_equiv` extracts from an abstract Morita equivalence
`R ≈ S` a concrete realization of `S` as a full-idempotent corner of a matrix ring over `R`.
Here we do the elementary direction: given a **full** idempotent `e` of `R`
(`TwoSidedIdeal.span {e} = ⊤`, i.e. `ReR = R`), we build an honest equivalence of module
categories

```
Corner.equivalence : ModuleCat.{u} R ≌ ModuleCat.{u} idem.Corner
```

whose functor is `M ↦ e • M` (`Corner.functor`), and deduce
`Corner.corner_isMoritaEquivalent : IsMoritaEquivalent ℤ R idem.Corner`.  Together the two files
supply the TODO "Morita equivalence in terms of full idempotents" of
`Mathlib/RingTheory/Morita/Basic.lean` (Lam, *Lectures on Modules and Rings*, GTM 189, (18.33);
Anderson–Fuller §22).

## Construction

Everything is tensor-product-free, matching the style of `DartLean/Slop/Matrix/Corner.lean`.

* `Corner.sub e M` is `e • M = {m | e • m = m}`, an `eRe`-module; `Corner.functor he` is the
  resulting additive functor `ModuleCat R ⥤ ModuleCat eRe`.
* `Corner.exists_sum_mul_mul_eq_one` unpacks fullness into a finite equation `1 = ∑ aᵢ e bᵢ`.
  This is the *only* place fullness is used, and it powers both
  `Corner.eq_of_smul_eq` ("an element of an `R`-module is determined by `t ↦ (e t) • m`"),
  hence `Corner.functor_faithful`, and the explicit preimage `m ↦ ∑ aᵢ • g((e bᵢ) • m)` of
  `Corner.functor_full`.
* Essential surjectivity (which needs **no** fullness) is by an explicit quasi-inverse on
  objects: `Corner.coind he N = Hom_{eRe}(eR, N)`, an `R`-module via `(r • φ) x = φ (x r)`, with
  `Corner.subCoindEquiv : e • Hom_{eRe}(eR, N) ≃ₗ[eRe] N` given by evaluation at `e`.

## Payoff

Mathlib knows that an equivalence preserves injective and projective objects, so combining
`Corner.equivalence` with the ideal correspondence
`Corner.spanIdealEquiv : e • (R·K) ≃ₗ[eRe] K` gives DART's `METAPROP_000008` for several
properties at once:

* `Corner.injective_corner` — `MP8` for `P80` (self-injective);
* `Corner.projective_corner` — `MP8` for `P70` (hereditary);
* `Corner.projective_corner_fg` — `MP8` for `P71` (semihereditary).

Finite presentation needs more work than injectivity/projectivity, since `functor he` must be shown
to send a fixed finite free module to a *finitely generated* projective, not just a projective one.
`Corner.sub_self_finite` gets this from `Corner.exists_sum_mul_mul_eq_one`'s `1 = ∑ aᵢ e bᵢ`
directly (`{e bᵢ}` generates `eR`), and `Corner.subMap_surjective_of_surjective` /
`Corner.subMapKerEquiv` / `Corner.subPiEquiv` chase this through an arbitrary finite presentation
to give `Corner.sub_finitePresentation_of_finitePresentation` — `MP8` for `P87` (coherent).

Essential-submodule-shaped properties (nonsingular, uniform dimension) need a *different* tool:
`Corner.essentialIn_spanIdeal_of_essential` shows a full idempotent's `spanIdeal` sends ideals of
`eRe` essential *in themselves* to ideals essential *inside* `Re = Ideal.span {e}` (elementary, via
`eq_of_smul_eq`, no equivalence/category theory needed — see its docstring), and
`DartLean.isCompl_span_singleton_idempotent` supplies the (fullness-free) direct sum `R = Re ⊕
    R(1-e)` needed to
glue that onto essentiality in all of `R`. Together these give `MP8` for `P73` (nonsingular) —
see `DartLean/Slop/RingProperties/P73/Meta.lean`'s `MP8_P73`.

Running the same equivalence *backwards* for the full idempotent `E_{i₀i₀}` of `Mₙ(R)`, whose
corner is `R` (`Corner.matrixCornerEquiv`), gives `Corner.injective_matrix`: `Mₙ(R)` is
self-injective when `R` is, i.e. `MP2` for `P80` — which in turn unlocks `MP1` for `P80`
through `MP1_of_MP2_and_MP8`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

namespace Corner



variable {R : Type u} [Ring R] {e : R}

/-! ## Fullness as a finite equation -/

/-- **Fullness, unpacked.**  `TwoSidedIdeal.span {e} = ⊤` (i.e. `ReR = R`) is equivalent to the
existence of a *finite* expression `1 = ∑ i, a i * e * b i`. -/
theorem exists_sum_mul_mul_eq_one (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) :
    ∃ (n : ℕ) (a b : Fin n → R), ∑ i, a i * e * b i = 1 := by
  classical
  set G : Set R := Set.range (fun p : R × R => p.1 * e * p.2) with hG
  set J : Ideal R := Ideal.span G with hJ
  have hmulright : ∀ x ∈ J, ∀ c : R, x * c ∈ J := by
    intro x hx c
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨p, rfl⟩ := hy
        exact Ideal.subset_span ⟨(p.1, p.2 * c), by simp [mul_assoc]⟩
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact J.add_mem hu hv
    | smul a u _ hu => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hu
  set T : TwoSidedIdeal R := TwoSidedIdeal.mk' (J : Set R) J.zero_mem
    (fun hx hy => J.add_mem hx hy) (fun hx => J.neg_mem hx)
    (fun {_ _} hy => Ideal.mul_mem_left _ _ hy)
    (fun {_ _} hx => hmulright _ hx _) with hT
  have h1 : (1 : R) ∈ J := by
    have hmem : (1 : R) ∈ TwoSidedIdeal.span ({e} : Set R) := by
      rw [hfull]; trivial
    have := TwoSidedIdeal.mem_span_iff.1 hmem T (by
      rw [Set.singleton_subset_iff, SetLike.mem_coe, hT, TwoSidedIdeal.mem_mk']
      exact Ideal.subset_span ⟨(1, 1), by simp⟩)
    rwa [hT, TwoSidedIdeal.mem_mk'] at this
  obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.1 h1
  have hg : ∀ i : Fin n, ∃ p : R × R, p.1 * e * p.2 = ((g i : R)) := fun i => (g i).property
  choose p hp using hg
  refine ⟨n, fun i => f i * (p i).1, fun i => (p i).2, ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hp i, smul_eq_mul]
  noncomm_ring

/-! ## The `eRe`-module `e • M` -/

section Sub

variable (he : IsIdempotentElem e)

/-- The additive subgroup of elements fixed by scalar multiplication by `e`.
For an idempotent `e` this is the image `e • M`. -/
def sub (e : R) (M : Type u) [AddCommGroup M] [Module R M] : AddSubgroup M where
  carrier := {m | e • m = m}
  zero_mem' := smul_zero e
  add_mem' {a b} ha hb := by
    change e • (a + b) = a + b
    rw [smul_add, show e • a = a from ha, show e • b = b from hb]
  neg_mem' {a} ha := by
    change e • (-a) = -a
    rw [smul_neg, show e • a = a from ha]

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

@[simp] theorem mem_sub_iff {m : M} : m ∈ sub e M ↔ e • m = m := Iff.rfl

theorem sub_smul_self (m : ↥(sub e M)) : e • (m : M) = (m : M) := m.property

include he in
theorem smul_mem_sub (r : R) (m : M) : (e * r) • m ∈ sub e M := by
  rw [mem_sub_iff, smul_smul, ← mul_assoc, he.eq]

/-- The element of `e • M` cut out by `e • m`. -/
def toSub (r : R) (m : M) : ↥(sub e M) := ⟨(e * r) • m, smul_mem_sub he r m⟩

@[simp] theorem toSub_val (r : R) (m : M) : (toSub he r m : M) = (e * r) • m := rfl

/-- `m ↦ (e * r) • m`, as an additive map `M →+ e • M`. -/
def toSubHom (r : R) : M →+ ↥(sub e M) where
  toFun := toSub he r
  map_zero' := Subtype.ext (by
    change (e * r) • (0 : M) = ((0 : ↥(sub e M)) : M)
    rw [smul_zero]; rfl)
  map_add' x y := Subtype.ext (by
    change (e * r) • (x + y) = ((toSub he r x + toSub he r y : ↥(sub e M)) : M)
    rw [smul_add]; rfl)

@[simp] theorem toSubHom_apply (r : R) (m : M) : toSubHom he r m = toSub he r m := rfl

instance instSMulSub : SMul he.Corner ↥(sub e M) where
  smul q m := ⟨q.val • m.val, by
    rw [mem_sub_iff, smul_smul, ((Subsemigroup.mem_corner_iff he).1 q.property).1]⟩

@[simp] theorem sub_smul_val (q : he.Corner) (m : ↥(sub e M)) :
    ((q • m : ↥(sub e M)) : M) = q.val • (m : M) := rfl

instance instModuleSub : Module he.Corner ↥(sub e M) where
  one_smul m := Subtype.ext (by change e • (m : M) = (m : M); exact m.property)
  mul_smul q q' m := Subtype.ext (by
    change (q.val * q'.val) • (m : M) = q.val • q'.val • (m : M)
    rw [smul_smul])
  smul_zero q := Subtype.ext (by change q.val • (0 : M) = 0; rw [smul_zero])
  smul_add q m m' := Subtype.ext (by
    change q.val • ((m : M) + (m' : M)) = q.val • (m : M) + q.val • (m' : M)
    rw [smul_add])
  add_smul q q' m := Subtype.ext (by
    change (q.val + q'.val) • (m : M) = q.val • (m : M) + q'.val • (m : M)
    rw [add_smul])
  zero_smul m := Subtype.ext (by change (0 : R) • (m : M) = (0 : M); rw [zero_smul])

/-- An `R`-linear map restricts to an `eRe`-linear map between the `e`-parts. -/
def subMap (f : M →ₗ[R] N) : ↥(sub e M) →ₗ[he.Corner] ↥(sub e N) where
  toFun m := ⟨f m.val, by rw [mem_sub_iff, ← map_smul, m.property]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp] theorem subMap_val (f : M →ₗ[R] N) (m : ↥(sub e M)) :
    ((subMap he f m : ↥(sub e N)) : N) = f (m : M) := rfl

end Sub

/-! ## The functor `M ↦ e • M` -/

section Functor

variable (he : IsIdempotentElem e)

/-- **The Morita functor of a corner ring**: `M ↦ e • M`, from `R`-modules to `eRe`-modules. -/
@[simps! obj]
def functor : ModuleCat.{u} R ⥤ ModuleCat.{u} he.Corner where
  obj M := ModuleCat.of he.Corner ↥(sub e (M : Type u))
  map f := ModuleCat.ofHom (subMap he f.hom)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem functor_map_hom {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    ((functor he).map f).hom = subMap he f.hom := rfl

instance functor_additive : (functor he).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

end Functor

/-! ## Full faithfulness -/

section FullyFaithful

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
include hfull

/-- **The key consequence of fullness**: an element of any `R`-module is determined by the
family `t ↦ (e * t) • m`.  (Indeed `1 = ∑ aᵢ e bᵢ`, so `m = ∑ aᵢ • ((e * bᵢ) • m)`.) -/
theorem eq_of_smul_eq {M : Type u} [AddCommGroup M] [Module R M] {y y' : M}
    (h : ∀ t : R, (e * t) • y = (e * t) • y') : y = y' := by
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  have hy : ∀ z : M, ∑ i, a i • ((e * b i) • z) = z := by
    intro z
    have hz : ∑ i, a i • ((e * b i) • z) = (∑ i, a i * e * b i) • z := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_assoc]
    rw [hz, hsum, one_smul]
  calc y = ∑ i, a i • ((e * b i) • y) := (hy y).symm
    _ = ∑ i, a i • ((e * b i) • y') := Finset.sum_congr rfl fun i _ => by rw [h]
    _ = y' := hy y'

/-- **`M ↦ e • M` is faithful** (this is where fullness of `e` is used). -/
theorem functor_faithful : (functor he).Faithful where
  map_injective {M N} f g hfg := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    refine eq_of_smul_eq hfull fun t => ?_
    have hsub : subMap he f.hom = subMap he g.hom := by
      rw [← functor_map_hom, ← functor_map_hom, hfg]
    have h := congrArg (fun (φ : ↥(sub e (M : Type u)) →ₗ[he.Corner] ↥(sub e (N : Type u))) =>
      ((φ (toSub he t m) : ↥(sub e (N : Type u))) : (N : Type u))) hsub
    simpa using h

/-- **`M ↦ e • M` is full** (again fullness of `e`): the `eRe`-linear map `g` is the restriction
of the `R`-linear map `m ↦ ∑ aᵢ • g((e bᵢ) • m)`, where `1 = ∑ aᵢ e bᵢ`. -/
theorem functor_full : (functor he).Full where
  map_surjective {M N} g := by
    classical
    obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
    set gg : ↥(sub e (M : Type u)) →ₗ[he.Corner] ↥(sub e (N : Type u)) := g.hom with hgg
    set F := (fun (m : (M : Type u)) =>
      ∑ i, a i • ((gg (toSub he (b i) m) : ↥(sub e (N : Type u))) : (N : Type u))) with hF
    -- The defining property of `F`: `(e * t) • F m = g ((e * t) • m)`.
    have hkey : ∀ (t : R) (m : (M : Type u)), toSub he t (F m) = gg (toSub he t m) := by
      intro t m
      have h1 : ∀ i : Fin n,
          toSub he t (a i • ((gg (toSub he (b i) m) : ↥(sub e (N : Type u))) : (N : Type u)))
            = proj he (t * a i) • gg (toSub he (b i) m) := by
        intro i
        refine Subtype.ext ?_
        have hy : e • ((gg (toSub he (b i) m) : ↥(sub e (N : Type u))) : (N : Type u))
            = ((gg (toSub he (b i) m) : ↥(sub e (N : Type u))) : (N : Type u)) :=
          (gg (toSub he (b i) m)).property
        rw [toSub_val, sub_smul_val, proj_val, smul_smul]
        calc (e * t * a i) • ((gg (toSub he (b i) m) : ↥(sub e (N : Type u))) : (N : Type u))
            = (e * t * a i) • (e • ((gg (toSub he (b i) m) :
                ↥(sub e (N : Type u))) : (N : Type u))) := by rw [hy]
          _ = ((e * t * a i) * e) • ((gg (toSub he (b i) m) :
                ↥(sub e (N : Type u))) : (N : Type u)) := by rw [smul_smul]
          _ = (e * (t * a i) * e) • ((gg (toSub he (b i) m) :
                ↥(sub e (N : Type u))) : (N : Type u)) := by rw [mul_assoc e t (a i)]
      have h2 : ∑ i, proj he (t * a i) • toSub he (b i) m = toSub he t m := by
        refine Subtype.ext ?_
        rw [AddSubmonoidClass.coe_finsetSum]
        have hterm : ∀ i : Fin n,
            ((proj he (t * a i) • toSub he (b i) m : ↥(sub e (M : Type u))) : (M : Type u))
              = (e * t * a i * e * b i) • m := by
          intro i
          rw [sub_smul_val, toSub_val, proj_val, smul_smul]
          congr 1
          calc e * (t * a i) * e * (e * b i) = e * (t * a i) * (e * e) * b i := by noncomm_ring
            _ = e * (t * a i) * e * b i := by rw [he.eq]
            _ = e * t * a i * e * b i := by noncomm_ring
        rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_smul, toSub_val]
        congr 1
        calc ∑ i, e * t * a i * e * b i = (e * t) * ∑ i, a i * e * b i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by noncomm_ring
          _ = e * t := by rw [hsum, mul_one]
      change toSubHom he t (F m) = _
      rw [hF]
      simp only []
      rw [map_sum (toSubHom he t : (N : Type u) →+ ↥(sub e (N : Type u)))]
      simp only [toSubHom_apply]
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← h2, map_sum]
      exact Finset.sum_congr rfl fun i _ => (LinearMap.map_smul gg _ _).symm
    -- `F` is additive
    have hadd : ∀ x y : (M : Type u), F (x + y) = F x + F y := by
      intro x y
      rw [hF]
      simp only []
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxy : toSub he (b i) (x + y) = toSub he (b i) x + toSub he (b i) y :=
        map_add (toSubHom he (b i)) x y
      rw [hxy, map_add]
      exact smul_add _ _ _
    -- `F` is `R`-linear
    have hsmul : ∀ (r : R) (m : (M : Type u)), F (r • m) = r • F m := by
      intro r m
      refine eq_of_smul_eq hfull fun t => ?_
      have htr : toSub he t (r • m) = toSub he (t * r) m :=
        Subtype.ext (by rw [toSub_val, toSub_val, smul_smul, mul_assoc])
      have e1 : (e * t) • F (r • m)
          = ((gg (toSub he t (r • m)) : ↥(sub e (N : Type u))) : (N : Type u)) :=
        congrArg Subtype.val (hkey t (r • m))
      have e2 : (e * t) • (r • F m)
          = ((gg (toSub he (t * r) m) : ↥(sub e (N : Type u))) : (N : Type u)) := by
        rw [smul_smul, mul_assoc]
        exact congrArg Subtype.val (hkey (t * r) m)
      rw [e1, e2, htr]
    have hres : ∀ m : ↥(sub e (M : Type u)),
        F (m : (M : Type u)) = ((gg m : ↥(sub e (N : Type u))) : (N : Type u)) := by
      intro m
      refine eq_of_smul_eq hfull fun t => ?_
      have hm : toSub he t (m : (M : Type u)) = proj he t • m := by
        refine Subtype.ext ?_
        rw [toSub_val, sub_smul_val, proj_val]
        conv_lhs => rw [← m.property]
        rw [smul_smul, mul_assoc]
      have e1 : (e * t) • F (m : (M : Type u))
          = ((gg (proj he t • m) : ↥(sub e (N : Type u))) : (N : Type u)) := by
        rw [← hm]
        exact congrArg Subtype.val (hkey t (m : (M : Type u)))
      have e2 : ((gg (proj he t • m) : ↥(sub e (N : Type u))) : (N : Type u))
          = (e * t) • ((gg m : ↥(sub e (N : Type u))) : (N : Type u)) := by
        rw [LinearMap.map_smul, sub_smul_val, proj_val]
        conv_rhs => rw [← (gg m).property]
        rw [smul_smul, mul_assoc]
      exact e1.trans e2
    refine ⟨ModuleCat.ofHom { toFun := F, map_add' := hadd, map_smul' := hsmul }, ?_⟩
    exact ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (hres m))

end FullyFaithful

/-! ## Essential surjectivity: the quasi-inverse `N ↦ Hom_{eRe}(eR, N)` -/

section EssSurj

variable (he : IsIdempotentElem e)

theorem mem_subSelf_iff {x : R} : x ∈ sub e R ↔ e * x = x := Iff.rfl

/-- The distinguished element `e` of the left `eRe`-module `eR`. -/
def eSelf : ↥(sub e R) := ⟨e, he.eq⟩

@[simp] theorem eSelf_val : (eSelf he : R) = e := rfl

/-- Right multiplication by `r`, an `eRe`-endomorphism of the left `eRe`-module `eR`.  This is
the right `R`-module structure of the `(eRe, R)`-bimodule `eR`. -/
def rmul (r : R) : ↥(sub e R) →ₗ[he.Corner] ↥(sub e R) where
  toFun x := ⟨(x : R) * r, by
    change e * ((x : R) * r) = (x : R) * r
    rw [← mul_assoc, show e * (x : R) = (x : R) from x.property]⟩
  map_add' x y := Subtype.ext (by
    change ((x : R) + (y : R)) * r = (x : R) * r + (y : R) * r
    rw [add_mul])
  map_smul' q x := Subtype.ext (by
    change ((q : he.Corner).val * (x : R)) * r = (q : he.Corner).val * ((x : R) * r)
    rw [mul_assoc])

@[simp] theorem rmul_val (r : R) (x : ↥(sub e R)) : (rmul he r x : R) = (x : R) * r := rfl

/-- **`Hom_{eRe}(eR, N)`**, made into an `R`-module by `(r • φ) x = φ (x * r)`.  This is the
quasi-inverse of `M ↦ e • M` on objects: see `subCoindEquiv`. -/
def coind (_he : IsIdempotentElem e) (N : Type u) [AddCommGroup N] [Module _he.Corner N] :
    Type u :=
  ↥(sub e R) →ₗ[_he.Corner] N

variable {N : Type u} [AddCommGroup N] [Module he.Corner N]

/-- `coind he N` re-viewed as a space of linear maps. -/
def coindLin (φ : coind he N) : ↥(sub e R) →ₗ[he.Corner] N := φ

/-- A linear map re-viewed as an element of `coind he N`. -/
def coindMk (φ : ↥(sub e R) →ₗ[he.Corner] N) : coind he N := φ

@[simp] theorem coindLin_mk (φ : ↥(sub e R) →ₗ[he.Corner] N) :
    coindLin he (coindMk he φ) = φ := rfl

theorem coind_ext {φ ψ : coind he N} (h : ∀ x, coindLin he φ x = coindLin he ψ x) : φ = ψ :=
  LinearMap.ext h

instance : AddCommGroup (coind he N) :=
  inferInstanceAs (AddCommGroup (↥(sub e R) →ₗ[he.Corner] N))

@[simp] theorem coindLin_add (φ ψ : coind he N) :
    coindLin he (φ + ψ) = coindLin he φ + coindLin he ψ := rfl

@[simp] theorem coindLin_zero : coindLin he (0 : coind he N) = 0 := rfl

instance : SMul R (coind he N) where
  smul r φ := coindMk he ((coindLin he φ).comp (rmul he r))

@[simp] theorem coindLin_smul (r : R) (φ : coind he N) (x : ↥(sub e R)) :
    coindLin he (r • φ) x = coindLin he φ (rmul he r x) := rfl

instance : Module R (coind he N) where
  one_smul φ := coind_ext he fun x => by
    change coindLin he φ (rmul he 1 x) = coindLin he φ x
    congr 1
    exact Subtype.ext (by change (x : R) * 1 = (x : R); rw [mul_one])
  mul_smul r r' φ := coind_ext he fun x => by
    change coindLin he φ (rmul he (r * r') x) = coindLin he φ (rmul he r' (rmul he r x))
    congr 1
    exact Subtype.ext (by change (x : R) * (r * r') = (x : R) * r * r'; rw [mul_assoc])
  smul_zero r := coind_ext he fun _ => rfl
  smul_add r φ ψ := coind_ext he fun _ => rfl
  add_smul r r' φ := coind_ext he fun x => by
    change coindLin he φ (rmul he (r + r') x)
      = coindLin he φ (rmul he r x) + coindLin he φ (rmul he r' x)
    rw [show rmul he (r + r') x = rmul he r x + rmul he r' x from
      Subtype.ext (by change (x : R) * (r + r') = (x : R) * r + (x : R) * r'; rw [mul_add]),
      map_add]
  zero_smul φ := coind_ext he fun x => by
    change coindLin he φ (rmul he 0 x) = 0
    rw [show rmul he (0 : R) x = 0 from
      Subtype.ext (by change (x : R) * 0 = (0 : R); rw [mul_zero]), map_zero]

/-- The element of `Hom_{eRe}(eR, N)` determined by `n : N`, namely `x ↦ (x e) • n`. -/
def coindOf (n : N) : coind he N :=
  coindMk he
    { toFun := fun x => proj he (x : R) • n
      map_add' := fun x y => by
        change proj he ((x : R) + (y : R)) • n = proj he (x : R) • n + proj he (y : R) • n
        rw [proj_add, add_smul]
      map_smul' := fun q x => by
        change proj he ((q : he.Corner).val * (x : R)) • n = q • (proj he (x : R) • n)
        rw [proj_val_mul, mul_smul] }

@[simp] theorem coindLin_coindOf (n : N) (x : ↥(sub e R)) :
    coindLin he (coindOf he n) x = proj he (x : R) • n := rfl

theorem proj_self : proj he e = 1 := Subtype.ext (by rw [proj_val, he.eq, he.eq]; rfl)

theorem coindOf_mem (n : N) : coindOf he n ∈ sub e (coind he N) := by
  rw [mem_sub_iff]
  refine coind_ext he fun x => ?_
  rw [coindLin_smul, coindLin_coindOf, coindLin_coindOf, rmul_val]
  congr 1
  refine Subtype.ext ?_
  rw [proj_val, proj_val, ← mul_assoc e (x : R) e, mul_assoc (e * (x : R)) e e, he.eq]

/-- **The counit: `e • Hom_{eRe}(eR, N) ≅ N`.**  Evaluation at `e` is an isomorphism of
`eRe`-modules, with inverse `n ↦ (x ↦ (x e) • n)`. -/
def subCoindEquiv : ↥(sub e (coind he N)) ≃ₗ[he.Corner] N where
  toFun φ := coindLin he (φ : coind he N) (eSelf he)
  map_add' φ ψ := rfl
  map_smul' q φ := by
    have hq : rmul he ((q : he.Corner).val) (eSelf he) = q • eSelf he := by
      refine Subtype.ext ?_
      rw [rmul_val, sub_smul_val, eSelf_val]
      change e * (q : he.Corner).val = (q : he.Corner).val * e
      rw [((Subsemigroup.mem_corner_iff he).1 q.property).1,
        ((Subsemigroup.mem_corner_iff he).1 q.property).2]
    change coindLin he (((q : he.Corner).val : R) • (φ : coind he N)) (eSelf he) = _
    rw [coindLin_smul, hq, LinearMap.map_smul]
    rfl
  invFun n := ⟨coindOf he n, coindOf_mem he n⟩
  left_inv φ := by
    refine Subtype.ext (coind_ext he fun x => ?_)
    rw [coindLin_coindOf]
    have h1 : proj he (x : R) • coindLin he (φ : coind he (N)) (eSelf he)
        = coindLin he (φ : coind he N) (proj he (x : R) • eSelf he) := (LinearMap.map_smul _ _
          _).symm
    rw [h1]
    have h2 : proj he (x : R) • eSelf he = rmul he e x := by
      refine Subtype.ext ?_
      rw [sub_smul_val, eSelf_val, rmul_val, proj_val]
      change e * (x : R) * e * e = (x : R) * e
      rw [mul_assoc (e * (x : R)) e e, he.eq, show e * (x : R) = (x : R) from x.property]
    rw [h2, ← coindLin_smul]
    congr 1
    exact φ.property
  right_inv n := by
    change coindLin he (coindOf he n) (eSelf he) = n
    rw [coindLin_coindOf, eSelf_val, proj_self, one_smul]

/-- **`M ↦ e • M` is essentially surjective** (no fullness needed). -/
theorem functor_essSurj : (functor he).EssSurj where
  mem_essImage N :=
    ⟨ModuleCat.of R (coind he (N : Type u)),
      ⟨(subCoindEquiv he).toModuleIso⟩⟩

end EssSurj


/-! ## The equivalence, and Morita equivalence of `R` with `eRe` -/

section Equivalence

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
include hfull

/-- The two `ℤ`-linear structures on a preadditive category agree (there is at most one
`ℤ`-module structure on an abelian group), so `Mathlib`'s `ModuleCat.Algebra.instLinear` and
`Linear.preadditiveIntLinear` may be interchanged. -/
instance subsingleton_linear_int {C : Type*} [Category C] [Preadditive C] :
    Subsingleton (CategoryTheory.Linear ℤ C) where
  allEq a b := by
    cases a; cases b
    congr 1
    exact funext fun X => funext fun Y => Subsingleton.elim _ _

theorem functor_isEquivalence : (functor he).IsEquivalence where
  faithful := functor_faithful he hfull
  full := functor_full he hfull
  essSurj := functor_essSurj he

/-- **Morita II, the elementary direction** (Lam, *Lectures on Modules and Rings*, GTM 189,
(18.33); Anderson–Fuller §22): for a **full** idempotent `e` (`ReR = R`), the functor
`M ↦ e • M` is an equivalence `ModuleCat R ≌ ModuleCat eRe`. -/
noncomputable def equivalence : ModuleCat.{u} R ≌ ModuleCat.{u} he.Corner :=
  have := functor_isEquivalence he hfull
  (functor he).asEquivalence

@[simp] theorem equivalence_functor : (equivalence he hfull).functor = functor he := rfl

open scoped ModuleCat.Algebra in
/-- **A full idempotent corner is Morita equivalent to the ring.**  This is the converse of
`DartLean.Morita.exists_fullIdempotent_corner_equiv` (`DartLean/Slop/Matrix/Morita.lean`), and the
remaining half of the TODO "Morita equivalence in terms of full idempotents" in
`Mathlib/RingTheory/Morita/Basic.lean`. -/
theorem corner_isMoritaEquivalent : IsMoritaEquivalent ℤ R he.Corner := by
  have h0 := functor_isEquivalence he hfull
  have h0' : (equivalence he hfull).functor.Additive := functor_additive he
  refine ⟨⟨{ eqv := equivalence he hfull, linear := ?_ }⟩⟩
  have h1 : (ModuleCat.Algebra.instLinear : CategoryTheory.Linear ℤ (ModuleCat.{u} R))
      = CategoryTheory.Linear.preadditiveIntLinear := Subsingleton.elim _ _
  have h2 : (ModuleCat.Algebra.instLinear : CategoryTheory.Linear ℤ (ModuleCat.{u} he.Corner))
      = CategoryTheory.Linear.preadditiveIntLinear := Subsingleton.elim _ _
  rw [h1, h2]
  infer_instance

end Equivalence

/-! ## `functor he` preserves epimorphisms, finite generation, and finite presentation -/

section PresentationTransfer

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)

include hfull

/-- **`subMap he` preserves surjectivity.**  Since `functor he` is an equivalence it is
(automatically, via `IsLeftAdjoint`) `PreservesEpimorphisms`, and epimorphisms of `ModuleCat` are
exactly surjections. -/
theorem subMap_surjective_of_surjective {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (l : M →ₗ[R] N) (hl : Function.Surjective l) :
    Function.Surjective (subMap he l) := by
  have := functor_isEquivalence he hfull
  have : CategoryTheory.Epi (ModuleCat.ofHom l) := (ModuleCat.epi_iff_surjective _).2 hl
  have h2 : CategoryTheory.Epi ((functor he).map (ModuleCat.ofHom l)) := inferInstance
  have h2' : CategoryTheory.Epi (ModuleCat.ofHom (subMap he l)) := h2
  exact (ModuleCat.epi_iff_surjective (ModuleCat.ofHom (subMap he l))).1 h2'

omit hfull in
/-- **`sub e` commutes with finite products of copies of `R`.**  Since the `R`-module structure
on `Fin n → R` and the `AddSubgroup.sub` construction are both pointwise, `e • x = x` for
`x : Fin n → R` iff it holds coordinatewise. -/
def subPiEquiv (n : ℕ) : ↥(sub e (Fin n → R)) ≃ₗ[he.Corner] (Fin n → ↥(sub e R)) where
  toFun x i := ⟨x.val i, congrFun (sub_smul_self x) i⟩
  invFun y := ⟨fun i => (y i).val, funext fun i => sub_smul_self (y i)⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext rfl

omit hfull in
/-- **The kernel of `subMap he l` is `sub e` of the kernel of `l`.** -/
def subMapKerEquiv {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (l : M →ₗ[R] N) :
    LinearMap.ker (subMap he l) ≃ₗ[he.Corner] ↥(sub e ↥(LinearMap.ker l)) where
  toFun x :=
    have hmem : (x.val : M) ∈ LinearMap.ker l := by
      rw [LinearMap.mem_ker]
      have hx : subMap he l x.val = 0 := x.property
      have hx' : (subMap he l x.val : N) = ((0 : ↥(sub e N)) : N) := congrArg Subtype.val hx
      rwa [subMap_val, ZeroMemClass.coe_zero] at hx'
    ⟨⟨x.val.val, hmem⟩, by
      refine Subtype.ext ?_
      rw [Submodule.coe_smul]
      exact sub_smul_self x.val⟩
  invFun y :=
    ⟨⟨y.val.val, by
      rw [mem_sub_iff]
      have h : (e • y.val : ↥(LinearMap.ker l)) = y.val := sub_smul_self y
      have h2 := congrArg Subtype.val h
      rwa [Submodule.coe_smul] at h2⟩,
    by
      rw [LinearMap.mem_ker]
      refine Subtype.ext ?_
      rw [subMap_val, ZeroMemClass.coe_zero]
      exact LinearMap.mem_ker.mp y.val.property⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext (Subtype.ext rfl)
  map_add' x y := Subtype.ext (Subtype.ext rfl)
  map_smul' q x := Subtype.ext (Subtype.ext rfl)

/-- **Dual basis lemma.**  For a full idempotent, `eR` is finitely generated as a left
`eRe`-module.  If `1 = ∑ᵢ aᵢ e bᵢ` (`exists_sum_mul_mul_eq_one`), then `{e bᵢ}` generates `eR`:
for `x ∈ eR` (so `ex = x`), `x = ∑ᵢ (x aᵢ e) (e bᵢ)` since
`∑ᵢ (x aᵢ e)(e bᵢ) = x ∑ᵢ aᵢ e bᵢ = x`. -/
theorem sub_self_finite : Module.Finite he.Corner ↥(sub e R) := by
  classical
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  have hgmem : ∀ i : Fin n, e • (e * b i) = e * b i := fun i => by
    rw [smul_eq_mul, ← mul_assoc, he.eq]
  set g : Fin n → ↥(sub e R) := fun i => ⟨e * b i, hgmem i⟩ with hg
  refine Module.Finite.of_fg_top ⟨Finset.univ.image g, ?_⟩
  rw [eq_top_iff]
  rintro x -
  have hcmem : ∀ i : Fin n, (x.val * a i * e) ∈ Subsemigroup.corner e := by
    intro i
    refine (Subsemigroup.mem_corner_iff he).2 ⟨?_, ?_⟩
    · calc e * (x.val * a i * e) = e * (x.val * (a i * e)) := by rw [mul_assoc x.val (a i) e]
        _ = e * x.val * (a i * e) := (mul_assoc e x.val (a i * e)).symm
        _ = x.val * (a i * e) := by rw [show e * x.val = x.val from x.property]
        _ = x.val * a i * e := (mul_assoc x.val (a i) e).symm
    · calc (x.val * a i * e) * e = x.val * a i * (e * e) := by rw [mul_assoc]
        _ = x.val * a i * e := by rw [he.eq]
  have step : ∀ i : Fin n, (x.val * a i * e) * (e * b i) = x.val * a i * e * b i := fun i => by
    calc (x.val * a i * e) * (e * b i) = (x.val * a i) * (e * (e * b i)) := by rw [mul_assoc]
      _ = (x.val * a i) * (e * e * b i) := by rw [← mul_assoc e e (b i)]
      _ = (x.val * a i) * (e * b i) := by rw [he.eq]
      _ = x.val * a i * e * b i := by rw [← mul_assoc]
  set c : Fin n → he.Corner := fun i => ⟨x.val * a i * e, hcmem i⟩ with hc
  have hrepr : x = ∑ i, c i • g i := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    have hterm : ∀ i : Fin n, ((c i • g i : ↥(sub e R)) : R) = x.val * a i * e * b i :=
      fun i => by rw [sub_smul_val, hc, hg]; exact step i
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    calc (x : R) = x.val * ∑ i, a i * e * b i := by rw [hsum, mul_one]
      _ = ∑ i, x.val * (a i * e * b i) := by rw [Finset.mul_sum]
      _ = ∑ i, x.val * a i * e * b i :=
          Finset.sum_congr rfl fun i _ => by noncomm_ring
  rw [hrepr]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_univ i)))

/-- **`sub e` preserves finite generation.**  Any `f.g.` `R`-module `M` surjects from a finite
free module `R^m`; `sub e` of that surjection is again surjective
    (`subMap_surjective_of_surjective`),
and `sub e (R^m) ≃ (eRe)^m`-worth of copies of `sub e R`, which is `f.g.` by `sub_self_finite`. -/
theorem sub_finite_of_finite {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite he.Corner ↥(sub e M) := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
  have hsurj := subMap_surjective_of_surjective he hfull f hf
  have : Module.Finite he.Corner ↥(sub e R) := sub_self_finite he hfull
  have : Module.Finite he.Corner (Fin m → ↥(sub e R)) := inferInstance
  have : Module.Finite he.Corner ↥(sub e (Fin m → R)) :=
    Module.Finite.equiv (subPiEquiv he m).symm
  exact Module.Finite.of_surjective (subMap he f) hsurj

/-- **`sub e R` is finitely presented.**  Finite generation is `sub_self_finite`; projectivity is
automatic (`R` is projective over itself, and equivalences preserve projective objects). -/
theorem sub_self_finitePresentation : Module.FinitePresentation he.Corner ↥(sub e R) := by
  have := functor_isEquivalence he hfull
  have : Module.Finite he.Corner ↥(sub e R) := sub_self_finite he hfull
  have : CategoryTheory.Projective (ModuleCat.of he.Corner ↥(sub e R)) :=
    (functor he).projective_obj_of_projective
      ((IsProjective.iff_projective (ModuleCat.of R R)).1 inferInstance)
  have : Module.Projective he.Corner ↥(sub e R) :=
    (IsProjective.iff_projective _).2 this
  exact Module.finitePresentation_of_projective _ _

/-- **`functor he` preserves finite presentation.**  Combines `sub_finite_of_finite` (for the
kernel of a chosen presentation), `sub_self_finitePresentation` and the finite-product instance
for `Module.FinitePresentation` (for the domain of that presentation), and
`subMap_surjective_of_surjective`/`subMapKerEquiv` to run
`Module.finitePresentation_of_surjective`. -/
theorem sub_finitePresentation_of_finitePresentation {M : Type u} [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] : Module.FinitePresentation he.Corner ↥(sub e M) := by
  obtain ⟨n, K, eM, hK⟩ := Module.FinitePresentation.exists_fin R M
  have hme : ↥(sub e M) ≃ₗ[he.Corner] ↥(sub e ((Fin n → R) ⧸ K)) := by
    have hiso : (functor he).obj (ModuleCat.of R M) ≅
        (functor he).obj (ModuleCat.of R ((Fin n → R) ⧸ K)) :=
      (functor he).mapIso eM.toModuleIso
    exact hiso.toLinearEquiv
  rw [hme.finitePresentation_iff]
  have hsurj := subMap_surjective_of_surjective he hfull (K.mkQ) K.mkQ_surjective
  have : Module.Finite he.Corner ↥(sub e R) := sub_self_finite he hfull
  have : Module.Finite R ↥K := Module.Finite.iff_fg.2 hK
  have : Module.Finite he.Corner ↥(sub e ↥(LinearMap.ker (K.mkQ))) := by
    rw [Submodule.ker_mkQ]
    exact sub_finite_of_finite he hfull
  have : Module.Finite he.Corner (LinearMap.ker (subMap he (K.mkQ))) :=
    Module.Finite.equiv (subMapKerEquiv he K.mkQ).symm
  have hkerfg : (LinearMap.ker (subMap he (K.mkQ))).FG := Module.Finite.iff_fg.1 this
  have : Module.FinitePresentation he.Corner ↥(sub e R) := sub_self_finitePresentation he hfull
  have : Module.FinitePresentation he.Corner (Fin n → ↥(sub e R)) := inferInstance
  have : Module.FinitePresentation he.Corner ↥(sub e (Fin n → R)) :=
    Module.FinitePresentation.of_equiv (subPiEquiv he n).symm
  exact Module.finitePresentation_of_surjective (subMap he (K.mkQ)) hsurj hkerfg

end PresentationTransfer

/-! ## The ideal correspondence `K ↦ R·K`, and transfer of module-theoretic properties -/

section Ideals

variable (he : IsIdempotentElem e)

/-- The left ideal `R·K` of `R` generated by a left ideal `K` of the corner ring `eRe`.  It is
arranged so that `e • (R·K) = K` (`spanIdealEquiv`). -/
def spanIdeal (K : Ideal he.Corner) : Ideal R :=
  Ideal.span ((fun q : he.Corner => q.val) '' (K : Set he.Corner))

variable (K : Ideal he.Corner)

theorem val_mem_spanIdeal {q : he.Corner} (hq : q ∈ K) : q.val ∈ spanIdeal he K :=
  Ideal.subset_span ⟨q, hq, rfl⟩

/-- Every element of `R·K` is already right-divisible by `e`. -/
theorem mul_e_of_mem_spanIdeal {r : R} (hr : r ∈ spanIdeal he K) : r * e = r := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨q, -, rfl⟩ := hx
      exact val_mul he q
  | zero => rw [zero_mul]
  | add x y _ _ hx hy => rw [add_mul, hx, hy]
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc, hx]

/-- The truncation `r ↦ e r e` maps `R·K` back into `K` — the "`eRe ∩ R·K = K`" computation. -/
theorem proj_mem_of_mem_spanIdeal {r : R} (hr : r ∈ spanIdeal he K) :
    ∀ t : R, proj he (t * r) ∈ K := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro t
      have key : proj he (t * q.val) = proj he t * q := by
        refine Subtype.ext ?_
        change e * (t * q.val) * e = e * t * e * q.val
        calc e * (t * q.val) * e = e * t * (q.val * e) := by simp only [mul_assoc]
          _ = e * t * q.val := by rw [val_mul he q]
          _ = e * t * (e * q.val) := by rw [mul_val he q]
          _ = e * t * e * q.val := by noncomm_ring
      rw [key]
      exact K.mul_mem_left _ hq
  | zero => intro t; rw [mul_zero, proj_zero]; exact K.zero_mem
  | add x y _ _ hx hy => intro t; rw [mul_add, proj_add]; exact K.add_mem (hx t) (hy t)
  | smul a x _ hx => intro t; rw [smul_eq_mul, ← mul_assoc]; exact hx (t * a)

theorem e_mul_of_mem_sub (x : ↥(sub e ↥(spanIdeal he K))) : e * x.val.val = x.val.val :=
  congrArg Subtype.val x.property

theorem mem_corner_of_mem_sub (x : ↥(sub e ↥(spanIdeal he K))) :
    x.val.val ∈ Subsemigroup.corner e :=
  (Subsemigroup.mem_corner_iff he).2
    ⟨e_mul_of_mem_sub he K x, mul_e_of_mem_spanIdeal he K x.val.property⟩

theorem mem_of_mem_sub (x : ↥(sub e ↥(spanIdeal he K))) :
    (⟨x.val.val, mem_corner_of_mem_sub he K x⟩ : he.Corner) ∈ K := by
  have h := proj_mem_of_mem_spanIdeal he K x.val.property 1
  have hp : proj he (1 * x.val.val) = ⟨x.val.val, mem_corner_of_mem_sub he K x⟩ := by
    refine Subtype.ext ?_
    rw [proj_val, one_mul, e_mul_of_mem_sub he K x, mul_e_of_mem_spanIdeal he K x.val.property]
  rwa [hp] at h

/-- **`e • (R·K) = K`.**  The `e`-part of the left ideal `R·K` of `R` is, as an `eRe`-module,
exactly `K` again.  This is the concrete form of "the equivalence `M ↦ e • M` matches up the
lattice of left ideals of `eRe` with a sublattice of that of `R`". -/
def spanIdealEquiv : ↥(sub e ↥(spanIdeal he K)) ≃ₗ[he.Corner] ↥K where
  toFun x := ⟨⟨x.val.val, mem_corner_of_mem_sub he K x⟩, mem_of_mem_sub he K x⟩
  invFun q := ⟨⟨q.val.val, val_mem_spanIdeal he K q.property⟩, Subtype.ext (mul_val he q.val)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spanIdeal_top : spanIdeal he (⊤ : Ideal he.Corner) = Ideal.span {e} := by
  refine le_antisymm (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨q, -, rfl⟩
    exact Ideal.mem_span_singleton'.2 ⟨q.val, val_mul he q⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact val_mem_spanIdeal he ⊤ (Submodule.mem_top (x := (1 : he.Corner)))

theorem spanIdeal_fg (hK : K.FG) : (spanIdeal he K).FG := by
  obtain ⟨s, hs⟩ := hK
  have heq : spanIdeal he K
      = Ideal.span ((fun q : he.Corner => q.val) '' (s : Set he.Corner)) := by
    refine le_antisymm ?_ ?_
    · rw [spanIdeal, Ideal.span_le]
      rintro _ ⟨q, hq, rfl⟩
      rw [← hs] at hq
      induction hq using Submodule.span_induction with
      | mem x hx => exact Ideal.subset_span ⟨x, hx, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx => exact Ideal.mul_mem_left _ _ hx
    · rw [Ideal.span_le]
      rintro _ ⟨q, hq, rfl⟩
      exact val_mem_spanIdeal he K (hs ▸ Ideal.subset_span hq)
  rw [heq]
  exact Submodule.fg_span (s.finite_toSet.image _)

end Ideals

section TwoSidedIdeals

variable (he : IsIdempotentElem e)

/-! ### The two-sided ideal correspondence across a corner

For **any** idempotent `e` the lattices of *two-sided* ideals of `R` and of `eRe` are linked by an
adjoint pair; the pair becomes an order isomorphism once `e` is **full**. This is the two-sided
companion of `spanIdeal`/`cornerIdeal` above, which does the same job for *left* ideals, and it is
what any `MP7`/`MP8` argument phrased with two-sided ideals needs — primes, minimal primes,
semiprimeness, and so on.

```
cornerOf I = I ∩ eRe                       (any idempotent),
push J     = {x | ∀ r s, e r x s e ∈ J}    (the largest ideal whose Peirce truncations lie in J).
```

`cornerOf ∘ push = id` needs nothing (`cornerOf_push`, take `r = s = 1`); `push ∘ cornerOf = id`
is where fullness enters (`push_cornerOf`: insert `1 = ∑ aᵢ e bᵢ` on *both* sides of `x`). `push`
is used rather than the naive `J ↦ R J R` precisely because `cornerOf ∘ push = id` is then a
one-liner. `mem_push_of_corner_mul`/`mem_of_val_mem_push` package the common "semiprime-style"
sandwich argument (`a (eRe) b ⊆ J ⟹ a R b ⊆ push J`, and membership downstairs is membership
upstairs) used by e.g. `MP7_P16`/`MP7_P17`. -/

/-- The two-sided ideal of `R` attached to a two-sided ideal `J` of the corner `eRe`: the largest
one all of whose Peirce truncations lie in `J`. -/
def push (J : TwoSidedIdeal he.Corner) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | ∀ r s : R, proj he (r * x * s) ∈ J}
    (by intro r s; simp)
    (fun {x y} hx hy r s => by
      have hrw : r * (x + y) * s = r * x * s + r * y * s := by noncomm_ring
      rw [hrw, proj_add]
      exact J.add_mem (hx r s) (hy r s))
    (fun {x} hx r s => by
      have hrw : r * (-x) * s = (-r) * x * s := by noncomm_ring
      rw [hrw]; exact hx (-r) s)
    (fun {x y} hy r s => by
      have hrw : r * (x * y) * s = (r * x) * y * s := by noncomm_ring
      rw [hrw]; exact hy _ _)
    (fun {x y} hx r s => by
      have hrw : r * (x * y) * s = r * x * (y * s) := by noncomm_ring
      rw [hrw]; exact hx _ _)

@[simp] theorem mem_push {J : TwoSidedIdeal he.Corner} {x : R} :
    x ∈ push he J ↔ ∀ r s : R, proj he (r * x * s) ∈ J :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- The two-sided ideal of the corner `eRe` cut out by a two-sided ideal `I` of `R`. -/
def cornerOf (I : TwoSidedIdeal R) : TwoSidedIdeal he.Corner :=
  TwoSidedIdeal.mk' {q : he.Corner | q.val ∈ I}
    I.zero_mem
    (fun {_ _} hx hy => I.add_mem hx hy)
    (fun {_} hx => I.neg_mem hx)
    (fun {x y} hy => I.mul_mem_left x.val y.val hy)
    (fun {x y} hx => I.mul_mem_right x.val y.val hx)

@[simp] theorem mem_cornerOf {I : TwoSidedIdeal R} {q : he.Corner} :
    q ∈ cornerOf he I ↔ q.val ∈ I :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem push_mono {J J' : TwoSidedIdeal he.Corner} (h : J ≤ J') : push he J ≤ push he J' :=
  fun _ hx => (mem_push he).2 fun r s => h ((mem_push he).1 hx r s)

theorem cornerOf_mono {I I' : TwoSidedIdeal R} (h : I ≤ I') : cornerOf he I ≤ cornerOf he I' :=
  fun _ hq => (mem_cornerOf he).2 (h ((mem_cornerOf he).1 hq))

/-- The truncation of `r q s` is `(proj r) q (proj s)`, for `q` in the corner. -/
theorem proj_mul_val_mul (q : he.Corner) (r s : R) :
    proj he (r * q.val * s) = proj he r * q * proj he s := by
  refine Subtype.ext ?_
  change e * (r * q.val * s) * e = e * r * e * q.val * (e * s * e)
  have h1 : e * q.val = q.val := mul_val he q
  have h2 : q.val * e = q.val := val_mul he q
  refine Eq.symm ?_
  calc e * r * e * q.val * (e * s * e)
      = e * r * (e * q.val) * (e * s * e) := by simp only [mul_assoc]
    _ = e * r * q.val * (e * s * e) := by rw [h1]
    _ = e * r * (q.val * e) * s * e := by simp only [mul_assoc]
    _ = e * r * q.val * s * e := by rw [h2]
    _ = e * (r * q.val * s) * e := by simp only [mul_assoc]

/-- **`push J ∩ eRe = J`** — the easy half; no fullness. -/
theorem cornerOf_push (J : TwoSidedIdeal he.Corner) : cornerOf he (push he J) = J := by
  ext q
  rw [mem_cornerOf, mem_push]
  constructor
  · intro h
    have hq := h 1 1
    rwa [one_mul, mul_one, proj_apply_val] at hq
  · intro hq r s
    rw [proj_mul_val_mul he q r s]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hq)

/-- **`(I ∩ eRe)`'s pushforward is `I` again** — this is where fullness is used: insert
`1 = ∑ aᵢ e bᵢ` on *both* sides of `x`. -/
theorem push_cornerOf (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) (I : TwoSidedIdeal R) :
    push he (cornerOf he I) = I := by
  ext x
  rw [mem_push]
  constructor
  · intro hx
    have hx' : ∀ r s : R, e * (r * x * s) * e ∈ I := fun r s => (mem_cornerOf he).1 (hx r s)
    obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
    have hxeq : x = ∑ i, ∑ j, a i * (e * (b i * x * a j) * e) * b j := by
      calc x = ((∑ i, a i * e * b i) * x) * (∑ j, a j * e * b j) := by
            rw [hsum, one_mul, mul_one]
        _ = ∑ i, ∑ j, a i * (e * (b i * x * a j) * e) * b j := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
    rw [hxeq]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (hx' (b i) (a j)))
  · intro hx r s
    refine (mem_cornerOf he).2 ?_
    change e * (r * x * s) * e ∈ I
    have h1 : r * x ∈ I := I.mul_mem_left r x hx
    have h2 : r * x * s ∈ I := I.mul_mem_right _ s h1
    have h3 : e * (r * x * s) ∈ I := I.mul_mem_left e _ h2
    exact I.mul_mem_right _ e h3

/-- The lattice isomorphism `TwoSidedIdeal (eRe) ≃o TwoSidedIdeal R` for a full idempotent. -/
def twoSidedOrderIso (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) :
    TwoSidedIdeal he.Corner ≃o TwoSidedIdeal R where
  toFun := push he
  invFun := cornerOf he
  left_inv := cornerOf_push he
  right_inv := push_cornerOf he hfull
  map_rel_iff' {J J'} := by
    change push he J ≤ push he J' ↔ J ≤ J'
    refine ⟨fun h => ?_, push_mono he⟩
    have hc := cornerOf_mono he h
    rwa [cornerOf_push, cornerOf_push] at hc

@[simp] theorem twoSidedOrderIso_apply (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
    (J : TwoSidedIdeal he.Corner) : twoSidedOrderIso he hfull J = push he J := rfl

theorem push_ne_top {J : TwoSidedIdeal he.Corner} (hJ : J ≠ ⊤) : push he J ≠ ⊤ := by
  intro hc
  refine hJ (TwoSidedIdeal.eq_top J ?_)
  have h1 : (1 : R) ∈ push he J := hc ▸ TwoSidedIdeal.mem_top _
  rw [mem_push] at h1
  have h2 := h1 1 1
  rwa [show proj he (1 * 1 * 1) = 1 from
    Subtype.ext (by change e * (1 * 1 * 1) * e = e; simpa using he.eq)] at h2

theorem ne_top_of_push_ne_top {J : TwoSidedIdeal he.Corner} (h : push he J ≠ ⊤) : J ≠ ⊤ := by
  intro hc
  refine h (TwoSidedIdeal.eq_top _ ?_)
  rw [mem_push]
  intro r s
  rw [hc]
  exact TwoSidedIdeal.mem_top _

/-- **`a (eRe) b ⊆ J` implies `a R b ⊆ push J`** — the sandwich argument behind
`isPrimeIdeal_push_iff` and the `MP7` semiprime-family arguments (`P16`, `P17`). -/
theorem mem_push_of_corner_mul {J : TwoSidedIdeal he.Corner} {a b : he.Corner}
    (hab : ∀ q : he.Corner, a * q * b ∈ J) (r : R) :
    a.val * r * b.val ∈ push he J := by
  have hc : (a * proj he r * b).val = a.val * r * b.val := by
    change a.val * (e * r * e) * b.val = a.val * r * b.val
    rw [show a.val * (e * r * e) * b.val = (a.val * e) * r * (e * b.val) by noncomm_ring,
      val_mul he a, mul_val he b]
  rw [mem_push]
  intro s t
  rw [← hc, proj_mul_val_mul]
  exact J.mul_mem_right _ _ (J.mul_mem_left _ _ (hab (proj he r)))

/-- Membership downstairs is membership upstairs: `q ∈ J ↔ q.1 ∈ push J`. -/
theorem val_mem_push_iff {J : TwoSidedIdeal he.Corner} {q : he.Corner} :
    q.val ∈ push he J ↔ q ∈ J := by
  rw [← mem_cornerOf he, cornerOf_push]

/-- An element of the corner lying in `push J` already lies in `J` (special case of
`val_mem_push_iff`, stated for the `a.1 ∈ push J → a ∈ J` direction used by `MP7`-style proofs). -/
theorem mem_of_val_mem_push {J : TwoSidedIdeal he.Corner} {a : he.Corner}
    (ha : a.val ∈ push he J) : a ∈ J :=
  (val_mem_push_iff he).mp ha

end TwoSidedIdeals

section IdempotentDecomposition

/-- **Coordinate idempotents of an internal decomposition of `R` into left ideals.**

If `f : ι → Ideal R` is an independent family of left ideals with `⨆ i, f i = ⊤`, then for each
`i` there is an `e : R` such that right multiplication by `e` is the projection of `R` onto
`f i` along `⨆ j ≠ i, f j`: it is the identity on `f i` and kills every `f j` with `j ≠ i`.

The proof is elementary and avoids `DirectSum`: writing `1 = ∑ l ∈ s, c l` with `c l ∈ f l`
(possible since `⨆ i, f i = ⊤`), one takes `e := c i`. Independence forces `y * c k = 0` whenever
`y ∈ f j` and `k ≠ j`, because `y * c k = y - ∑ l ≠ k, y * c l` lies in both `f k` and
`⨆ l ≠ k, f l`. Both conclusions follow. (Taking `a := e` in the first conclusion shows `e` is
idempotent, and the two conclusions together show the `e i` are orthogonal — hence the name —
though neither fact is needed downstream.) -/
theorem exists_idempotent_of_iSupIndep {R : Type*} [Ring R] {ι : Type*} (f : ι → Ideal R)
    (hindep : iSupIndep f) (hsup : ⨆ i, f i = ⊤) (i : ι) :
    ∃ e : R, (∀ a ∈ f i, a * e = a) ∧ (∀ b ∈ (⨆ j, ⨆ (_ : j ≠ i), f j), b * e = 0) ∧ e ∈ f i := by
  classical
  have h1 : (1 : R) ∈ ⨆ j, f j := by rw [hsup]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' f (1 : R)).mp h1
  rw [DFinsupp.sum] at hc
  have hzero : ∀ k, k ∉ c.support → (c k : R) = 0 := fun k hk => by
    rw [DFinsupp.notMem_support_iff.mp hk, ZeroMemClass.coe_zero]
  -- Every `y : R` expands along the decomposition of `1`.
  have hexp : ∀ y : R, ∑ l ∈ c.support, y * (c l : R) = y := fun y => by
    rw [← Finset.mul_sum, hc, mul_one]
  -- The key consequence of independence: `f j` is killed by right multiplication by `c k`, `k ≠ j`.
  have hA : ∀ j : ι, ∀ y ∈ f j, ∀ k, k ≠ j → y * (c k : R) = 0 := by
    intro j y hy k hkj
    have hmemk : y * (c k : R) ∈ f k := (f k).smul_mem' y (c k).property
    have hmemh : y * (c k : R) ∈ (⨆ l, ⨆ (_ : l ≠ k), f l) := by
      by_cases hk : k ∈ c.support
      · have hsplit := Finset.add_sum_erase c.support (fun l => y * (c l : R)) hk
        rw [hexp y] at hsplit
        rw [eq_sub_of_add_eq hsplit]
        refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ ?_)
        · exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hkj.symm hy)
        · intro l hl
          exact Submodule.mem_iSup_of_mem l
            (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hl) ((f l).smul_mem' y (c
              l).property))
      · rw [hzero k hk, mul_zero]
        exact Submodule.zero_mem _
    exact (Submodule.disjoint_def.mp (hindep k)) _ hmemk hmemh
  refine ⟨(c i : R), fun a ha => ?_, fun b hb => ?_, (c i).property⟩
  · conv_rhs => rw [← hexp a]
    rw [Finset.sum_eq_single i (fun l _ hli => hA i a ha l hli)
      (fun hi => by rw [hzero i hi, mul_zero])]
  · -- `{b | b * c i = 0}` is a left ideal containing every `f j` with `j ≠ i`, hence their sup.
    exact (iSup_le fun j => iSup_le fun hj => fun y hy => hA j y hy i (Ne.symm hj) :
      (⨆ j, ⨆ (_ : j ≠ i), f j) ≤
      ({ carrier := {b : R | b * (c i : R) = 0},
          add_mem' := by
            intro x y hx hy
            change _ * _ = 0
            rw [add_mul, hx, hy, add_zero],
          zero_mem' := by change (0 : R) * _ = 0; rw [zero_mul],
          smul_mem' := by
            intro r x hx
            change _ * _ = 0
            rw [smul_eq_mul, mul_assoc, hx, mul_zero] } : Ideal R)) hb

end IdempotentDecomposition

section UniserialCorner

/-! ### A cyclic uniserial summand has a **local** corner ring

*A cyclic uniserial module has a local endomorphism ring* (Anderson–Fuller, *Rings and Categories
of Modules*, GTM **13**, §17; Facchini, *Module Theory*, Progress in Math. **167**, Lemma 2.1 for
the general uniserial case, where `End` has up to two maximal ideals — projectivity is what cuts
that down to one), stated here `Module.End`-free: for a summand `f i = R e` of a decomposition
into left ideals, the endomorphism ring of `R e` is `(e R e)ᵒᵖ`, so the statement becomes
`IsLocalRing he.Corner` directly. Reusable for any "cyclic uniserial ⟹ local"
semiperfect/serial/Nakayama argument. -/

variable {R : Type*} [Ring R] {e : R}

/-- Membership in the principal **left** ideal `R y`. -/
theorem mem_span_singleton_iff' {x y : R} : x ∈ Ideal.span ({y} : Set R) ↔ ∃ a : R, a * y = x :=
  Submodule.mem_span_singleton

theorem coe_mem_span_singleton_e (he : IsIdempotentElem e) (q : he.Corner) :
    q.val ∈ Ideal.span ({e} : Set R) :=
  mem_span_singleton_iff'.mpr ⟨q.val, Corner.coe_mul_e he q⟩

theorem span_singleton_coe_le (he : IsIdempotentElem e) (q : he.Corner) :
    Ideal.span ({q.val} : Set R) ≤ Ideal.span ({e} : Set R) :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (coe_mem_span_singleton_e he q)

/-- Two comparable, independent principal left ideals: the smaller one is `⊥`. -/
private theorem eq_zero_of_le_of_inf {x y : R} (hxy : Ideal.span ({x} : Set R) ≤
    Ideal.span ({y} : Set R)) (hind : ∀ z : R, z ∈ Ideal.span ({x} : Set R) →
      z ∈ Ideal.span ({y} : Set R) → z = 0) : x = 0 :=
  hind x (Submodule.mem_span_singleton_self x) (hxy (Submodule.mem_span_singleton_self x))

/-- **`R q = R e` makes `q` a unit of the corner**, when `R e` is uniserial.

This is the projective half of "a cyclic uniserial module has a local endomorphism ring": a
left-invertible element of `e R e` is invertible, because the idempotent `q b` splits off a direct
summand of `R e`, and a chain has no nontrivial direct-sum decomposition. -/
theorem isUnit_of_mem_span_singleton (he : IsIdempotentElem e) (hne : e ≠ 0)
    (hchain : ∀ J K : Ideal R, J ≤ Ideal.span ({e} : Set R) → K ≤ Ideal.span ({e} : Set R) →
      J ≤ K ∨ K ≤ J)
    {q : he.Corner} (hq : e ∈ Ideal.span ({q.val} : Set R)) : IsUnit q := by
  obtain ⟨r, hr⟩ := mem_span_singleton_iff'.mp hq
  -- `b := e r e` is a left inverse of `q` in `eRe`.
  set b : he.Corner := Corner.embed he r with hb
  have hbq : b * q = 1 := Corner.val_inj he <| by
    change e * r * e * q.val = e
    rw [mul_assoc (e * r) e q.val, Corner.e_mul_coe he q, mul_assoc, hr, he.eq]
  -- `f := q * b` is an idempotent of `eRe`, and `R e = R f ⊕ R (e - f)`.
  set f : he.Corner := q * b with hf
  have hff : f * f = f := by
    rw [hf, mul_assoc, ← mul_assoc b q b, hbq, one_mul]
  have hfval : f.val * f.val = f.val := congrArg Subtype.val hff
  have hsub : (1 - f : he.Corner).val = e - f.val := rfl
  -- Independence of the two principal ideals.
  have hind : ∀ z : R, z ∈ Ideal.span ({f.val} : Set R) →
      z ∈ Ideal.span ({(1 - f : he.Corner).val} : Set R) → z = 0 := by
    intro z hz hz'
    obtain ⟨a, rfl⟩ := mem_span_singleton_iff'.mp hz
    obtain ⟨c, hc⟩ := mem_span_singleton_iff'.mp hz'
    calc a * f.val = a * f.val * f.val := by rw [mul_assoc, hfval]
      _ = c * (1 - f : he.Corner).val * f.val := by rw [hc]
      _ = 0 := by
          rw [mul_assoc, hsub, sub_mul, Corner.e_mul_coe he f, hfval, sub_self, mul_zero]
  have hindsymm : ∀ z : R, z ∈ Ideal.span ({(1 - f : he.Corner).val} : Set R) →
      z ∈ Ideal.span ({f.val} : Set R) → z = 0 := fun z h1 h2 => hind z h2 h1
  -- Comparability forces one of the two summands to vanish.
  rcases hchain _ _ (span_singleton_coe_le he f) (span_singleton_coe_le he (1 - f)) with h | h
  · -- `f = 0` collapses the corner: `b = 1 * b = b * q * b = b * f = 0`, so `1 = b * q = 0`.
    exfalso
    have hf0 : f = 0 := Corner.val_inj he (by simpa using eq_zero_of_le_of_inf h hind)
    have : b = 0 := by
      calc b = b * q * b := by rw [hbq, one_mul]
        _ = b * f := by rw [hf, mul_assoc]
        _ = 0 := by rw [hf0, mul_zero]
    exact hne (congrArg Subtype.val (by rw [← hbq, this, zero_mul] : (1 : he.Corner) = 0))
  · have h1f : (1 - f : he.Corner) = 0 :=
      Corner.val_inj he (by simpa using eq_zero_of_le_of_inf h hindsymm)
    have hqb : q * b = 1 := by rw [← hf]; exact (sub_eq_zero.mp h1f).symm
    exact ⟨⟨q, b, hqb, hbq⟩, rfl⟩

/-- **A cyclic uniserial projective has a local endomorphism ring**, in idempotent form: if the
left ideals of `R` contained in `R e` are linearly ordered and `e ≠ 0`, then the corner ring
`e R e` is local. -/
theorem isLocalRing_corner_of_chain (he : IsIdempotentElem e) (hne : e ≠ 0)
    (hchain : ∀ J K : Ideal R, J ≤ Ideal.span ({e} : Set R) → K ≤ Ideal.span ({e} : Set R) →
      J ≤ K ∨ K ≤ J) :
    IsLocalRing he.Corner := by
  have : Nontrivial he.Corner :=
    ⟨⟨1, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q => ?_
  have hsub : (1 - q : he.Corner).val = e - q.val := rfl
  have hsum : q.val + (1 - q : he.Corner).val = e := by rw [hsub]; abel
  rcases hchain _ _ (span_singleton_coe_le he q) (span_singleton_coe_le he (1 - q)) with h | h
  · refine Or.inr (isUnit_of_mem_span_singleton he hne hchain ?_)
    have hmem : q.val + (1 - q : he.Corner).val ∈ Ideal.span ({(1 - q : he.Corner).val} : Set R) :=
      Submodule.add_mem _ (h (Submodule.mem_span_singleton_self _))
        (Submodule.mem_span_singleton_self _)
    rwa [hsum] at hmem
  · refine Or.inl (isUnit_of_mem_span_singleton he hne hchain ?_)
    have hmem : q.val + (1 - q : he.Corner).val ∈ Ideal.span ({q.val} : Set R) :=
      Submodule.add_mem _ (Submodule.mem_span_singleton_self _)
        (h (Submodule.mem_span_singleton_self _))
    rwa [hsum] at hmem

/-- **A serial ring is semiperfect.**  Every nonzero summand of a decomposition of `_R R` into
uniserial left ideals is generated by an idempotent whose corner ring is local. -/
theorem exists_isIdempotentElem_isLocalRing {ι : Type*} (f : ι → Ideal R)
    (hindep : iSupIndep f) (hsup : ⨆ i, f i = ⊤)
    (hchain : ∀ i, ∀ J K : Ideal R, J ≤ f i → K ≤ f i → J ≤ K ∨ K ≤ J)
    (i : ι) (hne : f i ≠ ⊥) :
    ∃ (g : R) (hg : IsIdempotentElem g), Ideal.span ({g} : Set R) = f i ∧
      IsLocalRing hg.Corner := by
  obtain ⟨g, hgi, -, hgmem⟩ := exists_idempotent_of_iSupIndep f hindep hsup i
  have hg : IsIdempotentElem g := hgi g hgmem
  have hspan : Ideal.span ({g} : Set R) = f i := by
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr hgmem) fun a ha => ?_
    exact mem_span_singleton_iff'.mpr ⟨a, hgi a ha⟩
  refine ⟨g, hg, hspan, isLocalRing_corner_of_chain hg (fun h0 => hne ?_) ?_⟩
  · rw [← hspan, h0, Ideal.span_singleton_eq_bot.mpr rfl]
  · rw [hspan]; exact hchain i

end UniserialCorner

/-! ## `Re` is a direct summand, and essential ideals transfer along `spanIdeal` -/

section EssentialTransfer

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)

omit hfull in
/-- `spanIdeal he K` is always a sub-ideal of `Re = Ideal.span {e}` (no fullness needed): every
generator `q.1` (`q ∈ K ≤ eRe`) already satisfies `q.1 * e = q.1` (`val_mul`). -/
theorem spanIdeal_le_span_self (K : Ideal he.Corner) :
    spanIdeal he K ≤ Ideal.span ({e} : Set R) := by
  rw [spanIdeal, Ideal.span_le]
  rintro _ ⟨q, -, rfl⟩
  exact Ideal.mem_span_singleton'.2 ⟨q.val, val_mul he q⟩

omit hfull in
/-- `spanIdeal he` is monotone (immediate from `Ideal.span`/`Set.image` monotonicity). -/
theorem spanIdeal_mono {K K' : Ideal he.Corner} (h : K ≤ K') :
    spanIdeal he K ≤ spanIdeal he K' :=
  Ideal.span_mono (Set.image_mono h)

include hfull in
/-- **A full idempotent's `spanIdeal` sends essential ideals of `eRe` to ideals essential
in `Re = Ideal.span {e}`.**  Given `K` essential and a nonzero `L ≤ Re`, pick a nonzero
`x ∈ L ≤ Re` (so `x = x * e`); fullness (`eq_of_smul_eq`) supplies `t` with
`z := (e * t) * x ≠ 0`, which lies in `eRe` (both `e * z = z` — from the `e * t` factor — and
`z * e = z` — from `x = x * e`). Essentiality of `K` applied to the nonzero ideal `⟨eRe-span of the
corner element `q := z⟩` produces `q' = c • q ∈ K` with `q'.1 = (c.1 * e * t) * x ∈ L` (`L` a left
ideal) and `q'.1 ∈ spanIdeal he K` (`val_mem_spanIdeal`). -/
theorem essentialIn_spanIdeal_of_essential (K : Ideal he.Corner) (hK : IsEssential K) :
    IsEssentialIn (spanIdeal he K) (Ideal.span ({e} : Set R)) := by
  refine ⟨spanIdeal_le_span_self he K, ?_⟩
  intro L hLspan hL0
  obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hL0
  have hxe : x * e = x := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hLspan hxL)
    rw [← hr, mul_assoc, he.eq]
  obtain ⟨t, ht⟩ : ∃ t : R, (e * t) * x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (eq_of_smul_eq hfull
      (fun t => by rw [smul_eq_mul, smul_eq_mul, hcon t, mul_zero]))
  set z : R := (e * t) * x with hz
  have hez : e * z = z := by
    rw [hz]; calc e * (e * t * x) = e * e * t * x := by simp only [mul_assoc]
      _ = e * t * x := by rw [he.eq]
  have hze : z * e = z := by rw [hz, mul_assoc, hxe]
  set q : he.Corner := ⟨z, (Subsemigroup.mem_corner_iff he).2 ⟨hez, hze⟩⟩ with hq
  have hq0 : q ≠ 0 := fun h => ht (by
    have h' := congrArg Subtype.val h
    have h0 : (0 : he.Corner).val = 0 := rfl
    rwa [hq, h0] at h')
  obtain ⟨q', hq'mem, hq'0⟩ := (Submodule.ne_bot_iff _).mp
    (hK (Ideal.span ({q} : Set he.Corner))
      (by simpa [Submodule.span_singleton_eq_bot] using hq0))
  rw [Submodule.mem_inf] at hq'mem
  obtain ⟨hq'K, hq'span⟩ := hq'mem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hq'span
  refine (Submodule.ne_bot_iff _).mpr ⟨q'.val, ?_, fun h => hq'0 (Subtype.ext h)⟩
  rw [Submodule.mem_inf]
  refine ⟨val_mem_spanIdeal he K hq'K, ?_⟩
  have hcval : (c * q : he.Corner).val = c.val * z := rfl
  rw [← hc, hcval, hz]
  have : c.val * (e * t * x) = c.val * e * t * x := by simp only [mul_assoc]
  rw [this]
  exact Ideal.mul_mem_left L _ hxL

/-- **Disjointness transfers along `spanIdeal` for a full idempotent.**  If `K₁ ⊓ K₂ = ⊥` in
`eRe` then `spanIdeal he K₁ ⊓ spanIdeal he K₂ = ⊥` in `R`: a nonzero `w` in both spans lies in
`Re` (`spanIdeal_le_span_self`), so `w = w * e`; fullness supplies `t` with `(e * t) * w ≠ 0`, and
`proj he (t * w) = (e * t) * w` (using `w = w * e`) lies in *both* `K₁` and `K₂`
(`proj_mem_of_mem_spanIdeal`), witnessing `K₁ ⊓ K₂ ≠ ⊥`. -/
theorem disjoint_spanIdeal_of_disjoint (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
    (K₁ K₂ : Ideal he.Corner) (hK : Disjoint K₁ K₂) :
    Disjoint (spanIdeal he K₁) (spanIdeal he K₂) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro w hw
  rw [Submodule.mem_inf] at hw
  obtain ⟨hw1, hw2⟩ := hw
  rw [Submodule.mem_bot]
  by_contra hw0
  have hwe : w * e = w := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (spanIdeal_le_span_self he K₁ hw1)
    rw [← hr, mul_assoc, he.eq]
  obtain ⟨t, ht⟩ : ∃ t : R, (e * t) * w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 (eq_of_smul_eq hfull
      (fun t => by rw [smul_eq_mul, smul_eq_mul, hcon t, mul_zero]))
  have hprojval : (proj he (t * w)).val = (e * t) * w := by
    rw [proj_val, ← mul_assoc, mul_assoc (e * t) w e, hwe]
  have hmem1 : proj he (t * w) ∈ K₁ := proj_mem_of_mem_spanIdeal he K₁ hw1 t
  have hmem2 : proj he (t * w) ∈ K₂ := proj_mem_of_mem_spanIdeal he K₂ hw2 t
  have hzero : proj he (t * w) = 0 := hK.le_bot ⟨hmem1, hmem2⟩
  exact ht (by rw [← hprojval, hzero]; rfl)

end EssentialTransfer

/-! ## Transfer of injectivity and projectivity to the corner ring -/

section Transfer

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)

include hfull

/-- **Projectivity transfers along the equivalence.**  If the left ideal `R·K` of `R` is a
projective `R`-module then `K` is a projective `eRe`-module. -/
theorem projective_of_projective_spanIdeal (K : Ideal he.Corner)
    (h : Module.Projective R ↥(spanIdeal he K)) : Module.Projective he.Corner ↥K := by
  have := functor_isEquivalence he hfull
  have hP : CategoryTheory.Projective (ModuleCat.of R ↥(spanIdeal he K)) :=
    (IsProjective.iff_projective _).1 h
  have h2 : CategoryTheory.Projective ((functor he).obj (ModuleCat.of R ↥(spanIdeal he K))) :=
    (functor he).projective_obj_of_projective hP
  have h3 : CategoryTheory.Projective (ModuleCat.of he.Corner ↥K) :=
    CategoryTheory.Projective.of_iso (spanIdealEquiv he K).toModuleIso h2
  exact (IsProjective.iff_projective _).2 h3

/-- **Injectivity transfers along the equivalence.**  If the left ideal `R·K` of `R` is an
injective `R`-module then `K` is an injective `eRe`-module. -/
theorem injective_of_injective_spanIdeal (K : Ideal he.Corner)
    (h : Module.Injective R ↥(spanIdeal he K)) : Module.Injective he.Corner ↥K := by
  have := functor_isEquivalence he hfull
  have hI : CategoryTheory.Injective (ModuleCat.of R ↥(spanIdeal he K)) :=
    Module.injective_object_of_injective_module R _ (inj := h)
  have h2 : CategoryTheory.Injective ((functor he).obj (ModuleCat.of R ↥(spanIdeal he K))) :=
    (functor he).injective_obj_of_injective hI
  have h3 : CategoryTheory.Injective (ModuleCat.of he.Corner ↥K) :=
    CategoryTheory.Injective.of_iso (spanIdealEquiv he K).toModuleIso h2
  exact Module.injective_module_of_injective_object he.Corner _ (inj := h3)

end Transfer

/-! ## Projectivity of corner ideals with **no fullness hypothesis** (`MP7` for `P70`/`P71`)

`projective_of_projective_spanIdeal` above runs through `Corner.equivalence` and therefore needs
`e` to be full.  The variant in this section needs no fullness at all.

The point is that the fullness-free reduction — "`K` is a direct summand
of `(eR)^{(Λ)}`, so `MP7 P70` needs `eR` to be a projective left `eRe`-module" — is only a
*sufficient* condition, and a strictly weaker dual-basis argument closes the goal outright.  Write
`S := eRe` and `L := R·K = spanIdeal he K`.  The free `R`-module on the *set* `K` surjects onto `L`
(`range_linearCombination_toSpanIdeal`; `L` is by construction the `R`-span of `K`), and
projectivity of `L` splits that surjection by some `j : L →ₗ[R] (K →₀ R)`.  Truncating the
coefficients, `x ↦ (e · j(x)ₖ · e)ₖ`, is an `S`-linear map `K → (K →₀ S)` splitting the canonical
`(K →₀ S) ↠ K`: for `x ∈ K`,

`∑ₖ (e · j(x)ₖ · e) · k = ∑ₖ e · j(x)ₖ · k = e · (∑ₖ j(x)ₖ · k) = e · x = x`,

where the first step is `e · k = k` for `k ∈ K ⊆ eRe` and the last is `x ∈ eRe`.  So `K` is a
retract of a *free* `S`-module — the free module got replaced by one indexed by `K` itself, which
is what removes the need for `eR` to be projective.

`S`-linearity of the truncation is `proj (a · r) = a · proj r` for `a ∈ eRe` (`proj_val_mul`), and
it is exactly here that `K ⊆ eRe` (rather than an arbitrary left ideal of `R`) is used. -/

section ProjectiveNoFullness

variable (he : IsIdempotentElem e) (K : Ideal he.Corner)

/-- The inclusion `K ↪ R·K` of a left ideal of `eRe` into the left ideal of `R` it generates. -/
def toSpanIdeal (q : ↥K) : ↥(spanIdeal he K) := ⟨q.val.val, val_mem_spanIdeal he K q.property⟩

@[simp] theorem toSpanIdeal_val (q : ↥K) :
    ((toSpanIdeal he K q : ↥(spanIdeal he K)) : R) = (q : he.Corner).val := rfl

/-- **`R·K` is generated, as an `R`-module, by `K` itself.**  Phrased as surjectivity of the
canonical map out of the free `R`-module on the set `K`. -/
theorem range_linearCombination_toSpanIdeal :
    LinearMap.range (Finsupp.linearCombination R (toSpanIdeal he K)) = ⊤ := by
  rw [Finsupp.range_linearCombination]
  refine Submodule.map_injective_of_injective (Submodule.injective_subtype _) ?_
  rw [Submodule.map_span, Submodule.map_subtype_top]
  refine congrArg (Submodule.span R) ?_
  ext y
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q.val, q.property, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨toSpanIdeal he K ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, rfl⟩

/-- The truncation `r ↦ e * r * e` packaged as an additive homomorphism `R →+ eRe`. -/
def projAddHom : R →+ he.Corner where
  toFun := proj he
  map_zero' := proj_zero he
  map_add' := proj_add he

/-- The value map `K →+ R` of a left ideal `K` of `eRe`. -/
def idealValAddHom : ↥K →+ R where
  toFun q := q.val.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Projectivity transfers from `R·K` to `K` with no fullness hypothesis.**  Compare
`projective_of_projective_spanIdeal`, which gets the same conclusion for *any* module-categorical
property but only for a full idempotent. -/
theorem projective_of_projective_spanIdeal' (h : Module.Projective R ↥(spanIdeal he K)) :
    Module.Projective he.Corner ↥K := by
  classical
  obtain ⟨j, hj⟩ := LinearMap.exists_rightInverse_of_surjective
    (Finsupp.linearCombination R (toSpanIdeal he K)) (range_linearCombination_toSpanIdeal he K)
  refine Module.projective_def.2
    ⟨{ toFun := fun x => Finsupp.mapRange.addMonoidHom (projAddHom he) (j (toSpanIdeal he K x))
       map_add' := by
         intro x y
         change Finsupp.mapRange.addMonoidHom (projAddHom he)
             (j (toSpanIdeal he K x + toSpanIdeal he K y)) = _
         rw [map_add, map_add]
       map_smul' := by
         intro a x
         change Finsupp.mapRange.addMonoidHom (projAddHom he) (j (a.val • toSpanIdeal he K x)) = _
         rw [map_smul]
         ext k
         exact proj_val_mul he a _ }, ?_⟩
  intro x
  set w : ↥K →₀ R := j (toSpanIdeal he K x) with hw
  have hjx : Finsupp.linearCombination R (toSpanIdeal he K) w = toSpanIdeal he K x :=
    LinearMap.congr_fun hj (toSpanIdeal he K x)
  -- the identity `∑ₖ wₖ · k = x` in `R`
  have hsum : ∑ k ∈ w.support, w k * (k : he.Corner).val = (x : he.Corner).val := by
    have h1 := congrArg (fun z : ↥(spanIdeal he K) => (z : R)) hjx
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
    simpa using h1
  have hmr : (Finsupp.mapRange (proj he) (proj_zero he) w).sum (fun i a => a • id i)
      = w.sum fun i a => (proj he a) • id i :=
    Finsupp.sum_mapRange_index (fun _ => Subtype.ext (by simp))
  change Finsupp.linearCombination he.Corner id
      (Finsupp.mapRange (proj he) (proj_zero he) w) = x
  rw [Finsupp.linearCombination_apply, hmr]
  refine Subtype.ext (Subtype.ext ?_)
  have hL : ((w.sum fun k a => (proj he a) • id k : ↥K) : he.Corner).val
      = ∑ k ∈ w.support, e * w k * e * (k : he.Corner).val := by
    rw [Finsupp.sum]
    exact map_sum (idealValAddHom he K) _ _
  have hterm : ∀ k ∈ w.support,
      e * w k * e * (k : he.Corner).val = e * (w k * (k : he.Corner).val) := by
    intro k _
    rw [mul_assoc (e * w k) e, mul_val he (k : he.Corner), mul_assoc]
  rw [hL, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum]
  exact mul_val he (x : he.Corner)

/-- **`MP7` for hereditary-ness (`P70`)**: *every* corner `eRe` of a left hereditary ring is left
hereditary — no fullness needed, unlike `projective_corner`. -/
theorem projective_corner' (h : ∀ I : Ideal R, Module.Projective R I) :
    Module.Projective he.Corner ↥K :=
  projective_of_projective_spanIdeal' he K (h _)

/-- **`MP7` for semihereditary-ness (`P71`)**: every corner of a left semihereditary ring is left
semihereditary.  `K ↦ R·K` preserves finite generation (`spanIdeal_fg`), so the hypothesis is only
ever applied to a finitely generated left ideal of `R`. -/
theorem projective_corner_fg' (h : ∀ I : Ideal R, I.FG → Module.Projective R I) (hK : K.FG) :
    Module.Projective he.Corner ↥K :=
  projective_of_projective_spanIdeal' he K (h _ (spanIdeal_fg he K hK))

end ProjectiveNoFullness

/-! ## The three DART metaproperty payoffs -/

section Payoff

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)

/-- The retraction `R ↠ Re`, `r ↦ r * e`. -/
def retract : R →ₗ[R] ↥(Ideal.span ({e} : Set R)) where
  toFun r := ⟨r * e, Ideal.mem_span_singleton'.2 ⟨r, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by change (_ + _) * e = _ * e + _ * e; rw [add_mul])
  map_smul' a r := Subtype.ext (by change (a * r) * e = a * (r * e); rw [mul_assoc])

include he in
/-- **`Re` is a direct summand of `R`**, so it inherits Baer's criterion (hence injectivity) from
a self-injective `R`.  (No fullness needed.) -/
theorem baer_span_singleton (h : Module.Baer R R) :
    Module.Baer R ↥(Ideal.span ({e} : Set R)) := by
  refine h.of_isIdempotentElem he fun x => ?_
  rw [Ideal.mem_span_singleton']
  exact ⟨fun ⟨a, ha⟩ => by rw [← ha, mul_assoc, he.eq], fun hx => ⟨x, hx⟩⟩

include hfull

/-- **`MP8` for self-injectivity (`P80`)**: a full-idempotent corner of a (left) self-injective
ring is (left) self-injective.  Lam, *Lectures on Modules and Rings*, GTM 189, (18.24)/(18.33). -/
theorem injective_corner (h : Module.Injective R R) :
    Module.Injective he.Corner he.Corner := by
  have h1 : Module.Injective R ↥(spanIdeal he (⊤ : Ideal he.Corner)) := by
    rw [spanIdeal_top he]
    exact (baer_span_singleton he (Module.Baer.of_injective h)).injective
  have h2 := injective_of_injective_spanIdeal he hfull ⊤ h1
  exact (Module.Baer.of_equiv Submodule.topEquiv (Module.Baer.of_injective h2)).injective

/-- **`MP8` for hereditary-ness (`P70`)**: a full-idempotent corner of a (left) hereditary ring
is (left) hereditary. -/
theorem projective_corner (h : ∀ I : Ideal R, Module.Projective R I) (K : Ideal he.Corner) :
    Module.Projective he.Corner K :=
  projective_of_projective_spanIdeal he hfull K (h _)

/-- **`MP8` for semihereditary-ness (`P71`)**: a full-idempotent corner of a (left)
semihereditary ring is (left) semihereditary.  The point is that `K ↦ R·K` preserves finite
generation (`spanIdeal_fg`). -/
theorem projective_corner_fg (h : ∀ I : Ideal R, I.FG → Module.Projective R I)
    (K : Ideal he.Corner) (hK : K.FG) : Module.Projective he.Corner K :=
  projective_of_projective_spanIdeal he hfull K (h _ (spanIdeal_fg he K hK))

end Payoff

/-! ## The reverse transfer, and `Mₙ(R)` as a full corner situation -/

section Reverse

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)

include hfull

/-- An equivalence **reflects** injective objects: if `e • M` is injective then so is `M`. -/
theorem injective_of_functor_obj {X : ModuleCat.{u} R}
    (h : CategoryTheory.Injective ((functor he).obj X)) : CategoryTheory.Injective X := by
  have := functor_isEquivalence he hfull
  have h2 : CategoryTheory.Injective ((functor he).asEquivalence.inverse.obj
      ((functor he).obj X)) :=
    (functor he).asEquivalence.inverse.injective_obj_of_injective h
  exact CategoryTheory.Injective.of_iso ((functor he).asEquivalence.unitIso.app X).symm h2

/-- **Reverse transfer of injectivity**: if the left ideal `K` of `eRe` is injective as an
`eRe`-module then `R·K` is injective as an `R`-module. -/
theorem injective_spanIdeal_of_injective (K : Ideal he.Corner)
    (h : Module.Injective he.Corner K) : Module.Injective R ↥(spanIdeal he K) := by
  have hI : CategoryTheory.Injective (ModuleCat.of he.Corner ↥K) :=
    Module.injective_object_of_injective_module he.Corner _ (inj := h)
  have h2 : CategoryTheory.Injective ((functor he).obj (ModuleCat.of R ↥(spanIdeal he K))) :=
    CategoryTheory.Injective.of_iso (spanIdealEquiv he K).toModuleIso.symm hI
  exact Module.injective_module_of_injective_object R _
    (inj := injective_of_functor_obj he hfull h2)

end Reverse

/-! ## Reflecting finiteness, finite presentation and the submodule lattice

`Corner.injective_of_functor_obj` reflects a *categorical* property along the equivalence.  The
three lemmas of this section reflect the remaining shapes of property that DART's metaproperties
ask about, all of them by elementary means (no category theory):

* `finite_of_sub_finite` / `finitePresentation_of_sub_finitePresentation` — finiteness and finite
  presentation of `M` over `R` from that of `e • M` over `eRe`;
* `subSubmodule` — the map `N ↦ e • N` on the submodule lattice, which for a **full** idempotent
  is nonzero-reflecting (`subSubmodule_ne_bot`) and independence-preserving
  (`subSubmodule_iSupIndep`); this is what essential/uniform-dimension-shaped properties need.

Together with `Corner.matrixUnit_idem`/`matrixUnit_full`/`matrixCornerEquiv` below these give the
`MP2` ("passes to `Mₙ(R)`") half of DART's metaproperties for the corresponding `P_<n>`. -/

section Reflect

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)

variable {M : Type u} [AddCommGroup M] [Module R M]

include he hfull

/-- **`M` is generated over `R` by its `e`-part**: any `R`-submodule containing `e • M` is all of
`M`.  Indeed `1 = ∑ᵢ aᵢ e bᵢ` (`exists_sum_mul_mul_eq_one`) gives `m = ∑ᵢ aᵢ • ((e bᵢ) • m)`, and
each `(e bᵢ) • m` lies in `e • M`. -/
theorem eq_top_of_sub_le (N : Submodule R M) (hN : ∀ x : M, e • x = x → x ∈ N) : N = ⊤ := by
  classical
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  refine eq_top_iff.2 fun m _ => ?_
  have hm : ∑ i, a i • ((e * b i) • m) = m := by
    have hz : ∑ i, a i • ((e * b i) • m) = (∑ i, a i * e * b i) • m := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_assoc]
    rw [hz, hsum, one_smul]
  rw [← hm]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hN _ ?_)
  rw [smul_smul, ← mul_assoc, he.eq]

/-- **Reverse transfer of finite generation.**  If `e • M` is a finitely generated `eRe`-module
then `M` is a finitely generated `R`-module: an `eRe`-generating set of `e • M` already generates
`M` over `R`, by `eq_top_of_sub_le`. -/
theorem finite_of_sub_finite (h : Module.Finite he.Corner ↥(sub e M)) : Module.Finite R M := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.1 h
  set T : Submodule R M :=
    Submodule.span R ((s.image (fun x : ↥(sub e M) => (x : M)) : Finset M) : Set M) with hT
  have key : ∀ y : ↥(sub e M), (y : M) ∈ T := by
    intro y
    have hy : y ∈ (⊤ : Submodule he.Corner ↥(sub e M)) := Submodule.mem_top
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        refine Submodule.subset_span ?_
        rw [Finset.coe_image]
        exact ⟨z, hz, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => exact T.add_mem hu hv
    | smul c u _ hu => rw [sub_smul_val]; exact T.smul_mem c.val hu
  exact Module.finite_def.2
    ⟨s.image (fun x : ↥(sub e M) => (x : M)),
      eq_top_of_sub_le he hfull T fun x hx => key ⟨x, hx⟩⟩

/-- **Reverse transfer of finite presentation.**  If `e • M` is a finitely presented `eRe`-module
then `M` is a finitely presented `R`-module.

`M` is finitely generated by `finite_of_sub_finite`, so pick a surjection `l : Rᵏ ↠ M`.  Applying
`sub e` gives a surjection `(eRe)ᵏ`-worth of copies of `eR` onto `e • M`
(`subMap_surjective_of_surjective`, `subPiEquiv`, `sub_self_finite`), whose kernel is finitely
generated because `e • M` is finitely presented (`Module.FinitePresentation.fg_ker`).  That kernel
is `e • (ker l)` (`subMapKerEquiv`), so `ker l` is finitely generated over `R` by
`finite_of_sub_finite` again, and `Module.finitePresentation_of_surjective` closes it. -/
theorem finitePresentation_of_sub_finitePresentation
    (h : Module.FinitePresentation he.Corner ↥(sub e M)) : Module.FinitePresentation R M := by
  have hfp : Module.FinitePresentation he.Corner ↥(sub e M) := h
  have : Module.Finite R M := finite_of_sub_finite he hfull inferInstance
  obtain ⟨k, l, hl⟩ := Module.Finite.exists_fin' R M
  have hsurj := subMap_surjective_of_surjective he hfull l hl
  have : Module.Finite he.Corner ↥(sub e R) := sub_self_finite he hfull
  have : Module.Finite he.Corner ↥(sub e (Fin k → R)) :=
    Module.Finite.equiv (subPiEquiv he k).symm
  have h4 : (LinearMap.ker (subMap he l)).FG :=
    Module.FinitePresentation.fg_ker (subMap he l) hsurj
  have : Module.Finite he.Corner ↥(LinearMap.ker (subMap he l)) := Module.Finite.iff_fg.2 h4
  have h5 : Module.Finite he.Corner ↥(sub e ↥(LinearMap.ker l)) :=
    Module.Finite.equiv (subMapKerEquiv he l)
  have hker : Module.Finite R ↥(LinearMap.ker l) := finite_of_sub_finite he hfull h5
  exact Module.finitePresentation_of_surjective l hl (Module.Finite.iff_fg.1 hker)

end Reflect

section SubSubmodule

variable (he : IsIdempotentElem e) {M : Type u} [AddCommGroup M] [Module R M]

/-- **The submodule lattice map of the corner equivalence**: `N ↦ e • N`, from `R`-submodules of
`M` to `eRe`-submodules of `e • M`.  (Concretely `e • N = N ∩ (e • M)`, since `e • M` is the fixed
set of `e`.) -/
def subSubmodule (N : Submodule R M) : Submodule he.Corner ↥(sub e M) where
  carrier := {x | (x : M) ∈ N}
  add_mem' hx hy := N.add_mem hx hy
  zero_mem' := N.zero_mem
  smul_mem' c x hx := by
    change ((c • x : ↥(sub e M)) : M) ∈ N
    rw [sub_smul_val]
    exact N.smul_mem c.val hx

@[simp] theorem mem_subSubmodule {N : Submodule R M} {x : ↥(sub e M)} :
    x ∈ subSubmodule he N ↔ (x : M) ∈ N := Iff.rfl

theorem subSubmodule_mono {N N' : Submodule R M} (h : N ≤ N') :
    subSubmodule he N ≤ subSubmodule he N' := fun _ hx => h hx

/-- **`N ↦ e • N` preserves independence of a family of submodules.**  (No fullness needed: the
`eRe`-span of the `e • N j`, `j ≠ i`, sits inside `e • (⨆ j ≠ i, N j)` by monotonicity.) -/
theorem subSubmodule_iSupIndep {ι : Type*} (f : ι → Submodule R M) (h : iSupIndep f) :
    iSupIndep fun i => subSubmodule he (f i) := by
  rw [iSupIndep_def]
  intro i
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hle : (⨆ j, ⨆ (_ : j ≠ i), subSubmodule he (f j))
      ≤ subSubmodule he (⨆ j, ⨆ (_ : j ≠ i), f j) :=
    iSup_le fun j => iSup_le fun hj =>
      subSubmodule_mono he (le_iSup₂ (f := fun j (_ : j ≠ i) => f j) j hj)
  have hd := (iSupIndep_def.mp h) i
  rw [disjoint_iff] at hd
  have hmem : (x : M) ∈ f i ⊓ ⨆ j, ⨆ (_ : j ≠ i), f j := ⟨hx1, hle hx2⟩
  rw [hd, Submodule.mem_bot] at hmem
  rw [Submodule.mem_bot]
  exact Subtype.ext hmem

variable (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
include he hfull

/-- **`e • N ≠ 0` for a nonzero `N`, when `e` is full.**  A nonzero `y ∈ N` has `(e t) • y ≠ 0`
for some `t` (`eq_of_smul_eq`), and `(e t) • y` lies in both `N` and `e • M`. -/
theorem subSubmodule_ne_bot {N : Submodule R M} (hN : N ≠ ⊥) : subSubmodule he N ≠ ⊥ := by
  obtain ⟨y, hyN, hy0⟩ := (Submodule.ne_bot_iff N).mp hN
  obtain ⟨t, ht⟩ : ∃ t : R, (e * t) • y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hy0 (eq_of_smul_eq hfull fun t => by rw [hcon t, smul_zero])
  refine (Submodule.ne_bot_iff _).mpr ⟨⟨(e * t) • y, smul_mem_sub he t y⟩, ?_, ?_⟩
  · exact N.smul_mem _ hyN
  · exact fun h => ht (congrArg Subtype.val h)

end SubSubmodule

section MatrixCorner

open Matrix

variable {R : Type u} [Ring R] {n : ℕ} (i₀ : Fin n)

/-- The matrix unit `E_{i₀i₀}` is an idempotent of `Mₙ(R)`. -/
theorem matrixUnit_idem :
    IsIdempotentElem (single i₀ i₀ (1 : R)) := by
  change single i₀ i₀ (1 : R) * single i₀ i₀ (1 : R) = _
  rw [single_mul_single_same, mul_one]

/-- The matrix unit `E_{i₀i₀}` is a **full** idempotent of `Mₙ(R)`: `1 = ∑ᵢ
    E_{ii₀}E_{i₀i₀}E_{i₀i}`. -/
theorem matrixUnit_full :
    TwoSidedIdeal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R)) = ⊤ := by
  refine TwoSidedIdeal.eq_top _ ?_
  rw [← TwoSidedIdeal.mem_asIdeal, ← sum_single_one (m := Fin n) (α := R)]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [TwoSidedIdeal.mem_asIdeal]
  have hterm : single i i (1 : R)
      = single i i₀ (1 : R) * single i₀ i₀ (1 : R) * single i₀ i (1 : R) := by
    rw [single_mul_single_same, mul_one, single_mul_single_same, mul_one]
  rw [hterm]
  exact TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))

/-- **`E_{i₀i₀} Mₙ(R) E_{i₀i₀} ≅ R`.** -/
def matrixCornerEquiv : (matrixUnit_idem (R := R) i₀).Corner ≃+* R := by
  classical
  refine
    { toFun := fun q => q.val i₀ i₀
      invFun := fun r => ⟨single i₀ i₀ r, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_ }
  case refine_1 =>
    refine (Subsemigroup.mem_corner_iff (matrixUnit_idem i₀)).2 ⟨?_, ?_⟩
    · rw [single_mul_single_same, one_mul]
    · rw [single_mul_single_same, mul_one]
  case refine_2 =>
    intro q
    refine Subtype.ext ?_
    have h1 := ((Subsemigroup.mem_corner_iff (matrixUnit_idem i₀)).1 q.property).1
    have h2 := ((Subsemigroup.mem_corner_iff (matrixUnit_idem i₀)).1 q.property).2
    calc single i₀ i₀ (q.val i₀ i₀)
        = single i₀ i₀ (1 : R) * q.val * single i₀ i₀ (1 : R) := by
          rw [single_mul_mul_single, one_mul, mul_one]
      _ = q.val := by rw [h1, h2]
  case refine_3 =>
    intro r
    exact single_apply_same i₀ i₀ r
  case refine_4 =>
    intro q q'
    change (q.val * q'.val) i₀ i₀ = q.val i₀ i₀ * q'.val i₀ i₀
    have h2 := ((Subsemigroup.mem_corner_iff (matrixUnit_idem i₀)).1 q.property).2
    have h1' := ((Subsemigroup.mem_corner_iff (matrixUnit_idem i₀)).1 q'.property).1
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i₀]
    · intro b _ hb
      have : q.val i₀ b = 0 := by
        rw [← h2]
        exact mul_single_apply_of_ne _ _ _ _ _ hb _
      rw [this, zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ i₀) hcon
  case refine_5 =>
    intro q q'
    rfl

/-- **`Mₙ(R) ≅ (Mₙ(R)·E_{i₀i₀})ⁿ`** as left `Mₙ(R)`-modules: a matrix is the list of its columns,
each of which is an element of the "first column" left ideal `Mₙ(R)·E_{i₀i₀}`. -/
def matrixColEquiv :
    Matrix (Fin n) (Fin n) R ≃ₗ[Matrix (Fin n) (Fin n) R]
      (Fin n → ↥(Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R)))) where
  toFun M j := ⟨M * single j i₀ 1, Ideal.mem_span_singleton'.2
    ⟨M * single j i₀ 1, by rw [mul_assoc, single_mul_single_same, mul_one]⟩⟩
  map_add' M M' := by
    funext j
    exact Subtype.ext (by change (M + M') * _ = M * _ + M' * _; rw [add_mul])
  map_smul' c M := by
    funext j
    exact Subtype.ext (by change (c * M) * _ = c * (M * _); rw [mul_assoc])
  invFun N := ∑ j, (N j).val * single i₀ j 1
  left_inv M := by
    change ∑ j, (M * single j i₀ 1) * single i₀ j 1 = M
    rw [Finset.sum_congr rfl fun j _ => by
      rw [mul_assoc, single_mul_single_same, mul_one, (rfl : (1 : R) = 1)],
      ← Finset.mul_sum, sum_single_one, mul_one]
  right_inv N := by
    classical
    funext k
    refine Subtype.ext ?_
    change (∑ j, (N j).val * single i₀ j 1) * single k i₀ 1 = (N k).val
    rw [Finset.sum_mul, Finset.sum_eq_single k]
    · rw [mul_assoc, single_mul_single_same, mul_one,
        (TauCeti.mem_span_singleton_iff_mul_eq_self (matrixUnit_idem i₀)).mp (N k).property]
    · intro b _ hb
      rw [mul_assoc, single_mul_single_of_ne (h := hb), mul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ k) hcon

end MatrixCorner

section MatrixInjective

open Matrix

variable {R : Type u} [Ring R]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- **`MP2` for self-injectivity (`P80`)**: `Mₙ(R)` is left self-injective whenever `R` is.

Proof via the corner equivalence run *backwards*: `E_{i₀i₀}` is a full idempotent of `A = Mₙ(R)`
with `E_{i₀i₀} A E_{i₀i₀} ≅ R`, so `M ↦ E_{i₀i₀} • M` is an equivalence
`ModuleCat A ≌ ModuleCat R` which *reflects* injective objects; that makes the column module
`A·E_{i₀i₀}` an injective `A`-module, and `A ≅ (A·E_{i₀i₀})ⁿ` is a finite product of injectives. -/
theorem injective_matrix_of_index {n : ℕ} (i₀ : Fin n) (h : Module.Injective R R) :
    Module.Injective (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) := by
  classical
  have h1 : Module.Injective (matrixUnit_idem (R := R) i₀).Corner
      (matrixUnit_idem (R := R) i₀).Corner := by
    have φ : R ≃+* (matrixUnit_idem (R := R) i₀).Corner := (matrixCornerEquiv i₀).symm
    exact Module.Injective.of_ringEquiv φ φ.toSemilinearEquiv (inj := h)
  have h2 : Module.Injective (matrixUnit_idem (R := R) i₀).Corner
      ↥(⊤ : Ideal (matrixUnit_idem (R := R) i₀).Corner) :=
    (Module.Baer.of_equiv Submodule.topEquiv.symm (Module.Baer.of_injective h1)).injective
  have h3 : Module.Injective (Matrix (Fin n) (Fin n) R)
      ↥(spanIdeal (matrixUnit_idem (R := R) i₀) ⊤) :=
    injective_spanIdeal_of_injective _ (matrixUnit_full i₀) ⊤ h2
  rw [spanIdeal_top (matrixUnit_idem (R := R) i₀)] at h3
  have h4 : Module.Injective (Matrix (Fin n) (Fin n) R)
      (Fin n → ↥(Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R)))) := by
    have := h3
    infer_instance
  exact (Module.Baer.of_equiv (matrixColEquiv i₀).symm (Module.Baer.of_injective h4)).injective

/-- `Mₙ(R)` is left self-injective whenever `R` is and `n > 0`. -/
theorem injective_matrix {n : ℕ} (hn : 0 < n) (h : Module.Injective R R) :
    Module.Injective (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) :=
  injective_matrix_of_index ⟨0, hn⟩ h

end MatrixInjective

end Corner

/-! ## Extending (CS) modules: descent to a direct summand

The next three lemmas are pure module theory with no corner content — they would sit more
naturally in `DartLean/Slop/Injectivity/Essential.lean` — but they exist for the `MP8` proofs of
    `P110`
(CS), `P92` (continuous) and `P109` (quasi-continuous).  Under `Corner.equivalence` the ring
`eRe` corresponds to the *direct summand* `Re` of `_R R` (see `Corner.cornerIdeal` below), so
those three metaproperties are exactly the classical *"a direct summand of an extending /
continuous / quasi-continuous module is again one"* (Mohamed–Müller, *Continuous and Discrete
Modules*, LMS Lecture Notes 147, Propositions 2.7/2.8; Dung–Huynh–Smith–Wisbauer, *Extending
Modules*, Proposition 7.5).

For continuity (C2) and quasi-continuity (C3) the descent is a two-line consequence of
`isCompl_sup_of_inf_sup_eq` and `inf_sup_eq_of_isCompl_of_le` alone (a summand of a summand is a
summand, and a summand of `M` lying inside a summand `K` is a summand of `K`), and is done at the
call sites.  The C1 (CS) half is the substantial one: it goes through *closed* submodules, and is
`exists_isEssentialIn_inf_sup_of_isCS` below. -/

section ExtendingModule

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Essential closure inside a fixed submodule.**  Zorn's lemma applied to the poset of
essential extensions of `N` that stay inside `K`: the maximal one, `E`, is then *closed in `K`*
— it has no proper essential extension inside `K`, which is the third conjunct. -/
theorem exists_isEssentialIn_maximal_le {N K : Submodule R M} (hNK : N ≤ K) :
    ∃ E : Submodule R M, E ≤ K ∧ IsEssentialIn N E ∧
      ∀ X : Submodule R M, X ≤ K → IsEssentialIn E X → X = E := by
  have hNN : IsEssentialIn N N :=
    ⟨le_rfl, fun L hLN hL0 hcon => hL0 (by rwa [inf_eq_right.mpr hLN] at hcon)⟩
  obtain ⟨E, -, hmax⟩ :
      ∃ E, N ≤ E ∧ Maximal (· ∈ {X : Submodule R M | X ≤ K ∧ IsEssentialIn N X}) E := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) N ⟨hNK, hNN⟩
    refine ⟨sSup ch, ?_, fun z hz => le_sSup hz⟩
    rw [Set.mem_ofPred_eq]
    refine ⟨sSup_le fun z hz => (hchsub hz).1,
      le_trans (hchsub hy).2.le (le_sSup hy), fun L hL hL0 hcon => ?_⟩
    obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hL0
    obtain ⟨J, hJ, hxJ⟩ :=
      (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 (hL hxL)
    obtain ⟨r, hr0, hrN⟩ := exists_smul_mem_of_isEssentialIn (hchsub hJ).2 hxJ hx0
    have hmem : r • x ∈ N ⊓ L := ⟨hrN, L.smul_mem r hxL⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact hr0 hmem
  exact ⟨E, hmax.1.1, hmax.1.2, fun X hXK hEX =>
    le_antisymm (hmax.2 ⟨hXK, hmax.1.2.trans hEX⟩ hEX.le) hEX.le⟩

/-- **A closed submodule of a direct summand is closed in the whole module.**  Here "`N` is
closed in `K`" is spelled out as `hclosed`, and the conclusion is that the given essential
extension `X` of `N` *in `M`* is already `N`.

`X` misses `K'` (because `N` does, and `N ≤ₑ X`), so the projection of `X` onto `K` along `K'`
— in lattice form `(X ⊔ K') ⊓ K` — is an essential extension of `N` inside `K`, hence equal to
`N`.  That forces `X ≤ N ⊔ K'`, and `X ⊓ K' = ⊥` then gives `X = N`. -/
theorem eq_of_isEssentialIn_of_closed {N K K' : Submodule R M} (hK : IsCompl K K')
    (hNK : N ≤ K) (hclosed : ∀ Y : Submodule R M, Y ≤ K → IsEssentialIn N Y → Y = N)
    {X : Submodule R M} (hX : IsEssentialIn N X) : X = N := by
  have hXK' : X ⊓ K' = ⊥ := by
    by_contra hc
    refine hX.2 (X ⊓ K') inf_le_left hc (le_bot_iff.mp ?_)
    calc N ⊓ (X ⊓ K') ≤ K ⊓ K' := inf_le_inf hNK inf_le_right
      _ ≤ ⊥ := hK.disjoint.le_bot
  set X₁ : Submodule R M := (X ⊔ K') ⊓ K with hX₁def
  have hess : IsEssentialIn N X₁ := by
    refine ⟨le_inf (le_sup_of_le_left hX.le) hNK, fun L hL hL0 hcon => ?_⟩
    obtain ⟨y, hyL, hy0⟩ := (Submodule.ne_bot_iff L).mp hL0
    have hyK : y ∈ K := (hL.trans inf_le_right) hyL
    obtain ⟨x, hxX, c, hc, hxy⟩ := Submodule.mem_sup.mp ((hL.trans inf_le_left) hyL)
    have hx0 : x ≠ 0 := by
      rintro rfl
      refine hy0 ?_
      have : y ∈ K ⊓ K' := ⟨hyK, by rw [← hxy, zero_add]; exact hc⟩
      rw [hK.inf_eq_bot, Submodule.mem_bot] at this
      exact this
    obtain ⟨r, hr0, hrN⟩ := exists_smul_mem_of_isEssentialIn hX hxX hx0
    have hrc : r • c = 0 := by
      have : r • c ∈ K ⊓ K' := by
        refine ⟨?_, Submodule.smul_mem _ _ hc⟩
        have hrc' : r • c = r • y - r • x := by rw [← hxy, smul_add]; abel
        rw [hrc']
        exact sub_mem (Submodule.smul_mem _ _ hyK) (hNK hrN)
      rw [hK.inf_eq_bot, Submodule.mem_bot] at this
      exact this
    have hry : r • y = r • x := by rw [← hxy, smul_add, hrc, add_zero]
    have hmem : r • y ∈ N ⊓ L := ⟨by rw [hry]; exact hrN, Submodule.smul_mem _ _ hyL⟩
    rw [hcon, Submodule.mem_bot, hry] at hmem
    exact hr0 hmem
  have hX₁ : X₁ = N := hclosed X₁ inf_le_right hess
  refine le_antisymm (fun x hx => ?_) hX.le
  obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.mp (hK.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hkX₁ : k ∈ X₁ := by
    refine ⟨?_, hk⟩
    have : k = x - c := by rw [← hkc]; abel
    rw [this]
    exact sub_mem (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hc)
  rw [hX₁] at hkX₁
  have hc0 : c = 0 := by
    have : c ∈ X ⊓ K' := ⟨by
      have : c = x - k := by rw [← hkc]; abel
      rw [this]; exact sub_mem hx (hX.le hkX₁), hc⟩
    rw [hXK', Submodule.mem_bot] at this
    exact this
  rw [← hkc, hc0, add_zero]
  exact hkX₁

/-- **A direct summand of a direct summand is a direct summand.**  If `D ⊕ D₂ = K` and
`K ⊕ K' = M` then `D ⊕ (D₂ ⊕ K') = M`. -/
theorem isCompl_sup_of_inf_sup_eq {D D₂ K K' : Submodule R M} (hK : IsCompl K K')
    (hinf : D ⊓ D₂ = ⊥) (hsup : D ⊔ D₂ = K) : IsCompl D (D₂ ⊔ K') := by
  have hDK : D ≤ K := hsup ▸ le_sup_left
  have hD₂K : D₂ ≤ K := hsup ▸ le_sup_right
  constructor
  · rw [disjoint_iff, ← hinf]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left D le_sup_left)
    have h1 : (D₂ ⊔ K') ⊓ K = D₂ := by
      rw [sup_inf_assoc_of_le _ hD₂K, hK.symm.inf_eq_bot, sup_bot_eq]
    calc D ⊓ (D₂ ⊔ K') = (D ⊓ K) ⊓ (D₂ ⊔ K') := by rw [inf_eq_left.mpr hDK]
      _ = D ⊓ ((D₂ ⊔ K') ⊓ K) := by rw [inf_assoc, inf_comm K]
      _ = D ⊓ D₂ := by rw [h1]
      _ ≤ D₂ := inf_le_right
  · rw [codisjoint_iff, ← sup_assoc, hsup, hK.sup_eq_top]

/-- **A direct summand of `M` lying inside a direct summand `K` is a direct summand of `K`**:
if `D ⊕ X = M`, `K ⊕ K' = M` and `D ≤ K`, then `D ⊕ (X ⊓ K) = K` (modular law). -/
theorem inf_sup_eq_of_isCompl_of_le {D X K : Submodule R M} (hDX : IsCompl D X)
    (hDK : D ≤ K) : D ⊓ (X ⊓ K) = ⊥ ∧ D ⊔ (X ⊓ K) = K := by
  refine ⟨le_antisymm ?_ bot_le, ?_⟩
  · calc D ⊓ (X ⊓ K) ≤ D ⊓ X := inf_le_inf_left D inf_le_left
      _ ≤ ⊥ := hDX.disjoint.le_bot
  · rw [← sup_inf_assoc_of_le X hDK, hDX.sup_eq_top, top_inf_eq]

/-- **A direct summand of an extending (CS) module is extending.**  Given `M = K ⊕ K'` with `M`
extending and `N ≤ K`, the essential closure `E` of `N` inside `K`
(`exists_isEssentialIn_maximal_le`) is closed in `M` (`eq_of_isEssentialIn_of_closed`), hence
equal to the summand of `M` in which `M`'s extending property places it; being a summand of `M`
inside `K` it is a summand of `K` (`inf_sup_eq_of_isCompl_of_le`). -/
theorem exists_isEssentialIn_inf_sup_of_isCS
    (hCS : ∀ N : Submodule R M, ∃ D : Submodule R M, (∃ D', IsCompl D D') ∧ IsEssentialIn N D)
    {K K' : Submodule R M} (hK : IsCompl K K') {N : Submodule R M} (hNK : N ≤ K) :
    ∃ E E₂ : Submodule R M, IsEssentialIn N E ∧ E ⊓ E₂ = ⊥ ∧ E ⊔ E₂ = K := by
  obtain ⟨E, hEK, hNE, hEclosed⟩ := exists_isEssentialIn_maximal_le hNK
  obtain ⟨D, ⟨X, hDX⟩, hED⟩ := hCS E
  have hDE : D = E := eq_of_isEssentialIn_of_closed hK hEK hEclosed hED
  subst hDE
  obtain ⟨h1, h2⟩ := inf_sup_eq_of_isCompl_of_le hDX hEK
  exact ⟨D, X ⊓ K, hNE, h1, h2⟩

end ExtendingModule

namespace Corner

/-! ## The left-ideal lattice correspondence `Ideal (eRe) ≃ [⊥, Re]`

`spanIdeal he : Ideal eRe → Ideal R` (`K ↦ R·K`) has a two-sided inverse on the interval
`[⊥, Ideal.span {e}]` of left ideals of `R` contained in `Re`, namely `cornerIdeal he`
(`N ↦ N ∩ eRe`).  `cornerIdeal ∘ spanIdeal = id` (`cornerIdeal_spanIdeal`) needs nothing;
`spanIdeal ∘ cornerIdeal = id` (`spanIdeal_cornerIdeal`) needs `e` to be **full**.  Both maps are
monotone, so this is an isomorphism of lattices, and every lattice-theoretic property of left
ideals — essentiality, complements, ... — transfers along it.

This is the concrete, elementary form of the fact that `Corner.equivalence` matches the left
`eRe`-module `eRe` with the direct summand `Re` of the left `R`-module `R`
(`DartLean.isCompl_span_singleton_idempotent`).  Combined with the extending-module lemmas above
    it gives
`Corner.isCSRing`, i.e. `MP8` for `P110`, and (at the call sites, via
`isCompl_sup_of_inf_sup_eq` / `inf_sup_eq_of_isCompl_of_le`) `MP8` for `P92` and `P109`. -/

section IdealCorrespondence

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- `N ∩ eRe`, the left ideal of the corner ring `eRe` cut out by a left ideal `N` of `R`.  It is
inverse to `spanIdeal he` on the left ideals contained in `Re`. -/
def cornerIdeal (N : Ideal R) : Ideal he.Corner where
  carrier := {q : he.Corner | q.val ∈ N}
  add_mem' hx hy := N.add_mem hx hy
  zero_mem' := N.zero_mem
  smul_mem' c _ hx := N.mul_mem_left c.val hx

@[simp] theorem mem_cornerIdeal {N : Ideal R} {q : he.Corner} :
    q ∈ cornerIdeal he N ↔ q.val ∈ N := Iff.rfl

theorem cornerIdeal_mono {N N' : Ideal R} (h : N ≤ N') :
    cornerIdeal he N ≤ cornerIdeal he N' := fun _ hq => h hq

theorem cornerIdeal_inf (N N' : Ideal R) :
    cornerIdeal he (N ⊓ N') = cornerIdeal he N ⊓ cornerIdeal he N' := rfl

@[simp] theorem cornerIdeal_bot : cornerIdeal he (⊥ : Ideal R) = ⊥ := by
  refine le_antisymm (fun q hq => ?_) bot_le
  exact (Submodule.mem_bot _).2
    (Subtype.ext ((Submodule.mem_bot _).1 ((mem_cornerIdeal he).1 hq)))

/-- `Re` itself corresponds to all of `eRe`. -/
theorem cornerIdeal_span_self : cornerIdeal he (Ideal.span ({e} : Set R)) = ⊤ :=
  eq_top_iff.2 fun q _ =>
    (mem_cornerIdeal he).2 (Ideal.mem_span_singleton'.2 ⟨q.val, val_mul he q⟩)

@[simp] theorem spanIdeal_bot : spanIdeal he (⊥ : Ideal he.Corner) = ⊥ := by
  refine le_antisymm (Ideal.span_le.2 ?_) bot_le
  rintro _ ⟨q, hq, rfl⟩
  have hq0 : q = 0 := (Submodule.mem_bot _).1 hq
  subst hq0
  exact Submodule.zero_mem _

/-- **`(R·K) ∩ eRe = K`** — the easy half of the correspondence; no fullness needed. -/
theorem cornerIdeal_spanIdeal (K : Ideal he.Corner) :
    cornerIdeal he (spanIdeal he K) = K := by
  refine le_antisymm (fun q hq => ?_) (fun q hq => (mem_cornerIdeal he).2
    (val_mem_spanIdeal he K hq))
  have h := proj_mem_of_mem_spanIdeal he K ((mem_cornerIdeal he).1 hq) 1
  rwa [one_mul, proj_apply_val] at h

theorem spanIdeal_sup (K K' : Ideal he.Corner) :
    spanIdeal he (K ⊔ K') = spanIdeal he K ⊔ spanIdeal he K' := by
  refine le_antisymm (Ideal.span_le.2 ?_)
    (sup_le (spanIdeal_mono he le_sup_left) (spanIdeal_mono he le_sup_right))
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨q₁, h₁, q₂, h₂, rfl⟩ := Submodule.mem_sup.mp hq
  exact Submodule.add_mem _ (Submodule.mem_sup_left (val_mem_spanIdeal he K h₁))
    (Submodule.mem_sup_right (val_mem_spanIdeal he K' h₂))

/-- The principal left ideal of `eRe` generated by `q` spans the principal left ideal of `R`
generated by `q`. -/
theorem spanIdeal_span_singleton (q : he.Corner) :
    spanIdeal he (Ideal.span ({q} : Set he.Corner)) = Ideal.span ({q.val} : Set R) := by
  refine le_antisymm (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    exact Ideal.mem_span_singleton'.2 ⟨c.val, rfl⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact val_mem_spanIdeal he _ (Ideal.subset_span rfl)

variable (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
include hfull

/-- **`R·(N ∩ eRe) = N` for `N ≤ Re`** — the half of the correspondence that uses fullness.
Writing `1 = ∑ᵢ aᵢ e bᵢ` and `x = x e` (valid since `x ∈ Re`), each `e bᵢ x` lies in `eRe ∩ N`
and `x = ∑ᵢ aᵢ (e bᵢ x)`. -/
theorem spanIdeal_cornerIdeal {N : Ideal R} (hN : N ≤ Ideal.span ({e} : Set R)) :
    spanIdeal he (cornerIdeal he N) = N := by
  classical
  refine le_antisymm (Ideal.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (mem_cornerIdeal he).1 hq
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  have hxe : x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN hx)
  have hmem : ∀ i : Fin n, e * b i * x ∈ Subsemigroup.corner e := fun i =>
    (Subsemigroup.mem_corner_iff he).2
      ⟨by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, hxe]⟩
  have hq : ∀ i : Fin n, (⟨e * b i * x, hmem i⟩ : he.Corner) ∈ cornerIdeal he N := fun i =>
    (mem_cornerIdeal he).2 (N.mul_mem_left _ hx)
  have hgen : ∀ i : Fin n, e * b i * x ∈ spanIdeal he (cornerIdeal he N) := fun i =>
    val_mem_spanIdeal he _ (hq i)
  have hrepr : ∑ i, a i * (e * b i * x) = x := by
    calc ∑ i, a i * (e * b i * x) = (∑ i, a i * e * b i) * x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by noncomm_ring
      _ = x := by rw [hsum, one_mul]
  rw [← hrepr]
  exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hgen i)

/-- `K ↦ R·K` preserves intersections (it is half of a lattice isomorphism). -/
theorem spanIdeal_inf (K K' : Ideal he.Corner) :
    spanIdeal he (K ⊓ K') = spanIdeal he K ⊓ spanIdeal he K' := by
  have hle : spanIdeal he K ⊓ spanIdeal he K' ≤ Ideal.span ({e} : Set R) :=
    le_trans inf_le_left (spanIdeal_le_span_self he K)
  conv_rhs => rw [← spanIdeal_cornerIdeal he hfull hle]
  rw [cornerIdeal_inf, cornerIdeal_spanIdeal, cornerIdeal_spanIdeal]

/-- **A direct summand of `eRe` spans a direct summand of `R`.**  `R·D` and
`R·D' + R(1-e)` are complementary: the first two pieces already exhaust `Re`
(`spanIdeal_sup`, `spanIdeal_top`), and `R = Re ⊕ R(1-e)`. -/
theorem isCompl_spanIdeal {D D' : Ideal he.Corner} (h : IsCompl D D') :
    IsCompl (spanIdeal he D) (spanIdeal he D' ⊔ Ideal.span ({(1 : R) - e} : Set R)) := by
  refine isCompl_sup_of_inf_sup_eq (DartLean.isCompl_span_singleton_idempotent he) ?_ ?_
  · rw [← spanIdeal_inf he hfull, h.inf_eq_bot, spanIdeal_bot]
  · rw [← spanIdeal_sup, h.sup_eq_top, spanIdeal_top]

theorem cornerIdeal_ne_bot {N : Ideal R} (hN : N ≤ Ideal.span ({e} : Set R)) (h0 : N ≠ ⊥) :
    cornerIdeal he N ≠ ⊥ := fun hc => h0 (by
  rw [← spanIdeal_cornerIdeal he hfull hN, hc, spanIdeal_bot])

omit hfull in
theorem spanIdeal_ne_bot {K : Ideal he.Corner} (h : K ≠ ⊥) : spanIdeal he K ≠ ⊥ := fun hc => h (by
  rw [← cornerIdeal_spanIdeal he K, hc, cornerIdeal_bot])

/-- **Essentiality transfers along the correspondence.** -/
theorem isEssentialIn_cornerIdeal {K : Ideal he.Corner} {E : Ideal R}
    (hE : E ≤ Ideal.span ({e} : Set R)) (h : IsEssentialIn (spanIdeal he K) E) :
    IsEssentialIn K (cornerIdeal he E) := by
  refine ⟨by rw [← cornerIdeal_spanIdeal he K]; exact cornerIdeal_mono he h.le,
    fun L hL hL0 hcon => ?_⟩
  have hLE : spanIdeal he L ≤ E := by
    rw [← spanIdeal_cornerIdeal he hfull hE]
    exact spanIdeal_mono he hL
  have hLne : spanIdeal he L ≠ ⊥ := spanIdeal_ne_bot he hL0
  have hne := h.2 (spanIdeal he L) hLE hLne
  refine hne ?_
  have hle : spanIdeal he K ⊓ spanIdeal he L ≤ Ideal.span ({e} : Set R) :=
    le_trans inf_le_left (spanIdeal_le_span_self he K)
  have := cornerIdeal_ne_bot he hfull hle
  by_contra hc
  refine this hc ?_
  rw [cornerIdeal_inf, cornerIdeal_spanIdeal, cornerIdeal_spanIdeal, hcon]

/-- **Complements transfer along the correspondence**: a decomposition `Re = E ⊕ E₂` of the
summand `Re` becomes a decomposition `eRe = (E ∩ eRe) ⊕ (E₂ ∩ eRe)`. -/
theorem isCompl_cornerIdeal {E E₂ : Ideal R} (hE : E ≤ Ideal.span ({e} : Set R))
    (hE₂ : E₂ ≤ Ideal.span ({e} : Set R)) (h1 : E ⊓ E₂ = ⊥)
    (h2 : E ⊔ E₂ = Ideal.span ({e} : Set R)) :
    IsCompl (cornerIdeal he E) (cornerIdeal he E₂) := by
  constructor
  · rw [disjoint_iff, ← cornerIdeal_inf, h1, cornerIdeal_bot]
  · rw [codisjoint_iff]
    have hsup : spanIdeal he (cornerIdeal he E ⊔ cornerIdeal he E₂)
        = Ideal.span ({e} : Set R) := by
      rw [spanIdeal_sup, spanIdeal_cornerIdeal he hfull hE, spanIdeal_cornerIdeal he hfull hE₂, h2]
    calc cornerIdeal he E ⊔ cornerIdeal he E₂
        = cornerIdeal he (spanIdeal he (cornerIdeal he E ⊔ cornerIdeal he E₂)) :=
          (cornerIdeal_spanIdeal he _).symm
      _ = ⊤ := by rw [hsup, cornerIdeal_span_self]

/-- **The converse of `isCompl_spanIdeal`**: a direct summand `N` of `R` that happens to lie
inside `Re` cuts out a direct summand of `eRe`.  (`N ⊕ (X ⊓ Re) = Re` by the modular law, then
transport.) -/
theorem isCompl_cornerIdeal_of_isCompl {N X : Ideal R} (hN : N ≤ Ideal.span ({e} : Set R))
    (h : IsCompl N X) :
    IsCompl (cornerIdeal he N) (cornerIdeal he (X ⊓ Ideal.span ({e} : Set R))) := by
  obtain ⟨h1, h2⟩ := inf_sup_eq_of_isCompl_of_le h hN
  exact isCompl_cornerIdeal he hfull hN inf_le_right h1 h2

/-- **`MP8` for the CS condition (`P110`)**: a full-idempotent corner of a left CS ring is
left CS.  The correspondence identifies `Ideal eRe` with the interval `[⊥, Re]`, and `Re` is a
direct summand of `R`, so this is `exists_isEssentialIn_inf_sup_of_isCS` transported. -/
theorem isCSRing (h : IsCSRing R) : IsCSRing he.Corner := by
  intro K
  obtain ⟨E, E₂, hess, h1, h2⟩ := exists_isEssentialIn_inf_sup_of_isCS h
    (DartLean.isCompl_span_singleton_idempotent he) (spanIdeal_le_span_self he K)
  have hE : E ≤ Ideal.span ({e} : Set R) := h2 ▸ le_sup_left
  have hE₂ : E₂ ≤ Ideal.span ({e} : Set R) := h2 ▸ le_sup_right
  exact ⟨cornerIdeal he E, ⟨cornerIdeal he E₂, isCompl_cornerIdeal he hfull hE hE₂ h1 h2⟩,
    isEssentialIn_cornerIdeal he hfull hE hess⟩

end IdealCorrespondence

/-! ## Lifting a homomorphism out of a corner ideal

The three DART properties `P95` (principally injective), `P107` (simple-injective) and `P108`
(FI-injective) all have the shape

> every `R`-linear `f : T →ₗ[R] R` out of a left ideal `T` *in some class* extends to `R →ₗ[R] R`.

`exists_spanIdealLift` is the single engine that transfers all three across a full-idempotent
corner: an `eRe`-linear `φ : K →ₗ[eRe] eRe` out of a left ideal `K` of `eRe` is the restriction of
an `R`-linear `ψ : R·K →ₗ[R] R`, whose range is `R·(range φ)`.  Together with
`Corner.spanIdeal_span_singleton` / `Corner.spanIdeal_fg` / `Corner.isAtom_spanIdeal` (which say
that `K ↦ R·K` preserves "principal", "f.g. range", "simple range") this reduces each `MP8`
statement to the corresponding property of `R`. -/

section IdealHomLift

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- The inclusion `eRe ↪ eR` of the corner ring into the left `eRe`-module `eR`. -/
def cornerToSub : he.Corner →ₗ[he.Corner] ↥(sub e R) where
  toFun q := ⟨q.val, mul_val he q⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cornerToSub_val (q : he.Corner) : (cornerToSub he q : R) = q.val := rfl

variable (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
include hfull

/-- **Lifting a map out of a corner ideal.**  For a *full* idempotent `e`, every `eRe`-linear map
`φ : K →ₗ[eRe] eRe` out of a left ideal `K` of `eRe` is the restriction of an `R`-linear map
`ψ : R·K →ₗ[R] R`, and `range ψ = R·(range φ)`.

The map is produced by fullness of the Morita functor `M ↦ e • M` (`functor_full`): under the
identification `e • (R·K) = K` (`spanIdealEquiv`) the composite `K →ₗ[eRe] eRe ↪ eR` is a map
between the images of `R·K` and `R`, hence comes from an `R`-linear map. -/
theorem exists_spanIdealLift (K : Ideal he.Corner) (φ : ↥K →ₗ[he.Corner] he.Corner) :
    ∃ ψ : ↥(spanIdeal he K) →ₗ[R] R,
      (∀ (q : he.Corner) (hq : q ∈ K), ψ ⟨q.val, val_mem_spanIdeal he K hq⟩ = (φ ⟨q, hq⟩).val) ∧
      LinearMap.range ψ = spanIdeal he (LinearMap.range φ) := by
  classical
  set L : ↥(sub e ↥(spanIdeal he K)) →ₗ[he.Corner] ↥(sub e R) :=
    (cornerToSub he).comp (φ.comp (spanIdealEquiv he K).toLinearMap) with hL
  obtain ⟨f, hf⟩ := (functor_full he hfull).map_surjective
    (X := ModuleCat.of R ↥(spanIdeal he K)) (Y := ModuleCat.of R R) (ModuleCat.ofHom L)
  have hsub : subMap he f.hom = L := by
    rw [← functor_map_hom, hf]; rfl
  -- the defining property: `ψ` restricted to `K` is `φ`
  have hval : ∀ (q : he.Corner) (hq : q ∈ K),
      f.hom ⟨q.val, val_mem_spanIdeal he K hq⟩ = (φ ⟨q, hq⟩).val := by
    intro q hq
    have hmem : (⟨q.val, val_mem_spanIdeal he K hq⟩ : ↥(spanIdeal he K)) ∈
        sub e ↥(spanIdeal he K) := Subtype.ext (mul_val he q)
    have := congrArg
      (fun (g : ↥(sub e ↥(spanIdeal he K)) →ₗ[he.Corner] ↥(sub e R)) =>
        ((g ⟨⟨q.val, val_mem_spanIdeal he K hq⟩, hmem⟩ : ↥(sub e R)) : R)) hsub
    exact this
  refine ⟨f.hom, hval, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, hq, rfl⟩ := hy
      rw [hval q hq]
      exact val_mem_spanIdeal he _ ⟨⟨q, hq⟩, rfl⟩
    | zero =>
      rw [show ((⟨0, Submodule.zero_mem _⟩ : ↥(spanIdeal he K))) = 0 from rfl, map_zero]
      exact Submodule.zero_mem _
    | add y z hy hz ihy ihz =>
      rw [show ((⟨y + z, Submodule.add_mem _ hy hz⟩ : ↥(spanIdeal he K)))
        = ⟨y, hy⟩ + ⟨z, hz⟩ from rfl, map_add]
      exact Submodule.add_mem _ ihy ihz
    | smul a y hy ihy =>
      rw [show ((⟨a • y, Submodule.smul_mem _ a hy⟩ : ↥(spanIdeal he K)))
        = a • ⟨y, hy⟩ from rfl, map_smul]
      exact Submodule.smul_mem _ a ihy
  · rw [spanIdeal, Ideal.span_le]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k, rfl⟩ := hp
    exact ⟨⟨k.val.val, val_mem_spanIdeal he K k.property⟩, hval k.val k.property⟩

/-- **`K ↦ R·K` preserves atoms**, i.e. it takes a simple left ideal of `eRe` to a simple left
ideal of `R`.  This is the ideal-lattice correspondence `Ideal (eRe) ≃ [⊥, Re]` (`spanIdeal` /
`cornerIdeal`) read off at atoms. -/
theorem isAtom_spanIdeal {K : Ideal he.Corner} (hK : IsAtom K) : IsAtom (spanIdeal he K) := by
  refine ⟨spanIdeal_ne_bot he hK.1, fun N hN => ?_⟩
  have hle : N ≤ Ideal.span ({e} : Set R) := le_trans hN.le (spanIdeal_le_span_self he K)
  have hcN : cornerIdeal he N ≤ K := by
    rw [← cornerIdeal_spanIdeal he K]; exact cornerIdeal_mono he hN.le
  rcases eq_or_lt_of_le hcN with heq | hlt
  · exact absurd (by rw [← spanIdeal_cornerIdeal he hfull hle, heq]) hN.ne
  · rw [← spanIdeal_cornerIdeal he hfull hle, hK.2 _ hlt, spanIdeal_bot]

end IdealHomLift

/-! ## Atoms of the ideal lattice, and the socle

`isAtom_spanIdeal` (above) sends atoms of `Ideal (eRe)` to atoms of `Ideal R`.  The three lemmas
here complete the picture in the other direction and supply the one genuinely *new* input the
socle needs: fullness forces every atom of `Ideal R` to have a companion atom **inside** `Re`.
Together they give `MP8` for `P98` (simple socle) and `P100` (nonzero socle) — see
`DartLean/Slop/RingProperties/P100/Meta.lean`. -/

section Atoms

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- **A nonzero image of a simple submodule is simple.**  If `S` is an atom of `Submodule R M` and
`f : M →ₗ[R] N` does not kill it, then `S.map f` is an atom of `Submodule R N`.  Elementary: a
submodule `T < S.map f` pulls back to `f⁻¹(T) ⊓ S`, which is `⊥` or `S` by atomicity; the second
case forces `S.map f ≤ T`, the first forces `T = ⊥`. -/
theorem _root_.DartLean.isAtom_map_of_isAtom {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {S : Submodule R M}
    (hS : IsAtom S) (h0 : S.map f ≠ ⊥) : IsAtom (S.map f) := by
  refine ⟨h0, fun T hT => ?_⟩
  rcases hS.le_iff.mp (inf_le_right : T.comap f ⊓ S ≤ S) with hb | ht
  · refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨s, hs, rfl⟩ := hT.le hx
    have hmem : s ∈ T.comap f ⊓ S := ⟨hx, hs⟩
    rw [hb, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot, hmem, map_zero]
  · refine absurd (le_antisymm hT.le ?_) hT.ne
    rw [Submodule.map_le_iff_le_comap, ← ht]
    exact inf_le_left

/-- Right multiplication by `c`, as an endomorphism of the left `R`-module `R`. -/
def rmulEnd {R : Type u} [Ring R] (c : R) : R →ₗ[R] R where
  toFun x := x * c
  map_add' _ _ := add_mul _ _ _
  map_smul' r x := mul_assoc r x c

@[simp] theorem rmulEnd_apply {R : Type u} [Ring R] (c x : R) : rmulEnd c x = x * c := rfl

variable (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
include hfull

/-- **Fullness puts an atom inside `Re`.**  If `S` is a simple left ideal of `R` and `e` is full,
then some right translate `S·(aᵢe)` of `S` is a *nonzero* left ideal contained in
`Re = Ideal.span {e}`, hence again simple.

This is the crucial step for the socle: writing `1 = ∑ᵢ aᵢ e bᵢ`, a nonzero `s ∈ S` satisfies
`s = ∑ᵢ (s aᵢ e) bᵢ`, so `s aᵢ e ≠ 0` for at least one `i`; right multiplication by `aᵢ e` is a
left `R`-linear map, so its image `S·(aᵢe)` is an atom by `isAtom_map_of_isAtom`.

(Note: the idempotence hypothesis `he` is not needed for this statement, so it does not appear in
the signature — `hfull` is the first explicit argument.) -/
theorem exists_isAtom_le_span_singleton {S : Ideal R} (hS : IsAtom S) :
    ∃ T : Ideal R, IsAtom T ∧ T ≤ Ideal.span ({e} : Set R) := by
  classical
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  obtain ⟨s, hsS, hs0⟩ := (Submodule.ne_bot_iff S).mp hS.1
  obtain ⟨i, hi⟩ : ∃ i : Fin n, s * (a i * e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hs0 ?_
    calc s = s * 1 := (mul_one s).symm
      _ = ∑ i, s * (a i * e) * b i := by
          rw [← hsum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by noncomm_ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hcon i, zero_mul]
  refine ⟨Submodule.map (rmulEnd (a i * e)) S, isAtom_map_of_isAtom _ hS ?_, ?_⟩
  · exact (Submodule.ne_bot_iff _).mpr
      ⟨s * (a i * e), Submodule.mem_map_of_mem hsS, hi⟩
  · rintro _ ⟨x, -, rfl⟩
    exact Ideal.mem_span_singleton'.2 ⟨x * a i, by rw [rmulEnd_apply, mul_assoc]⟩

/-- **Fullness puts an *isomorphic copy* of a simple left ideal inside `Re`.**  Strengthening of
`exists_isAtom_le_span_singleton`: the atom it produces is a right translate `S·c` of `S`, and
right multiplication by `c` is an `R`-linear map which, being nonzero on the simple module `S`,
is injective there.  So the atom found inside `Re` is not merely *some* atom, it is `R`-linearly
isomorphic to `S` — which is what a "minimal left ideal isomorphic to a given simple module"
statement (Kasch, `P81`) needs. -/
theorem exists_isAtom_le_span_singleton_equiv {S : Ideal R} (hS : IsAtom S) :
    ∃ T : Ideal R, IsAtom T ∧ T ≤ Ideal.span ({e} : Set R) ∧ Nonempty (↥S ≃ₗ[R] ↥T) := by
  classical
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  obtain ⟨s, hsS, hs0⟩ := (Submodule.ne_bot_iff S).mp hS.1
  obtain ⟨i, hi⟩ : ∃ i : Fin n, s * (a i * e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hs0 ?_
    calc s = s * 1 := (mul_one s).symm
      _ = ∑ i, s * (a i * e) * b i := by
          rw [← hsum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by noncomm_ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hcon i, zero_mul]
  set c : R := a i * e with hc
  set f : ↥S →ₗ[R] R := (rmulEnd c).domRestrict S with hf
  have hrange : LinearMap.range f = Submodule.map (rmulEnd c) S := LinearMap.range_domRestrict _ _
  have hne : Submodule.map (rmulEnd c) S ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨s * c, Submodule.mem_map_of_mem hsS, hi⟩
  have hSsimple : IsSimpleModule R ↥S := isSimpleModule_iff_isAtom.mpr hS
  have hker : LinearMap.ker f = ⊥ := by
    rcases hSsimple.eq_bot_or_eq_top (LinearMap.ker f) with hb | ht
    · exact hb
    · exact absurd (by rw [← hrange, LinearMap.range_eq_bot.mpr (LinearMap.ker_eq_top.mp ht)]) hne
  refine ⟨Submodule.map (rmulEnd c) S, isAtom_map_of_isAtom _ hS hne, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact Ideal.mem_span_singleton'.2 ⟨x * a i, by rw [rmulEnd_apply, hc, mul_assoc]⟩
  · exact ⟨(LinearEquiv.ofInjective f (LinearMap.ker_eq_bot.mp hker)).trans
      (LinearEquiv.ofEq _ _ hrange)⟩

/-- **`N ↦ N ∩ eRe` preserves atoms** (the converse of `isAtom_spanIdeal`): an atom of `Ideal R`
that happens to lie inside `Re` cuts out an atom of `Ideal (eRe)`.  Immediate from the lattice
correspondence `spanIdeal`/`cornerIdeal`. -/
theorem isAtom_cornerIdeal {N : Ideal R} (hN : N ≤ Ideal.span ({e} : Set R)) (h : IsAtom N) :
    IsAtom (cornerIdeal he N) := by
  refine ⟨cornerIdeal_ne_bot he hfull hN h.1, fun K hK => ?_⟩
  have h1 : spanIdeal he K ≤ N := by
    rw [← spanIdeal_cornerIdeal he hfull hN]
    exact spanIdeal_mono he hK.le
  rcases h.le_iff.mp h1 with hb | ht
  · rw [← cornerIdeal_spanIdeal he K, hb, cornerIdeal_bot]
  · exact absurd (by rw [← cornerIdeal_spanIdeal he K, ht]) hK.ne

end Atoms

/-! ## Corners and Dedekind finiteness

Direct finiteness (`a b = 1 → b a = 1`) is *not* Morita invariant — that is the whole point of
`PROP_000042` (stably finite) existing alongside it — but it **is** inherited by every corner, full
or not: the trick is to complete `a, b ∈ eRe` to `a + (1 - e)`, `b + (1 - e)` in `R`.  Combined
with `matrixDiagCornerEquiv` — matrices over `eRe` are a corner of matrices over `R`, at the
diagonal idempotent `diag(e, …, e)` — this gives `MP7` (hence `MP8`) for stable finiteness; see
`DartLean/Slop/RingProperties/P42/Meta.lean`. -/

section DedekindFinite

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- **A corner of a Dedekind-finite ring is Dedekind finite** (no fullness needed).  If
`a b = e` in `eRe` then `(a + (1-e))(b + (1-e)) = 1` in `R`, because `a(1-e) = (1-e)b = 0` and
`(1-e)² = 1-e`; direct finiteness of `R` reverses the product and the same expansion reads off
`b a = e`. -/
theorem isDedekindFiniteMonoid [IsDedekindFiniteMonoid R] :
    IsDedekindFiniteMonoid he.Corner where
  mul_eq_one_symm {a b} hab := by
    have hab' : a.val * b.val = e := congrArg Subtype.val hab
    have addComplement_mul (x y : he.Corner) :
        (x.val + (1 - e)) * (y.val + (1 - e)) = x.val * y.val + (1 - e) := by
      have hx : x.val * (1 - e) = 0 := by
        rw [mul_sub, mul_one, val_mul, sub_self]
      have hy : (1 - e) * y.val = 0 := by
        rw [sub_mul, one_mul, mul_val, sub_self]
      simp only [add_mul, mul_add, hx, hy, he.one_sub.eq, add_zero, zero_add]
    have hone : (a.val + (1 - e)) * (b.val + (1 - e)) = 1 := by
      rw [addComplement_mul, hab', add_sub_cancel]
    have hrev := mul_eq_one_symm hone
    rw [addComplement_mul] at hrev
    have hba : b.val * a.val = e := by simpa using eq_sub_of_add_eq hrev
    exact Subtype.ext hba

include he in
/-- `diag(e, …, e)` is an idempotent of `Mₙ(R)` whenever `e` is one of `R`. -/
theorem diagonalIdem (n : ℕ) :
    IsIdempotentElem (Matrix.diagonal (fun _ : Fin n => e)) := by
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => he.eq)

/-- The coercion `eRe ↪ R`, as an additive monoid hom (so that `map_sum` applies to the entries of
a matrix product). -/
def valAddHom : he.Corner →+ R where
  toFun q := q.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **`Mₙ(eRe) ≃+* diag(e)·Mₙ(R)·diag(e)`.**  Matrices over the corner ring are exactly the corner
of the matrix ring at the diagonal idempotent: `diag(e) M diag(e)` has entries `e Mᵢⱼ e`.  This is
the ingredient that turns the (non-Morita-invariant) direct finiteness of `Mₙ(R)` into stable
finiteness of `eRe`. -/
def matrixDiagCornerEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) he.Corner ≃+* (diagonalIdem he n).Corner where
  toFun N := ⟨Matrix.of fun i j => (N i j).val,
    (Subsemigroup.mem_corner_iff (diagonalIdem he n)).2
      ⟨by ext i j; rw [Matrix.diagonal_mul]; exact mul_val he (N i j),
       by ext i j; rw [Matrix.mul_diagonal]; exact val_mul he (N i j)⟩⟩
  invFun M := Matrix.of fun i j =>
    ⟨M.val i j, (Subsemigroup.mem_corner_iff he).2
      ⟨by
        have h := ((Subsemigroup.mem_corner_iff (diagonalIdem he n)).1 M.property).1
        have := congrFun (congrFun h i) j
        rwa [Matrix.diagonal_mul] at this,
       by
        have h := ((Subsemigroup.mem_corner_iff (diagonalIdem he n)).1 M.property).2
        have := congrFun (congrFun h i) j
        rwa [Matrix.mul_diagonal] at this⟩⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_add' N N' := rfl
  map_mul' N N' := by
    refine Subtype.ext ?_
    ext i j
    change ((N * N') i j).val = ∑ k, (N i k).val * (N' k j).val
    rw [Matrix.mul_apply]
    exact map_sum (valAddHom he) _ _

end DedekindFinite

/-! ## The center of a full corner: `Z(R) ≃+* Z(eRe)`

For a **full** idempotent `e`, right multiplication by `e` is a ring isomorphism from the center of
`R` onto the center of `eRe`, with inverse `c ↦ ∑ᵢ aᵢ c bᵢ` computed from any fullness witness
`1 = ∑ᵢ aᵢ e bᵢ`.  This is the elementary form of "Morita equivalent rings have isomorphic
centers" (Lam, *Lectures on Modules and Rings*, GTM 189, (18.42); Anderson–Fuller,
*Rings and Categories of Modules*, GTM 13, §21).  It gives `MP8` for `P38` (directly
irreducible), and is reusable for `MP10`-style questions in the other direction. -/

section Center

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

include he in
/-- For a central `z`, the element `z e` lies in the corner `eRe`. -/
theorem center_mul_mem_corner {z : R} (hz : ∀ g : R, g * z = z * g) :
    z * e ∈ Subsemigroup.corner e :=
  (Subsemigroup.mem_corner_iff he).2
    ⟨by rw [← mul_assoc, hz e, mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩

/-- For a central `z`, the element `z e` is central in `eRe`. -/
theorem center_mul_central {z : R} (hz : ∀ g : R, g * z = z * g) (q : he.Corner) :
    q.val * (z * e) = (z * e) * q.val := by
  calc q.val * (z * e) = (q.val * z) * e := (mul_assoc _ _ _).symm
    _ = (z * q.val) * e := by rw [hz]
    _ = z * (q.val * e) := mul_assoc _ _ _
    _ = z * q.val := by rw [val_mul he q]
    _ = z * (e * q.val) := by rw [mul_val he q]
    _ = (z * e) * q.val := (mul_assoc _ _ _).symm

/-- **`z ↦ z e`, the ring hom `Z(R) →+* Z(eRe)`** (no fullness needed for it to be well defined;
fullness is what makes it bijective — see `centerEquiv`). -/
def centerHom : Subring.center R →+* Subring.center he.Corner where
  toFun z := ⟨⟨z.val * e, center_mul_mem_corner he (Subring.mem_center_iff.1 z.property)⟩,
    Subring.mem_center_iff.2 fun q =>
      Subtype.ext (center_mul_central he (Subring.mem_center_iff.1 z.property) q)⟩
  map_one' := Subtype.ext (Subtype.ext (one_mul e))
  map_zero' := Subtype.ext (Subtype.ext (zero_mul e))
  map_add' z z' := Subtype.ext (Subtype.ext (add_mul z.val z'.val e))
  map_mul' z z' := Subtype.ext (Subtype.ext (by
    have hz' := Subring.mem_center_iff.1 z'.property e
    symm
    calc (z.val * e) * (z'.val * e) = z.val * (e * z'.val) * e := by simp only [mul_assoc]
      _ = z.val * (z'.val * e) * e := by rw [hz']
      _ = z.val * z'.val * (e * e) := by noncomm_ring
      _ = z.val * z'.val * e := by rw [he.eq]))

@[simp] theorem centerHom_val (z : Subring.center R) : ((centerHom he z).val).val = z.val * e := rfl

variable (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
include hfull

/-- **`centerHom` is injective for a full idempotent**: a central `z` is recovered from `z e` as
`z = z · 1 = ∑ᵢ aᵢ (z e) bᵢ`. -/
theorem centerHom_injective : Function.Injective (centerHom he) := by
  classical
  intro z z' h
  have hval : z.val * e = z'.val * e :=
    congrArg (fun w : Subring.center he.Corner => (w.val).val) h
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  have key : ∀ w : Subring.center R, w.val = ∑ i, a i * (w.val * e) * b i := by
    intro w
    have hw := Subring.mem_center_iff.1 w.property
    calc w.val = w.val * 1 := (mul_one _).symm
      _ = ∑ i, w.val * (a i * e * b i) := by rw [← hsum, Finset.mul_sum]
      _ = ∑ i, a i * (w.val * e) * b i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc w.val * (a i * e * b i) = (w.val * a i) * e * b i := by simp only [mul_assoc]
            _ = (a i * w.val) * e * b i := by rw [hw (a i)]
            _ = a i * (w.val * e) * b i := by noncomm_ring
  exact Subtype.ext (by rw [key z, key z', hval])

/-- **`centerHom` is surjective for a full idempotent.**  Given `c` central in `eRe`, the element
`z = ∑ᵢ aᵢ c bᵢ` is central in `R`: both `g z` and `z g` expand — after inserting
`1 = ∑ aⱼ e bⱼ` on the appropriate side — to the same double sum
`∑ᵢ∑ⱼ aᵢ (e bᵢ g aⱼ e) c bⱼ`, using only that `c` commutes with every `e y e`.  And `z e = c`
by the same trick with `g = e`. -/
theorem centerHom_surjective : Function.Surjective (centerHom he) := by
  classical
  rintro ⟨⟨x, hxmem⟩, hxcen⟩
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  have hex : e * x = x := ((Subsemigroup.mem_corner_iff he).1 hxmem).1
  have hxe : x * e = x := ((Subsemigroup.mem_corner_iff he).1 hxmem).2
  -- `x` commutes with every element of `eRe`
  have hcen : ∀ y : R, x * (e * y * e) = (e * y * e) * x := fun y =>
    (congrArg (fun t : he.Corner => t.val) (Subring.mem_center_iff.1 hxcen (proj he y))).symm
  have hkey : ∀ y : R, x * y * e = (e * y * e) * x := by
    intro y
    have h : x * (e * y * e) = x * y * e := by
      calc x * (e * y * e) = (x * e) * (y * e) := by simp only [mul_assoc]
        _ = x * (y * e) := by rw [hxe]
        _ = x * y * e := by noncomm_ring
    rw [← h, hcen y]
  have hzc : ∀ g : R, g * (∑ i, a i * x * b i) = (∑ i, a i * x * b i) * g := by
    intro g
    have hA : g * (∑ i, a i * x * b i)
        = ∑ j, ∑ i, a i * (e * (b i * g * a j) * e) * x * b j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc g * (a j * x * b j) = ((∑ i, a i * e * b i) * g) * (a j * x * b j) := by
            rw [hsum, one_mul]
        _ = ∑ i, (a i * e * b i * g) * (a j * x * b j) := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ i, a i * (e * (b i * g * a j) * e) * x * b j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            calc (a i * e * b i * g) * (a j * x * b j)
                = a i * (e * (b i * g * a j)) * (e * x) * b j := by rw [hex]; noncomm_ring
              _ = a i * (e * (b i * g * a j) * e) * x * b j := by simp only [mul_assoc]
    have hB : (∑ i, a i * x * b i) * g
        = ∑ i, ∑ j, a i * (e * (b i * g * a j) * e) * x * b j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc (a i * x * b i) * g = ((a i * x * b i) * g) * (∑ j, a j * e * b j) := by
            rw [hsum, mul_one]
        _ = ∑ j, ((a i * x * b i) * g) * (a j * e * b j) := by rw [Finset.mul_sum]
        _ = ∑ j, a i * (e * (b i * g * a j) * e) * x * b j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            calc ((a i * x * b i) * g) * (a j * e * b j)
                = a i * (x * (b i * g * a j) * e) * b j := by noncomm_ring
              _ = a i * ((e * (b i * g * a j) * e) * x) * b j := by rw [hkey]
              _ = a i * (e * (b i * g * a j) * e) * x * b j := by simp only [mul_assoc]
    rw [hA, hB, Finset.sum_comm]
  refine ⟨⟨∑ i, a i * x * b i, Subring.mem_center_iff.2 hzc⟩, ?_⟩
  refine Subtype.ext (Subtype.ext ?_)
  change (∑ i, a i * x * b i) * e = x
  have h1 : (∑ i, a i * x * b i) * e = e * (∑ i, a i * x * b i) := (hzc e).symm
  rw [h1, Finset.mul_sum]
  calc ∑ i, e * (a i * x * b i) = ∑ i, x * (a i * e * b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc e * (a i * x * b i) = (e * a i) * (e * x) * b i := by rw [hex]; noncomm_ring
          _ = (e * a i * e) * x * b i := by simp only [mul_assoc]
          _ = (x * a i * e) * b i := by rw [← hkey (a i)]
          _ = x * (a i * e * b i) := by noncomm_ring
    _ = x * ∑ i, a i * e * b i := by rw [Finset.mul_sum]
    _ = x := by rw [hsum, mul_one]

/-- **`Z(R) ≃+* Z(eRe)` for a full idempotent `e`** — right multiplication by `e`.  The
elementary form of "Morita equivalent rings have isomorphic centers". -/
noncomputable def centerEquiv : Subring.center R ≃+* Subring.center he.Corner :=
  RingEquiv.ofBijective (centerHom he)
    ⟨centerHom_injective he hfull, centerHom_surjective he hfull⟩

end Center

/-! ## Units and annihilators across a corner: the Peirce completion `x ↦ x + (1 - e)`

For `x ∈ eRe` the element `t := x + (1 - e)` of `R` acts as `x` on `Re` and as the identity on
`R(1-e)`; it satisfies `e * t = t * e = x`.  This is the standard device for turning a statement
about elements of the corner into one about elements of `R` (it already appears, ad hoc, in
`Corner.isDedekindFiniteMonoid` above).  Two transfers, in opposite directions:

* `Corner.isUnit_of_isUnit_addOneSub` — **no fullness needed**: if `t` is a unit of `R` then `x`
  is a unit of `eRe`.  Since `e` commutes with `t` it commutes with `t⁻¹`, and `e t⁻¹ e` inverts
  `x` in `eRe`.
* `Corner.eq_zero_of_mul_addOneSub_eq_zero` — **fullness is needed**: if `x` has zero left
  annihilator *in `eRe`*, then `t` has zero left annihilator *in `R`*.  From `y t = 0` one gets
  `y x = 0` and `y e = y`, so each truncation `e bᵢ y` lies in `eRe` and kills `x`, hence vanishes;
  `1 = ∑ᵢ aᵢ e bᵢ` then reconstitutes `y = ∑ᵢ aᵢ (e bᵢ y) = 0`.  For a general idempotent this step
  fails — the `eRe`-annihilator hypothesis only ever sees the truncations of `y`, and without
  fullness they do not determine `y`.

Together they give `MP8` for co-Hopfian rings (`PROP_000083`,
`DartLean/Slop/RingProperties/P83/Meta.lean`): a left-annihilator-free element of `eRe` is
completed to a left-annihilator-free element of `R`, made a unit there, and truncated back. -/

section UnitLift

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- The **Peirce completion** `x + (1 - e) ∈ R` of an element `x` of the corner `eRe`. -/
def addOneSub (q : he.Corner) : R := q.val + (1 - e)

@[simp] theorem e_mul_addOneSub (q : he.Corner) : e * addOneSub he q = q.val := by
  rw [addOneSub, mul_add, mul_val he q, mul_sub, mul_one, he.eq, sub_self, add_zero]

@[simp] theorem addOneSub_mul_e (q : he.Corner) : addOneSub he q * e = q.val := by
  rw [addOneSub, add_mul, val_mul he q, sub_mul, one_mul, he.eq, sub_self, add_zero]

/-- **A unit completion truncates back to a unit of the corner** (no fullness needed). -/
theorem isUnit_of_isUnit_addOneSub {q : he.Corner} (h : IsUnit (addOneSub he q)) : IsUnit q := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨u, ht1, ht2⟩ : ∃ u : R, addOneSub he q * u = 1 ∧ u * addOneSub he q = 1 :=
    ⟨((v⁻¹ : Rˣ) : R), by rw [← hv]; exact v.mul_inv, by rw [← hv]; exact v.inv_mul⟩
  -- `e` commutes with `t`, hence with `u = t⁻¹`.
  have hcomm : e * u = u * e := by
    calc e * u = (u * addOneSub he q) * e * u := by rw [ht2, one_mul]
      _ = u * (addOneSub he q * e) * u := by noncomm_ring
      _ = u * (e * addOneSub he q) * u := by rw [addOneSub_mul_e, e_mul_addOneSub]
      _ = u * e * (addOneSub he q * u) := by noncomm_ring
      _ = u * e := by rw [ht1, mul_one]
  refine ⟨⟨q, proj he u, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change q.val * (e * u * e) = e
    rw [← addOneSub_mul_e he q]
    calc
      addOneSub he q * e * (e * u * e) = addOneSub he q * (e * e) * u * e := by
        simp only [mul_assoc]
      _ = addOneSub he q * (e * u) * e := by rw [he.eq]; noncomm_ring
      _ = addOneSub he q * (u * e) * e := by rw [hcomm]
      _ = addOneSub he q * u * (e * e) := by noncomm_ring
      _ = e := by rw [he.eq, ht1, one_mul]
  · change e * u * e * q.val = e
    rw [← e_mul_addOneSub he q]
    calc
      e * u * e * (e * addOneSub he q) = e * u * (e * e) * addOneSub he q := by
        simp only [mul_assoc]
      _ = e * (u * e) * addOneSub he q := by rw [he.eq]; noncomm_ring
      _ = e * (e * u) * addOneSub he q := by rw [hcomm]
      _ = e * e * (u * addOneSub he q) := by noncomm_ring
      _ = e := by rw [he.eq, ht2, mul_one]

/-- **The left annihilator of the completion is zero as soon as the corner's is** — this is where
fullness enters. -/
theorem eq_zero_of_mul_addOneSub_eq_zero (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)
    {q : he.Corner} (hq : ∀ p : he.Corner, p * q = 0 → p = 0) {y : R}
    (hy : y * addOneSub he q = 0) : y = 0 := by
  classical
  have hyx : y * q.val = 0 := by
    rw [← addOneSub_mul_e he q, ← mul_assoc, hy, zero_mul]
  have hye : y * e = y := by
    have hsplit : y * addOneSub he q = y * q.val + (y - y * e) := by
      rw [addOneSub, mul_add, mul_sub, mul_one]
    rw [hy, hyx, zero_add] at hsplit
    exact (sub_eq_zero.1 hsplit.symm).symm
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  have hmem : ∀ i : Fin n, e * b i * y ∈ Subsemigroup.corner e := fun i =>
    (Subsemigroup.mem_corner_iff he).2
      ⟨by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, hye]⟩
  have hzero : ∀ i : Fin n, e * b i * y = 0 := fun i =>
    congrArg Subtype.val
      (hq ⟨e * b i * y, hmem i⟩
        (Subtype.ext (show (e * b i * y) * q.val = 0 by rw [mul_assoc, hyx, mul_zero])))
  calc y = (∑ i, a i * e * b i) * y := by rw [hsum, one_mul]
    _ = ∑ i, a i * (e * b i * y) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by noncomm_ring
    _ = 0 := by simp [hzero]

end UnitLift

/-! ## Annihilators across a corner

Two elementary transfers, **neither of which needs fullness**, so the metaproperties they power
come out at `MP7` strength rather than merely `MP8`.

`Corner.preimage_leftAnnihilator` / `Corner.image_subset_rightAnnihilator_image_leftAnnihilator`
are the corner analogues of `Subring.preimage_leftAnnihilator` /
`Subring.image_subset_rightAnnihilator_image_leftAnnihilator`
    (`DartLean/Slop/Annihilators/Annihilator.lean`).
A corner `eRe` is *not* a subring of `R` (its identity is `e`, not `1`), but the two lemmas only
ever use that multiplication and `0` are inherited, which they are.  Together they let a chain of
*intrinsic* left annihilators of `eRe` be replaced by the chain of genuine left annihilators
`l_R(r_R(eRe-image))` of `R` — the same double-annihilator device the `MP3` proofs for `P89` /
`P90` use for subrings.  This gives `MP7` (hence `MP8`) for `P89`, `P90` and the annihilator
half of `P86` (Goldie).
-/

section CornerAnnihilator

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- **The left annihilator of `X ⊆ eRe` computed intrinsically in the corner ring is the trace on
`eRe` of the left annihilator computed in `R`.**  Corner analogue of
`Subring.preimage_leftAnnihilator`; no fullness, no idempotence beyond what `he.Corner` needs. -/
theorem preimage_leftAnnihilator (X : Set he.Corner) :
    (Subtype.val : he.Corner → R) ⁻¹' (leftAnnihilator ((Subtype.val : he.Corner → R) '' X)) =
      (leftAnnihilator X : Set he.Corner) := by
  ext a
  refine ⟨fun h x hx => Subtype.ext (h _ ⟨x, hx, rfl⟩), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩
  exact congrArg Subtype.val (h x hx)

/-- If `X ⊆ eRe`, then `X`'s image in `R` right-annihilates the image of the intrinsic left
annihilator `l_{eRe}(X)`.  Corner analogue of
`Subring.image_subset_rightAnnihilator_image_leftAnnihilator`. -/
theorem image_subset_rightAnnihilator_image_leftAnnihilator (X : Set he.Corner) :
    (Subtype.val : he.Corner → R) '' X ⊆
      (rightAnnihilator ((Subtype.val : he.Corner → R) ''
        (leftAnnihilator X : Set he.Corner)) : Set R) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩
  exact congrArg Subtype.val (ha x hx)

end CornerAnnihilator

section SubCongr

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)
variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **An `R`-linear isomorphism induces an `eRe`-linear isomorphism of the `e`-parts.**  This is
`Corner.functor he` applied to an isomorphism, spelled without category theory (and without
fullness). -/
def subCongr (f : M ≃ₗ[R] N) : ↥(sub e M) ≃ₗ[he.Corner] ↥(sub e N) where
  __ := subMap he (f : M →ₗ[R] N)
  invFun := subMap he (f.symm : N →ₗ[R] M)
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

@[simp] theorem subCongr_val (f : M ≃ₗ[R] N) (m : ↥(sub e M)) :
    ((subCongr he f m : ↥(sub e N)) : N) = f (m : M) := rfl

end SubCongr

end Corner

/-- **Generic bridge: `MP1` (Morita invariance) implies `MP8` (full corners).**  A full-idempotent
corner is Morita equivalent to the ring (`Corner.corner_isMoritaEquivalent`, Morita II), so any
Morita-invariant property is inherited by every full corner.

This is the missing fourth member of the bridge family in `DartLean/RingMetaProperty.lean`
(`MP2_of_MP1`, `MP5_of_MP6`, `MP10_of_MP3`, `MP8_of_MP7`); it lives here rather than there
because it needs the full Morita II development.  Together with the existing
`MP1_of_MP2_and_MP8` (`DartLean/Slop/Matrix/Morita.lean`) it says `MP1 ↔ MP2 ∧ MP8`. -/
theorem MP8_of_MP1 {P : RingProperty} (h : MP1 P) : MP8 P := by
  dsimp [MP1, MP8] at h ⊢
  intro R _ e he hfull hP
  exact h (Corner.corner_isMoritaEquivalent he hfull) hP

end DartLean
