/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.Annihilator
public import LeanPool.Dart.Proofs.Injectivity.Essential
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.RingTheory.Nilpotent.Basic
public import LeanPool.Dart.Proofs.Radicals.JacobsonQuasiRegular

/-! # The singular submodule and the left singular ideal

This file develops the singular-submodule theory (on top of the essential-submodule theory of
`DartLean/Slop/Injectivity/Essential.lean`), once, for the whole formalization.

For a left `R`-module `M`, the **singular submodule** is
`Z(M) = {m : M | ann(m) is an essential left ideal of R}`,
where `ann(m) = {r : R | r • m = 0}` is `elemAnnihilator` from
`DartLean/Slop/Annihilators/Annihilator.lean`. Instantiated at `M = R` — where
`ann(x) = l(x) = leftAnnihilator {x}` — it is the **left singular ideal** `Z(_R R)`, which is in
addition closed under right multiplication and so is a *two-sided* ideal (`singularIdeal`).

Per this project's left-handed convention everything is stated on the left:
`Ideal R = Submodule R R` is Mathlib's lattice of *left* ideals.

Contents:

* `singularSubmodule R M` / `singularIdeal R` — `Z(M)` and `Z(_R R)`.
* `IsLeftNonsingular` — `Z(_R R) = 0`, the predicate underlying DART's `PROP_000073`, together
  with the ring-isomorphism transport (`isEssential_leftAnnihilator_congr`) that its
  `well_defined` field needs.
* `exists_forall_mul_mul_eq_of_disjoint` — Baer's criterion in the form all the self-injective
  arguments below use it.
* **Utumi's theorem** `Z(_R R) = J(R)` for a left self-injective ring (Lam, *Lectures on Modules
  and Rings*, 13.2(1)), elementwise in both directions, plus the "Utumi core"
  `exists_isEssential_leftAnnihilator_sub` behind it.
* `isLeftNonsingular_of_isReduced` — reduced rings are left nonsingular (Lam 7.7).
* `isLeftNonsingular_of_isSemisimpleRing` — semisimple rings are left nonsingular, via
  `eq_top_of_isEssential_of_isSemisimpleRing` (an essential left ideal of a semisimple ring is
  everything).
* **Mewborn–Winton** (Lam 7.15): over a left Noetherian ring the singular ideal is nilpotent.
-/

@[expose] public section

namespace DartLean

universe u



/-! ### The singular submodule -/

section SingularSubmodule

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The **singular submodule** `Z(M) = {m : M | ann(m) is essential in _R R}`.

That this is a submodule is the first real fact of the theory: closure under addition is
`essential_inf`, and closure under scalars is `essential_comap` applied to right multiplication
(`elemAnnihilator_smul`). -/
def singularSubmodule (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {m : M | IsEssential (elemAnnihilator R m)}
  zero_mem' := by simpa using isEssential_top (R := R) (M := R)
  add_mem' {a b} ha hb :=
    IsEssential.mono (inf_le_elemAnnihilator_add a b) (essential_inf ha hb)
  smul_mem' c m hm := by
    rw [Set.mem_ofPred_eq, elemAnnihilator_smul]
    exact essential_comap _ hm

@[simp] theorem mem_singularSubmodule {m : M} :
    m ∈ singularSubmodule R M ↔ IsEssential (elemAnnihilator R m) := Iff.rfl

/-- Membership in the singular submodule of `R` itself, phrased with left annihilators. -/
theorem mem_singularSubmodule_self {R : Type*} [Ring R] {x : R} :
    x ∈ singularSubmodule R R ↔ IsEssential (leftAnnihilator {x}) := by
  rw [mem_singularSubmodule, elemAnnihilator_eq_leftAnnihilator]

end SingularSubmodule

/-! ### The left singular ideal -/

section SingularIdeal

variable {R : Type*} [Ring R]

/-- **The left singular ideal `Z(_R R) = {x : R | l(x) is essential}` is two-sided.**

Bundled as a `TwoSidedIdeal R` (rather than only as `singularSubmodule R R`) so that the
`TwoSidedIdeal`/`IsSimpleRing` API applies to it directly, as in `T571`. The left-ideal
structure is `singularSubmodule R R`; closure under right multiplication is
`leftAnnihilator_singleton_le_mul_right`. -/
def singularIdeal (R : Type*) [Ring R] : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (singularSubmodule R R)
    (singularSubmodule R R).zero_mem
    (fun ha hb => (singularSubmodule R R).add_mem ha hb)
    (fun ha => (singularSubmodule R R).neg_mem ha)
    (fun {x _} hy => (singularSubmodule R R).smul_mem x hy)
    (fun {x r} hx => mem_singularSubmodule_self.mpr
      (IsEssential.mono (leftAnnihilator_singleton_le_mul_right x r)
        (mem_singularSubmodule_self.mp hx)))

@[simp] theorem mem_singularIdeal {x : R} :
    x ∈ singularIdeal R ↔ IsEssential (leftAnnihilator {x}) := by
  rw [singularIdeal, TwoSidedIdeal.mem_mk']
  exact mem_singularSubmodule_self

theorem coe_singularIdeal (R : Type*) [Ring R] :
    (singularIdeal R : Set R) = (singularSubmodule R R : Set R) := by
  ext x; simpa using mem_singularSubmodule_self.symm

/-- The left singular ideal is closed under **left** multiplication: if `l(z)` is essential then
so is `l(s * z)`, because `l(s * z)` is the preimage of `l(z)` under right multiplication by `s`
(`leftAnnihilator_singleton_mul`, `essential_comap`). -/
theorem isEssential_leftAnnihilator_mul {z : R} (hz : IsEssential (leftAnnihilator {z}))
    (s : R) : IsEssential (leftAnnihilator {s * z}) := by
  rw [leftAnnihilator_singleton_mul]
  exact essential_comap _ hz

/-- The left singular ideal is closed under **right** multiplication: `l(z) ≤ l(z * r)`. -/
theorem isEssential_leftAnnihilator_mul_right {z : R} (hz : IsEssential (leftAnnihilator {z}))
    (r : R) : IsEssential (leftAnnihilator {z * r}) :=
  IsEssential.mono (leftAnnihilator_singleton_le_mul_right z r) hz

/-- `R` is **left nonsingular**: its left singular ideal vanishes, i.e. the only element with an
essential left annihilator is `0`. This is the predicate behind DART's `PROP_000073`. -/
def IsLeftNonsingular (R : Type*) [Ring R] : Prop :=
  ∀ x : R, IsEssential (leftAnnihilator {x}) → x = 0

theorem isLeftNonsingular_iff_singularIdeal_eq_bot :
    IsLeftNonsingular R ↔ singularIdeal R = ⊥ := by
  constructor
  · intro h
    refine SetLike.ext fun x => ⟨fun hx => (TwoSidedIdeal.mem_bot _).mpr (h x (by simpa using hx)),
      fun hx => ?_⟩
    rw [(TwoSidedIdeal.mem_bot _).mp hx, mem_singularIdeal, leftAnnihilator_singleton_zero]
    exact isEssential_top
  · intro h x hx
    exact (TwoSidedIdeal.mem_bot _).mp (h ▸ mem_singularIdeal.mpr hx)

theorem isLeftNonsingular_iff_singularSubmodule_eq_bot :
    IsLeftNonsingular R ↔ singularSubmodule R R = ⊥ := by
  refine ⟨fun h => eq_bot_iff.mpr fun x hx => ?_, fun h x hx => ?_⟩
  · simpa using h x (mem_singularSubmodule_self.mp hx)
  · have hmem : x ∈ singularSubmodule R R := mem_singularSubmodule_self.mpr hx
    rw [h] at hmem
    simpa using hmem

/-- Having an essential left annihilator transports along a ring isomorphism: `φ`'s induced order
isomorphism of left-ideal lattices carries `l(φ x)` to `l(x)` (`comap_leftAnnihilator`), and
essentiality only depends on that lattice (`IsEssential.orderIso`). -/
theorem isEssential_leftAnnihilator_congr {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S)
    (x : R) : IsEssential (leftAnnihilator {φ x}) ↔ IsEssential (leftAnnihilator {x}) := by
  have key : ∀ {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S) (x : R),
      IsEssential (leftAnnihilator {φ x}) → IsEssential (leftAnnihilator {x}) := by
    intro R S _ _ φ x h
    have h' := h.orderIso φ.idealComapOrderIso
    rwa [comap_leftAnnihilator, Set.image_singleton, φ.symm_apply_apply] at h'
  exact ⟨key φ x, fun h => key φ.symm (φ x) (by rwa [φ.symm_apply_apply])⟩

end SingularIdeal

/-! ### Reduced rings are left nonsingular -/

section Reduced

variable {R : Type*} [Ring R]

/-- In a reduced ring `a * b = 0` implies `b * a = 0`: `(b * a) ^ 2 = b * (a * b) * a = 0`, so
`b * a` is nilpotent, hence zero. -/
theorem IsReduced.mul_eq_zero_comm (hred : IsReduced R) {a b : R} (h : a * b = 0) : b * a = 0 := by
  refine hred.eq_zero _ ⟨2, ?_⟩
  rw [pow_two, mul_assoc, ← mul_assoc a b a, h, zero_mul, mul_zero]

/-- **A reduced ring is left nonsingular** (Lam, *Lectures on Modules and Rings*, 7.7): the left
annihilator `l(x)` always meets `R * x` trivially, so an essential `l(x)` forces `R * x = 0`.

Indeed if `y = r * x` satisfies `y * x = 0`, then reducedness turns that into `x * y = 0`
(`IsReduced.mul_eq_zero_comm`), whence `y ^ 2 = r * (x * y) = 0` and `y = 0`.

This is the whole content of DART's `LOG_000043` (`T43`), and the reverse direction of
`LOG_000224` (`T224`). -/
theorem isLeftNonsingular_of_isReduced (hred : IsReduced R) : IsLeftNonsingular R := by
  intro x hx
  have hinf : leftAnnihilator {x} ⊓ Ideal.span {x} = ⊥ := by
    rw [eq_bot_iff]
    rintro y hy
    rw [Submodule.mem_inf] at hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [mem_leftAnnihilator_singleton] at hy1
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy2
    rw [smul_eq_mul] at hy1 ⊢
    -- `x * (r * x) = 0` by reducedness, hence `(r * x) ^ 2 = r * (x * (r * x)) = 0`.
    have hxy : x * (r * x) = 0 := IsReduced.mul_eq_zero_comm hred hy1
    have : (r * x) * (r * x) = 0 := by rw [mul_assoc, hxy, mul_zero]
    simpa using hred.eq_zero _ ⟨2, by rwa [pow_two]⟩
  by_contra hx0
  refine hx (Ideal.span {x}) (fun hcon => hx0 ?_) hinf
  have : x ∈ Ideal.span ({x} : Set R) := Ideal.subset_span rfl
  rw [hcon] at this
  simpa using this

end Reduced

/-! ### Semisimple rings are left nonsingular -/

section Semisimple

/-- In a semisimple ring an essential left ideal is everything: every left ideal is a direct
summand, so an essential one has zero complement. -/
theorem eq_top_of_isEssential_of_isSemisimpleRing {R : Type*} [Ring R] [IsSemisimpleRing R]
    {I : Ideal R} (hI : IsEssential I) : I = ⊤ := by
  obtain ⟨J, hJ⟩ := exists_isCompl I
  have hJ0 : J = ⊥ := by
    by_contra hJ0
    exact hI J hJ0 hJ.inf_eq_bot
  rw [← top_le_iff, ← hJ.sup_eq_top, hJ0, sup_bot_eq]

/-- **A semisimple ring is left nonsingular.**  An essential `l(x)` is all of `R`
(`eq_top_of_isEssential_of_isSemisimpleRing`), and `l(x) = R` forces `x = 1 * x = 0`. -/
theorem isLeftNonsingular_of_isSemisimpleRing {R : Type*} [Ring R] [IsSemisimpleRing R] :
    IsLeftNonsingular R := by
  intro x hx
  have htop := eq_top_of_isEssential_of_isSemisimpleRing hx
  have : (1 : R) ∈ leftAnnihilator ({x} : Set R) := by rw [htop]; trivial
  simpa using mem_leftAnnihilator_singleton.mp this

end Semisimple

/-! ### Baer's criterion, elementwise

Every self-injective argument below (and in `T219`/`T220`) uses left self-injectivity in exactly
one way: an `R`-linear map defined on a left ideal is the restriction of right multiplication by
a single ring element. -/

section Baer

variable {R : Type*} [Ring R]

/-- **Baer's criterion, elementwise**: in a left self-injective ring, every `R`-linear map from a
left ideal `L` to `R` is right multiplication by a single element `b`. -/
theorem exists_forall_eq_mul_of_injective (inj : Module.Injective R R) (L : Ideal R)
    (f : L →ₗ[R] R) : ∃ b : R, ∀ (l : R) (hl : l ∈ L), f ⟨l, hl⟩ = l * b := by
  obtain ⟨g, hg⟩ := Module.Baer.of_injective inj L f
  refine ⟨g 1, fun l hl => ?_⟩
  have hval : g l = l * g 1 := by simpa [smul_eq_mul] using g.map_smul l (1 : R)
  rw [← hg l hl, hval]

/-- The engine of the Johnson/Utumi arguments: in a left self-injective ring, if right
multiplication by `a` is injective on a left ideal `C` (equivalently `l(a) ⊓ C = ⊥`), then it has
a *ring-element* inverse on `C` — there is `b` with `c * a * b = c` for every `c ∈ C`.

Right multiplication by `a` identifies `C` with the left ideal `C * a`; the inverse
`C * a → C ↪ R` is `R`-linear, and left self-injectivity extends it to right multiplication by
some `b` (`exists_forall_eq_mul_of_injective`). -/
theorem exists_forall_mul_mul_eq_of_disjoint (inj : Module.Injective R R) {a : R} {C : Ideal R}
    (hdisj : Disjoint (leftAnnihilator {a}) C) : ∃ b : R, ∀ c ∈ C, c * a * b = c := by
  have hinj' : Function.Injective ((LinearMap.mulRight R a).domRestrict C) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨c, hc⟩ hker
    have hca : c * a = 0 := by simpa [LinearMap.domRestrict] using hker
    have : c = 0 := by
      simpa using hdisj.le_bot ⟨mem_leftAnnihilator_singleton.mpr hca, hc⟩
    simpa [Submodule.mem_bot, Subtype.ext_iff] using this
  obtain ⟨b, hb⟩ := exists_forall_eq_mul_of_injective inj
    (LinearMap.range ((LinearMap.mulRight R a).domRestrict C))
    (C.subtype ∘ₗ (LinearEquiv.ofInjective ((LinearMap.mulRight R a).domRestrict C)
      hinj').symm.toLinearMap)
  refine ⟨b, fun c hc => ?_⟩
  have hmem : c * a ∈ LinearMap.range ((LinearMap.mulRight R a).domRestrict C) := ⟨⟨c, hc⟩, rfl⟩
  have h1 := hb (c * a) hmem
  have h2 : (LinearEquiv.ofInjective ((LinearMap.mulRight R a).domRestrict C)
      hinj').symm ⟨c * a, hmem⟩ = (⟨c, hc⟩ : C) := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp)
  simpa [h2] using h1.symm

end Baer

/-! ### Utumi's theorem: `Z(_R R) = J(R)` for a left self-injective ring -/

section Utumi

variable {R : Type*} [Ring R]

/-- The **Utumi core**: in a left self-injective ring, for every `a` there is `x` such that
`a - a * x * a` lies in the left singular ideal, i.e. has an *essential* left annihilator.

Choose (Zorn) a left ideal `C` maximal disjoint from `l(a)`, so `l(a) ⊕ C` is essential
(`exists_disjoint_sup_essential`), and let `b` invert right multiplication by `a` on `C`
(`exists_forall_mul_mul_eq_of_disjoint`). Then all of `l(a) ⊔ C` kills `a - a * b * a` on the
left.

Adding left nonsingularity to this gives von Neumann regularity (`T219`); adding nothing but
`Z ⊆ J` gives that `R ⧸ J(R)` is von Neumann regular, which is the Faith/quasi-Frobenius route
in `P19`. -/
theorem exists_isEssential_leftAnnihilator_sub (inj : Module.Injective R R) (a : R) :
    ∃ x : R, IsEssential (leftAnnihilator {a - a * x * a}) := by
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential (leftAnnihilator (R := R) {a})
  obtain ⟨b, hb⟩ := exists_forall_mul_mul_eq_of_disjoint inj hdisj
  refine ⟨b, IsEssential.mono (N := leftAnnihilator (R := R) {a} ⊔ C) ?_ hess⟩
  rw [sup_le_iff]
  refine ⟨fun y hy => mem_leftAnnihilator_singleton.mpr ?_,
    fun c hc => mem_leftAnnihilator_singleton.mpr ?_⟩
  · have hya : y * a = 0 := mem_leftAnnihilator_singleton.mp hy
    rw [mul_sub, hya, ← mul_assoc, ← mul_assoc, hya, zero_mul, zero_mul, sub_zero]
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, hb c hc, sub_self]

/-- In a left self-injective ring, `1 - z` is right invertible whenever `z` has an essential left
annihilator: `l(1 - z) ⊓ l(z) = 0` and `l(z)` is essential, so `l(1 - z) = 0`, i.e. right
multiplication by `1 - z` is injective, and Baer's criterion inverts it. -/
theorem exists_one_sub_mul_eq_one_of_isEssential (inj : Module.Injective R R) {z : R}
    (hz : IsEssential (leftAnnihilator {z})) : ∃ u : R, (1 - z) * u = 1 := by
  have hann : leftAnnihilator {(1 : R) - z} = ⊥ := by
    by_contra hne
    obtain ⟨y, ⟨hy1, hy2⟩, hyne⟩ := (Submodule.ne_bot_iff _).mp (hz _ hne)
    have h1 : y * z = 0 := mem_leftAnnihilator_singleton.mp hy1
    have h2 : y * (1 - z) = 0 := mem_leftAnnihilator_singleton.mp hy2
    rw [mul_sub, mul_one, h1, sub_zero] at h2
    exact hyne h2
  obtain ⟨u, hu⟩ := exists_forall_mul_mul_eq_of_disjoint (a := (1 : R) - z) (C := ⊤) inj
    (by rw [hann]; exact disjoint_bot_left)
  exact ⟨u, by simpa using hu 1 trivial⟩

/-- In a left self-injective ring, `1 - z` is a *unit* whenever `l(z)` is essential: `1 - z` has a
right inverse `u` (`exists_one_sub_mul_eq_one_of_isEssential`), and `u = 1 - (-(z*u))` with
`-(z*u)` again of essential annihilator, so `u` is right invertible too, forcing both to be
units. This is the elementwise engine behind Utumi's `Z(R) ⊆ J(R)` (Lam 13.2(1)). -/
theorem isUnit_one_sub_of_isEssential (inj : Module.Injective R R) {z : R}
    (hz : IsEssential (leftAnnihilator {z})) : IsUnit (1 - z) := by
  obtain ⟨u, hu⟩ := exists_one_sub_mul_eq_one_of_isEssential inj hz
  have hz' : IsEssential (leftAnnihilator {-(z * u)}) := by
    rw [leftAnnihilator_singleton_neg]
    exact isEssential_leftAnnihilator_mul_right hz u
  obtain ⟨v, hv⟩ := exists_one_sub_mul_eq_one_of_isEssential inj hz'
  have htu : (1 : R) - -(z * u) = u := by
    have h' : u - z * u = 1 := by rw [← hu, sub_mul, one_mul]
    rw [sub_neg_eq_add]
    calc (1 : R) + z * u = (u - z * u) + z * u := by rw [h']
      _ = u := by abel
  rw [htu] at hv
  have hvz : v = 1 - z := by
    calc v = 1 * v := (one_mul v).symm
      _ = ((1 - z) * u) * v := by rw [hu]
      _ = (1 - z) * (u * v) := mul_assoc _ _ _
      _ = 1 - z := by rw [hv, mul_one]
  refine ⟨⟨1 - z, u, hu, ?_⟩, rfl⟩
  rw [← hvz]
  exact hv

/-- **Utumi, `Z(_R R) ⊆ J(R)`** (Lam 13.2(1)), elementwise: in a left self-injective ring, an
element with essential left annihilator lies in the Jacobson radical. If `z ∉ m` for a maximal
left ideal `m`, then `1 - s*z ∈ m` for some `s`; but `s*z` still has essential annihilator, so
`1 - s*z` is a unit — contradicting `m ≠ ⊤`. -/
theorem mem_jacobson_of_isEssential_leftAnnihilator (inj : Module.Injective R R) {z : R}
    (hz : IsEssential (leftAnnihilator {z})) : z ∈ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Submodule.mem_sInf.mpr fun m hm => ?_
  by_contra hzm
  have hlt : m < m ⊔ Ideal.span {z} :=
    lt_of_le_of_ne le_sup_left fun heq =>
      hzm (by rw [heq]; exact Submodule.mem_sup_right (Ideal.subset_span rfl))
  have htop : m ⊔ Ideal.span {z} = ⊤ := (Ideal.isMaximal_def.mp hm).2 _ hlt
  have h1 : (1 : R) ∈ m ⊔ Ideal.span {z} := by rw [htop]; trivial
  obtain ⟨x, hxm, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hx : x = 1 - s * z := eq_sub_of_add_eq hxy
  have hunit : IsUnit x := by
    rw [hx]
    exact isUnit_one_sub_of_isEssential inj (isEssential_leftAnnihilator_mul hz s)
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hxm hunit)

/-- **Utumi, `J(R) ⊆ Z(_R R)`** (Lam 13.2(1)), elementwise: in a left self-injective ring, every
element of the Jacobson radical has essential left annihilator. If `l(a) ⊓ K = 0`, Baer's
criterion extends the inverse of `k ↦ k * a` on `K*a` to right multiplication by some `b`, so
`k * (1 - a*b) = 0` for all `k ∈ K`; but `a*b ∈ J(R)` makes `1 - a*b` a unit, so `K = 0`. -/
theorem isEssential_leftAnnihilator_of_mem_jacobson (inj : Module.Injective R R) {a : R}
    (ha : a ∈ Ring.jacobson R) : IsEssential (leftAnnihilator {a}) := by
  intro K hK hcon
  obtain ⟨b, hb⟩ := exists_forall_mul_mul_eq_of_disjoint inj (a := a) (C := K)
    (disjoint_iff.mpr hcon)
  have hmemJ : a * b ∈ Ring.jacobson R := Ideal.mul_mem_right _ _ ha
  obtain ⟨u, hu⟩ := (isUnit_one_sub_of_mem_jacobson hmemJ).exists_right_inv
  refine hK (eq_bot_iff.mpr fun k hk => ?_)
  have h0 : k * (1 - a * b) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hb k hk, sub_self]
  have hk0 : k = 0 := by
    calc k = k * ((1 - a * b) * u) := by rw [hu, mul_one]
      _ = k * (1 - a * b) * u := (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
  simpa using hk0

/-- **Utumi's theorem** (Lam, *Lectures on Modules and Rings*, 13.2(1)): the left singular ideal
of a left self-injective ring is its Jacobson radical, `Z(_R R) = J(R)`. -/
theorem singularIdeal_eq_jacobson (inj : Module.Injective R R) :
    (singularIdeal R : Set R) = (Ring.jacobson R : Set R) := by
  ext z
  exact ⟨fun hz => mem_jacobson_of_isEssential_leftAnnihilator inj (mem_singularIdeal.mp hz),
    fun hz => mem_singularIdeal.mpr (isEssential_leftAnnihilator_of_mem_jacobson inj hz)⟩

/-- Corollary of Utumi's theorem: a *semiprimitive* left self-injective ring is left nonsingular.
(The converse direction of `T233`'s hypothesis; note that `J(R) = 0` is genuinely needed —
`ℤ/4` is self-injective with singular ideal `(2) ≠ 0`.) -/
theorem isLeftNonsingular_of_jacobson_eq_bot (inj : Module.Injective R R)
    (hJ : Ring.jacobson R = ⊥) : IsLeftNonsingular R := fun z hz => by
  simpa [hJ] using mem_jacobson_of_isEssential_leftAnnihilator inj hz

end Utumi

/-! ### Mewborn–Winton: `Z(_R R)` is nilpotent under ACC on left annihilators -/

section MewbornWinton

variable {R : Type*} [Ring R]

/-- **Mewborn–Winton** (Lam 7.15, left-handed), under the hypothesis the proof actually uses: if
`R` satisfies the ascending chain condition on **left annihilator** ideals, then a left ideal `I`
that is closed under right multiplication and all of whose elements have *essential* left
annihilator (i.e. `I ≤ Z(_R R)`) is nilpotent.

The chain condition is spelled `WellFoundedGT` on the sub-poset of `Ideal R` cut out by "is a
`leftAnnihilator`" — which is exactly the second conjunct of `P86` (Goldie), and is strictly
weaker than left Noetherian (see `isNilpotent_of_forall_isEssential_leftAnnihilator` for that
corollary). This is what makes the `←` direction of `T253` go through.

ACC stabilizes the chain `l(Iⁿ)` — every term of which is an annihilator — and a maximal element
of `{l(b) | b ∈ I, b * I^(n₀+1) ≠ 0}` — again a set of annihilators — combined with essentiality
then forces `I^(n₀+2) = 0`. -/
theorem isNilpotent_of_wellFoundedGT_leftAnnihilator
    (hacc : WellFoundedGT {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X}) {I : Ideal R}
    (hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I)
    (hess : ∀ a ∈ I, IsEssential (leftAnnihilator {a})) : IsNilpotent I := by
  have := hacc
  -- (1) ACC on annihilators stabilizes the ascending chain `n ↦ l(Iⁿ)`.
  let A : ℕ →o {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X} :=
    ⟨fun n => ⟨leftAnnihilator ((I ^ n : Ideal R) : Set R), _, rfl⟩,
      fun n m hnm w hw x hx => hw x (Ideal.pow_le_pow_right hnm hx)⟩
  obtain ⟨n₀, hn₀A⟩ := WellFoundedGT.monotone_chain_condition A
  have hn₀ : ∀ m, n₀ ≤ m → leftAnnihilator ((I ^ n₀ : Ideal R) : Set R)
      = leftAnnihilator ((I ^ m : Ideal R) : Set R) :=
    fun m hm => congrArg Subtype.val (hn₀A m hm)
  refine ⟨n₀ + 1 + 1, ?_⟩
  rw [Ideal.zero_eq_bot]
  by_contra hne
  have hex : ∃ a ∈ I, ∃ w ∈ (I ^ (n₀ + 1) : Ideal R), a * w ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hne ?_
    rw [Submodule.pow_succ' (h := Nat.succ_ne_zero n₀)]
    exact le_bot_iff.mp (Ideal.mul_le.mpr fun r hr s hs => by
      rw [Submodule.mem_bot]; exact hall r hr s hs)
  obtain ⟨a, haI, w, hw, haw⟩ := hex
  -- (2) ACC on annihilators supplies a maximal element of a set of *annihilator* ideals.
  obtain ⟨M, hMmem, hMmax⟩ := hacc.has_min
    {J : {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X} |
      ∃ b ∈ I, (∃ v ∈ (I ^ (n₀ + 1) : Ideal R), b * v ≠ 0) ∧ (J : Ideal R) = leftAnnihilator {b}}
    ⟨⟨leftAnnihilator {a}, {a}, rfl⟩, a, haI, ⟨w, hw, haw⟩, rfl⟩
  obtain ⟨a₀, ha₀I, ⟨w₀, hw₀, ha₀w₀⟩, hMeq⟩ := hMmem
  have hz : ∀ z ∈ I, ∀ v ∈ (I ^ (n₀ + 1) : Ideal R), a₀ * z * v = 0 := by
    intro z hzI
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv, hvne⟩ := hcon
    have ha₀ne : a₀ ≠ 0 := fun h => ha₀w₀ (by rw [h, zero_mul])
    obtain ⟨y, hy, hyne⟩ := (Submodule.ne_bot_iff _).mp
      (hess z hzI (Ideal.span {a₀}) fun hsp => ha₀ne (Ideal.span_singleton_eq_bot.mp hsp))
    obtain ⟨hyz, hysp⟩ := hy
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hysp
    have hrmem : r ∈ leftAnnihilator {a₀ * z} := by
      refine mem_leftAnnihilator_singleton.mpr ?_
      rw [← mul_assoc, hr]
      exact mem_leftAnnihilator_singleton.mp hyz
    have hrnot : r ∉ leftAnnihilator {a₀} := fun hmem =>
      hyne (by rw [← hr]; exact mem_leftAnnihilator_singleton.mp hmem)
    have hlt : leftAnnihilator {a₀} < leftAnnihilator {a₀ * z} := by
      refine lt_of_le_of_ne (fun x hx => ?_) fun heq => hrnot (heq.symm ▸ hrmem)
      refine mem_leftAnnihilator_singleton.mpr ?_
      rw [← mul_assoc, mem_leftAnnihilator_singleton.mp hx, zero_mul]
    refine hMmax ⟨leftAnnihilator {a₀ * z}, {a₀ * z}, rfl⟩
      ⟨a₀ * z, hIr a₀ ha₀I z, ⟨v, hv, hvne⟩, rfl⟩ ?_
    change (M : Ideal R) < leftAnnihilator {a₀ * z}
    rw [hMeq]
    exact hlt
  have hstab : leftAnnihilator ((I ^ (n₀ + 1) : Ideal R) : Set R)
      = leftAnnihilator ((I ^ (n₀ + 1 + 1) : Ideal R) : Set R) :=
    (hn₀ (n₀ + 1) (Nat.le_succ n₀)).symm.trans
      (hn₀ (n₀ + 1 + 1) ((Nat.le_succ n₀).trans (Nat.le_succ (n₀ + 1))))
  have ha₀ann : a₀ ∈ leftAnnihilator ((I ^ (n₀ + 1 + 1) : Ideal R) : Set R) := by
    intro x hx
    have hx' : x ∈ I • (I ^ (n₀ + 1) : Ideal R) := by
      rw [Ideal.smul_eq_mul, ← Submodule.pow_succ' (h := Nat.succ_ne_zero n₀)]
      exact hx
    refine Submodule.smul_induction_on hx' (fun z hzI v hv => ?_) fun p q hp hq => ?_
    · rw [smul_eq_mul, ← mul_assoc]
      exact hz z hzI v hv
    · rw [mul_add, hp, hq, add_zero]
  rw [← hstab] at ha₀ann
  exact ha₀w₀ (ha₀ann w₀ hw₀)

/-- **Mewborn–Winton** for left Noetherian rings (Lam 7.15): the left Noetherian case of
`isNilpotent_of_wellFoundedGT_leftAnnihilator`, since ACC on *all* left ideals restricts to ACC on
the left annihilators. Applied to `J(R)` of a left self-injective ring via
`isEssential_leftAnnihilator_of_mem_jacobson`, this is the nilpotent-radical half of Faith's
theorem in `P19`. -/
theorem isNilpotent_of_forall_isEssential_leftAnnihilator [IsNoetherianRing R] {I : Ideal R}
    (hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I)
    (hess : ∀ a ∈ I, IsEssential (leftAnnihilator {a})) : IsNilpotent I :=
  haveI : WellFoundedGT (Submodule R R) := isNoetherian_iff.mp (isNoetherianRing_iff.mp ‹_›)
  isNilpotent_of_wellFoundedGT_leftAnnihilator inferInstance hIr hess

end MewbornWinton

/-! ### Hereditary rings: nonsingularity and finite generation of projectives

Lam, *Lectures on Modules and Rings* (GTM 189), (7.7), (7.60) and (7.61), pp. 266-267 — the
machinery behind Sandomierski's theorem (7.58), formalized as `T274`.
-/

section Hereditary

variable {R : Type*} [Ring R]

/-- **LMR (7.7), left version: a left (semi)hereditary ring is left nonsingular.**

If every left ideal is projective then, for `a : R`, the left ideal `R·a` is projective, so the
surjection `R ↠ R·a`, `r ↦ r * a`, splits.  Its kernel is `l(a)`, and the image of the splitting
is a submodule of `R` meeting `l(a)` trivially.  If `l(a)` is essential that image must be `⊥`, so
the splitting is `0`, forcing `R·a = ⊥` and hence `a = 1 * a = 0`. -/
theorem isLeftNonsingular_of_forall_projective
    (hher : ∀ I : Ideal R, Module.Projective R I) : IsLeftNonsingular R := by
  intro a ha
  -- `f : r ↦ r * a` is left `R`-linear from `R` to itself.
  let f : R →ₗ[R] R :=
    { toFun := fun r => r * a
      map_add' := fun x z => add_mul x z a
      map_smul' := fun c x => by simp [smul_eq_mul, mul_assoc] }
  have hfa : f 1 = a := one_mul a
  have : Module.Projective R (LinearMap.range f) := hher (LinearMap.range f)
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  -- The image of the splitting meets `ker f = l(a)` trivially.
  have hdisj : leftAnnihilator {a} ⊓ LinearMap.range s = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, p, rfl⟩
    have hp : f.rangeRestrict (s p) = p := congrFun (congrArg DFunLike.coe hs) p
    have hzero : f.rangeRestrict (s p) = 0 := by
      apply Subtype.ext
      simpa [f] using mem_leftAnnihilator_singleton.mp hx1
    rw [hp] at hzero
    simp [hzero]
  -- Essentiality of `l(a)` therefore kills the image, hence kills `R·a`.
  have hs0 : LinearMap.range s = ⊥ := by
    by_contra hne
    exact ha _ hne hdisj
  have : (⟨a, ⟨1, hfa⟩⟩ : LinearMap.range f) = 0 := by
    have hp : f.rangeRestrict (s ⟨a, ⟨1, hfa⟩⟩) = ⟨a, ⟨1, hfa⟩⟩ :=
      congrFun (congrArg DFunLike.coe hs) _
    have : s ⟨a, ⟨1, hfa⟩⟩ = 0 := by
      have hmem : s ⟨a, ⟨1, hfa⟩⟩ ∈ LinearMap.range s := ⟨_, rfl⟩
      rwa [hs0, Submodule.mem_bot] at hmem
    rw [this] at hp
    simpa using hp.symm
  simpa using congrArg Subtype.val this

/-- **LMR (7.61).**  Over a left nonsingular ring, a linear functional `M →ₗ[R] R` that kills an
essential submodule is zero.

For `x : M` the left ideal `{r | r • x ∈ N}` is the preimage of `N` under `r ↦ r • x`, hence
essential (`essential_comap`), and it annihilates `f x`; so `l(f x)` is essential and `f x = 0`. -/
theorem eq_zero_of_isEssential_le_ker (hns : IsLeftNonsingular R) {M : Type*} [AddCommGroup M]
    [Module R M] {N : Submodule R M} (hN : IsEssential N) {f : M →ₗ[R] R}
    (hf : N ≤ LinearMap.ker f) : f = 0 := by
  ext x
  refine hns (f x) (IsEssential.mono ?_ (essential_comap (LinearMap.toSpanSingleton R M x) hN))
  intro r hr
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply] at hr
  have := hf hr
  rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at this
  simpa using this

/-- **LMR (7.60).**  Over a left nonsingular ring, a projective module that is *essentially
finitely generated* is finitely generated.

Dual Basis Lemma: `Module.Projective` gives `s : M →ₗ[R] (M →₀ R)` splitting the canonical map
from the free module, so `fᵢ := (s ·) i` is a family of functionals with `x = Σᵢ fᵢ(x) • i`.  If
`N = span B` is essential with `B` finite, only the finitely many `i` in the supports of the
`s b`, `b ∈ B`, can have `fᵢ ≠ 0` on `B`; every other `fᵢ` kills `N`, hence is `0` by (7.61).  So
those finitely many `i` generate `M`. -/
theorem module_finite_of_projective_of_isEssential_fg (hns : IsLeftNonsingular R) {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Projective R M] {N : Submodule R M} (hfg : N.FG)
    (hN : IsEssential N) : Module.Finite R M := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective R M)
  obtain ⟨B, hB⟩ := hfg
  set I₀ : Finset M := B.biUnion fun b => (s b).support with hI₀
  -- Off `I₀` the coordinate functionals kill `N`, hence vanish.
  have hvanish : ∀ i : M, i ∉ I₀ → ∀ x : M, (s x) i = 0 := by
    intro i hi
    have hker : N ≤ LinearMap.ker ((FunLike.evalLinearMap R (M →₀ R) i).comp s) := by
      rw [← hB, Submodule.span_le]
      intro b hb
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        FunLike.evalLinearMap_apply]
      by_contra hne
      exact hi (Finset.mem_biUnion.mpr ⟨b, hb, Finsupp.mem_support_iff.mpr hne⟩)
    have := eq_zero_of_isEssential_le_ker hns hN hker
    intro x
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, FunLike.evalLinearMap_apply] using
      congrFun (congrArg DFunLike.coe this) x
  refine Module.finite_def.mpr ⟨I₀, le_antisymm le_top fun x _ => ?_⟩
  have hx : (Finsupp.linearCombination R id) (s x) = x := hs x
  rw [← hx, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ?_
  by_contra hmem
  exact (Finsupp.mem_support_iff.mp hi) (hvanish i (by simpa using hmem) x)

end Hereditary

end DartLean

namespace DartLean

section MovedHelpers

variable {R : Type u} [Ring R]

namespace DistributiveNoetherianDuo

/-- In a reduced ring, `x y = 0 ⟹ x z y = 0` (the insertion-of-factors property). -/
theorem mul_mul_eq_zero [IsReduced R] {x y : R} (h : x * y = 0) (z : R) : x * z * y = 0 := by
  have hyx : y * x = 0 :=
    IsReduced.eq_zero _ ⟨2, by rw [pow_two, mul_assoc, ← mul_assoc x, h, zero_mul, mul_zero]⟩
  refine IsReduced.eq_zero _ ⟨2, ?_⟩
  calc (x * z * y) ^ 2 = x * z * (y * x) * z * y := by rw [sq]; noncomm_ring
    _ = 0 := by rw [hyx]; simp

end DistributiveNoetherianDuo

namespace DuoDistributive

/-- A ring in which every square-zero element vanishes is reduced. -/
theorem isReduced_of_sq (h : ∀ a : R, a * a = 0 → a = 0) : IsReduced R :=
  (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun a ha => h a (by rwa [sq] at ha)

end DuoDistributive

namespace CenterTopRegular

/-- A left ideal all of whose elements are nilpotent lies in the Jacobson radical. -/
theorem le_jacobson_of_forall_isNilpotent {R : Type*} [Ring R] {I : Ideal R}
    (h : ∀ x ∈ I, IsNilpotent x) : I ≤ Ring.jacobson R := by
  intro x hx
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Submodule.mem_sInf.mpr fun m hm => ?_
  have hm' : Ideal.IsMaximal m := hm
  by_contra hxm
  have hlt : m < m ⊔ Ideal.span {x} :=
    lt_of_le_of_ne le_sup_left fun hc =>
      hxm (hc ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton x)))
  have htop : m ⊔ Ideal.span {x} = ⊤ := hm'.out.2 _ hlt
  have h1 : (1 : R) ∈ m ⊔ Ideal.span {x} := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hnil : IsNilpotent (r * x) := h _ (I.mul_mem_left r hx)
  have hsub : a = 1 - r * x := eq_sub_of_add_eq hab
  have hu : IsUnit a := hsub ▸ IsNilpotent.isUnit_one_sub hnil
  exact hm'.ne_top (Ideal.eq_top_of_isUnit_mem m ha hu)

end CenterTopRegular

namespace Goldie

/-- **A semiprimitive ring is semiprime**, elementwise. -/
theorem semiprime_of_jacobson_eq_bot {R : Type*} [Ring R] (h : Ring.jacobson R = ⊥) (a : R)
    (ha : ∀ r : R, a * r * a = 0) : a = 0 := by
  have hmem : a ∈ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    refine ⟨1 - y * a, ?_⟩
    have hz : y * (a * y * a) = 0 := by rw [ha y, mul_zero]
    have he : (1 - y * a) * y * a + (1 - y * a) - 1 = -(y * (a * y * a)) := by noncomm_ring
    rw [he, hz, neg_zero]
    exact Submodule.zero_mem _
  rw [h, Submodule.mem_bot] at hmem
  exact hmem

end Goldie

namespace P50

/-- The Jacobson radical is preserved by a ring isomorphism. -/
theorem mem_jacobson_congr {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S) (x : R) :
    φ x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h y
    have := h (φ y)
    rw [show (1 : S) + φ y * φ x = φ (1 + y * x) by simp] at this
    exact (MulEquiv.isUnit_map φ.toMulEquiv).mp this
  · intro h y
    have h2 := (MulEquiv.isUnit_map φ.toMulEquiv (x := 1 + φ.symm y * x)).mpr (h (φ.symm y))
    simpa using h2

end P50

namespace FPFKasch

theorem isUnit_of_one_sub_mem {a : R} (ha : 1 - a ∈ Ring.jacobson R) : IsUnit a := by
  simpa using isUnit_one_sub_of_mem_jacobson ha

end FPFKasch

end MovedHelpers

end DartLean
