/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P158.Def
public import LeanPool.Dart.Proofs.Regular.CleanContinuous
public import LeanPool.Dart.Proofs.Regular.InternalCancellation
public import LeanPool.Dart.Proofs.Regular.StableRange

/-!
# Utumi's theorem and unit regularity modulo the radical

This file is the `T232` half of the Utumi/Goodearl chain

> `R` Dedekind finite and left self-injective  ⟹  `R ⧸ J(R)` unit regular  ⟹  `R` has
> stable range 1.

The last implication is `StableRange.lean`'s
`isStableRange1_of_isUnitRegular` + `isStableRange1_of_quotient_jacobson`.  Both are proved
here.

## Contents

* `UtumiUnitRegular.isVonNeumannRegular_quotient_jacobson` — **Utumi's regularity theorem**:
  for a left self-injective ring `R`, the ring `R ⧸ J(R)` is von Neumann regular.  This is a
  three-line consequence of `Singular.lean`'s `exists_isEssential_leftAnnihilator_sub` (the
  "Utumi core") and `mem_jacobson_of_isEssential_leftAnnihilator` (`Z(_R R) ⊆ J(R)`).
  (Y. Utumi, *On continuous rings and self injective rings*, Trans. AMS **118** (1965), 158–173;
  T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, 13.2.)

* `UtumiUnitRegular.isDedekindFiniteMonoid_quotient_jacobson` — Dedekind finiteness passes to
  `R ⧸ J(R)` (units lift modulo the radical).

* `UtumiUnitRegular.exists_linearEquiv_of_isCompl` — **internal cancellation** for a
  Dedekind-finite left self-injective ring: if `R = A₁ ⊕ B₁ = A₂ ⊕ B₂` as left ideals and
  `A₁ ≅ A₂`, then `B₁ ≅ B₂`.  This is Utumi's Theorem 5.6 (= Goodearl 9.17 via 4.1(b)); the
  module-theoretic machinery it runs on is `DartLean/Slop/Regular/InternalCancellation.lean`, and
    **general
  comparability is not needed** — Berberian's central cover
    (`DartLean/Slop/Annihilators/CentralCover.lean`) supplies
  the one separation statement the argument uses.

* `UtumiUnitRegular.exists_unit_sub_mul_mul_mem_jacobson` and
  `UtumiUnitRegular.isUnitRegular_quotient_jacobson` — the reduction of `T232` to cancellation:
  `R ⧸ J(R)` is *unit* regular.  This is Goodearl's argument for
  4.1 (c) ⟹ (a) run with *essential* complements in place of exact ones, so that it applies to
  the (non-regular) self-injective ring `R` itself rather than to `R ⧸ J(R)`.

## The shape of the argument

Fix `a : R` and write `K = l(a)` for its left annihilator.

* Choose `C` maximal among the left ideals disjoint from `K`.  Then `K ⊕ C` is essential
  (`isEssential_sup_of_maximal_disjoint`) and `C` is *closed*
  (`isClosedSubmodule_of_maximal_disjoint`), hence — `R` being injective over itself — an
  injective module and a direct summand: `R = C ⊕ C'`.
* Right multiplication by `a` is injective on `C` (its kernel is `K ⊓ C = 0`), so
  `C ≅ Ca`; therefore `Ca` is injective too and `R = Ca ⊕ D` for some `D`.
* Cancellation gives `C' ≅ D`, and then
  `g : R = Ca ⊕ D → C ⊕ C' = R` built from `(·a)⁻¹ : Ca ≅ C` and `D ≅ C'` is an
  **automorphism** of `R` as a left module over itself, i.e. right multiplication by a *unit*
  `u`.  By construction `c * a * u = c` for `c ∈ C`, so `K ⊔ C` annihilates `a - a * u * a` on
  the left; that annihilator is therefore essential, and `a - a * u * a ∈ Z(_R R) = J(R)`.

Note that the automorphism is produced without any appeal to Baer's criterion: `Ca ⊕ D` is all
of `R`, so the map is already defined everywhere.
-/

@[expose] public section

namespace DartLean

universe u



namespace UtumiUnitRegular

variable {R : Type u} [Ring R]

/-! ## Utumi's regularity theorem -/

/-- **Utumi's theorem**: if `R` is left self-injective then `R ⧸ J(R)` is von Neumann regular.

For every `a` the "Utumi core" `exists_isEssential_leftAnnihilator_sub` produces `x` with
`l(a - a * x * a)` essential, i.e. `a - a * x * a ∈ Z(_R R)`, and `Z(_R R) ⊆ J(R)` for a left
self-injective ring (`mem_jacobson_of_isEssential_leftAnnihilator`). -/
theorem isVonNeumannRegular_quotient_jacobson (hinj : Module.Injective R R) :
    IsVonNeumannRegular (R ⧸ Ring.jacobson R) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, hx⟩ := exists_isEssential_leftAnnihilator_sub hinj a
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  have hmem : a - a * x * a ∈ Ring.jacobson R :=
    mem_jacobson_of_isEssential_leftAnnihilator hinj hx
  have := (Ideal.Quotient.eq_zero_iff_mem (I := Ring.jacobson R)).mpr hmem
  rw [map_sub, map_mul, map_mul] at this
  exact sub_eq_zero.mp this

/-- Dedekind finiteness passes to `R ⧸ J(R)`: if `x * y = 1` in the quotient then `x * y` is a
unit in `R` (units lift modulo the radical), so `x` has a genuine right inverse in `R`, and
Dedekind finiteness of `R` turns it into a two-sided one. -/
theorem isDedekindFiniteMonoid_quotient_jacobson (hdf : IsDedekindFiniteMonoid R) :
    IsDedekindFiniteMonoid (R ⧸ Ring.jacobson R) := by
  constructor
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hu : IsUnit (a * b) := by
    refine isUnit_of_isUnit_quotient_jacobson R ?_
    rw [map_mul, hxy]
    exact isUnit_one
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have h1 : a * (b * w) = 1 := by rw [← mul_assoc]; exact hw
  have h2 : b * w * a = 1 := hdf.mul_eq_one_symm h1
  have h3 : (Ideal.Quotient.mk (Ring.jacobson R) b) * (Ideal.Quotient.mk _ w) *
      (Ideal.Quotient.mk _ a) = 1 := by
    rw [← map_mul, ← map_mul, h2, map_one]
  -- a right inverse that is also left invertible is a two-sided inverse
  have hy : (Ideal.Quotient.mk (Ring.jacobson R) b) * (Ideal.Quotient.mk _ w) =
      Ideal.Quotient.mk _ b := by
    calc (Ideal.Quotient.mk (Ring.jacobson R) b) * (Ideal.Quotient.mk _ w)
        = (Ideal.Quotient.mk (Ring.jacobson R) b) * (Ideal.Quotient.mk _ w) *
          ((Ideal.Quotient.mk _ a) * (Ideal.Quotient.mk _ b)) := by rw [hxy, mul_one]
      _ = ((Ideal.Quotient.mk (Ring.jacobson R) b) * (Ideal.Quotient.mk _ w) *
          (Ideal.Quotient.mk _ a)) * (Ideal.Quotient.mk _ b) := by simp only [mul_assoc]
      _ = Ideal.Quotient.mk _ b := by rw [h3, one_mul]
  calc (Ideal.Quotient.mk (Ring.jacobson R) b) * (Ideal.Quotient.mk _ a)
      = (Ideal.Quotient.mk (Ring.jacobson R) b) * (Ideal.Quotient.mk _ w) *
        (Ideal.Quotient.mk _ a) := by rw [hy]
    _ = 1 := h3

/-! ## Internal cancellation -/

/-- Left self-injectivity gives Utumi's condition **C2**: a left ideal isomorphic to a direct
summand is itself injective, hence a direct summand. -/
theorem isC2Ring_of_injective' (hinj : Module.Injective R R) : IsC2Ring R := by
  rintro I D ⟨D', hD⟩ ⟨φ⟩
  exact exists_isCompl_of_injective
    (injective_of_linearEquiv φ.symm (injective_of_isCompl hinj hD))

open InternalCancellation in
/-- **Internal cancellation for a Dedekind-finite left self-injective ring** (Utumi,
*On continuous rings and self injective rings*, Trans. AMS **118** (1965), Theorem 5.6; Goodearl,
*Von Neumann Regular Rings*, 2nd ed., Theorem 9.17 via 4.1(b)).

If `R = A₁ ⊕ B₁ = A₂ ⊕ B₂` as left ideals and `A₁ ≅ A₂` as left `R`-modules, then `B₁ ≅ B₂`.

**Proof.**  Take a *maximal partial isomorphism* `G` from `B₁` to `B₂` (a submodule of `R × R`
whose two projections are injective).  Then:

* `dom G` and `cod G` are injective, hence direct summands
  (`injective_dom_cod_of_maximal`): otherwise the isomorphism `dom G ≃ cod G` extends to their
  injective hulls, computed inside `B₁` and `B₂`, and the graph of the extension is strictly
  bigger.  Write `B₁ = dom G ⊕ R e'` and `B₂ = cod G ⊕ R f'`.
* `e' R f' ⊆ J(R)` (`mul_mul_mem_jacobson_of_maximal`): right multiplication by `x = e' z f'` is
  injective on a complement `C` of `l(x) ⊓ R e'` inside `R e'` and lands in `R f'`, so
  `eq_bot_of_maximal` kills `C`; hence `l(x)` is essential and `x ∈ Z(_R R) = J(R)`.
* In the regular, left CS, left nonsingular, semiprime, Dedekind-finite ring `R ⧸ J(R)` the images
  of `e'` and `f'` therefore annihilate each other both ways, so their **central covers** `s` and
  `t` are orthogonal central idempotents (`exists_central_separating`).  Since `A₁ ⊕ dom G` and
  `A₂ ⊕ cod G` are the complements of `R e'` and `R f'`, the idempotents `1 - e'` and `1 - f'` are
  equivalent; multiplying that equivalence by `s` gives a one-sided inverse in the corner ring
  `s (R⧸J) s`, and Dedekind finiteness turns it into a two-sided one, forcing `e' ∈ J(R)`, i.e.
  `e' = 0` (`eq_zero_of_central_separation`).  Symmetrically `f' = 0`.

So `B₁ = dom G ≅ cod G = B₂`.  This route needs neither general comparability nor the Boolean
algebra of central idempotents: Berberian's central cover
    (`DartLean/Slop/Annihilators/CentralCover.lean`) supplies
exactly the separation statement the argument uses. -/
theorem exists_linearEquiv_of_isCompl (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) {A₁ B₁ A₂ B₂ : Submodule R R}
    (h₁ : IsCompl A₁ B₁) (h₂ : IsCompl A₂ B₂) (e : A₁ ≃ₗ[R] A₂) :
    Nonempty (B₁ ≃ₗ[R] B₂) := by
  classical
  have hB₁ : Module.Injective R B₁ := injective_of_isCompl hinj h₁.symm
  have hB₂ : Module.Injective R B₂ := injective_of_isCompl hinj h₂.symm
  obtain ⟨G, hmax⟩ := exists_maximal_isPartialIso B₁ B₂
  obtain ⟨hXinj, hYinj⟩ := injective_dom_cod_of_maximal hB₁ hB₂ hmax
  obtain ⟨Z, hZ⟩ := exists_isCompl_of_injective hXinj
  obtain ⟨W, hW⟩ := exists_isCompl_of_injective hYinj
  have hXB : dom G ≤ B₁ := hmax.1.dom_le
  have hYB : cod G ≤ B₂ := hmax.1.cod_le
  -- the leftover summands
  have hB₁eq : dom G ⊔ (B₁ ⊓ Z) = B₁ := by
    have := sup_inf_assoc_of_le (α := Submodule R R) (x := dom G) Z hXB
    rw [hZ.sup_eq_top, top_inf_eq] at this
    rw [inf_comm B₁ Z]
    exact this.symm
  have hB₂eq : cod G ⊔ (B₂ ⊓ W) = B₂ := by
    have := sup_inf_assoc_of_le (α := Submodule R R) (x := cod G) W hYB
    rw [hW.sup_eq_top, top_inf_eq] at this
    rw [inf_comm B₂ W]
    exact this.symm
  have hXX' : Disjoint (dom G) (B₁ ⊓ Z) := hZ.disjoint.mono_right inf_le_right
  have hYY' : Disjoint (cod G) (B₂ ⊓ W) := hW.disjoint.mono_right inf_le_right
  -- `A₁ ⊕ dom G` is a complement of the leftover `B₁ ⊓ Z`
  have hPX' : IsCompl (B₁ ⊓ Z : Submodule R R) (A₁ ⊔ dom G) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro z ⟨hzX', hzP⟩
      obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp hzP
      have haB : a ∈ B₁ := by
        have : a = (a + x) - x := by abel
        rw [this]
        exact sub_mem hzX'.1 (hXB hx)
      have ha0 : a = 0 := by simpa using h₁.disjoint.le_bot ⟨ha, haB⟩
      subst ha0
      rw [zero_add] at hzX' ⊢
      simpa using hXX'.le_bot ⟨hx, hzX'⟩
    · rw [codisjoint_iff, eq_top_iff, ← h₁.sup_eq_top]
      refine sup_le (le_sup_left.trans le_sup_right) fun z hz => ?_
      obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp (hB₁eq.ge hz)
      exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_sup_right hx))
        (Submodule.mem_sup_left hw)
  have hQY' : IsCompl (B₂ ⊓ W : Submodule R R) (A₂ ⊔ cod G) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro z ⟨hzY', hzQ⟩
      obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hzQ
      have haB : a ∈ B₂ := by
        have : a = (a + y) - y := by abel
        rw [this]
        exact sub_mem hzY'.1 (hYB hy)
      have ha0 : a = 0 := by simpa using h₂.disjoint.le_bot ⟨ha, haB⟩
      subst ha0
      rw [zero_add] at hzY' ⊢
      simpa using hYY'.le_bot ⟨hy, hzY'⟩
    · rw [codisjoint_iff, eq_top_iff, ← h₂.sup_eq_top]
      refine sup_le (le_sup_left.trans le_sup_right) fun z hz => ?_
      obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp (hB₂eq.ge hz)
      exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_sup_right hx))
        (Submodule.mem_sup_left hw)
  obtain ⟨e', he', hX'eq⟩ := exists_isIdempotentElem_span_eq_of_isCompl hPX'
  obtain ⟨f', hf', hY'eq⟩ := exists_isIdempotentElem_span_eq_of_isCompl hQY'
  have hX'B : (Ideal.span {e'} : Ideal R) ≤ B₁ := hX'eq ▸ inf_le_left
  have hY'B : (Ideal.span {f'} : Ideal R) ≤ B₂ := hY'eq ▸ inf_le_left
  have hXd : Disjoint (Ideal.span {e'} : Ideal R) (dom G) := hX'eq ▸ hXX'.symm
  have hYd : Disjoint (Ideal.span {f'} : Ideal R) (cod G) := hY'eq ▸ hYY'.symm
  -- Step 3: `e' R f' ⊆ J(R)`
  have hstep3 : ∀ z : R, e' * z * f' ∈ Ring.jacobson R := fun z =>
    mul_mul_mem_jacobson_of_maximal hinj hmax he' hf' hX'B hY'B hXd hYd z
  -- the quotient `T = R ⧸ J(R)`
  set T := R ⧸ Ring.jacobson R with hT
  set π : R →+* T := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  have hcsR : IsCSRing R := isCSRing_of_injective hinj
  have hregT : IsVonNeumannRegular T := isVonNeumannRegular_quotient_jacobson hinj
  have hnsT : IsLeftNonsingular T := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregT
  have hcsT : IsCSRing T := CleanContinuous.isCSRing_quotient_jacobson hcsR
    (isC2Ring_of_injective' hinj)
  have hsemiT : ∀ a : T, (∀ r : T, a * r * a = 0) → a = 0 :=
    isSemiprime_of_isVonNeumannRegular hregT
  have hdfT : IsDedekindFiniteMonoid T := isDedekindFiniteMonoid_quotient_jacobson hdf
  have hef : ∀ z : T, π e' * z * π f' = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ← map_mul]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hstep3 w)
  have hfe : ∀ z : T, π f' * z * π e' = 0 := by
    intro z
    refine hsemiT _ fun r => ?_
    calc π f' * z * π e' * r * (π f' * z * π e')
        = π f' * z * (π e' * r * π f') * z * π e' := by noncomm_ring
      _ = 0 := by rw [hef r]; simp
  obtain ⟨s, t, hs, hsc, ht, htc, hse, htf, hst⟩ :=
    exists_central_separating hsemiT hnsT hcsT hfe
  -- the equivalence `1 - e' ~ 1 - f'`
  obtain ⟨ab⟩ : Nonempty ((Ideal.span {1 - e'} : Ideal R) ≃ₗ[R] (Ideal.span {1 - f'} : Ideal R))
    := by
    obtain ⟨ρ₁⟩ := nonempty_linearEquiv_prod_sup (h₁.disjoint.mono_right hXB)
    obtain ⟨ρ₂⟩ := nonempty_linearEquiv_prod_sup (h₂.disjoint.mono_right hYB)
    have hc₁ : IsCompl (B₁ ⊓ Z : Submodule R R) (Ideal.span {1 - e'}) := by
      rw [hX'eq]; exact isCompl_span_singleton_idempotent he'
    have hc₂ : IsCompl (B₂ ⊓ W : Submodule R R) (Ideal.span {1 - f'}) := by
      rw [hY'eq]; exact isCompl_span_singleton_idempotent hf'
    exact ⟨((Submodule.quotientEquivOfIsCompl _ _ hPX').symm.trans
      (Submodule.quotientEquivOfIsCompl _ _ hc₁)).symm.trans
      ((ρ₁.symm.trans ((LinearEquiv.prodCongr e hmax.1.equiv).trans ρ₂)).trans
        (((Submodule.quotientEquivOfIsCompl _ _ hQY').symm.trans
          (Submodule.quotientEquivOfIsCompl _ _ hc₂))))⟩
  obtain ⟨a, b, hab, hba⟩ := exists_mul_eq_of_linearEquiv he'.one_sub hf'.one_sub ab
  -- Dedekind finiteness kills both leftovers
  have hπab : π a * π b = 1 - π e' := by rw [← map_mul, hab, map_sub, map_one]
  have hπba : π b * π a = 1 - π f' := by rw [← map_mul, hba, map_sub, map_one]
  have hts : t * s = 0 := by rw [← (Semigroup.mem_center_iff.mp htc) s]; exact hst
  have he0 : π e' = 0 :=
    eq_zero_of_central_separation hdfT hs hsc hse htf hst hπab hπba
  have hf0 : π f' = 0 :=
    eq_zero_of_central_separation hdfT ht htc htf hse hts hπba hπab
  have he'0 : e' = 0 :=
    eq_zero_of_isIdempotentElem_of_mem_jacobson he' ((Ideal.Quotient.eq_zero_iff_mem).mp he0)
  have hf'0 : f' = 0 :=
    eq_zero_of_isIdempotentElem_of_mem_jacobson hf' ((Ideal.Quotient.eq_zero_iff_mem).mp hf0)
  have hXB₁ : dom G = B₁ := by
    rw [← hB₁eq, hX'eq, he'0]
    simp
  have hYB₂ : cod G = B₂ := by
    rw [← hB₂eq, hY'eq, hf'0]
    simp
  exact ⟨(LinearEquiv.ofEq _ _ hXB₁).symm.trans (hmax.1.equiv.trans (LinearEquiv.ofEq _ _ hYB₂))⟩

/-- **A Dedekind-finite left self-injective ring is an `IC` ring** (DART `PROP_000158`).

This is `exists_linearEquiv_of_isCompl` repackaged: `P158.IC` is literally the statement that
`R = A ⊕ B = A' ⊕ B'` with `A ≅ A'` forces `B ≅ B'`.  DaRT reaches the same conclusion the long
way round — `LOG_000232` (this rule's stable range 1), `LOG_000470` (sr1 ⟹ UGP), `LOG_000471`
(UGP ⟹ IC) — so nothing is missing upstream; internal cancellation is simply what the proof of
`T232` produces first. -/
theorem ic_of_injective (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R) :
    P158.IC R := fun _ _ _ _ hAB hA'B' ⟨φ⟩ => exists_linearEquiv_of_isCompl hinj hdf hAB hA'B' φ

/-- `PROP_000158` holds for every Dedekind-finite left self-injective ring. -/
theorem p158_of_injective (hinj : Module.Injective R R) (hdf : IsDedekindFiniteMonoid R) :
    P158 R := ic_of_injective hinj hdf

/-! ## The reduction of `T232` to cancellation -/

/-- A bijective `R`-linear endomorphism of `R` (as a left module over itself) is right
multiplication by a **unit**. -/
theorem exists_unit_forall_eq_mul (g : R ≃ₗ[R] R) : ∃ u : Rˣ, ∀ z : R, g z = z * (u : R) := by
  have hg : ∀ z : R, g z = z * g 1 := fun z => by
    conv_lhs => rw [show z = z • (1 : R) by simp]
    rw [map_smul, smul_eq_mul]
  have hgs : ∀ z : R, g.symm z = z * g.symm 1 := fun z => by
    conv_lhs => rw [show z = z • (1 : R) by simp]
    rw [map_smul, smul_eq_mul]
  refine ⟨⟨g 1, g.symm 1, ?_, ?_⟩, hg⟩
  · have := g.symm_apply_apply 1
    rwa [hgs (g 1)] at this
  · have := g.apply_symm_apply 1
    rwa [hg (g.symm 1)] at this

/-- **The core of `T232`.**  For `R` Dedekind finite and left self-injective, every `a : R` is
unit regular *modulo the Jacobson radical*: there is a unit `u` with `a - a * u * a ∈ J(R)`.

Modulo `exists_linearEquiv_of_isCompl` this is unconditional; see the module docstring for the
construction. -/
theorem exists_unit_sub_mul_mul_mem_jacobson (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) (a : R) :
    ∃ u : Rˣ, a - a * (u : R) * a ∈ Ring.jacobson R := by
  -- `C`: a maximal complement of the left annihilator `K = l(a)`.
  obtain ⟨C, hmax⟩ := exists_maximal_disjoint (M := R) (leftAnnihilator {a})
  have hdisj : Disjoint (leftAnnihilator {a}) C := hmax.1
  have hess : IsEssential (leftAnnihilator {a} ⊔ C) := isEssential_sup_of_maximal_disjoint hmax
  have hCinj : Module.Injective R C := (isClosedSubmodule_of_maximal_disjoint hmax).injective hinj
  obtain ⟨C', hCC'⟩ := exists_isCompl_of_injective hCinj
  -- right multiplication by `a` is injective on `C`, so `C ≅ C * a`.
  set m : C →ₗ[R] R := (LinearMap.mulRight R a).domRestrict C with hm
  have hminj : Function.Injective m := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨c, hc⟩ hker
    have hca : c * a = 0 := by simpa [hm, LinearMap.domRestrict] using hker
    have : c = 0 := by
      simpa using hdisj.le_bot ⟨mem_leftAnnihilator_singleton.mpr hca, hc⟩
    simpa [Submodule.mem_bot, Subtype.ext_iff] using this
  set eCa : C ≃ₗ[R] LinearMap.range m := LinearEquiv.ofInjective m hminj with heCa
  have hCainj : Module.Injective R (LinearMap.range m) := injective_of_linearEquiv eCa hCinj
  obtain ⟨D, hCaD⟩ := exists_isCompl_of_injective hCainj
  -- cancellation
  obtain ⟨eD⟩ := exists_linearEquiv_of_isCompl hinj hdf hCC' hCaD eCa
  -- the automorphism `g` of `R`
  set p₁ : (LinearMap.range m × D) ≃ₗ[R] R := Submodule.prodEquivOfIsCompl _ _ hCaD with hp₁
  set p₂ : (C × C') ≃ₗ[R] R := Submodule.prodEquivOfIsCompl _ _ hCC' with hp₂
  set g : R ≃ₗ[R] R := (p₁.symm.trans ((eCa.symm).prodCongr (eD.symm))).trans p₂ with hgdef
  obtain ⟨u, hu⟩ := exists_unit_forall_eq_mul g
  refine ⟨u, ?_⟩
  -- `g` sends `c * a` back to `c`, i.e. `c * a * u = c` for `c ∈ C`.
  have hcau : ∀ c ∈ C, c * a * (u : R) = c := by
    intro c hc
    have hx : ((eCa ⟨c, hc⟩ : LinearMap.range m) : R) = c * a := rfl
    have hstep : g (((eCa ⟨c, hc⟩ : LinearMap.range m) : R)) = c := by
      rw [hgdef]
      simp [hp₁, hp₂, Submodule.coe_prodEquivOfIsCompl']
    rw [hx] at hstep
    rw [← hu, hstep]
  -- so `K ⊔ C` annihilates `a - a * u * a` on the left
  refine mem_jacobson_of_isEssential_leftAnnihilator hinj (IsEssential.mono ?_ hess)
  rw [sup_le_iff]
  constructor
  · intro y hy
    have hya : y * a = 0 := mem_leftAnnihilator_singleton.mp hy
    refine mem_leftAnnihilator_singleton.mpr ?_
    rw [mul_sub, hya, ← mul_assoc, ← mul_assoc, hya, zero_mul, zero_mul, sub_zero]
  · intro c hc
    refine mem_leftAnnihilator_singleton.mpr ?_
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hcau c hc, sub_self]

/-- **`R ⧸ J(R)` is unit regular** for `R` Dedekind finite and left self-injective — the
statement `T232` needs.  (Utumi; Goodearl, *Von Neumann Regular Rings*, Theorem 9.17.) -/
theorem isUnitRegular_quotient_jacobson (hinj : Module.Injective R R)
    (hdf : IsDedekindFiniteMonoid R) : IsUnitRegular (R ⧸ Ring.jacobson R) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨u, hu⟩ := exists_unit_sub_mul_mul_mem_jacobson hinj hdf a
  refine ⟨Units.map (Ideal.Quotient.mk (Ring.jacobson R) : R →* R ⧸ Ring.jacobson R) u, ?_⟩
  have := (Ideal.Quotient.eq_zero_iff_mem (I := Ring.jacobson R)).mpr hu
  rw [map_sub, map_mul, map_mul] at this
  exact sub_eq_zero.mp this

end UtumiUnitRegular

end DartLean
