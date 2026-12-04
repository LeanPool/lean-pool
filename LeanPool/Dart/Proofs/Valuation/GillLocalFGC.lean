/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Valuation.AlmostMaximal
public import LeanPool.Dart.Proofs.Injectivity.InjectiveHull
public import LeanPool.Dart.Proofs.RingProperties.P165.Def

/-! # Gill's theorem: a local FGC ring is an almost maximal valuation ring

> **D. T. Gill, *Almost maximal valuation rings*, J. London Math. Soc. (2) **4** (1971) 140–146,
> Theorem (p. 142).**  For a local ring `R` with maximal ideal `M` the following are equivalent:
> (i) `E(R/M)` is uniserial; (ii) `R` is an almost maximal valuation ring; (iii) every
> indecomposable injective `R`-module is uniserial; (iv) every finitely generated `R`-module is a
> direct sum of cyclic `R`-modules.

The implication this file proves is **(iv) ⟹ (i) ⟹ (ii)**, i.e. *a local FGC ring is an almost
maximal valuation ring* — the same statement as Matlis, *Decomposable modules*, Trans. AMS **125**
(1966) 147–179 for the domain case, and independently Lafon (C. R. Acad. Sci. Paris **268** (1969)
1309–1311).  It is the converse of `Kaplansky.isFGCRing_of_isAlmostMaximalValuation` (`T505`),
which was already in the repository, and it is **ingredient 1 of kernel 2** of the FGC
classification (Vámos Theorem B, `DartLean/Slop/Valuation/FGCStructure.lean` /
    `DartLean/Slop/Valuation/FGCWaist.lean`, fully closed).

## Route

Let `E` be an injective hull of the residue field `R ⧸ 𝔪`
    (`DartLean/Slop/Injectivity/InjectiveHull.lean`).

* `Gill.le_range_of_ne_bot` / `Gill.isEssential_of_ne_bot`: `R ⧸ 𝔪` is simple, so *every* nonzero
  submodule of `E` contains `range` of the structure map, hence is essential — `E` is **uniform**.
* `Gill.exists_span_eq_sup`: a uniform module over an FGC ring has **cyclic** finitely generated
  submodules (a direct sum of two nonzero submodules cannot sit inside a uniform module).
* `Gill.span_singleton_total`, `Gill.uniserial`: Gill's (iv) ⟹ (i).  Write `Rx + Ry = Rz`; then
  `(1 - (ar + bs)) z = 0`, so `ar + bs` is a unit, so one of `r`, `s` is — this is where locality
  enters.  Hence the submodules of `E` are **totally ordered**.
* `Gill.exists_mem_annSub`, `Gill.annihilator_annSub`: `E` **cogenerates**, in the sharp form
  `Ann_R (Ann_E I) = I`.  Because the ideals of `R` are totally ordered
  (`ideal_total_of_isFGCRing`), the ideals *not* containing a fixed `a ≠ 0` form a chain, so they
  have a **largest** element `C₀` — no Zorn is needed — and `𝔪 a ⊆ C₀` because `a ∉ 𝔪 a`.  Thus
  `R ⧸ 𝔪 ↪ R ⧸ C₀` via `1 ↦ a`, and injectivity of `E` extends the structure map along it.
* `Gill.exists_congruence_solution`: Gill's (i) ⟹ (ii), the congruence step.  All the
  `Eₐ = Ann_E (Jₐ)` sit inside a single cyclic `R e₀` (any `e₀ ∉ Ann_E I₀`, which exists because
  `I₀ ≠ 0` and `E` is faithful), so the partial "multiplication by `xₐ`" maps glue over the
  **directed** family of ideals `Tₐ = {t | t e₀ ∈ Eₐ}` and extend to `Φ : R →ₗ E` by injectivity.
  Uniseriality of `E` puts `Φ 1` back inside `R e₀`, and the resulting `r` solves the system.
* `isAlmostMaximalValuation_of_isFGCRing` — the assembly, in `P165`'s formulation.
-/

@[expose] public section

universe u

namespace DartLean



namespace Gill

/-! ### A directed colimit of linear maps

Mathlib has `Subalgebra.iSupLift` but no `Submodule` analogue, so we build the one we need. -/

section LiftDirected

variable {R : Type u} [Ring R] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {κ : Type u} [Nonempty κ]
  (p : κ → Submodule R M) (hdir : Directed (· ≤ ·) p) (f : ∀ i, ↥(p i) →ₗ[R] N)

/-- Lift a quotient representative along a section of the quotient map. -/
noncomputable def liftFun (x : ↥(⨆ i, p i)) : N :=
  f ((Submodule.mem_iSup_of_directed p hdir).mp x.property).choose
    ⟨(x : M), ((Submodule.mem_iSup_of_directed p hdir).mp x.property).choose_spec⟩

variable (hcomp : ∀ (i j : κ) (x : M) (hi : x ∈ p i) (hj : x ∈ p j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩)

include hcomp in
theorem liftFun_eq (x : ↥(⨆ i, p i)) (i : κ) (hi : (x : M) ∈ p i) :
    liftFun p hdir f x = f i ⟨(x : M), hi⟩ := by
  unfold liftFun
  exact hcomp _ _ _ _ _

/-- Glue a compatible family of linear maps defined on a **directed** family of submodules. -/
noncomputable def liftDirected : ↥(⨆ i, p i) →ₗ[R] N where
  toFun := liftFun p hdir f
  map_add' a b := by
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed p hdir).mp a.property
    obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed p hdir).mp b.property
    obtain ⟨k, hik, hjk⟩ := hdir i j
    have ha : (a : M) ∈ p k := hik hi
    have hb : (b : M) ∈ p k := hjk hj
    rw [liftFun_eq p hdir f hcomp a k ha, liftFun_eq p hdir f hcomp b k hb,
      liftFun_eq p hdir f hcomp (a + b) k (by simpa using add_mem ha hb), ← map_add]
    rfl
  map_smul' c a := by
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed p hdir).mp a.property
    rw [liftFun_eq p hdir f hcomp a i hi,
      liftFun_eq p hdir f hcomp (c • a) i (by simpa using Submodule.smul_mem _ c hi), ← map_smul]
    rfl

theorem liftDirected_apply (x : ↥(⨆ i, p i)) (i : κ) (hi : (x : M) ∈ p i) :
    liftDirected p hdir f hcomp x = f i ⟨(x : M), hi⟩ :=
  liftFun_eq p hdir f hcomp x i hi

end LiftDirected

/-! ### The annihilator of an ideal inside a module -/

section AnnSub

variable {R : Type u} [CommRing R]

/-- `annSub E I = {e ∈ E | I • e = 0}`, the annihilator of the ideal `I` inside the module `E`. -/
def annSub (E : Type u) [AddCommGroup E] [Module R E] (I : Ideal R) : Submodule R E where
  carrier := {e | ∀ a ∈ I, a • e = 0}
  add_mem' {x y} hx hy a ha := by rw [smul_add, hx a ha, hy a ha, add_zero]
  zero_mem' a _ := smul_zero a
  smul_mem' c x hx a ha := by rw [smul_comm, hx a ha, smul_zero]

variable {E : Type u} [AddCommGroup E] [Module R E]

@[simp] theorem mem_annSub {I : Ideal R} {e : E} : e ∈ annSub E I ↔ ∀ a ∈ I, a • e = 0 := Iff.rfl

theorem annSub_mono {I J : Ideal R} (h : I ≤ J) : annSub E J ≤ annSub E I :=
  fun _ he a ha => he a (h ha)

theorem annSub_bot : annSub E (⊥ : Ideal R) = ⊤ := by
  ext e
  simp only [mem_annSub, Submodule.mem_top, iff_true]
  intro a ha
  rw [Ideal.mem_bot.mp ha, zero_smul]

/-- `Ann_R (Ann_E I) ⊇ I` always. -/
theorem le_annihilator_annSub (I : Ideal R) : I ≤ (annSub E I).annihilator := by
  intro a ha
  rw [Submodule.mem_annihilator]
  exact fun e he => he a ha

end AnnSub

/-! ### Uniformity and uniseriality of the injective hull of the residue field -/

section Hull

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {jh : (R ⧸ maximalIdeal R) →ₗ[R] E}

theorem isSimpleModule_residue : IsSimpleModule R (R ⧸ maximalIdeal R) :=
  isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal R).out

/-- Every nonzero submodule of the injective hull of the (simple) residue field contains the
whole copy of the residue field. -/
theorem le_range_of_ne_bot (hj : IsInjectiveHull jh) {N : Submodule R E} (hN : N ≠ ⊥) :
    LinearMap.range jh ≤ N := by
  have := isSimpleModule_residue (R := R)
  obtain ⟨v, ⟨⟨u, rfl⟩, hvN⟩, hv0⟩ := (Submodule.ne_bot_iff _).mp (hj.essential_range N hN)
  have hu0 : u ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  rintro _ ⟨y, rfl⟩
  obtain ⟨c, hc⟩ := IsSimpleModule.toSpanSingleton_surjective R hu0 y
  have : y = c • u := by rw [← hc]; rfl
  rw [this, map_smul]
  exact N.smul_mem c hvN

/-- **`E` is uniform**: every nonzero submodule is essential. -/
theorem isEssential_of_ne_bot (hj : IsInjectiveHull jh) {N : Submodule R E} (hN : N ≠ ⊥) :
    IsEssential N :=
  IsEssential.mono (le_range_of_ne_bot hj hN) hj.essential_range

/-- **A finitely generated submodule of `E` is cyclic** — a uniform module cannot contain a
direct sum of two nonzero submodules, so the FGC decomposition has a single nonzero summand. -/
theorem exists_span_eq_sup (hj : IsInjectiveHull jh) (hR : IsFGCRing R) (x y : E) :
    ∃ z : E, Submodule.span R {x} ⊔ Submodule.span R {y} = Submodule.span R {z} := by
  classical
  obtain ⟨κ, a, hind, hsup⟩ := hR.exists_span_decomposition
    (Submodule.span R {x} ⊔ Submodule.span R {y})
    ((Submodule.fg_span_singleton x).sup (Submodule.fg_span_singleton y))
  by_cases hall : ∀ i, a i = 0
  · refine ⟨0, ?_⟩
    rw [← hsup, Submodule.span_zero_singleton]
    exact le_antisymm (iSup_le fun i => by rw [hall i, Submodule.span_zero_singleton]) bot_le
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
    refine ⟨a i₀, ?_⟩
    rw [← hsup]
    refine le_antisymm (iSup_le fun i => ?_)
      (le_iSup (fun i => Submodule.span R {a i}) i₀)
    by_cases hii : i = i₀
    · rw [hii]
    · have hai : a i = 0 := by
        by_contra hne
        have hdisj : Disjoint (Submodule.span R {a i}) (Submodule.span R {a i₀}) :=
          (hind i).mono_right
            (le_iSup_of_le i₀ (le_iSup (fun _ : i₀ ≠ i => Submodule.span R {a i₀}) (Ne.symm hii)))
        refine isEssential_of_ne_bot hj
          (N := Submodule.span R {a i₀}) (by simpa using hi₀)
          (Submodule.span R {a i}) (by simpa using hne) ?_
        rw [inf_comm]
        exact hdisj.eq_bot
      rw [hai, Submodule.span_zero_singleton]
      exact bot_le

/-- **Gill's (iv) ⟹ (i), the cyclic case**: any two cyclic submodules of `E` are comparable. -/
theorem span_singleton_total (hj : IsInjectiveHull jh) (hR : IsFGCRing R) (x y : E) :
    Submodule.span R {x} ≤ Submodule.span R {y} ∨
      Submodule.span R {y} ≤ Submodule.span R {x} := by
  obtain ⟨z, hz⟩ := exists_span_eq_sup hj hR x y
  have hxz : x ∈ Submodule.span R ({z} : Set E) := by
    rw [← hz]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
  have hyz : y ∈ Submodule.span R ({z} : Set E) := by
    rw [← hz]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  have hzxy : z ∈ Submodule.span R ({x} : Set E) ⊔ Submodule.span R ({y} : Set E) := by
    rw [hz]; exact Submodule.mem_span_singleton_self z
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hxz
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hyz
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hzxy
  obtain ⟨aa, ha⟩ := Submodule.mem_span_singleton.mp hp
  obtain ⟨bb, hb⟩ := Submodule.mem_span_singleton.mp hq
  -- `z = (aa * r + bb * s) • z`
  have hzz : ((1 : R) - (aa * r + bb * s)) • z = 0 := by
    have : z = (aa * r + bb * s) • z := by
      rw [add_smul, mul_smul, mul_smul, hr, hs, ha, hb, hpq]
    rw [sub_smul, one_smul, ← this, sub_self]
  by_cases hz0 : z = 0
  · left
    have : x = 0 := by rw [← hr, hz0, smul_zero]
    rw [this, Submodule.span_zero_singleton]
    exact bot_le
  · have hunit : IsUnit (aa * r + bb * s) := by
      by_contra hcon
      exact hz0 (by
        have h1 : IsUnit ((1 : R) - (aa * r + bb * s)) :=
          IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hcon
        obtain ⟨v, hv⟩ := h1
        calc z = (v.inv * v.val) • z := by rw [v.inv_val, one_smul]
        _ = v.inv • (v.val • z) := by rw [mul_smul]
        _ = 0 := by rw [hv, hzz, smul_zero])
    have hsplit : IsUnit (aa * r) ∨ IsUnit (bb * s) := by
      by_contra hcon
      push Not at hcon
      exact (mem_nonunits_iff.mp
        (by
          have := Ideal.add_mem (maximalIdeal R)
            ((mem_maximalIdeal _).mpr hcon.1) ((mem_maximalIdeal _).mpr hcon.2)
          exact (mem_maximalIdeal _).mp this)) hunit
    rcases hsplit with h | h
    · right
      have hru : IsUnit r := isUnit_of_mul_isUnit_right h
      obtain ⟨v, hv⟩ := hru
      have hzx : z ∈ Submodule.span R ({x} : Set E) := by
        refine Submodule.mem_span_singleton.mpr ⟨v.inv, ?_⟩
        rw [← hr, ← hv, ← mul_smul, v.inv_val, one_smul]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.span_singleton_le_iff_mem _ _|>.mpr hzx hyz)
    · left
      have hsu : IsUnit s := isUnit_of_mul_isUnit_right h
      obtain ⟨v, hv⟩ := hsu
      have hzy : z ∈ Submodule.span R ({y} : Set E) := by
        refine Submodule.mem_span_singleton.mpr ⟨v.inv, ?_⟩
        rw [← hs, ← hv, ← mul_smul, v.inv_val, one_smul]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.span_singleton_le_iff_mem _ _|>.mpr hzy hxz)

/-- **Gill's (iv) ⟹ (i)**: the submodule lattice of `E` is totally ordered. -/
theorem uniserial (hj : IsInjectiveHull jh) (hR : IsFGCRing R) (A B : Submodule R E) :
    A ≤ B ∨ B ≤ A := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hAB, hBA⟩ := hcon
  obtain ⟨x, hxA, hxB⟩ := IsConcreteLE.not_le_iff_exists.mp hAB
  obtain ⟨y, hyB, hyA⟩ := IsConcreteLE.not_le_iff_exists.mp hBA
  rcases span_singleton_total hj hR x y with h | h
  · exact hxB (h (Submodule.mem_span_singleton_self x) |> fun hm =>
      (Submodule.span_singleton_le_iff_mem _ _).mpr hyB hm)
  · exact hyA ((Submodule.span_singleton_le_iff_mem _ _).mpr hxA
      (h (Submodule.mem_span_singleton_self y)))

end Hull

/-! ### `E` cogenerates: the double-annihilator identity -/

section Cogen

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {jh : (R ⧸ maximalIdeal R) →ₗ[R] E}

/-- The **largest** ideal not containing a given nonzero `a`.  Over a local FGC ring the ideals
are totally ordered, so the ideals missing `a` form a chain and their supremum still misses `a`;
no Zorn's lemma is needed. -/
theorem exists_max_ideal_notMem (hR : IsFGCRing R) {a : R} (ha : a ≠ 0) :
    ∃ C : Ideal R, a ∉ C ∧ ∀ D : Ideal R, a ∉ D → D ≤ C := by
  classical
  set S : Set (Ideal R) := {C : Ideal R | a ∉ C} with hS
  have hbot : (⊥ : Ideal R) ∈ S := fun h => ha (Ideal.mem_bot.mp h)
  have : Nonempty ↥S := ⟨⟨⊥, hbot⟩⟩
  have hdir : Directed (· ≤ ·) (fun i : ↥S => (i : Ideal R)) := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    rcases ideal_total_of_isFGCRing hR p q with h | h
    · exact ⟨⟨q, hq⟩, h, le_rfl⟩
    · exact ⟨⟨p, hp⟩, le_rfl, h⟩
  refine ⟨⨆ i : ↥S, (i : Ideal R), ?_, ?_⟩
  · intro hmem
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hmem
    exact i.property hi
  · intro D hD
    exact le_iSup (fun i : ↥S => (i : Ideal R)) ⟨D, hD⟩

/-- **`E` cogenerates**: if `a ∉ I` then some `e ∈ E` is killed by `I` but not by `a`. -/
theorem exists_mem_annSub (hj : IsInjectiveHull jh) (hR : IsFGCRing R) {I : Ideal R} {a : R}
    (ha : a ∉ I) : ∃ e : E, e ∈ annSub E I ∧ a • e ≠ 0 := by
  classical
  have := isSimpleModule_residue (R := R)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ I.zero_mem)
  obtain ⟨C, hCa, hCmax⟩ := exists_max_ideal_notMem hR ha0
  have hIC : I ≤ C := hCmax I ha
  -- `𝔪 a ⊆ C`, because `a ∉ 𝔪 a` (Nakayama for a single element).
  have hmaC : ∀ m ∈ maximalIdeal R, m * a ∈ C := by
    have hD : a ∉ Submodule.map (LinearMap.toSpanSingleton R R a) (maximalIdeal R) := by
      rintro hmem
      obtain ⟨m, hm, hma⟩ := Submodule.mem_map.mp hmem
      have : ((1 : R) - m) * a = 0 := by
        rw [sub_mul, one_mul]
        have hma' : m * a = a := hma
        rw [hma', sub_self]
      have hu : IsUnit ((1 : R) - m) :=
        IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).mp hm)
      exact ha0 (by
        obtain ⟨v, hv⟩ := hu
        calc a = v.inv * (v.val * a) := by rw [← mul_assoc, v.inv_val, one_mul]
        _ = 0 := by rw [hv, this, mul_zero])
    intro m hm
    refine hCmax _ hD ?_
    exact Submodule.mem_map.mpr ⟨m, hm, rfl⟩
  -- `R ⧸ 𝔪 ↪ R ⧸ C`, `1 ↦ a`.
  set g : R →ₗ[R] R ⧸ C := (Submodule.mkQ C).comp (LinearMap.toSpanSingleton R R a) with hg
  have hgker : maximalIdeal R ≤ LinearMap.ker g := by
    intro m hm
    simp only [hg, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmaC m hm
  set k : (R ⧸ maximalIdeal R) →ₗ[R] R ⧸ C := Submodule.liftQ _ g hgker with hk
  have hk1 : k (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a := by
    change g 1 = _
    simp [hg]
  have hone : (Submodule.Quotient.mk 1 : R ⧸ maximalIdeal R) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact fun h => (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hkinj : Function.Injective k := by
    have hker := IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker k)
    rcases hker with h | h
    · exact LinearMap.ker_eq_bot.mp h
    · exfalso
      have : k (Submodule.Quotient.mk 1) = 0 := by
        have : (Submodule.Quotient.mk 1 : R ⧸ maximalIdeal R) ∈ LinearMap.ker k := by
          rw [h]; trivial
        exact this
      rw [hk1, Submodule.Quotient.mk_eq_zero] at this
      exact hCa this
  obtain ⟨h, hh⟩ := hj.injective_module.out k hkinj jh
  refine ⟨h (Submodule.Quotient.mk 1), ?_, ?_⟩
  · intro b hb
    have : b • (Submodule.Quotient.mk 1 : R ⧸ C) = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact hIC hb
    rw [← map_smul, this, map_zero]
  · have hae : a • h (Submodule.Quotient.mk 1) = h (Submodule.Quotient.mk a) := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hae, ← hk1, hh]
    exact fun hc => hone (hj.injective_map (by simpa using hc))

/-- **The double-annihilator identity** `Ann_R (Ann_E I) = I` — Gill's use of `E(R/𝔪)` as an
injective cogenerator. -/
theorem annihilator_annSub (hj : IsInjectiveHull jh) (hR : IsFGCRing R) (I : Ideal R) :
    (annSub E I).annihilator = I := by
  refine le_antisymm (fun a ha => ?_) (le_annihilator_annSub I)
  by_contra haI
  obtain ⟨e, he, hae⟩ := exists_mem_annSub (jh := jh) hj hR haI
  exact hae (Submodule.mem_annihilator.mp ha e he)

/-- `E` is a faithful `R`-module. -/
theorem annSub_ne_top (hj : IsInjectiveHull jh) (hR : IsFGCRing R) {I : Ideal R} (hI : I ≠ ⊥) :
    (annSub E I) ≠ ⊤ := by
  intro hc
  refine hI ?_
  rw [← annihilator_annSub (jh := jh) hj hR I, hc, ← annSub_bot (E := E),
    annihilator_annSub (jh := jh) hj hR]

end Cogen

/-! ### The congruence step -/

section Congruence

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {jh : (R ⧸ maximalIdeal R) →ₗ[R] E}

/-- **Gill's (i) ⟹ (ii)**: a pairwise solvable system of congruences whose moduli all contain a
fixed nonzero ideal `I₀` has a simultaneous solution. -/
theorem exists_congruence_solution (hj : IsInjectiveHull jh) (hR : IsFGCRing R)
    {κ : Type u} (J : κ → Ideal R) (xs : κ → R) (I₀ : Ideal R) (hI₀ : I₀ ≠ ⊥)
    (hle : ∀ α, I₀ ≤ J α) (hpair : ∀ α β, xs α - xs β ∈ J α ⊔ J β) :
    ∃ r : R, ∀ α, r - xs α ∈ J α := by
  classical
  by_cases htop : ∀ α, J α = ⊤
  · exact ⟨0, fun α => (htop α) ▸ Submodule.mem_top⟩
  push Not at htop
  obtain ⟨α₀, hα₀⟩ := htop
  have : Nonempty κ := ⟨α₀⟩
  -- a vector outside `Ann_E I₀`
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, e₀ ∉ annSub E I₀ := by
    by_contra hc
    push Not at hc
    exact annSub_ne_top (jh := jh) hj hR hI₀ (eq_top_iff.mpr fun e _ => hc e)
  set Ea : κ → Submodule R E := fun α => annSub E (J α) with hEa
  have he₀α : ∀ α, e₀ ∉ Ea α := fun α h => he₀ (annSub_mono (hle α) h)
  have hEale : ∀ α, Ea α ≤ Submodule.span R {e₀} := by
    intro α
    rcases uniserial hj hR (Ea α) (Submodule.span R {e₀}) with h | h
    · exact h
    · exact absurd (h (Submodule.mem_span_singleton_self e₀)) (he₀α α)
  set T : κ → Ideal R := fun α => (Ea α).comap (LinearMap.toSpanSingleton R E e₀) with hT
  have hTmem : ∀ (α : κ) (t : R), t ∈ T α ↔ t • e₀ ∈ Ea α := fun _ _ => Iff.rfl
  have hdirT : Directed (· ≤ ·) T := by
    intro α β
    rcases ideal_total_of_isFGCRing hR (T α) (T β) with h | h
    · exact ⟨β, h, le_rfl⟩
    · exact ⟨α, le_rfl, h⟩
  -- the partial maps "multiplication by `xs α`"
  set fα : ∀ α, ↥(T α) →ₗ[R] E := fun α =>
    (LinearMap.toSpanSingleton R E e₀).comp
      ((LinearMap.mulLeft R (xs α)).comp (T α).subtype) with hfα
  have hfα_apply : ∀ (α : κ) (t : ↥(T α)), fα α t = (xs α * (t : R)) • e₀ := by
    intro α t
    simp [hfα, LinearMap.toSpanSingleton_apply]
  have hcomp : ∀ (α β : κ) (t : R) (hα : t ∈ T α) (hβ : t ∈ T β),
      fα α ⟨t, hα⟩ = fα β ⟨t, hβ⟩ := by
    intro α β t hα hβ
    rw [hfα_apply, hfα_apply]
    have hv : ∀ c ∈ J α ⊔ J β, c • (t • e₀) = (0 : E) := by
      intro c hc
      obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hc
      rw [← hpq, add_smul, (hTmem α t).mp hα p hp, (hTmem β t).mp hβ q hq, add_zero]
    have := hv _ (hpair α β)
    rw [sub_smul, sub_eq_zero, smul_smul, smul_smul] at this
    exact this
  -- glue and extend
  set U : Ideal R := ⨆ α, T α with hU
  set ψ : ↥U →ₗ[R] E := liftDirected T hdirT fα hcomp with hψ
  obtain ⟨Φ, hΦ⟩ := hj.injective_module.out U.subtype (Submodule.injective_subtype U) ψ
  set w : E := Φ 1 with hw
  have hΦsmul : ∀ t : R, Φ t = t • w := by
    intro t
    rw [hw, ← map_smul]
    congr 1
    simp
  have hTw : ∀ (α : κ) (t : R), t ∈ T α → t • w = (xs α * t) • e₀ := by
    intro α t ht
    have htU : t ∈ U := le_iSup T α ht
    have h1 : Φ ((⟨t, htU⟩ : ↥U) : R) = ψ ⟨t, htU⟩ := hΦ ⟨t, htU⟩
    rw [← hΦsmul]
    rw [show ((⟨t, htU⟩ : ↥U) : R) = t from rfl] at h1
    rw [h1, hψ, liftDirected_apply T hdirT fα hcomp ⟨t, htU⟩ α ht, hfα_apply]
  -- `w` lies in `R e₀`
  obtain ⟨r, hr⟩ : ∃ r : R, w = r • e₀ := by
    rcases span_singleton_total hj hR w e₀ with h | h
    · exact (Submodule.mem_span_singleton.mp (h (Submodule.mem_span_singleton_self w))).imp
        fun _ h => h.symm
    · obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (h (Submodule.mem_span_singleton_self e₀))
      -- `1 - s * xs α₀` kills `Ea α₀`, hence lies in `J α₀ ≤ 𝔪`, so `s` is a unit
      have hkill : ∀ e ∈ Ea α₀, ((1 : R) - s * xs α₀) • e = 0 := by
        intro e he
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hEale α₀ he)
        have htT : t ∈ T α₀ := by rw [hTmem, ht]; exact he
        have h1 : t • e₀ = (s * xs α₀ * t) • e₀ := by
          calc t • e₀ = t • (s • w) := by rw [hs]
          _ = s • (t • w) := by rw [smul_comm]
          _ = s • ((xs α₀ * t) • e₀) := by rw [hTw α₀ t htT]
          _ = (s * xs α₀ * t) • e₀ := by rw [smul_smul, ← mul_assoc]
        rw [← ht, sub_smul, one_smul, smul_smul, ← h1, sub_self]
      have hmem : (1 : R) - s * xs α₀ ∈ J α₀ := by
        rw [← annihilator_annSub (jh := jh) hj hR (J α₀), Submodule.mem_annihilator]
        exact hkill
      have hnu : (1 : R) - s * xs α₀ ∈ nonunits R :=
        (mem_maximalIdeal _).mp (IsLocalRing.le_maximalIdeal hα₀ hmem)
      have hsu : IsUnit (s * xs α₀) := IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ hnu
      obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_left hsu
      refine ⟨v.inv, ?_⟩
      calc w = (v.inv * v.val) • w := by rw [v.inv_val, one_smul]
      _ = v.inv • (s • w) := by rw [mul_smul, hv]
      _ = v.inv • e₀ := by rw [hs]
  -- conclude
  refine ⟨r, fun α => ?_⟩
  rw [← annihilator_annSub (jh := jh) hj hR (J α), Submodule.mem_annihilator]
  intro e he
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hEale α he)
  have htT : t ∈ T α := by rw [hTmem, ht]; exact he
  rw [← ht, sub_smul, smul_smul, smul_smul, mul_comm r t, ← smul_smul, ← hr, hTw α t htT,
    sub_self]

end Congruence

end Gill

/-! ### The theorem -/

open IsLocalRing in
/-- **Gill 1971, Theorem (iv) ⟹ (ii)** (equivalently Matlis 1966 / Lafon 1969): a **local FGC
ring is an almost maximal valuation ring**.

This is the converse of `Kaplansky.isFGCRing_of_isAlmostMaximalValuation` (`T505`), and is
ingredient 1 of Vámos's Theorem B (`IsFGCFactor.of_isFGCRing_of_unique_minimalPrime`). -/
theorem isAlmostMaximalValuation_of_isFGCRing {R : Type u} [CommRing R] [IsLocalRing R]
    (hR : IsFGCRing R) : IsAlmostMaximalValuation R := by
  classical
  obtain ⟨E, _, _, jh, hj⟩ := exists_isInjectiveHull (R := R) (R ⧸ maximalIdeal R)
  refine ⟨ideal_total_of_isFGCRing hR, fun I hI => ?_⟩
  intro κ b rr hpairq
  -- lift the system to `R`
  choose xs hxs using fun α => Ideal.Quotient.mk_surjective (I := I) (rr α)
  set J : κ → Ideal R := fun α => (b α).comap (Ideal.Quotient.mk I) with hJ
  have hle : ∀ α, I ≤ J α := by
    intro α c hc
    simp only [hJ, Ideal.mem_comap]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hc]
    exact Submodule.zero_mem _
  have hpair : ∀ α β, xs α - xs β ∈ J α ⊔ J β := by
    intro α β
    obtain ⟨z, hzα, hzβ⟩ := hpairq α β
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hα : y - xs α ∈ J α := by
      simp only [hJ, Ideal.mem_comap, map_sub, hxs]
      exact hzα
    have hβ : y - xs β ∈ J β := by
      simp only [hJ, Ideal.mem_comap, map_sub, hxs]
      exact hzβ
    have : xs α - xs β = (y - xs β) - (y - xs α) := by ring
    rw [this]
    exact Submodule.sub_mem _ (Ideal.mem_sup_right hβ) (Ideal.mem_sup_left hα)
  obtain ⟨r, hr⟩ := Gill.exists_congruence_solution (jh := jh) hj hR J xs I hI hle hpair
  refine ⟨Ideal.Quotient.mk I r, fun α => ?_⟩
  have := hr α
  simp only [hJ, Ideal.mem_comap, map_sub, hxs] at this
  exact this

end DartLean
