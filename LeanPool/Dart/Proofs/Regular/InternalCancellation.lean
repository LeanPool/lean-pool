/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.CentralCover
public import LeanPool.Dart.Proofs.Injectivity.InjectiveHull
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Internal cancellation, module by module

This file is the reusable half of **Utumi's Theorem 5.6** (*On continuous rings and self injective
rings*, Trans. AMS **118** (1965), 158–173) = **Goodearl 9.17** ("a directly finite regular right
self-injective ring is unit regular"): *a Dedekind-finite left self-injective ring has internal
cancellation*.  The assembly over `R ⧸ J(R)` lives in
    `DartLean/Slop/Injectivity/UtumiUnitRegular.lean`
(`UtumiUnitRegular.exists_linearEquiv_of_isCompl`), which is what `T232` runs on.

The argument replaces Goodearl's route through **general comparability** (9.14/9.15, a Zorn
argument over partial isomorphisms of nonsingular injective modules plus the *complete* Boolean
algebra of central idempotents) by a single application of Berberian's **central cover**
(`DartLean/Slop/Annihilators/CentralCover.lean`), which needs no completeness at all.  What is
    left is:

1. `exists_maximal_isPartialIso` — Zorn over `IsPartialIso B₁ B₂`, the submodules `G ≤ B₁ × B₂`
   of `M × M` on which both projections are injective, i.e. graphs of isomorphisms between a
   submodule of `B₁` and a submodule of `B₂`.  `dom G`, `cod G` and `IsPartialIso.equiv` read off
   the domain, codomain and the isomorphism between them.
2. `injective_dom_cod_of_maximal` — for a **maximal** `G` (with `B₁`, `B₂` injective) both
   `dom G` and `cod G` are injective, hence direct summands: otherwise `dom G ≃ cod G` extends to
   the injective hulls computed *inside* `B₁` and `B₂` (`exists_isEssentialIn_injective_le` plus
   Eckmann–Schopf, `InjectiveHull.lean`) and the graph of the extension is strictly larger.
3. `eq_bot_of_maximal` — a maximal `G` leaves no isomorphic pair of nonzero submodules outside
   `dom G` and `cod G`: `G ⊔ graphOf ψ` would be strictly larger.
4. `mul_mul_mem_jacobson_of_maximal` — the ring-theoretic payoff at `M = R`: if the two leftover
   summands are `R e'` and `R f'`, then `e' R f' ⊆ J(R)`.  Right multiplication by `x = e' z f'`
   is injective on a complement `C` of `l(x) ⊓ R e'` inside `R e'` and lands in `R f'`, so (3)
   kills `C`; then `l(x) ⊇ (l(x) ⊓ R e') ⊕ R (1 - e')` is essential, i.e. `x ∈ Z(_R R) = J(R)`.
5. `exists_central_separating` — **the substitute for general comparability**: in a semiprime
   left nonsingular left CS ring, `f R e = 0` forces the central covers `C(e)`, `C(f)` to be
   *orthogonal* central idempotents lying over `e` and `f`.
6. `eq_zero_of_central_separation` — Dedekind finiteness of the corner ring at a central
   idempotent then forces `e = 0` as soon as `1 - e` and `1 - f` are equivalent idempotents.

Everything except (4)–(6) is stated for an arbitrary module `M`, so the partial-isomorphism layer
is available for any cancellation-style argument.
-/

@[expose] public section

universe u

namespace DartLean



namespace InternalCancellation

variable {R : Type u} [Ring R]

/-! ## Elementary idempotent bookkeeping -/

/-- Dedekind finiteness is inherited by the corner ring at a **central** idempotent, in the
elementwise form actually used below. -/
theorem mul_eq_central_symm (hdf : IsDedekindFiniteMonoid R) {s a b : R}
    (hs : IsIdempotentElem s) (hsc : s ∈ Set.center R) (ha : s * a = a) (hb : s * b = b)
    (hab : a * b = s) : b * a = s := by
  have hac : a * s = a := by rw [(Semigroup.mem_center_iff.mp hsc) a, ha]
  have hbc : b * s = b := by rw [(Semigroup.mem_center_iff.mp hsc) b, hb]
  have h1 : (a + (1 - s)) * (b + (1 - s)) = 1 := by
    have h2 : a * (1 - s) = 0 := by rw [mul_sub, mul_one, hac, sub_self]
    have h3 : (1 - s) * b = 0 := by rw [sub_mul, one_mul, hb, sub_self]
    have h4 : (1 - s) * (1 - s) = 1 - s := by
      have := hs.eq; noncomm_ring [this]
    calc (a + (1 - s)) * (b + (1 - s))
        = a * b + a * (1 - s) + (1 - s) * b + (1 - s) * (1 - s) := by noncomm_ring
      _ = 1 := by rw [hab, h2, h3, h4]; abel
  have h5 := hdf.mul_eq_one_symm h1
  have h6 : b * (1 - s) = 0 := by rw [mul_sub, mul_one, hbc, sub_self]
  have h7 : (1 - s) * a = 0 := by rw [sub_mul, one_mul, ha, sub_self]
  have h8 : (1 - s) * (1 - s) = 1 - s := by have := hs.eq; noncomm_ring [this]
  have : b * a + (1 - s) = 1 := by
    calc b * a + (1 - s) = b * a + b * (1 - s) + (1 - s) * a + (1 - s) * (1 - s) := by
          rw [h6, h7, h8]; abel
      _ = (b + (1 - s)) * (a + (1 - s)) := by noncomm_ring
      _ = 1 := h5
  have := this
  linear_combination (norm := noncomm_ring) this


/-- An isomorphism `R p ≃ R q` of left ideals generated by idempotents is realized by a pair of
elements: `a * b = p` and `b * a = q`, i.e. `p` and `q` are *equivalent* idempotents. -/
theorem exists_mul_eq_of_linearEquiv {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (φ : (Ideal.span {p} : Ideal R) ≃ₗ[R] (Ideal.span {q} : Ideal R)) :
    ∃ a b : R, a * b = p ∧ b * a = q := by
  have hpm : p ∈ (Ideal.span {p} : Ideal R) := Ideal.mem_span_singleton_self p
  have hqm : q ∈ (Ideal.span {q} : Ideal R) := Ideal.mem_span_singleton_self q
  set a : R := (φ ⟨p, hpm⟩ : R) with ha
  set b : R := (φ.symm ⟨q, hqm⟩ : R) with hb
  have hfwd : ∀ x (hx : x ∈ (Ideal.span {p} : Ideal R)), (φ ⟨x, hx⟩ : R) = x * a := by
    intro x hx
    have hxp : (⟨x, hx⟩ : (Ideal.span {p} : Ideal R)) = x • (⟨p, hpm⟩ : (Ideal.span {p} : Ideal
      R)) := by
      ext; simpa [smul_eq_mul] using ((TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp hx).symm
    rw [hxp, map_smul]
    simp [ha, smul_eq_mul]
  have hbwd : ∀ y (hy : y ∈ (Ideal.span {q} : Ideal R)), (φ.symm ⟨y, hy⟩ : R) = y * b := by
    intro y hy
    have hyq : (⟨y, hy⟩ : (Ideal.span {q} : Ideal R)) = y • (⟨q, hqm⟩ : (Ideal.span {q} : Ideal
      R)) := by
      ext; simpa [smul_eq_mul] using ((TauCeti.mem_span_singleton_iff_mul_eq_self hq).mp hy).symm
    rw [hyq, map_smul]
    simp [hb, smul_eq_mul]
  refine ⟨a, b, ?_, ?_⟩
  · have h := congrArg (fun z : (Ideal.span {p} : Ideal R) => (z : R)) (φ.symm_apply_apply ⟨p, hpm⟩)
    simp only at h
    rw [← h]
    have := hbwd a (φ ⟨p, hpm⟩).property
    rw [← this]
  · have h := congrArg (fun z : (Ideal.span {q} : Ideal R) => (z : R)) (φ.apply_symm_apply ⟨q, hqm⟩)
    simp only at h
    rw [← h]
    have := hfwd b (φ.symm ⟨q, hqm⟩).property
    rw [← this]


/-! ## Module-theoretic helpers -/

section Modules

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- The join of two **disjoint** submodules is their product.  (Mathlib's
`Submodule.prodEquivOfIsCompl` only covers the case where the join is everything.) -/
theorem nonempty_linearEquiv_prod_sup {A B : Submodule R M} (h : Disjoint A B) :
    Nonempty ((A × B) ≃ₗ[R] ↥(A ⊔ B)) := by
  set f : (A × B) →ₗ[R] M := A.subtype.coprod B.subtype with hf
  have hrange : LinearMap.range f = A ⊔ B := by
    rw [hf, LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
  have hker : LinearMap.ker f = ⊥ := by
    rw [hf, LinearMap.ker_coprod_of_disjoint_range, Submodule.ker_subtype,
      Submodule.ker_subtype, Submodule.prod_bot]
    rwa [Submodule.range_subtype, Submodule.range_subtype]
  exact ⟨(LinearEquiv.ofInjective f (LinearMap.ker_eq_bot.mp hker)).trans
    (LinearEquiv.ofEq _ _ hrange)⟩

/-- Essentiality is preserved by pushing forward along an **injective** linear map. -/
theorem isEssentialIn_map_of_injective {N : Type u} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) {A B : Submodule R M}
    (h : IsEssentialIn A B) : IsEssentialIn (A.map f) (B.map f) := by
  refine ⟨Submodule.map_mono h.le, fun K hK hK0 hcon => ?_⟩
  have hKle : K.comap f ≤ B := by
    intro x hx
    have : f x ∈ B.map f := hK hx
    obtain ⟨y, hy, hxy⟩ := this
    rwa [← hf hxy]
  have hK0' : K.comap f ≠ ⊥ := by
    intro h0
    refine hK0 (le_antisymm (fun z hz => ?_) bot_le)
    obtain ⟨y, hy, rfl⟩ := hK hz
    have : y ∈ K.comap f := hz
    rw [h0, Submodule.mem_bot] at this
    simp [this]
  refine h.2 _ hKle hK0' (le_antisymm (fun z hz => ?_) bot_le)
  have : f z ∈ A.map f ⊓ K := ⟨Submodule.mem_map_of_mem hz.1, hz.2⟩
  rw [hcon, Submodule.mem_bot] at this
  simpa [Submodule.mem_bot] using hf (by simpa using this)

end Modules


/-! ## Partial isomorphisms as graphs -/

section Graph

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- The graph of an isomorphism `φ : U ≃ₗ V` between two submodules of `M`, as a submodule of
`M × M`. -/
def graphOf {U V : Submodule R M} (φ : U ≃ₗ[R] V) : Submodule R (M × M) :=
  LinearMap.range (LinearMap.prod U.subtype (V.subtype ∘ₗ (φ : U →ₗ[R] V)))

theorem mem_graphOf {U V : Submodule R M} (φ : U ≃ₗ[R] V) {z : M × M} :
    z ∈ graphOf φ ↔ ∃ h : z.1 ∈ U, ((φ ⟨z.1, h⟩ : V) : M) = z.2 := by
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨h, hz⟩
    exact ⟨⟨z.1, h⟩, by ext <;> simp [hz]⟩

theorem graphOf_le_prod {U V : Submodule R M} (φ : U ≃ₗ[R] V) {B₁ B₂ : Submodule R M}
    (hU : U ≤ B₁) (hV : V ≤ B₂) : graphOf φ ≤ B₁.prod B₂ := by
  rintro z hz
  obtain ⟨h, hz⟩ := (mem_graphOf φ).mp hz
  exact ⟨hU h, hz ▸ hV (φ ⟨z.1, h⟩).property⟩

/-- A submodule of `M × M` is a **partial isomorphism** from `B₁` to `B₂` when it is the graph of
an isomorphism between a submodule of `B₁` and a submodule of `B₂`: it sits inside `B₁ × B₂` and
neither projection has a kernel. -/
structure IsPartialIso (B₁ B₂ : Submodule R M) (G : Submodule R (M × M)) : Prop where
  le_prod : G ≤ B₁.prod B₂
  fst : ∀ z ∈ G, z.1 = 0 → z.2 = 0
  snd : ∀ z ∈ G, z.2 = 0 → z.1 = 0

/-- The domain of a partial isomorphism. -/
def dom (G : Submodule R (M × M)) : Submodule R M := G.map (LinearMap.fst R M M)

/-- The codomain of a partial isomorphism. -/
def cod (G : Submodule R (M × M)) : Submodule R M := G.map (LinearMap.snd R M M)

theorem mem_dom {G : Submodule R (M × M)} {x : M} : x ∈ dom G ↔ ∃ y, (x, y) ∈ G := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact ⟨b, hab⟩
  · rintro ⟨y, hy⟩; exact ⟨(x, y), hy, rfl⟩

theorem mem_cod {G : Submodule R (M × M)} {y : M} : y ∈ cod G ↔ ∃ x, (x, y) ∈ G := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact ⟨a, hab⟩
  · rintro ⟨x, hx⟩; exact ⟨(x, y), hx, rfl⟩

variable {B₁ B₂ : Submodule R M} {G : Submodule R (M × M)}

theorem IsPartialIso.dom_le (h : IsPartialIso B₁ B₂ G) : dom G ≤ B₁ := by
  rintro x hx
  obtain ⟨y, hy⟩ := mem_dom.mp hx
  exact (h.le_prod hy).1

theorem IsPartialIso.cod_le (h : IsPartialIso B₁ B₂ G) : cod G ≤ B₂ := by
  rintro y hy
  obtain ⟨x, hx⟩ := mem_cod.mp hy
  exact (h.le_prod hx).2

theorem IsPartialIso.injective_fst (h : IsPartialIso B₁ B₂ G) :
    Function.Injective ((LinearMap.fst R M M).domRestrict G) := by
  intro z w hzw
  have hzw' : (z : M × M).1 = (w : M × M).1 := hzw
  have hmem : ((z : M × M) - (w : M × M)) ∈ G := G.sub_mem z.property w.property
  have h1 : ((z : M × M) - (w : M × M)).1 = 0 := sub_eq_zero.mpr hzw'
  have h2 : ((z : M × M) - (w : M × M)).2 = 0 := h.fst _ hmem h1
  exact Subtype.ext (Prod.ext_iff.mpr ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩)

theorem IsPartialIso.injective_snd (h : IsPartialIso B₁ B₂ G) :
    Function.Injective ((LinearMap.snd R M M).domRestrict G) := by
  intro z w hzw
  have hzw' : (z : M × M).2 = (w : M × M).2 := hzw
  have hmem : ((z : M × M) - (w : M × M)) ∈ G := G.sub_mem z.property w.property
  have h2 : ((z : M × M) - (w : M × M)).2 = 0 := sub_eq_zero.mpr hzw'
  have h1 : ((z : M × M) - (w : M × M)).1 = 0 := h.snd _ hmem h2
  exact Subtype.ext (Prod.ext_iff.mpr ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩)

/-- `G ≃ dom G`, by the first projection. -/
noncomputable def IsPartialIso.domEquiv (h : IsPartialIso B₁ B₂ G) : G ≃ₗ[R] dom G :=
  (LinearEquiv.ofInjective _ h.injective_fst).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict G (LinearMap.fst R M M)))

/-- `G ≃ cod G`, by the second projection. -/
noncomputable def IsPartialIso.codEquiv (h : IsPartialIso B₁ B₂ G) : G ≃ₗ[R] cod G :=
  (LinearEquiv.ofInjective _ h.injective_snd).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict G (LinearMap.snd R M M)))

/-- The isomorphism between the domain and the codomain of a partial isomorphism. -/
noncomputable def IsPartialIso.equiv (h : IsPartialIso B₁ B₂ G) : dom G ≃ₗ[R] cod G :=
  h.domEquiv.symm.trans h.codEquiv

theorem IsPartialIso.equiv_apply (h : IsPartialIso B₁ B₂ G) {x y : M} (hxy : (x, y) ∈ G) :
    ((h.equiv ⟨x, mem_dom.mpr ⟨y, hxy⟩⟩ : cod G) : M) = y := by
  have hd : (⟨x, mem_dom.mpr ⟨y, hxy⟩⟩ : dom G) = h.domEquiv ⟨(x, y), hxy⟩ := Subtype.ext rfl
  rw [hd, IsPartialIso.equiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

end Graph


/-! ## Zorn: maximal partial isomorphisms -/

section Zorn

variable {M : Type u} [AddCommGroup M] [Module R M]

theorem exists_maximal_isPartialIso (B₁ B₂ : Submodule R M) :
    ∃ G : Submodule R (M × M), Maximal (fun G' => IsPartialIso B₁ B₂ G') G := by
  have hbot : IsPartialIso B₁ B₂ (⊥ : Submodule R (M × M)) := by
    refine ⟨bot_le, ?_, ?_⟩ <;>
      · intro z hz _
        simp only [Submodule.mem_bot] at hz
        simp [hz]
  obtain ⟨G, -, hmax⟩ :
      ∃ G, (⊥ : Submodule R (M × M)) ≤ G ∧
        Maximal (· ∈ {G' : Submodule R (M × M) | IsPartialIso B₁ B₂ G'}) G := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) ⊥ hbot
    refine ⟨sSup ch, ?_, fun z hz => le_sSup hz⟩
    change IsPartialIso B₁ B₂ (sSup ch)
    have hmem : ∀ z ∈ sSup ch, ∃ J ∈ ch, z ∈ J := fun z hz =>
      (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hz
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨J, hJ, hzJ⟩ := hmem z hz
      exact (hchsub hJ).le_prod hzJ
    · obtain ⟨J, hJ, hzJ⟩ := hmem z hz
      exact (hchsub hJ).fst z hzJ
    · obtain ⟨J, hJ, hzJ⟩ := hmem z hz
      exact (hchsub hJ).snd z hzJ
  exact ⟨G, hmax⟩

end Zorn

/-! ## Injective hulls inside a summand -/

section Hulls

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- An injective hull of `N` computed **inside** an injective submodule `B` containing it. -/
theorem exists_isEssentialIn_injective_le {B : Submodule R M} (hB : Module.Injective R B)
    (N : Submodule R M) (hN : N ≤ B) :
    ∃ E : Submodule R M, IsEssentialIn N E ∧ E ≤ B ∧ Module.Injective R E := by
  obtain ⟨E₀, hess, -, -, hE₀inj⟩ :=
    exists_isCompl_isEssentialIn_of_injective hB (N.comap B.subtype)
  refine ⟨E₀.map B.subtype, ?_, ?_, ?_⟩
  · have := isEssentialIn_map_of_injective B.subtype B.injective_subtype hess
    rwa [Submodule.map_comap_eq_self (by simpa using hN)] at this
  · rintro x ⟨z, -, rfl⟩; exact z.property
  · exact injective_of_linearEquiv
      (Submodule.equivMapOfInjective B.subtype B.injective_subtype E₀) hE₀inj

end Hulls


/-! ## A maximal partial isomorphism has summands for domain and codomain -/

section Maximal

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- **Step 1 of the cancellation argument.**  For a *maximal* partial isomorphism `G` from `B₁` to
`B₂` (with `B₁`, `B₂` injective), both `dom G` and `cod G` are injective modules — hence direct
summands.  Otherwise the isomorphism `dom G ≃ cod G` extends to their injective hulls, computed
inside `B₁` and `B₂`, and the graph of that extension is a strictly larger partial isomorphism. -/
theorem injective_dom_cod_of_maximal {B₁ B₂ : Submodule R M}
    (hB₁ : Module.Injective R B₁) (hB₂ : Module.Injective R B₂)
    {G : Submodule R (M × M)} (hmax : Maximal (fun G' => IsPartialIso B₁ B₂ G') G) :
    Module.Injective R (dom G) ∧ Module.Injective R (cod G) := by
  obtain ⟨EX, hXE, hEXB, hEXinj⟩ := exists_isEssentialIn_injective_le hB₁ (dom G) hmax.1.dom_le
  obtain ⟨EY, hYE, hEYB, hEYinj⟩ := exists_isEssentialIn_injective_le hB₂ (cod G) hmax.1.cod_le
  have hh1 : IsInjectiveHull (Submodule.inclusion hXE.le) := isInjectiveHull_inclusion hXE hEXinj
  have hh2 : IsInjectiveHull (Submodule.inclusion hYE.le) := isInjectiveHull_inclusion hYE hEYinj
  have hh2' : IsInjectiveHull
      ((Submodule.inclusion hYE.le) ∘ₗ (hmax.1.equiv : dom G →ₗ[R] cod G)) :=
    hh2.comp_linearEquiv hmax.1.equiv
  obtain ⟨ê, hê⟩ := IsInjectiveHull.linearEquiv hh1 hh2'
  set G' : Submodule R (M × M) := graphOf ê with hG'
  have hGle : G ≤ G' := by
    rintro ⟨x, y⟩ hxy
    have hxdom : x ∈ dom G := mem_dom.mpr ⟨y, hxy⟩
    refine (mem_graphOf ê).mpr ⟨hXE.le hxdom, ?_⟩
    have h := hê ⟨x, hxdom⟩
    have h' : ((ê ⟨x, hXE.le hxdom⟩ : EY) : M) = y := by
      have hcoe := congrArg (fun z : EY => (z : M)) h
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hcoe
      rw [show (Submodule.inclusion hXE.le ⟨x, hxdom⟩) = ⟨x, hXE.le hxdom⟩ from rfl] at hcoe
      rw [hcoe]
      exact hmax.1.equiv_apply hxy
    exact h'
  have hpi : IsPartialIso B₁ B₂ G' := by
    refine ⟨graphOf_le_prod ê hEXB hEYB, ?_, ?_⟩
    · rintro ⟨x, y⟩ hz hx
      obtain ⟨hxE, hxy⟩ := (mem_graphOf ê).mp hz
      simp only at hx hxy
      subst hx
      rw [← hxy]
      have hz0 : (⟨0, hxE⟩ : EX) = 0 := rfl
      rw [hz0]
      simp
    · rintro ⟨x, y⟩ hz hy
      obtain ⟨hxE, hxy⟩ := (mem_graphOf ê).mp hz
      simp only at hy hxy
      subst hy
      have h0 : (ê ⟨x, hxE⟩ : EY) = 0 := Subtype.ext hxy
      have hx0 : (⟨x, hxE⟩ : EX) = 0 := ê.injective (by rw [h0, map_zero])
      exact congrArg Subtype.val hx0
  have hle : G' ≤ G := hmax.2 hpi hGle
  have hEXdom : EX ≤ dom G := by
    intro u hu
    refine mem_dom.mpr ⟨((ê ⟨u, hu⟩ : EY) : M), hle ?_⟩
    exact (mem_graphOf ê).mpr ⟨hu, rfl⟩
  have hEYcod : EY ≤ cod G := by
    intro v hv
    refine mem_cod.mpr ⟨((ê.symm ⟨v, hv⟩ : EX) : M), hle ?_⟩
    refine (mem_graphOf ê).mpr ⟨(ê.symm ⟨v, hv⟩).property, ?_⟩
    simp
  constructor
  · have : dom G = EX := le_antisymm hXE.le hEXdom
    rw [this]; exact hEXinj
  · have : cod G = EY := le_antisymm hYE.le hEYcod
    rw [this]; exact hEYinj

end Maximal


section Step4

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- **Step 2 of the cancellation argument.**  A maximal partial isomorphism leaves *no* isomorphic
pair of nonzero submodules outside its domain and codomain: if `U ≤ B₁` misses `dom G`, `V ≤ B₂`
misses `cod G` and `U ≃ V`, then `U = ⊥`.  Otherwise `G ⊔ graph ψ` is a strictly larger partial
isomorphism. -/
theorem eq_bot_of_maximal {B₁ B₂ : Submodule R M} {G : Submodule R (M × M)}
    (hmax : Maximal (fun G' => IsPartialIso B₁ B₂ G') G) {U V : Submodule R M}
    (hU : U ≤ B₁) (hV : V ≤ B₂) (hUd : Disjoint U (dom G)) (hVc : Disjoint V (cod G))
    (ψ : U ≃ₗ[R] V) : U = ⊥ := by
  have hpi : IsPartialIso B₁ B₂ (G ⊔ graphOf ψ) := by
    refine ⟨sup_le hmax.1.le_prod (graphOf_le_prod ψ hU hV), ?_, ?_⟩
    · rintro z hz hz1
      obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨hw1, hw2⟩ := (mem_graphOf ψ).mp hw
      have hg1 : g.1 ∈ dom G := mem_dom.mpr ⟨g.2, hg⟩
      have hsum : g.1 + w.1 = 0 := hz1
      have hneg : w.1 = -g.1 := by linear_combination (norm := abel) hsum
      have hmem : w.1 ∈ U ⊓ dom G := ⟨hw1, by rw [hneg]; exact neg_mem hg1⟩
      have hw1' : w.1 = 0 := by simpa using hUd.le_bot hmem
      have hg1' : g.1 = 0 := by rw [hw1', add_zero] at hsum; exact hsum
      have hg2 : g.2 = 0 := hmax.1.fst g hg hg1'
      have hzero : (⟨w.1, hw1⟩ : U) = 0 := Subtype.ext hw1'
      have hw2' : w.2 = 0 := by simp [← hw2, hzero]
      change g.2 + w.2 = 0
      rw [hg2, hw2', add_zero]
    · rintro z hz hz2
      obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨hw1, hw2⟩ := (mem_graphOf ψ).mp hw
      have hg2 : g.2 ∈ cod G := mem_cod.mpr ⟨g.1, hg⟩
      have hw2mem : w.2 ∈ V := hw2 ▸ (ψ ⟨w.1, hw1⟩).property
      have hsum : g.2 + w.2 = 0 := hz2
      have hneg : w.2 = -g.2 := by linear_combination (norm := abel) hsum
      have hmem : w.2 ∈ V ⊓ cod G := ⟨hw2mem, by rw [hneg]; exact neg_mem hg2⟩
      have hw2' : w.2 = 0 := by simpa using hVc.le_bot hmem
      have hg2' : g.2 = 0 := by rw [hw2', add_zero] at hsum; exact hsum
      have hg1 : g.1 = 0 := hmax.1.snd g hg hg2'
      have h0 : (ψ ⟨w.1, hw1⟩ : V) = 0 := Subtype.ext (by rw [hw2]; exact hw2')
      have hz0 : (⟨w.1, hw1⟩ : U) = 0 := by
        apply ψ.injective
        rw [h0, map_zero]
      have hw1' : w.1 = 0 := congrArg Subtype.val hz0
      change g.1 + w.1 = 0
      rw [hg1, hw1', add_zero]
  have hle : G ⊔ graphOf ψ ≤ G := hmax.2 hpi le_sup_left
  have hUdom : U ≤ dom G := by
    intro u hu
    exact mem_dom.mpr ⟨((ψ ⟨u, hu⟩ : V) : M),
      hle (Submodule.mem_sup_right ((mem_graphOf ψ).mpr ⟨hu, rfl⟩))⟩
  exact le_antisymm (hUd le_rfl hUdom) bot_le

end Step4


/-! ## Step 3: the two leftover summands annihilate each other modulo the radical -/

section Leftover

/-- **Step 3 of the cancellation argument.**  If `R e'` sits inside `B₁` away from `dom G` and
`R f'` sits inside `B₂` away from `cod G`, for a *maximal* partial isomorphism `G`, then
`e' R f' ⊆ J(R)`.

Right multiplication by `x = e' z f'` is injective on a complement `C` of `l(x) ⊓ R e'` inside
`R e'`, and carries it into `R f'`; `eq_bot_of_maximal` therefore kills `C`, so `l(x) ⊓ R e'` is
essential in `R e'`.  Adding `R (1 - e') ⊆ l(x)` makes `l(x)` essential in `R`, i.e.
`x ∈ Z(_R R) = J(R)`. -/
theorem mul_mul_mem_jacobson_of_maximal (hinj : Module.Injective R R)
    {B₁ B₂ : Submodule R R} {G : Submodule R (R × R)}
    (hmax : Maximal (fun G' => IsPartialIso B₁ B₂ G') G)
    {e' f' : R} (he' : IsIdempotentElem e') (hf' : IsIdempotentElem f')
    (hX'B : (Ideal.span {e'} : Ideal R) ≤ B₁) (hY'B : (Ideal.span {f'} : Ideal R) ≤ B₂)
    (hXd : Disjoint (Ideal.span {e'} : Ideal R) (dom G))
    (hYd : Disjoint (Ideal.span {f'} : Ideal R) (cod G))
    (z : R) : e' * z * f' ∈ Ring.jacobson R := by
  set x : R := e' * z * f' with hxdef
  have hxf : x * f' = x := by rw [hxdef, mul_assoc, hf'.eq]
  have hcompl := isCompl_span_singleton_idempotent he'
  set L : Ideal R := leftAnnihilator {x} ⊓ Ideal.span {e'} with hL
  have hLdisj : Disjoint L (Ideal.span {1 - e'} : Ideal R) :=
    hcompl.disjoint.mono_left (inf_le_right)
  obtain ⟨D, hDle, hDmax⟩ := exists_maximal_disjoint_of_le hLdisj
  have hess : IsEssential (L ⊔ D) := isEssential_sup_of_maximal_disjoint hDmax
  set C : Ideal R := D ⊓ Ideal.span {e'} with hC
  have hDeq : D = C ⊔ Ideal.span {1 - e'} := by
    have hmod : (Ideal.span {1 - e'} ⊔ Ideal.span {e'}) ⊓ D
        = Ideal.span {1 - e'} ⊔ (Ideal.span {e'} ⊓ D) := sup_inf_assoc_of_le _ hDle
    rw [sup_comm (Ideal.span {1 - e'}) (Ideal.span {e'}), hcompl.sup_eq_top, top_inf_eq] at hmod
    rw [hC, inf_comm D (Ideal.span {e'}), sup_comm]
    exact hmod
  -- right multiplication by `x` is injective on `C`
  set m : C →ₗ[R] R := (LinearMap.mulRight R x).domRestrict C with hm
  have hminj : Function.Injective m := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨c, hc⟩ hker
    have hcx : c * x = 0 := by simpa [hm, LinearMap.domRestrict] using hker
    have hmem : c ∈ L ⊓ D := ⟨⟨mem_leftAnnihilator_singleton.mpr hcx, hc.2⟩, hc.1⟩
    have : c = 0 := by simpa using hDmax.1.le_bot hmem
    simpa [Submodule.mem_bot, Subtype.ext_iff] using this
  set ψ : C ≃ₗ[R] LinearMap.range m := LinearEquiv.ofInjective m hminj with hψ
  have hVle : LinearMap.range m ≤ (Ideal.span {f'} : Ideal R) := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    refine (TauCeti.mem_span_singleton_iff_mul_eq_self hf').mpr ?_
    change c * x * f' = c * x
    rw [mul_assoc, hxf]
  have hCbot : C = ⊥ := by
    refine eq_bot_of_maximal hmax (le_trans inf_le_right hX'B)
      (le_trans hVle hY'B) ?_ ?_ ψ
    · exact hXd.mono_left inf_le_right
    · exact hYd.mono_left hVle
  -- so `l(x)` is essential
  refine mem_jacobson_of_isEssential_leftAnnihilator hinj (IsEssential.mono ?_ hess)
  rw [hDeq, hCbot, bot_sup_eq, sup_le_iff]
  refine ⟨inf_le_left, ?_⟩
  intro y hy
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  refine mem_leftAnnihilator_singleton.mpr ?_
  rw [hxdef]
  calc r * (1 - e') * (e' * z * f') = r * ((1 - e') * e') * z * f' := by noncomm_ring
    _ = 0 := by rw [sub_mul, one_mul, he'.eq, sub_self]; simp

end Leftover


/-! ## Step 4: separating the two leftovers by central idempotents -/

section Central

/-- **Step 4 of the cancellation argument.**  In a semiprime left nonsingular left CS ring, two
idempotents with `f R e = 0` are separated by a pair of **orthogonal central idempotents**: the
central covers `C(e)` and `C(f)`.

This replaces Goodearl's general comparability (9.14/9.15) — all that the cancellation argument
needs of it is this one separation statement, and Berberian's central cover supplies it directly
(no Boolean algebra, no completeness). -/
theorem exists_central_separating (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hns : IsLeftNonsingular R) (hcs : IsCSRing R) {e f : R}
    (hfe : ∀ z : R, f * z * e = 0) :
    ∃ s t : R, IsIdempotentElem s ∧ s ∈ Set.center R ∧ IsIdempotentElem t ∧
      t ∈ Set.center R ∧ s * e = e ∧ t * f = f ∧ s * t = 0 := by
  obtain ⟨s, hs, hsc, hse, -, hsfaith⟩ := exists_centralCover hsemi hns hcs e
  obtain ⟨t, ht, htc, htf, htmin, -⟩ := exists_centralCover hsemi hns hcs f
  have hcs' := Semigroup.mem_center_iff.mp hsc
  have hct' := Semigroup.mem_center_iff.mp htc
  have hsf : s * f = 0 := by
    refine hsfaith (s * f) ?_ ?_
    · rw [mul_assoc, hcs' f, ← mul_assoc, hs.eq]
    · intro a b
      calc s * f * (a * e * b) = s * (f * a * e) * b := by noncomm_ring
        _ = 0 := by rw [hfe a, mul_zero, zero_mul]
  have hone : IsIdempotentElem (1 - s) := hs.one_sub
  have honec : (1 - s) ∈ Set.center R := one_sub_mem_center hsc
  have honef : (1 - s) * f = f := by rw [sub_mul, one_mul, hsf, sub_zero]
  have hts : t * (1 - s) = t := htmin (1 - s) hone honec honef
  have hts0 : t * s = 0 := by
    rw [mul_sub, mul_one] at hts
    exact sub_eq_self.mp hts
  exact ⟨s, t, hs, hsc, ht, htc, hse, htf, by rw [hct' s]; exact hts0⟩

/-- **Step 5, the endgame.**  Given the central separation of Step 4 and an equivalence
`1 - e ~ 1 - f` of idempotents, Dedekind finiteness of the corner ring at the central idempotent
`s` forces `e = 0`. -/
theorem eq_zero_of_central_separation (hdf : IsDedekindFiniteMonoid R) {e f a b s t : R}
    (hs : IsIdempotentElem s) (hsc : s ∈ Set.center R) (hse : s * e = e) (htf : t * f = f)
    (hst : s * t = 0) (hab : a * b = 1 - e) (hba : b * a = 1 - f) : e = 0 := by
  have hcs' := Semigroup.mem_center_iff.mp hsc
  have hes : e * s = e := by rw [hcs' e, hse]
  have hfs : f * s = 0 := by
    calc f * s = t * f * s := by rw [htf]
      _ = t * (f * s) := by noncomm_ring
      _ = t * (s * f) := by rw [hcs' f]
      _ = t * s * f := by noncomm_ring
      _ = s * t * f := by rw [hcs' t]
      _ = 0 := by rw [hst, zero_mul]
  have hA : s * (a * s) = a * s := by rw [← mul_assoc, ← hcs' a, mul_assoc, hs.eq]
  have hB : s * (b * s) = b * s := by rw [← mul_assoc, ← hcs' b, mul_assoc, hs.eq]
  have hBA : (b * s) * (a * s) = s := by
    calc (b * s) * (a * s) = b * (s * a) * s := by noncomm_ring
      _ = b * (a * s) * s := by rw [← hcs' a]
      _ = (b * a) * (s * s) := by noncomm_ring
      _ = (1 - f) * s := by rw [hs.eq, hba]
      _ = s := by rw [sub_mul, one_mul, hfs, sub_zero]
  have hAB : (a * s) * (b * s) = s := mul_eq_central_symm hdf hs hsc hB hA hBA
  have hAB' : (a * s) * (b * s) = s - e := by
    calc (a * s) * (b * s) = a * (s * b) * s := by noncomm_ring
      _ = a * (b * s) * s := by rw [← hcs' b]
      _ = (a * b) * (s * s) := by noncomm_ring
      _ = (1 - e) * s := by rw [hs.eq, hab]
      _ = s - e := by rw [sub_mul, one_mul, hes]
  exact sub_eq_self.mp (hAB'.symm.trans hAB)

end Central

end InternalCancellation

end DartLean
