/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.Matrix.Corner

/-! # Morita I: Morita equivalence via full idempotents

Mathlib's `IsMoritaEquivalent R A B` (`Mathlib/RingTheory/Morita/Basic.lean`) is a bare
`ModuleCat A ≌ ModuleCat B`, with no theory connecting it to any ring-theoretic predicate; its
module docstring lists "Morita equivalence in terms of full idempotents" as a TODO.  This file
supplies that TODO in the one direction DART's `METAPROP_000001` needs, at `R := ℤ` and in a
single universe:

* `Morita.exists_fullIdempotent_corner_equiv` — if `R` and `S` are Morita equivalent then
  `S ≃+* e Mₙ(R) e` for some `n > 0` and some **full** idempotent `e` (Lam, *A First Course in
  Noncommutative Rings*, GTM 131, Theorem 18.33; Anderson–Fuller §22).
* `MP1_of_MP2_and_MP8` — hence `MP2 P → MP8 P → MP1 P`: matrix-stability plus
  full-corner-stability implies Morita invariance.

## Proof outline

Write `E : ModuleCat R ≌ ModuleCat S` and `P := E(R)`, `Q := E⁻¹(S)`.

1. `Morita.gammaFun` is the natural additive bijection `Hom_S(P, N) ≃ E⁻¹(N)` obtained from full
   faithfulness of `E` plus `Hom_S(S, -) ≅ id`.  Two consequences, both proved from it directly
   (no `CategoryTheory.Projective`/generator API needed):
   `Morita.subsingleton_of_hom_subsingleton` (`P` is a **generator**) and `Morita.exists_lift`
   (`P` is **projective**).
2. `Morita.exists_splitEpi_finPow` — the trace ideal `∑_{f : P →ₗ S} range f` is all of `S`
   (else `S ⧸ T` would be a nonzero module receiving no nonzero map from `P`), so `S` is a split
   quotient of `Pᵐ` with `m > 0`.
3. `Morita.finPiIso` (an additive functor between module categories commutes with finite powers)
   transports that back through `E`: `Morita.exists_retract_free` makes `Q` a **retract of `Rᵐ`**.
4. Apply Mathlib's `ModuleCat.matrixEquivalence` (`ModuleCat R ≌ ModuleCat Mₘ(R)`).  Since
   `Morita.matrixFreeIso` identifies the image of `Rᵐ` with the free rank-one `Mₘ(R)`-module,
   `Q` becomes a retract of `Mₘ(R)`; `Morita.retract_idem`/`Morita.retractEquiv` turn a retract of
   the free rank-one module into an idempotent `e` together with an isomorphism onto `Mₘ(R)·e`.
5. Fullness of `e` is step 1's generator property applied to the composite equivalence
   `ModuleCat S ≌ ModuleCat Mₘ(R)`: if `Mₘ(R)eMₘ(R) ≠ Mₘ(R)` then `Mₘ(R) ⧸ Mₘ(R)eMₘ(R)` is a
   nonzero module killed by `e`, hence receiving no nonzero map from `Mₘ(R)·e`.
6. `S ≃+* e Mₘ(R) e` is the chain
   `Sᵐᵒᵖ ≅ End_S(S) ≅ End_R(Q) ≅ End_{Mₘ(R)}(Mₘ(R)e) ≅ (e Mₘ(R) e)ᵐᵒᵖ`, the last step being
   `Corner.equivEndOp` from `DartLean/Slop/Matrix/Corner.lean`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace DartLean



namespace Morita

section CatGeneral

variable {C : Type*} {D : Type*} [Category C] [Category D]

/-- The functor of an equivalence preserves epimorphisms. -/
theorem epi_functor_map (E : C ≌ D) {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (E.functor.map f) := by
  have h2 : Epi (E.inverse.map (E.functor.map f)) := by
    have hnat : f ≫ E.unitIso.hom.app Y
        = E.unitIso.hom.app X ≫ (E.functor ⋙ E.inverse).map f := E.unitIso.hom.naturality f
    have : Epi (E.unitIso.hom.app X ≫ (E.functor ⋙ E.inverse).map f) := by
      rw [← hnat]; infer_instance
    exact epi_of_epi (E.unitIso.hom.app X) _
  constructor
  intro Z a b hab
  apply E.inverse.map_injective
  exact (cancel_epi (E.inverse.map (E.functor.map f))).1
    (by rw [← E.inverse.map_comp, ← E.inverse.map_comp, hab])

end CatGeneral

section FinPi

variable {R S : Type u} [Ring R] [Ring S]

/-- The inclusion of the `i`-th factor of `Mᵐ`, as a morphism of `ModuleCat R`. -/
def finInc (M : ModuleCat.{u} R) (m : ℕ) (i : Fin m) : M ⟶ ModuleCat.of R (Fin m → M) :=
  ModuleCat.ofHom (LinearMap.single R (fun _ : Fin m => (M : Type u)) i)

/-- The projection onto the `i`-th factor of `Mᵐ`, as a morphism of `ModuleCat R`. -/
def finPrj (M : ModuleCat.{u} R) (m : ℕ) (i : Fin m) : ModuleCat.of R (Fin m → M) ⟶ M :=
  ModuleCat.ofHom (LinearMap.proj i)

theorem finInc_hom_apply (M : ModuleCat.{u} R) (m : ℕ) (i : Fin m) (x : M) :
    (finInc M m i).hom x = Pi.single i x := rfl

theorem finPrj_hom_apply (M : ModuleCat.{u} R) (m : ℕ) (i : Fin m)
    (x : Fin m → (M : Type u)) : (finPrj M m i).hom x = x i := rfl

theorem finInc_comp_finPrj (M : ModuleCat.{u} R) (m : ℕ) (i j : Fin m) :
    finInc M m i ≫ finPrj M m j = if i = j then 𝟙 M else 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  by_cases h : i = j
  · subst h; simp [finInc, finPrj]
  · simp [finInc, finPrj, h]

theorem sum_finPrj_comp_finInc (M : ModuleCat.{u} R) (m : ℕ) :
    ∑ i : Fin m, finPrj M m i ≫ finInc M m i = 𝟙 (ModuleCat.of R (Fin m → M)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [ModuleCat.hom_sum]
  simp only [ModuleCat.hom_comp, finInc, finPrj, ModuleCat.hom_ofHom, ModuleCat.hom_id,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
    LinearMap.id_apply]
  exact Finset.univ_sum_single x

/-- **An additive functor between module categories commutes with finite powers.** -/
def finPiIso (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive]
    (M : ModuleCat.{u} R) (m : ℕ) :
    F.obj (ModuleCat.of R (Fin m → M)) ≅ ModuleCat.of S (Fin m → F.obj M) where
  hom := ModuleCat.ofHom (LinearMap.pi fun i => (F.map (finPrj M m i)).hom)
  inv := ModuleCat.ofHom (∑ i : Fin m, (F.map (finInc M m i)).hom ∘ₗ LinearMap.proj i)
  hom_inv_id := by
    have key : ∑ i : Fin m, F.map (finPrj M m i ≫ finInc M m i)
        = 𝟙 (F.obj (ModuleCat.of R (Fin m → M))) := by
      rw [← F.map_sum, sum_finPrj_comp_finInc, F.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have := congrArg (fun t : F.obj (ModuleCat.of R (Fin m → M)) ⟶ _ => t.hom y) key
    simpa [ModuleCat.hom_sum, F.map_comp] using this
  inv_hom_id := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    funext j
    have hz : ∀ i : Fin m, (F.map (finPrj M m j)).hom ((F.map (finInc M m i)).hom (z i))
        = (F.map (finInc M m i ≫ finPrj M m j)).hom (z i) := by
      intro i; rw [F.map_comp]; rfl
    have : (F.map (finPrj M m j)).hom
        (∑ i : Fin m, (F.map (finInc M m i)).hom (z i)) = z j := by
      rw [map_sum]
      simp only [hz, finInc_comp_finPrj]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    simpa using this

end FinPi

section Gamma

variable {C : Type*} {D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

theorem preimage_add (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] {X Y : C}
    (a b : F.obj X ⟶ F.obj Y) : F.preimage (a + b) = F.preimage a + F.preimage b := by
  apply F.map_injective
  simp [F.map_add]

end Gamma

section EndEquiv

variable {C : Type*} {D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- A fully faithful additive functor induces a ring isomorphism on endomorphism rings. -/
noncomputable def endRingEquivMap (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] (X : C) :
    End X ≃+* End (F.obj X) where
  toFun f := .of (F.map f.asHom)
  invFun f := .of (F.preimage f.asHom)
  left_inv f := End.ext (F.preimage_map f.asHom)
  right_inv f := End.ext (F.map_preimage f.asHom)
  map_mul' x y := End.ext (F.map_comp y.asHom x.asHom)
  map_add' _ _ := End.ext F.map_add

/-- An isomorphism of objects induces a ring isomorphism on endomorphism rings. -/
def endRingEquivOfIso {X Y : C} (α : X ≅ Y) : End X ≃+* End Y where
  toFun f := .of (α.inv ≫ f.asHom ≫ α.hom)
  invFun g := .of (α.hom ≫ g.asHom ≫ α.inv)
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_mul' f g := by ext; simp
  map_add' f g := by ext; simp [Preadditive.add_comp, Preadditive.comp_add]

end EndEquiv

section Retract

variable {A : Type u} [Ring A] {P : ModuleCat.{u} A}
  {a : P ⟶ ModuleCat.of A A} {b : ModuleCat.of A A ⟶ P}

theorem endSelf_hom_eq (φ : ModuleCat.of A A ⟶ ModuleCat.of A A) (x : A) :
    φ.hom x = x * φ.hom (1 : A) := by
  have h : φ.hom (x • (1 : A)) = x • φ.hom (1 : A) := map_smul _ _ _
  simpa using h

theorem retract_idem (hab : a ≫ b = 𝟙 P) :
    IsIdempotentElem ((b ≫ a).hom (1 : A)) := by
  have hcomp : (b ≫ a) ≫ (b ≫ a) = b ≫ a := by
    rw [Category.assoc, ← Category.assoc a, hab, Category.id_comp]
  have h : (b ≫ a).hom ((b ≫ a).hom (1 : A)) = (b ≫ a).hom (1 : A) :=
    congrArg (fun t : ModuleCat.of A A ⟶ ModuleCat.of A A => t.hom (1 : A)) hcomp
  rw [endSelf_hom_eq (b ≫ a) ((b ≫ a).hom (1 : A))] at h
  exact h

theorem retract_injective (hab : a ≫ b = 𝟙 P) : Function.Injective a.hom := by
  intro p q hpq
  have h : ∀ x : P, b.hom (a.hom x) = x := fun x => by
    have := congrArg (fun t : P ⟶ P => t.hom x) hab
    simpa using this
  rw [← h p, ← h q, hpq]

theorem retract_range (hab : a ≫ b = 𝟙 P) :
    LinearMap.range a.hom = Ideal.span {(b ≫ a).hom (1 : A)} := by
  have h : ∀ x : P, b.hom (a.hom x) = x := fun x => by
    have := congrArg (fun t : P ⟶ P => t.hom x) hab
    simpa using this
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    refine Ideal.mem_span_singleton'.2 ⟨a.hom p, ?_⟩
    have h1 : (b ≫ a).hom (a.hom p) = a.hom p := by
      change a.hom (b.hom (a.hom p)) = a.hom p
      rw [h p]
    calc a.hom p * (b ≫ a).hom (1 : A) = (b ≫ a).hom (a.hom p) := (endSelf_hom_eq _ _).symm
      _ = a.hom p := h1
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨b.hom (1 : A), rfl⟩

/-- A retract of the free rank-one module `A` is isomorphic to the left ideal `Ae` generated by
the corresponding idempotent `e`. -/
noncomputable def retractEquiv (hab : a ≫ b = 𝟙 P) :
    (P : Type u) ≃ₗ[A] ↥(Ideal.span {(b ≫ a).hom (1 : A)}) :=
  (LinearEquiv.ofInjective a.hom (retract_injective hab)).trans
    (LinearEquiv.ofEq _ _ (retract_range hab))

end Retract

section Prog

variable {R S : Type u} [Ring R] [Ring S] (E : ModuleCat.{u} R ≌ ModuleCat.{u} S)

/-- The image of the free rank-one module `R` under the functor of a module-category
equivalence.  Classically this is a *progenerator*: a finitely generated projective generator
of `ModuleCat S`. -/
abbrev prog : ModuleCat.{u} S := E.functor.obj (ModuleCat.of R R)

/-- The natural additive bijection `Hom_S(E(R), N) ≃+ E⁻¹(N)`, i.e. the statement that the
inverse functor of the equivalence is corepresented by the progenerator `E(R)`. -/
noncomputable def gammaFun {N : ModuleCat.{u} S} (g : prog E ⟶ N) : E.inverse.obj N :=
  (E.functor.preimage (g ≫ E.counitInv.app N)).hom (1 : R)

theorem gammaFun_add [E.functor.Additive] {N : ModuleCat.{u} S} (g h : prog E ⟶ N) :
    gammaFun E (g + h) = gammaFun E g + gammaFun E h := by
  rw [gammaFun, gammaFun, gammaFun, Preadditive.add_comp, preimage_add]
  simp

/-- Naturality of `gammaFun` in `N`. -/
theorem gammaFun_naturality {N N' : ModuleCat.{u} S} (g : prog E ⟶ N) (h : N ⟶ N') :
    gammaFun E (g ≫ h) = (E.inverse.map h).hom (gammaFun E g) := by
  have hkey : E.functor.preimage ((g ≫ h) ≫ E.counitInv.app N')
      = E.functor.preimage (g ≫ E.counitInv.app N) ≫ E.inverse.map h := by
    apply E.functor.map_injective
    rw [E.functor.map_comp, Functor.map_preimage, Functor.map_preimage, Category.assoc,
      Category.assoc]
    exact congrArg (fun t => g ≫ t) (E.counitIso.inv.naturality h)
  rw [gammaFun, gammaFun, hkey]
  rfl

theorem gammaFun_injective {N : ModuleCat.{u} S} :
    Function.Injective (gammaFun E (N := N)) := by
  intro g g' hgg
  have h1 : E.functor.preimage (g ≫ E.counitInv.app N)
      = E.functor.preimage (g' ≫ E.counitInv.app N) :=
    ModuleCat.hom_ext (LinearMap.ext_ring hgg)
  have h2 : g ≫ E.counitInv.app N = g' ≫ E.counitInv.app N := by
    have := congrArg E.functor.map h1
    simpa using this
  have : IsIso (E.counitInv.app N) := inferInstance
  exact (cancel_mono (E.counitInv.app N)).1 h2

theorem gammaFun_surjective {N : ModuleCat.{u} S} :
    Function.Surjective (gammaFun E (N := N)) := by
  intro y
  refine ⟨E.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)) ≫
    E.counit.app N, ?_⟩
  rw [gammaFun, Category.assoc, E.counitIso.hom_inv_id_app]
  simp [LinearMap.toSpanSingleton_apply]

/-- **`E(R)` is a generator**: a module admitting no nonzero map from the progenerator is
zero. -/
theorem subsingleton_of_hom_subsingleton [E.inverse.Additive] {N : ModuleCat.{u} S}
    (h : Subsingleton (prog E ⟶ N)) : Subsingleton (N : Type u) := by
  have h1 : Subsingleton (E.inverse.obj N : Type u) := by
    constructor
    intro a b
    obtain ⟨g, rfl⟩ := gammaFun_surjective E a
    obtain ⟨g', rfl⟩ := gammaFun_surjective E b
    rw [Subsingleton.elim g g']
  have h2 : 𝟙 (E.inverse.obj N) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)
  have h4 : (𝟙 N : N ⟶ N) = 0 := by
    apply E.inverse.map_injective
    rw [E.inverse.map_id, h2, E.inverse.map_zero]
  refine ⟨fun a b => ?_⟩
  have hz : ∀ x : (N : Type u), x = 0 := fun x => by
    have := congrArg (fun t : N ⟶ N => t.hom x) h4
    simpa using this
  rw [hz a, hz b]

/-- **`E(R)` is projective**: maps out of the progenerator lift along epimorphisms. -/
theorem exists_lift {N N' : ModuleCat.{u} S} (π : N ⟶ N')
    (hπ : LinearMap.range π.hom = ⊤) (g : prog E ⟶ N') :
    ∃ h : prog E ⟶ N, h ≫ π = g := by
  have : Epi π := (ModuleCat.epi_iff_range_eq_top π).2 hπ
  have : Epi (E.inverse.map π) := epi_functor_map E.symm π
  have hsurj : LinearMap.range (E.inverse.map π).hom = ⊤ :=
    ModuleCat.range_eq_top_of_epi _
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 hsurj (gammaFun E g)
  obtain ⟨h, rfl⟩ := gammaFun_surjective E y
  exact ⟨h, gammaFun_injective E (by rw [gammaFun_naturality]; exact hy)⟩

/-- **The trace ideal of the progenerator `E(R)` is all of `S`.**

If it were not, `S ⧸ T` would be a nonzero `S`-module receiving no nonzero map from `E(R)`
(every such map lifts to `S` by projectivity, and then lands in `T`), contradicting the fact
that `E(R)` is a generator. -/
theorem exists_splitEpi_finPow [E.inverse.Additive] :
    ∃ (m : ℕ) (Φ : ModuleCat.of S (Fin m → (prog E : Type u)) ⟶ ModuleCat.of S S)
      (sec : ModuleCat.of S S ⟶ ModuleCat.of S (Fin m → (prog E : Type u))),
      0 < m ∧ sec ≫ Φ = 𝟙 (ModuleCat.of S S) := by
  classical
  set T : Submodule S S :=
    Submodule.span S (⋃ f : (prog E : Type u) →ₗ[S] S, Set.range f) with hTdef
  have hTtop : T = ⊤ := by
    by_contra hne
    have hnt : Nontrivial (S ⧸ T) := Submodule.Quotient.nontrivial_iff.2 hne
    have hsub : Subsingleton (prog E ⟶ ModuleCat.of S (S ⧸ T)) := by
      have hz : ∀ g : prog E ⟶ ModuleCat.of S (S ⧸ T), g = 0 := by
        intro g
        obtain ⟨k, hk⟩ :=
          exists_lift E (ModuleCat.ofHom T.mkQ) (by simp) g
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        have hgx : g.hom x = T.mkQ (k.hom x) := by rw [← hk]; rfl
        rw [hgx]
        exact (Submodule.Quotient.mk_eq_zero T).2
          (Submodule.subset_span (Set.mem_iUnion.2 ⟨k.hom, ⟨x, rfl⟩⟩))
      exact ⟨fun a b => by rw [hz a, hz b]⟩
    have := subsingleton_of_hom_subsingleton E hsub
    exact false_of_nontrivial_of_subsingleton (S ⧸ T)
  have h1 : (1 : S) ∈ T := hTtop ▸ Submodule.mem_top
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.1 h1
  have hmem : ∀ i : Fin n, ∃ (f : (prog E : Type u) →ₗ[S] S) (x : (prog E : Type u)),
      f x = ((gg i : (⋃ f : (prog E : Type u) →ₗ[S] S, Set.range f)) : S) := by
    intro i
    obtain ⟨f, hf⟩ := Set.mem_iUnion.1 (gg i).property
    obtain ⟨x, hx⟩ := hf
    exact ⟨f, x, hx⟩
  choose ff xx hxx using hmem
  let F : Fin (n + 1) → ((prog E : Type u) →ₗ[S] S) := Fin.cons 0 ff
  let Y : Fin (n + 1) → (prog E : Type u) := Fin.cons 0 fun i => c i • xx i
  have hF0 : F 0 = 0 := rfl
  have hFs : ∀ i : Fin n, F i.succ = ff i := fun _ => rfl
  have hY0 : Y 0 = 0 := rfl
  have hYs : ∀ i : Fin n, Y i.succ = c i • xx i := fun _ => rfl
  have hone : ∑ i : Fin (n + 1), F i (Y i) = 1 := by
    rw [Fin.sum_univ_succ, hF0, hY0]
    simp only [LinearMap.zero_apply, zero_add, hFs, hYs]
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hxx i]
  refine ⟨n + 1,
    ModuleCat.ofHom (∑ i : Fin (n + 1),
      (F i) ∘ₗ LinearMap.proj (R := S) (φ := fun _ : Fin (n + 1) => (prog E : Type u)) i),
    ModuleCat.ofHom (LinearMap.pi fun i : Fin (n + 1) =>
      LinearMap.toSpanSingleton S (prog E : Type u) (Y i)),
    Nat.succ_pos n, ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply,
    LinearMap.toSpanSingleton_apply]
  calc ∑ i : Fin (n + 1), (F i) (a • Y i)
      = a • ∑ i : Fin (n + 1), (F i) (Y i) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    _ = a := by rw [hone, smul_eq_mul, mul_one]

/-- **`E⁻¹(S)` is a retract of a nonzero finite free module `Rᵐ`.**  This packages
finite generation *and* projectivity of the progenerator on the `R`-side; both come from the
trace computation on the `S`-side, transported back through the (fully faithful) equivalence. -/
theorem exists_retract_free [E.functor.Additive] [E.inverse.Additive] :
    ∃ (m : ℕ) (π : ModuleCat.of R (Fin m → R) ⟶ E.inverse.obj (ModuleCat.of S S))
      (sec : E.inverse.obj (ModuleCat.of S S) ⟶ ModuleCat.of R (Fin m → R)),
      0 < m ∧ sec ≫ π = 𝟙 _ := by
  obtain ⟨m, Φ, sec, hm, hsec⟩ := exists_splitEpi_finPow E
  let ι := finPiIso E.functor (ModuleCat.of R R) m
  let κ := E.counitIso.app (ModuleCat.of S S)
  refine ⟨m, E.functor.preimage (ι.hom ≫ Φ ≫ κ.inv),
    E.functor.preimage (κ.hom ≫ sec ≫ ι.inv), hm, ?_⟩
  apply E.functor.map_injective
  rw [E.functor.map_comp, Functor.map_preimage, Functor.map_preimage, E.functor.map_id]
  simp only [Category.assoc]
  rw [← Category.assoc ι.inv, ι.inv_hom_id, Category.id_comp, ← Category.assoc sec, hsec,
    Category.id_comp, κ.hom_inv_id]
  rfl

end Prog

section MatrixFree

open Matrix.Module

variable {R : Type u} [Ring R]

instance toMatrixModCat_additive (m : ℕ) :
    (ModuleCat.toMatrixModCat R (Fin m)).Additive where
  map_add {_ _ _ _} := ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)

/-- The underlying linear equivalence of `matrixFreeIso`. -/
def matrixFreeLinearEquiv (m : ℕ) :
    ((ModuleCat.toMatrixModCat R (Fin m)).obj (ModuleCat.of R (Fin m → R)) : Type u)
      ≃ₗ[Matrix (Fin m) (Fin m) R] Matrix (Fin m) (Fin m) R where
  toFun v := Matrix.of v
  map_add' _ _ := rfl
  map_smul' x v := by
    refine Matrix.ext fun i k => ?_
    change (∑ j : Fin m, x i j • (v j : Fin m → R)) k = (x * Matrix.of v) i k
    rw [Matrix.mul_apply, Finset.sum_apply]
    rfl
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The Morita functor `ModuleCat R ⥤ ModuleCat Mₘ(R)` takes the free module `Rᵐ` to the
free rank-one `Mₘ(R)`-module.** -/
def matrixFreeIso (m : ℕ) :
    (ModuleCat.toMatrixModCat R (Fin m)).obj (ModuleCat.of R (Fin m → R)) ≅
      ModuleCat.of (Matrix (Fin m) (Fin m) R) (Matrix (Fin m) (Fin m) R) :=
  (matrixFreeLinearEquiv m).toModuleIso

end MatrixFree

section Main

variable {R S : Type u} [Ring R] [Ring S]

open Matrix.Module in
/-- **Morita I** (Lam, *A First Course in Noncommutative Rings*, GTM 131, Theorem 18.33; also
Anderson–Fuller §22), in the direction this repo needs:

> every ring Morita equivalent to `R` is isomorphic to a **full idempotent corner** `e Mₙ(R) e`
> of a matrix ring over `R`.

This is the theorem Mathlib's `Mathlib/RingTheory/Morita/Basic.lean` lists as a TODO
("Morita equivalence in terms of full idempotents"). -/
theorem exists_fullIdempotent_corner_equiv (h : IsMoritaEquivalent ℤ R S) :
    ∃ (n : ℕ) (e : Matrix (Fin n) (Fin n) R) (idem : IsIdempotentElem e),
      0 < n ∧ TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (S ≃+* idem.Corner) := by
  obtain ⟨⟨E0⟩⟩ := h
  let E : ModuleCat.{u} R ≌ ModuleCat.{u} S := E0.eqv
  have hEf : E.functor.Additive := inferInstanceAs E0.eqv.functor.Additive
  have hEi : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨m, π, sec, hm, hsec⟩ := exists_retract_free E
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let A : Type u := Matrix (Fin m) (Fin m) R
  let mE : ModuleCat.{u} R ≌ ModuleCat.{u} A :=
    ModuleCat.matrixEquivalence R (⟨0, hm⟩ : Fin m)
  have hmEf : mE.functor.Additive := toMatrixModCat_additive m
  have hmEi : mE.inverse.Additive := Equivalence.inverse_additive mE
  let Q : ModuleCat.{u} R := E.inverse.obj (ModuleCat.of S S)
  let w : mE.functor.obj (ModuleCat.of R (Fin m → R)) ≅ ModuleCat.of A A := matrixFreeIso m
  let a : mE.functor.obj Q ⟶ ModuleCat.of A A := mE.functor.map sec ≫ w.hom
  let b : ModuleCat.of A A ⟶ mE.functor.obj Q := w.inv ≫ mE.functor.map π
  have hab : a ≫ b = 𝟙 (mE.functor.obj Q) := by
    simp only [a, b, Category.assoc]
    rw [← Category.assoc w.hom, w.hom_inv_id, Category.id_comp, ← mE.functor.map_comp, hsec,
      mE.functor.map_id]
  set e : A := (b ≫ a).hom (1 : A) with he_def
  have he : IsIdempotentElem e := retract_idem hab
  -- the composite equivalence `ModuleCat S ≌ ModuleCat Mₘ(R)`, whose progenerator is `mE(Q)`
  let EA : ModuleCat.{u} S ≌ ModuleCat.{u} A := E.symm.trans mE
  have hEAf : EA.functor.Additive := inferInstanceAs (E.inverse ⋙ mE.functor).Additive
  have hEAi : EA.inverse.Additive := inferInstanceAs (mE.inverse ⋙ E.functor).Additive
  -- fullness of the idempotent
  have hfull : TwoSidedIdeal.span ({e} : Set A) = ⊤ := by
    set J : Ideal A := Ideal.span (Set.range fun p : A × A => p.1 * e * p.2) with hJ
    have heJ : ∀ y : A, e * y ∈ J := fun y => Ideal.subset_span ⟨(1, y), by simp⟩
    have hJtop : J = ⊤ := by
      by_contra hnetop
      have hnt : Nontrivial (A ⧸ J) := Submodule.Quotient.nontrivial_iff.2 hnetop
      have hesmul : ∀ z : A ⧸ J, e • z = 0 := by
        intro z
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J z
        exact (Submodule.Quotient.mk_eq_zero J).2 (heJ y)
      have hz : ∀ g : mE.functor.obj Q ⟶ ModuleCat.of A (A ⧸ J), g = 0 := by
        intro g
        refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
        simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
        have hba : ∀ y : (mE.functor.obj Q : Type u), b.hom (a.hom y) = y := fun y => by
          have := congrArg (fun t : mE.functor.obj Q ⟶ mE.functor.obj Q => t.hom y) hab
          simpa using this
        have hp₀e : b.hom e = e • b.hom e := by
          conv_lhs => rw [← he.eq]
          exact map_smul b.hom e e
        have hg0 : g.hom (b.hom e) = 0 := by
          have hstep : g.hom (b.hom e) = e • g.hom (b.hom e) := by
            conv_lhs => rw [hp₀e]
            exact map_smul g.hom e _
          rw [hstep, hesmul]
        obtain ⟨x, hx⟩ : ∃ x : A, x * e = a.hom p :=
          Ideal.mem_span_singleton'.1 (by rw [← retract_range hab]; exact ⟨p, rfl⟩)
        have hpx : p = x • b.hom e := by
          rw [← hba p, ← hx]
          exact map_smul b.hom x e
        rw [hpx, map_smul, hg0, smul_zero]
      have hsub : Subsingleton (prog EA ⟶ ModuleCat.of A (A ⧸ J)) :=
        ⟨fun x y => by rw [hz x, hz y]⟩
      have := subsingleton_of_hom_subsingleton EA hsub
      exact false_of_nontrivial_of_subsingleton (A ⧸ J)
    have hJle : J ≤ (TwoSidedIdeal.span ({e} : Set A)).asIdeal := by
      rw [hJ, Ideal.span_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_asIdeal]
      exact TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
    exact (TwoSidedIdeal.span ({e} : Set A)).eq_top
      (TwoSidedIdeal.mem_asIdeal.1 (hJle (hJtop ▸ Submodule.mem_top)))
  -- the ring isomorphism `S ≃+* eMₘ(R)e`
  let ζ : Sᵐᵒᵖ ≃+* Module.End A ↥(Ideal.span ({e} : Set A)) :=
    (RingEquiv.moduleEndSelf S).trans <|
      ((ModuleCat.endRingEquiv (ModuleCat.of S S)).symm.trans <|
        (endRingEquivMap E.inverse (ModuleCat.of S S)).trans <|
          (endRingEquivMap mE.functor Q).trans <|
            (endRingEquivOfIso (retractEquiv hab).toModuleIso).trans
              (ModuleCat.endRingEquiv (ModuleCat.of A ↥(Ideal.span ({e} : Set A)))))
  exact ⟨m, e, he, hm, hfull,
    ⟨((RingEquiv.opOp S).trans (RingEquiv.op ζ)).trans (Corner.equivEndOp he).symm⟩⟩

end Main

end Morita

/-- **Morita invariance is implied by matrix-stability together with full-corner-stability.**

Given `MP2` (`P` passes to `Mₙ(R)`, `n > 0`) and `MP8` (`P` passes to full idempotent corners),
`P` is Morita invariant (`MP1`): a ring `S` Morita equivalent to `R` is a full idempotent corner
of some `Mₙ(R)` by `Morita.exists_fullIdempotent_corner_equiv`, so `P.left R` travels
`R ↝ Mₙ(R) ↝ e Mₙ(R) e ≅ S`. -/
theorem MP1_of_MP2_and_MP8 {P : RingProperty} (h2 : MP2 P) (h8 : MP8 P) : MP1 P := by
  dsimp [MP1, MP2, MP8] at h2 h8 ⊢
  intro R S _ _ hmor hPR
  obtain ⟨n, e, idem, hn, hfull, ⟨iso⟩⟩ := Morita.exists_fullIdempotent_corner_equiv hmor
  exact P.well_defined iso.symm (h8 idem hfull (h2 n hn hPR))

end DartLean
