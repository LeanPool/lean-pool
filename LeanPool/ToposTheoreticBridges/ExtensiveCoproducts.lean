/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Extensive coproducts of a given shape

Mathlib's `FinitaryExtensive` says that finite coproducts are van Kampen: disjoint, and stable
under pullback. `ExtensiveCoproducts ι C` says it for the coproducts indexed by `ι`, which may be
infinite.

## Main results

* `ExtensiveCoproducts` holds for finite `ι` in a finitary extensive category, and for every
  `ι : Type u` in `Type u`, in presheaves and in sheaves of types;
* `IsCoproduct`: a family of morphisms `P j ⟶ Z` presents `Z` as a coproduct;
* `isCoproduct_of_isPiece`: the power `(∐ X)ⁿ`, or any object `Z` with `n` morphisms to `∐ X`, is
  the coproduct of the pieces of `Z` where the `i`-th morphism takes its values in `X (σ i)`, over
  all `σ : Fin n → ι`. For the power itself the pieces are the products `∏ X (σ i)`
  (`isPiece_sigmaIncl`): finite products distribute over the coproducts of shape `ι`;
* `IsCoproduct.exists_extension`: pulling subobjects back along a summand has a right adjoint, which
  extends a subobject by everything on the other summands;
* `isCoproduct_arrow`: pairwise disjoint subobjects contained together in no proper subobject
  present the object as their coproduct.
-/

@[expose] public section

namespace LeanPool.ToposTheoreticBridges

open CategoryTheory CategoryTheory.Limits

universe w v v' u u'

/-- The coproducts of shape `ι` are van Kampen: disjoint, and stable under pullback. -/
class ExtensiveCoproducts (ι : Type w) (C : Type u) [Category.{v} C] : Prop where
  /-- Every coproduct of shape `ι` is van Kampen. -/
  isVanKampen : ∀ {F : Discrete ι ⥤ C} {c : Cocone F}, IsColimit c → IsVanKampenColimit c

/-! ## Instances -/

instance (priority := 100) extensiveCoproducts_of_finite (ι : Type w) [Finite ι] (C : Type u)
    [Category.{v} C] [FinitaryExtensive C] : ExtensiveCoproducts ι C :=
  ⟨fun hc => FinitaryExtensive.isVanKampen_finiteCoproducts hc⟩

instance extensiveCoproducts_type (ι : Type w) : ExtensiveCoproducts ι (Type u) := by
  refine ⟨fun {F c} hc => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X : ι → Type u, F = Discrete.functor X :=
    ⟨F.obj ∘ Discrete.mk,
      Functor.hext (fun _ => rfl) (by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl : i = j⟩⟩; simp)⟩
  intro F' c' α f h _
  obtain ⟨X', rfl⟩ : ∃ X' : ι → Type u, F' = Discrete.functor X' :=
    ⟨F'.obj ∘ Discrete.mk,
      Functor.hext (fun _ => rfl) (by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl : i = j⟩⟩; simp)⟩
  have hw (i : ι) : α.app ⟨i⟩ ≫ c.ι.app ⟨i⟩ = c'.ι.app ⟨i⟩ ≫ f := NatTrans.congr_app h ⟨i⟩
  have hw' (i : ι) (x : X' i) : f (c'.ι.app ⟨i⟩ x) = c.ι.app ⟨i⟩ (α.app ⟨i⟩ x) :=
    (ConcreteCategory.congr_hom (hw i) x).symm
  have key (i j : ι) (x : X i) (y : X j) (e : c.ι.app ⟨i⟩ x = c.ι.app ⟨j⟩ y) :
      (⟨i, x⟩ : Σ i, X i) = ⟨j, y⟩ :=
    ((Cofan.nonempty_isColimit_iff_bijective_fromSigma (F := X) c).1 ⟨hc⟩).1 e
  have hs := ((Cofan.nonempty_isColimit_iff_bijective_fromSigma (F := X) c).1 ⟨hc⟩).2
  constructor
  · rintro ⟨hc'⟩ ⟨j⟩
    have hb := (Cofan.nonempty_isColimit_iff_bijective_fromSigma (F := X') c').1 ⟨hc'⟩
    refine (Types.isPullback_iff _ _ _ _).2 ⟨(hw j).symm, fun x y e => ?_, fun x y e => ?_⟩
    · have := hb.1 (a₁ := ⟨j, x⟩) (a₂ := ⟨j, y⟩) e.1
      simpa using this
    · obtain ⟨⟨i, x'⟩, rfl⟩ := hb.2 x
      have e' : f (c'.ι.app ⟨i⟩ x') = c.ι.app ⟨j⟩ y := e
      rw [hw'] at e'
      have := key i j _ _ e'
      obtain rfl : i = j := congrArg Sigma.fst this
      exact ⟨x', rfl, eq_of_heq (Sigma.mk.inj this).2⟩
  · intro H
    refine (Cofan.nonempty_isColimit_iff_bijective_fromSigma (F := X') c').2 ⟨?_, fun z => ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ e
      have e0 : c'.ι.app ⟨i⟩ x = c'.ι.app ⟨j⟩ y := e
      have e1 := congrArg f e0
      rw [hw', hw'] at e1
      have h1 := key i j _ _ e1
      obtain rfl : i = j := congrArg Sigma.fst h1
      have := ((Types.isPullback_iff _ _ _ _).1 (H ⟨i⟩)).2.1 x y
        ⟨e0, eq_of_heq (Sigma.mk.inj h1).2⟩
      rw [this]
    · obtain ⟨⟨i, y⟩, hy⟩ := hs (f z)
      obtain ⟨x, hx, -⟩ := ((Types.isPullback_iff _ _ _ _).1 (H ⟨i⟩)).2.2 z y hy.symm
      exact ⟨⟨i, x⟩, hx⟩

/-- The evaluation argument generalizes Mathlib's `CategoryTheory.finitaryExtensive_functor`
to a fixed, possibly infinite coproduct shape. -/
instance extensiveCoproducts_functor (ι : Type w) (C : Type u) [Category.{v} C] (D : Type u')
    [Category.{v'} D] [HasPullbacks C] [HasCoproductsOfShape ι C] [ExtensiveCoproducts ι C] :
    ExtensiveCoproducts ι (D ⥤ C) :=
  ⟨fun hc => isVanKampenColimit_of_evaluation _ _ fun _ =>
    ExtensiveCoproducts.isVanKampen (isColimitOfPreserves _ hc)⟩

/-- Extensive coproducts pass to a reflective subcategory whose reflector preserves pullbacks.
The counit transport and colimit comparison adapt Mathlib's
`CategoryTheory.finitaryExtensive_of_reflective`. -/
theorem extensiveCoproducts_of_reflective {ι : Type w} {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] [HasPullbacks C] [HasCoproductsOfShape ι C] [ExtensiveCoproducts ι C]
    {Gl : C ⥤ D} {Gr : D ⥤ C} (adj : Gl ⊣ Gr) [Gr.Full] [Gr.Faithful]
    [PreservesLimitsOfShape WalkingCospan Gl] : ExtensiveCoproducts ι D := by
  refine ⟨fun {F c} hc => ?_⟩
  have : PreservesColimitsOfShape (Discrete ι) Gl :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  refine (IsVanKampenColimit.precompose_isIso_iff
    (Functor.isoWhiskerLeft _ (asIso adj.counit) ≪≫ Functor.rightUnitor _).hom).mp ?_
  refine ((ExtensiveCoproducts.isVanKampen (colimit.isColimit (F ⋙ Gr))).map_reflective
    adj).of_iso (IsColimit.uniqueUpToIso ?_ ?_)
  · exact isColimitOfPreserves Gl (colimit.isColimit _)
  · exact (IsColimit.precomposeHomEquiv _ _).symm hc

instance extensiveCoproducts_sheaf (ι : Type u) {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) : ExtensiveCoproducts ι (Sheaf J (Type u)) :=
  extensiveCoproducts_of_reflective (sheafificationAdjunction J (Type u))

/-! ## Coproduct presentations -/

variable {C : Type u} [Category.{v} C]

/-- The morphisms `p j : P j ⟶ Z` present `Z` as the coproduct of the `P j`. -/
def IsCoproduct {J : Type w} {P : J → C} {Z : C} (p : ∀ j, P j ⟶ Z) : Prop :=
  Nonempty (IsColimit (Cofan.mk Z p))

theorem isCoproduct_iff {J : Type w} {P : J → C} {Z : C} {p : ∀ j, P j ⟶ Z} :
    IsCoproduct p ↔ ∀ {W : C} (g : ∀ j, P j ⟶ W), ∃! h : Z ⟶ W, ∀ j, p j ≫ h = g j := by
  constructor
  · rintro ⟨hc⟩ W g
    exact ⟨Cofan.IsColimit.desc hc g, fun j => Cofan.IsColimit.fac hc g j,
      fun h hh => Cofan.IsColimit.hom_ext hc _ _ fun j =>
        (hh j).trans (Cofan.IsColimit.fac hc g j).symm⟩
  · intro H
    exact ⟨Cofan.IsColimit.mk _ (fun t => (H t.inj).choose) (fun t => (H t.inj).choose_spec.1)
      fun t m hm => (H t.inj).choose_spec.2 m hm⟩

theorem isCoproduct_ι {J : Type w} (P : J → C) [HasCoproduct P] : IsCoproduct (Sigma.ι P) :=
  ⟨coproductIsCoproduct P⟩

namespace IsCoproduct

section

variable {J : Type w} {P : J → C} {Z : C} {p : ∀ j, P j ⟶ Z} (hp : IsCoproduct p)

include hp

theorem hom_ext {W : C} {a b : Z ⟶ W} (h : ∀ j, p j ≫ a = p j ≫ b) : a = b :=
  (isCoproduct_iff.1 hp fun j => p j ≫ b).unique h fun _ => rfl

theorem exists_desc {W : C} (g : ∀ j, P j ⟶ W) : ∃ h : Z ⟶ W, ∀ j, p j ≫ h = g j :=
  (isCoproduct_iff.1 hp g).exists

variable [ExtensiveCoproducts J C]

theorem isVanKampen : IsVanKampenColimit (Cofan.mk Z p) :=
  let ⟨hc⟩ := hp
  ExtensiveCoproducts.isVanKampen hc

/-- Coproducts are stable under pullback. -/
theorem of_isPullback {W : C} (f : W ⟶ Z) {Q : J → C} {w : ∀ j, Q j ⟶ W} {q : ∀ j, Q j ⟶ P j}
    (h : ∀ j, IsPullback (w j) (q j) f (p j)) : IsCoproduct w :=
  (hp.isVanKampen (Cofan.mk W w) (Discrete.natTrans fun j => q j.as) f
    (by ext ⟨j⟩; exact (h j).w.symm) (NatTrans.Equifibered.of_discrete _)).2 fun j => h j.as

theorem mono [HasInitial C] (j : J) : Mono (p j) :=
  mono_of_cofan_isVanKampen hp.isVanKampen ⟨j⟩

/-- Subobjects of the summands glue to a subobject of the coproduct. -/
theorem exists_subobject [HasPullbacks C] [HasCoproductsOfShape J C]
    (D : ∀ j, Subobject (P j)) :
    ∃ R : Subobject Z, ∀ j, (Subobject.pullback (p j)).obj R = D j := by
  let m : (∐ fun j => (D j : C)) ⟶ Z := Sigma.desc fun j => (D j).arrow ≫ p j
  have hm (j : J) : IsPullback (Sigma.ι (fun j => (D j : C)) j) (D j).arrow m (p j) :=
    (hp.isVanKampen (Cofan.mk _ (Sigma.ι fun j => (D j : C)))
      (Discrete.natTrans fun j => (D j.as).arrow) m
      (by ext ⟨j⟩; exact (Sigma.ι_comp_desc (fun j => (D j).arrow ≫ p j) j).symm)
      (NatTrans.Equifibered.of_discrete _)).1
      ⟨coproductIsCoproduct _⟩ ⟨j⟩
  have : Mono m := by
    refine ⟨fun {W} a b hab => ?_⟩
    refine (hp.of_isPullback (a ≫ m) fun j =>
      IsPullback.of_hasPullback (a ≫ m) (p j)).hom_ext fun j => ?_
    have ea : (pullback.fst (a ≫ m) (p j) ≫ a) ≫ m = pullback.snd (a ≫ m) (p j) ≫ p j := by
      rw [Category.assoc, pullback.condition]
    have eb : (pullback.fst (a ≫ m) (p j) ≫ b) ≫ m = pullback.snd (a ≫ m) (p j) ≫ p j := by
      rw [Category.assoc, ← hab, pullback.condition]
    rw [← (hm j).lift_fst _ _ ea, ← (hm j).lift_fst _ _ eb]
    congr 1
    rw [← cancel_mono (D j).arrow, (hm j).lift_snd, (hm j).lift_snd]
  refine ⟨Subobject.mk m, fun j => ?_⟩
  rw [Subobject.pullback_obj_mk (hm j), Subobject.mk_arrow]

/-- Inclusions of subobjects are checked on the summands. -/
theorem le_of_pullback_le [HasPullbacks C] {A B : Subobject Z}
    (h : ∀ j, (Subobject.pullback (p j)).obj A ≤ (Subobject.pullback (p j)).obj B) : A ≤ B := by
  have hA := hp.of_isPullback A.arrow fun j => (Subobject.isPullback (p j) A)
  have hB (j : J) : B.Factors (((Subobject.pullback (p j)).obj A).arrow ≫ p j) :=
    (Limits.pullback_factors_iff (p j) B _).1
      (Subobject.factors_of_le _ (h j) (Subobject.factors_self _))
  obtain ⟨d, hd⟩ := hA.exists_desc fun j => B.factorThru _ (hB j)
  refine Subobject.le_of_comm d (hA.hom_ext fun j => ?_)
  rw [← Category.assoc, hd, Subobject.factorThru_arrow, (Subobject.isPullback (p j) A).w]

/-- Every subobject `Q` of a summand has a largest extension to the coproduct, equal to `⊤` on the
other summands. So pulling back along the inclusion of a summand has a right adjoint. -/
theorem exists_extension [HasPullbacks C] [HasCoproductsOfShape J C] (j : J)
    (Q : Subobject (P j)) :
    ∃ R : Subobject Z, (Subobject.pullback (p j)).obj R = Q ∧
      (∀ k, k ≠ j → (Subobject.pullback (p k)).obj R = ⊤) ∧
      ∀ A, (Subobject.pullback (p j)).obj A ≤ Q → A ≤ R := by
  classical
  obtain ⟨R, hR⟩ := hp.exists_subobject (Function.update (fun _ => ⊤) j Q)
  have hj : (Subobject.pullback (p j)).obj R = Q := by rw [hR, Function.update_self]
  have hk (k : J) (h : k ≠ j) : (Subobject.pullback (p k)).obj R = ⊤ := by
    rw [hR, Function.update_of_ne h]
  refine ⟨R, hj, hk, fun A hA => hp.le_of_pullback_le fun k => ?_⟩
  by_cases h : k = j
  · subst h
    rwa [hj]
  · rw [hk k h]
    exact le_top

/-- Distinct summands are disjoint: an object with morphisms to two of them that agree in the
coproduct has no proper subobject. -/
theorem eq_top_of_ne [HasPullbacks C] [HasCoproductsOfShape J C] {i j : J}
    (hij : i ≠ j) {W : C} (a : W ⟶ P i) (b : W ⟶ P j) (h : a ≫ p i = b ≫ p j)
    (Q : Subobject W) : Q = ⊤ := by
  have hW := hp.of_isPullback (a ≫ p i) fun k => IsPullback.of_hasPullback (a ≫ p i) (p k)
  obtain ⟨R, hi, hj, -⟩ := hW.exists_extension i
    ((Subobject.pullback (pullback.fst (a ≫ p i) (p i))).obj Q)
  have hR : R.Factors (𝟙 W) := by
    have := (Limits.pullback_factors_iff (pullback.fst (a ≫ p i) (p j)) R
      (pullback.lift (𝟙 W) b (by rw [Category.id_comp, h]))).1
        (by rw [hj j hij.symm]; exact Subobject.top_factors _)
    rwa [pullback.lift_fst] at this
  have hRt : R = ⊤ := top_unique (Subobject.le_of_factors (by
    simpa using Subobject.factors_of_factors_right (⊤ : Subobject W).arrow hR))
  have hQ := (Limits.pullback_factors_iff (pullback.fst (a ≫ p i) (p i)) Q
      (pullback.lift (𝟙 W) a (by rw [Category.id_comp]))).1
        (by rw [← hi, hRt, Subobject.pullback_top]; exact Subobject.top_factors _)
  rw [pullback.lift_fst] at hQ
  exact top_unique (Subobject.le_of_factors (by
    simpa using Subobject.factors_of_factors_right (⊤ : Subobject W).arrow hQ))

/-- A subobject with morphisms to two distinct summands that agree in the coproduct lies below
every subobject. -/
theorem le_of_ne [HasPullbacks C] [HasCoproductsOfShape J C] {i j : J}
    (hij : i ≠ j) {V : C} {A : Subobject V} (a : (A : C) ⟶ P i) (b : (A : C) ⟶ P j)
    (h : a ≫ p i = b ≫ p j) (Q : Subobject V) : A ≤ Q := by
  have := hp.eq_top_of_ne hij a b h ((Subobject.pullback A.arrow).obj Q)
  refine Subobject.le_of_factors ?_
  rw [← Category.id_comp A.arrow, ← Limits.pullback_factors_iff, this]
  exact Subobject.top_factors _

end

end IsCoproduct

/-- Pairwise disjoint subobjects that lie in no proper subobject present the ambient object as
their coproduct. -/
theorem isCoproduct_arrow {J : Type w} [HasPullbacks C] [HasCoproductsOfShape J C]
    [ExtensiveCoproducts J C] [HasInitial C] [HasStrictInitialObjects C] {Z : C}
    (D : J → Subobject Z) (hdisj : ∀ i j, i ≠ j → D i ⊓ D j ≤ ⊥)
    (htop : ∀ R : Subobject Z, (∀ j, D j ≤ R) → R = ⊤) : IsCoproduct fun j => (D j).arrow := by
  let m : (∐ fun j => (D j : C)) ⟶ Z := Sigma.desc fun j => (D j).arrow
  have hm (j : J) : Sigma.ι (fun j => (D j : C)) j ≫ m = (D j).arrow := Sigma.ι_comp_desc _ _
  have hc : IsCoproduct (Sigma.ι fun j => (D j : C)) := isCoproduct_ι _
  have : Mono m := by
    refine ⟨fun {W} a b hab => ?_⟩
    refine (hc.of_isPullback a fun i => IsPullback.of_hasPullback _ _).hom_ext fun i => ?_
    refine (hc.of_isPullback (pullback.fst a (Sigma.ι (fun j => (D j : C)) i) ≫ b)
      fun j => IsPullback.of_hasPullback _ _).hom_ext fun j => ?_
    let u := pullback.fst (pullback.fst a (Sigma.ι (fun j => (D j : C)) i) ≫ b)
      (Sigma.ι (fun j => (D j : C)) j)
    let v := pullback.snd (pullback.fst a (Sigma.ι (fun j => (D j : C)) i) ≫ b)
      (Sigma.ι (fun j => (D j : C)) j)
    have hb : u ≫ pullback.fst a _ ≫ b = v ≫ Sigma.ι (fun j => (D j : C)) j := pullback.condition
    have ha : u ≫ pullback.fst a _ ≫ a =
        (u ≫ pullback.snd a _) ≫ Sigma.ι (fun j => (D j : C)) i := by
      rw [pullback.condition, Category.assoc]
    have e : (u ≫ pullback.snd a _) ≫ (D i).arrow = v ≫ (D j).arrow := by
      rw [← hm, ← hm, ← Category.assoc, ← Category.assoc, ← ha, ← hb]
      simp only [Category.assoc, hab]
    change u ≫ pullback.fst a _ ≫ a = u ≫ pullback.fst a _ ≫ b
    by_cases hij : i = j
    · subst hij
      rw [ha, hb, (cancel_mono (D i).arrow).1 e]
    · let t := (Subobject.inf_isPullback (D i) (D j)).lift _ _ e ≫
        Subobject.ofLE _ _ (hdisj i j hij) ≫ Subobject.botCoeIsoInitial.hom
      rw [← cancel_epi (inv t)]
      exact initial.hom_ext _ _
  have : IsIso m := (Subobject.isIso_iff_mk_eq_top m).2 (htop _ fun j =>
    Subobject.le_mk_of_comm (Sigma.ι (fun j => (D j : C)) j) (hm j))
  refine isCoproduct_iff.2 fun {W} g => ⟨inv m ≫ Sigma.desc g, fun j => ?_, fun h hh => ?_⟩
  · rw [← hm, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
  · rw [IsIso.eq_inv_comp]
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [← Category.assoc, hm, hh, Sigma.ι_comp_desc]

/-! ## Powers of a coproduct -/

section Pieces

variable {ι : Type w} {X : ι → C} {Y : C} (inj : ∀ i, X i ⟶ Y)

/-- `p : P ⟶ Z` is the piece of `Z` where each `f i : Z ⟶ Y` takes its values in the summand
`X (σ i)` of `Y`. -/
structure IsPiece {n : ℕ} {Z : C} (f : Fin n → (Z ⟶ Y)) (σ : Fin n → ι) {P : C} (p : P ⟶ Z) :
    Prop where
  /-- A piece is a subobject. -/
  mono : Mono p
  /-- A morphism factors through the piece when its composites with the `f i` factor through the
  summands. -/
  factors_iff : ∀ {W : C} (a : W ⟶ Z), (∃ c, c ≫ p = a) ↔ ∀ i, ∃ b, b ≫ inj (σ i) = a ≫ f i

variable {inj}

/-- An object with `n` morphisms to a coproduct is the coproduct of its pieces. -/
theorem isCoproduct_of_isPiece [HasInitial C] [HasPullbacks C] [ExtensiveCoproducts ι C]
    (h : IsCoproduct inj) {n : ℕ} {Z : C} (f : Fin n → (Z ⟶ Y)) {P : (Fin n → ι) → C}
    (p : ∀ σ, P σ ⟶ Z) (hp : ∀ σ, IsPiece inj f σ (p σ)) : IsCoproduct p := by
  induction n generalizing Z with
  | zero =>
    have hi (σ : Fin 0 → ι) : IsIso (p σ) := by
      have := (hp σ).mono
      obtain ⟨c, hc⟩ := ((hp σ).factors_iff (𝟙 Z)).2 fun i => i.elim0
      exact ⟨c, by rw [← cancel_mono (p σ), Category.assoc, hc, Category.comp_id,
        Category.id_comp], hc⟩
    refine isCoproduct_iff.2 fun {W} g => ⟨inv (p default) ≫ g default, fun σ => ?_,
      fun h hh => ?_⟩
    · obtain rfl := Subsingleton.elim σ default
      simp
    · rw [← hh default, IsIso.inv_hom_id_assoc]
  | succ n ih =>
    have hm := h.mono
    have hZ : IsCoproduct fun s => pullback.fst (f 0) (inj s) :=
      h.of_isPullback (f 0) fun s => IsPullback.of_hasPullback _ _
    have hl (s : ι) (σ : Fin n → ι) : ∃ l : P (Fin.cons s σ) ⟶ pullback (f 0) (inj s),
        l ≫ pullback.fst (f 0) (inj s) = p (Fin.cons s σ) := by
      obtain ⟨b, hb⟩ := ((hp (Fin.cons s σ)).factors_iff (p _)).1 ⟨𝟙 _, Category.id_comp _⟩ 0
      exact ⟨pullback.lift (p _) b hb.symm, pullback.lift_fst _ _ _⟩
    choose l hl using hl
    have key (s : ι) : IsCoproduct (l s) := by
      refine ih (fun i => pullback.fst (f 0) (inj s) ≫ f i.succ) _ fun σ => ⟨?_, fun {W} a => ?_⟩
      · have : Mono (l s σ ≫ pullback.fst (f 0) (inj s)) := by
          rw [hl]
          exact (hp _).mono
        exact mono_of_mono _ (pullback.fst (f 0) (inj s))
      · have e : (∃ c, c ≫ l s σ = a) ↔
            ∃ c, c ≫ p (Fin.cons s σ) = a ≫ pullback.fst (f 0) (inj s) := by
          refine exists_congr fun c => ?_
          rw [← hl, ← Category.assoc]
          exact (cancel_mono (pullback.fst (f 0) (inj s))).symm
        refine e.trans (((hp _).factors_iff _).trans (Fin.forall_fin_succ.trans ?_))
        simp only [Category.assoc]
        refine and_iff_right ⟨a ≫ pullback.snd (f 0) (inj s), ?_⟩
        rw [pullback.condition]
        exact Category.assoc _ _ _
    refine isCoproduct_iff.2 fun {W} g => ?_
    choose d hd using fun s => (key s).exists_desc fun σ => g (Fin.cons s σ)
    obtain ⟨t, ht⟩ := hZ.exists_desc d
    refine ⟨t, fun σ => ?_, fun t' ht' => hZ.hom_ext fun s => (key s).hom_ext fun σ => ?_⟩
    · obtain ⟨s, σ, rfl⟩ : ∃ s σ', σ = Fin.cons s σ' := ⟨_, _, (Fin.cons_self_tail σ).symm⟩
      rw [← hl, Category.assoc, ht, hd]
    · rw [ht, hd, ← ht', ← hl, Category.assoc]

variable (inj)

/-- The inclusion of the product of the summands `X (σ i)` in the power of the coproduct. -/
noncomputable abbrev sigmaIncl [HasFiniteProducts C] {n : ℕ} (σ : Fin n → ι) :
    (∏ᶜ fun i => X (σ i)) ⟶ ∏ᶜ fun _ : Fin n => Y :=
  Limits.Pi.map fun i => inj (σ i)

theorem isPiece_sigmaIncl [HasFiniteProducts C] [∀ i, Mono (inj i)] {n : ℕ} (σ : Fin n → ι) :
    IsPiece inj (Pi.π fun _ : Fin n => Y) σ (sigmaIncl inj σ) where
  mono := inferInstance
  factors_iff a := by
    constructor
    · rintro ⟨c, rfl⟩ i
      exact ⟨c ≫ Pi.π _ i, by simp⟩
    · intro h
      choose b hb using h
      exact ⟨Pi.lift b, by ext i; simp [hb]⟩

/-- Finite products distribute over extensive coproducts. -/
theorem isCoproduct_sigmaIncl [HasInitial C] [HasPullbacks C] [HasFiniteProducts C]
    [ExtensiveCoproducts ι C] {inj : ∀ i, X i ⟶ Y} (h : IsCoproduct inj) (n : ℕ) :
    IsCoproduct fun σ : Fin n → ι => sigmaIncl inj σ :=
  have := h.mono
  isCoproduct_of_isPiece h _ _ fun σ => isPiece_sigmaIncl inj σ

end Pieces

end LeanPool.ToposTheoreticBridges
