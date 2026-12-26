/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Homomorphisms
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.ManySortedFormula
public import LeanPool.ToposTheoreticBridges.ExtensiveCoproducts

/-!
# Many-sorted structures in a category

Structures of a many-sorted signature `S` in a category `E`, the interpretation of many-sorted
geometric formulas, and the comparison with the one-sorted structures of `S.language`.

## Main definitions

* `ManySorted.MCatStructure S E`: an object for each sort, with morphisms for the function symbols
  and subobjects (images) for the relation symbols; `MCatStructure.Hom` and the category of
  structures; `MCatStructure.interp` and `MCatStructure.IsModel`;
* `ManySorted.IsEncoding M N inj`: the one-sorted structure `N` encodes `M` along the morphisms
  `inj s : M.carrier s ⟶ N.carrier`;
* `MCatStructure.enc`: the encoding of `M`, on the coproduct of its sorts;
* `ManySorted.decodeCat`: the many-sorted structure of a model of the typing theory, whose sorts are
  the subobjects defined by the sort predicates.

## Main results

* `IsEncoding.interp_enc`: on the product of the sorts of its variables, the translation of a
  formula is interpreted in `N` by the interpretation of the formula in `M`;
* `IsEncoding.isModel_iff`: `N` is a model of `T.enc` exactly when `M` is a model of `T`;
* `IsEncoding.homEquiv`: the homomorphisms `M ⟶ M'` are the homomorphisms of their encodings;
* `nonempty_decodeCat_enc_iso` and `isomorphic_enc_decodeCat`: encoding and decoding are inverse to
  each other up to isomorphism;
* `isomorphic_map_enc` and `nonempty_map_decodeCat_iso`: both commute with the functors preserving
  finite limits, epimorphisms and coproducts;
* `isModel_enc_iff_exists_sheaf` and `isModel_map_sheaf`: the case of sheaf topoi, with the inverse
  images of geometric morphisms.

## Implementation notes

The results are proved for any pair `(M, N)` with `IsEncoding M N inj`, a property that both
constructions satisfy and that functors preserve; the round trips and the naturality follow, since
two encodings of isomorphic structures are isomorphic. The category `E` has finite limits, images
and coproducts, and the coproducts indexed by `S.sort` and by `Fin n → S.sort` are assumed van
Kampen (`ExtensiveCoproducts`), which holds in every sheaf topos.
-/

@[expose] public section

universe u v w v' w'

namespace LeanPool.ClassifyingTopoi

namespace ManySorted

open CategoryTheory CategoryTheory.Limits ToposTheoreticBridges

variable {S : Signature.{u}} {E : Type w} [Category.{v} E]

/-! ## Images and suprema -/

section Images

/-- The image of `f` lies below every subobject through which `f` factors. -/
theorem imageSubobject_le_of_factors [HasImages E] {A X : E} (f : A ⟶ X) {Q : Subobject X}
    (h : Q.Factors f) : imageSubobject f ≤ Q :=
  imageSubobject_le f (Q.factorThru f h) (Subobject.factorThru_arrow _ _ _)

theorem imageSubobject_factors_self [HasImages E] {A X : E} (f : A ⟶ X) :
    (imageSubobject f).Factors f := by
  simpa using imageSubobject_factors_comp_self f (𝟙 A)

/-- Pulling back along a monomorphism `m` the image of `f ≫ m` gives the image of `f`. -/
theorem pullback_imageSubobject_comp_mono [HasFiniteLimits E] [HasImages E] {A X Y : E}
    (f : A ⟶ X) (m : X ⟶ Y) [Mono m] :
    (Subobject.pullback m).obj (imageSubobject (f ≫ m)) = imageSubobject f := by
  refine le_antisymm ?_ (imageSubobject_le_of_factors _
    ((pullback_factors_iff _ _ _).2 (imageSubobject_factors_self _)))
  have h : imageSubobject (f ≫ m) ≤ (Subobject.map m).obj (imageSubobject f) := by
    refine imageSubobject_le_of_factors _ ?_
    rw [← Subobject.mk_arrow (imageSubobject f), Subobject.map_mk]
    exact (Subobject.mk_factors_iff _ _).2 ⟨factorThruImageSubobject f, by
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ m) (imageSubobject_arrow_comp f))⟩
  exact ((Subobject.pullback m).monotone h).trans (Subobject.pullback_map_self m _).le

/-- The image of the coproduct of a family of subobjects is its supremum. -/
theorem imageSubobject_sigmaDesc_le_iff [HasImages E] {ι : Type*} {X : E} (A : ι → Subobject X)
    [HasCoproduct fun i => (A i : E)] {Q : Subobject X} :
    imageSubobject (Sigma.desc fun i => (A i).arrow) ≤ Q ↔ ∀ i, A i ≤ Q := by
  constructor
  · refine fun h i => le_trans (Subobject.le_of_factors ?_) h
    have := imageSubobject_factors_comp_self (Sigma.desc fun i => (A i).arrow)
      (Sigma.ι (fun i => (A i : E)) i)
    rwa [Sigma.ι_comp_desc] at this
  · exact fun h => imageSubobject_le _ (Sigma.desc fun i => Subobject.ofLE _ _ (h i))
      (Sigma.hom_ext _ _ fun i => by simp)

/-- For a monomorphism `m : A ⟶ X`, a morphism to `X¹` factors through the image of
`A ⟶ X ⟶ X¹` when its coordinate factors through `m`. -/
theorem imageSubobject_point_factors_iff [HasFiniteProducts E] [HasImages E] {A X : E}
    (m : A ⟶ X) [Mono m] {W : E} (a : W ⟶ ∏ᶜ fun _ : Fin 1 => X) :
    (imageSubobject (m ≫ Pi.lift fun _ : Fin 1 => 𝟙 X)).Factors a ↔
      ∃ b, b ≫ m = a ≫ Pi.π (fun _ => X) 0 := by
  have hl : Mono (Pi.lift fun _ : Fin 1 => 𝟙 X) :=
    mono_of_mono_fac (Pi.lift_comp_π (fun _ : Fin 1 => 𝟙 X) 0)
  rw [imageSubobject_mono]
  constructor
  · intro h
    obtain ⟨b, h⟩ : ∃ b : W ⟶ A, b ≫ m ≫ (Pi.lift fun _ : Fin 1 => 𝟙 X) = a :=
      (Subobject.mk_factors_iff _ _).1 h
    exact ⟨b, by rw [← h]; simp⟩
  · rintro ⟨b, h⟩
    refine (Subobject.mk_factors_iff _ _).2 ⟨b, ?_⟩
    change b ≫ m ≫ (Pi.lift fun _ : Fin 1 => 𝟙 X) = a
    refine Limits.Pi.hom_ext _ _ fun j => ?_
    obtain rfl := Subsingleton.elim j 0
    simpa using h

/-- Equalizers do not change when both morphisms are followed by a monomorphism. -/
theorem equalizerSubobject_comp_mono [HasFiniteLimits E] {X Y Z : E} (f g : X ⟶ Y) (m : Y ⟶ Z)
    [Mono m] :
    equalizerSubobject (f ≫ m) (g ≫ m) = equalizerSubobject f g := by
  refine le_antisymm (Subobject.le_of_factors ?_) (Subobject.le_of_factors ?_) <;>
    rw [equalizerSubobject_factors_iff]
  · have := equalizerSubobject_arrow_comp (f ≫ m) (g ≫ m)
    rwa [← Category.assoc, ← Category.assoc, cancel_mono] at this
  · rw [← Category.assoc, equalizerSubobject_arrow_comp, Category.assoc]

end Images

/-! ## Many-sorted structures in a category -/

/-- A structure of a many-sorted signature in a category with finite products: an object for each
sort, a morphism for each function symbol and, for each relation symbol, an object over the
product of its argument sorts, whose image interprets the relation. -/
structure MCatStructure (S : Signature.{u}) (E : Type w) [Category.{v} E]
    [HasFiniteProducts E] where
  /-- The object of each sort. -/
  carrier : S.sort → E
  /-- The interpretation of the function symbols. -/
  funMap : ∀ {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort},
    S.func n dom cod → ((∏ᶜ fun i => carrier (dom i)) ⟶ carrier cod)
  /-- An object over the product of the argument sorts whose image interprets a relation
  symbol. -/
  relMap : ∀ {n : ℕ} {dom : Fin n → S.sort}, S.rel n dom → Over (∏ᶜ fun i => carrier (dom i))

namespace MCatStructure

section FiniteProducts

variable [HasFiniteProducts E] (M : MCatStructure S E)

/-- The assignments of the context `σ`: the product of the sorts of its variables. -/
noncomputable abbrev ctx {n : ℕ} (σ : Fin n → S.sort) : E := ∏ᶜ fun i => M.carrier (σ i)

/-- The interpretation of a term as a morphism. -/
noncomputable def termMap (M : MCatStructure S E) {n : ℕ} {σ : Fin n → S.sort} :
    {s : S.sort} → Term σ s → (M.ctx σ ⟶ M.carrier s)
  | _, .var i => Pi.π (fun i => M.carrier (σ i)) i
  | _, .func f ts => Pi.lift (fun j => M.termMap (ts j)) ≫ M.funMap f

/-- The projection forgetting the last variable of a context. -/
noncomputable abbrev init {n : ℕ} (σ : Fin (n + 1) → S.sort) :
    M.ctx σ ⟶ M.ctx fun i => σ i.castSucc :=
  Pi.lift fun i : Fin n => Pi.π (fun i => M.carrier (σ i)) i.castSucc

end FiniteProducts

variable [HasFiniteLimits E] [HasImages E]

/-- The interpretation of a many-sorted geometric formula as a subobject. -/
noncomputable def interp [HasCoproducts.{u} E] (M : MCatStructure S E) :
    {n : ℕ} → {σ : Fin n → S.sort} → Formula S σ → Subobject (M.ctx σ)
  | _, _, .top => ⊤
  | _, _, .and φ ψ => M.interp φ ⊓ M.interp ψ
  | _, _, .iSup φ => imageSubobject (Sigma.desc fun i => (M.interp (φ i)).arrow)
  | _, _, .equal t₁ t₂ => equalizerSubobject (M.termMap t₁) (M.termMap t₂)
  | _, _, .rel R ts =>
    (Subobject.pullback (Pi.lift fun i => M.termMap (ts i))).obj
      (imageSubobject (M.relMap R).hom)
  | _, _, .ex (σ := σ) φ => (Subobject.exists (M.init σ)).obj (M.interp φ)

/-- A model of a many-sorted geometric theory. -/
def IsModel [HasCoproducts.{u} E] (M : MCatStructure S E) (T : Theory S) : Prop :=
  ∀ τ ∈ T, M.interp τ.lhs ≤ M.interp τ.rhs

/-- A homomorphism of many-sorted structures: a morphism for each sort, commuting with the
function symbols and mapping each relation into its counterpart. -/
@[ext]
structure Hom (M N : MCatStructure S E) where
  /-- The morphism on each sort. -/
  toHom : ∀ s, M.carrier s ⟶ N.carrier s
  /-- It commutes with the function symbols. -/
  map_fun : ∀ {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod),
    M.funMap f ≫ toHom cod = Limits.Pi.map (fun i => toHom (dom i)) ≫ N.funMap f
  /-- It maps the relations into the relations. -/
  map_rel : ∀ {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom),
    imageSubobject (M.relMap R).hom ≤
      (Subobject.pullback (Limits.Pi.map fun i => toHom (dom i))).obj
        (imageSubobject (N.relMap R).hom)

/-- The many-sorted structures and their homomorphisms form a category. -/
instance : Category (MCatStructure S E) where
  Hom := Hom
  id M :=
    { toHom := fun _ => 𝟙 _
      map_fun := fun f => by simp
      map_rel := fun R => by simp [Subobject.pullback_id] }
  comp {M N P} φ ψ :=
    { toHom := fun s => φ.toHom s ≫ ψ.toHom s
      map_fun := fun {n dom cod} f => by
        rw [← Category.assoc, φ.map_fun, Category.assoc, ψ.map_fun, ← Category.assoc,
          Limits.Pi.map_comp_map]
      map_rel := fun {n dom} R => by
        have : (Limits.Pi.map fun i => φ.toHom (dom i) ≫ ψ.toHom (dom i)) =
            Limits.Pi.map (fun i => φ.toHom (dom i)) ≫
              Limits.Pi.map fun i => ψ.toHom (dom i) := (Limits.Pi.map_comp_map _ _).symm
        rw [this, Subobject.pullback_comp]
        exact (φ.map_rel R).trans ((Subobject.pullback _).monotone (ψ.map_rel R)) }
  id_comp φ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id φ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc φ ψ χ := Hom.ext (funext fun _ => Category.assoc _ _ _)

@[simp]
theorem id_toHom (M : MCatStructure S E) (s : S.sort) : Hom.toHom (𝟙 M) s = 𝟙 _ := rfl

@[simp]
theorem comp_toHom {M N P : MCatStructure S E} (φ : M ⟶ N) (ψ : N ⟶ P) (s : S.sort) :
    Hom.toHom (φ ≫ ψ) s = Hom.toHom φ s ≫ Hom.toHom ψ s := rfl

end MCatStructure

/-! ## Encodings -/

section Encoding

variable [HasFiniteLimits E] [HasImages E]

/-- A function symbol of `S` as a symbol of the one-sorted language. -/
def funcSym {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod) :
    S.language.Functions n := EncFunc.mk dom cod f

/-- A relation symbol of `S` as a symbol of the one-sorted language. -/
def relSym {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom) : S.language.Relations n :=
  EncRel.rel dom R

/-- The sort predicate `is s` as a symbol of the one-sorted language. -/
def isSym (s : S.sort) : S.language.Relations 1 := EncRel.is s

/-- The one-sorted structure `N` is an encoding of the many-sorted structure `M` along
`inj s : M.carrier s ⟶ N.carrier`: its carrier is the coproduct of the sorts of `M`, the
predicates `is s` are the summands, and the symbols of `S` are interpreted on the products of
summands by their interpretation in `M`. A function symbol returns its first argument on the
other products of summands. -/
structure IsEncoding (M : MCatStructure S E) (N : CatStructure S.language E)
    (inj : ∀ s, M.carrier s ⟶ N.carrier) : Prop where
  /-- The carrier is the coproduct of the sorts. -/
  isCoproduct : IsCoproduct inj
  /-- The function symbols on well-sorted arguments. -/
  map_fun : ∀ {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod),
    sigmaIncl inj dom ≫ N.funMap (funcSym f) =
      M.funMap f ≫ inj cod
  /-- The function symbols on ill-sorted arguments. -/
  map_junk : ∀ {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod)
    (σ : Fin n → S.sort) (i : Fin n), σ i ≠ dom i →
    sigmaIncl inj σ ≫ N.funMap (funcSym f) =
      sigmaIncl inj σ ≫ Pi.π (fun _ => N.carrier) ⟨0, i.pos⟩
  /-- The sort predicates. -/
  map_is : ∀ (s : S.sort) {W : E} (a : W ⟶ N.pow 1),
    (imageSubobject (N.relMap (isSym s)).hom).Factors a ↔
      ∃ b, b ≫ inj s = a ≫ Pi.π (fun _ => N.carrier) 0
  /-- The relation symbols. -/
  map_rel : ∀ {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom),
    imageSubobject (N.relMap (relSym R)).hom =
      imageSubobject ((M.relMap R).hom ≫ sigmaIncl inj dom)

omit [HasImages E] in
/-- A term interpreted at a morphism, in sorted variables. -/
theorem termMap_app (N : CatStructure S.language E) {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort}
    (f : S.func n dom cod) :
    N.termMap (app f) = N.funMap (funcSym f) := by
  have : (Pi.lift fun j : Fin n => N.termMap (.var j)) = 𝟙 (N.pow n) := by
    ext j
    simp [CatStructure.termMap]
  exact (congrArg (· ≫ _) this).trans (Category.id_comp _)

variable [HasCoproducts.{u} E]

theorem interp_bigAnd_le (N : CatStructure S.language E) {k : ℕ} :
    {n : ℕ} → (φ : Fin n → GeometricFormula.{u} S.language k) → (i : Fin n) →
      N.interp (bigAnd φ) ≤ N.interp (φ i)
  | _ + 1, φ, i => by
    refine Fin.cases inf_le_left (fun i => ?_) i
    exact inf_le_right.trans (interp_bigAnd_le N (fun i => φ i.succ) i)

theorem interp_bigAnd_factors (N : CatStructure S.language E) {k : ℕ} {W : E} (a : W ⟶ N.pow k) :
    {n : ℕ} → (φ : Fin n → GeometricFormula.{u} S.language k) →
      (∀ i, (N.interp (φ i)).Factors a) → (N.interp (bigAnd φ)).Factors a
  | 0, _, _ => Subobject.top_factors a
  | _ + 1, φ, h => (Subobject.inf_factors a).2
      ⟨h 0, interp_bigAnd_factors N a (fun i => φ i.succ) fun i => h i.succ⟩

omit [HasFiniteLimits E] [HasImages E] in
variable (E) in
theorem hasInitial_of_hasCoproducts : HasInitial E :=
  have := hasFiniteCoproducts_of_hasCoproducts.{u} E
  inferInstance

namespace IsEncoding

variable {M : MCatStructure S E} {N : CatStructure S.language E}
  {inj : ∀ s, M.carrier s ⟶ N.carrier} (H : IsEncoding M N inj)

include H

/-- The formula "`t` has sort `s`" holds where `t` takes its values in the sort `s`. -/
theorem interp_isF_factors {n : ℕ} (s : S.sort) (t : S.language.Term (Fin n)) {W : E}
    (a : W ⟶ N.pow n) :
    (N.interp (isF s t)).Factors a ↔ ∃ b, b ≫ inj s = a ≫ N.termMap t := by
  refine (pullback_factors_iff _ _ _).trans ((H.map_is s _).trans ?_)
  simp

omit [HasCoproducts.{u} E] in
/-- Terms are interpreted in the encoding by their interpretation in the many-sorted
structure. -/
theorem incl_termMap {n : ℕ} {σ : Fin n → S.sort} {s : S.sort} (t : Term σ s) :
    sigmaIncl inj σ ≫ N.termMap t.enc = M.termMap t ≫ inj s := by
  induction t with
  | var i => simp [Term.enc, CatStructure.termMap, MCatStructure.termMap]
  | @func k dom cod f ts ih =>
    have : sigmaIncl inj σ ≫ (Pi.lift fun j => N.termMap (ts j).enc) =
        (Pi.lift fun j => M.termMap (ts j)) ≫ sigmaIncl inj dom := by
      ext j
      simp [ih]
    simp only [Term.enc, CatStructure.termMap, MCatStructure.termMap, Category.assoc]
    rw [← Category.assoc, this, Category.assoc]
    exact congrArg (_ ≫ ·) (H.map_fun f)

/-- A term has its sort. -/
theorem pullback_isF {n : ℕ} {σ : Fin n → S.sort} {s : S.sort} (t : Term σ s) :
    (Subobject.pullback (sigmaIncl inj σ)).obj (N.interp (isF s t.enc)) = ⊤ := by
  refine top_unique (Subobject.le_of_factors ((pullback_factors_iff _ _ _).2
    ((H.interp_isF_factors s _ _).2 ⟨(⊤ : Subobject _).arrow ≫ M.termMap t, ?_⟩)))
  rw [Category.assoc, Category.assoc, H.incl_termMap]

/-- Variables have their sorts. -/
theorem pullback_typed {n : ℕ} (σ : Fin n → S.sort) :
    (Subobject.pullback (sigmaIncl inj σ)).obj (N.interp (typed σ)) = ⊤ :=
  top_unique (Subobject.le_of_factors ((pullback_factors_iff _ _ _).2
    (interp_bigAnd_factors N _ _ fun i => (pullback_factors_iff _ _ _).1
      (Subobject.factors_of_le _ (H.pullback_isF (Term.var (σ := σ) i)).ge
        (Subobject.top_factors _)))))

variable [ExtensiveCoproducts S.sort E]

theorem mono (s : S.sort) : Mono (inj s) :=
  have := hasInitial_of_hasCoproducts.{u} E
  H.isCoproduct.mono s

theorem isCoproduct_incl (n : ℕ) :
    IsCoproduct fun σ : Fin n → S.sort => sigmaIncl inj σ :=
  have := hasInitial_of_hasCoproducts.{u} E
  isCoproduct_sigmaIncl H.isCoproduct n

/-- A term has no other sort than its own. -/
theorem pullback_isF_le {n : ℕ} {σ : Fin n → S.sort} {s s' : S.sort} (t : Term σ s) (h : s' ≠ s)
    (Q : Subobject (M.ctx σ)) :
    (Subobject.pullback (sigmaIncl inj σ)).obj (N.interp (isF s' t.enc)) ≤ Q := by
  have := hasInitial_of_hasCoproducts.{u} E
  obtain ⟨b, hb⟩ := (H.interp_isF_factors s' _ _).1 ((pullback_factors_iff _ _ _).1
    (Subobject.factors_self ((Subobject.pullback (sigmaIncl inj σ)).obj
      (N.interp (isF s' t.enc)))))
  refine H.isCoproduct.le_of_ne h.symm (Subobject.arrow _ ≫ M.termMap t) b ?_ Q
  rw [hb, Category.assoc, Category.assoc, H.incl_termMap]

/-- Variables have no other sorts than their own. -/
theorem pullback_typed_le {n : ℕ} {σ dom : Fin n → S.sort} (h : σ ≠ dom)
    (Q : Subobject (M.ctx σ)) :
    (Subobject.pullback (sigmaIncl inj σ)).obj (N.interp (typed dom)) ≤ Q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ((Subobject.pullback _).monotone (interp_bigAnd_le N _ i)).trans
    (H.pullback_isF_le (Term.var (σ := σ) i) (Ne.symm hi) Q)

variable [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E]

/-- **The interpretation of a formula in the encoding**: on the product of the sorts of its
variables, the translation of a many-sorted formula is interpreted by the interpretation of the
formula. -/
theorem interp_enc {n : ℕ} {σ : Fin n → S.sort} (φ : Formula S σ) :
    (Subobject.pullback (sigmaIncl inj σ)).obj (N.interp φ.enc) = M.interp φ := by
  have := hasInitial_of_hasCoproducts.{u} E
  have hm := H.mono
  induction φ with
  | top => exact Subobject.pullback_top _
  | and φ ψ ihφ ihψ =>
    exact (Subobject.inf_pullback _ _ _).trans (congrArg₂ _ ihφ ihψ)
  | @iSup n σ ι φ ih =>
    refine le_antisymm ?_ ((imageSubobject_sigmaDesc_le_iff _).2 fun i => ?_)
    · obtain ⟨R, hR, -, hle⟩ := (H.isCoproduct_incl n).exists_extension σ (M.interp (.iSup φ))
      rw [← hR]
      refine (Subobject.pullback _).monotone ((imageSubobject_sigmaDesc_le_iff _).2 fun i =>
        hle _ ?_)
      rw [ih]
      exact (imageSubobject_sigmaDesc_le_iff _).1 le_rfl i
    · rw [← ih]
      exact (Subobject.pullback _).monotone ((imageSubobject_sigmaDesc_le_iff _).1 le_rfl i)
  | equal t₁ t₂ =>
    refine (pullback_equalizer _ _ _).trans ?_
    simp only [H.incl_termMap, equalizerSubobject_comp_mono]
    rfl
  | @rel n k σ dom R ts =>
    have : sigmaIncl inj σ ≫ (Pi.lift fun j => N.termMap (ts j).enc) =
        (Pi.lift fun j => M.termMap (ts j)) ≫ sigmaIncl inj dom := by
      ext j
      simp [H.incl_termMap]
    refine (Subobject.pullback_comp _ _ _).symm.trans ?_
    rw [this, Subobject.pullback_comp]
    refine (congrArg (fun A => (Subobject.pullback _).obj ((Subobject.pullback _).obj A))
      (H.map_rel R)).trans ?_
    rw [pullback_imageSubobject_comp_mono]
    rfl
  | @ex n σ φ ih =>
    have hπ (τ : Fin (n + 1) → S.sort) : sigmaIncl inj τ ≫ (Pi.lift fun i : Fin n =>
        Pi.π (fun _ : Fin (n + 1) => N.carrier) i.castSucc) =
          M.init τ ≫ sigmaIncl inj fun i => τ i.castSucc := by
      ext i
      simp
    let A := N.interp (.and (isF (σ (Fin.last n)) (.var (Fin.last n))) φ.enc)
    have hA : (Subobject.pullback (sigmaIncl inj σ)).obj A = M.interp φ := by
      refine (Subobject.inf_pullback _ _ _).trans ?_
      rw [ih]
      exact (congrArg (· ⊓ _) (H.pullback_isF (Term.var (σ := σ) (Fin.last n)))).trans
        (top_inf_eq _)
    refine le_antisymm ?_ (((Subobject.existsPullbackAdj _).gc.le_iff_le).2 ?_)
    · obtain ⟨R, hR, hRt, -⟩ := (H.isCoproduct_incl n).exists_extension (fun i => σ i.castSucc)
        (M.interp (.ex φ))
      rw [← hR]
      refine (Subobject.pullback _).monotone (((Subobject.existsPullbackAdj _).gc.le_iff_le).2
        ((H.isCoproduct_incl (n + 1)).le_of_pullback_le fun τ => ?_))
      rw [← Subobject.pullback_comp, hπ, Subobject.pullback_comp]
      by_cases hτ : (fun i : Fin n => τ i.castSucc) = fun i => σ i.castSucc
      · by_cases hl : τ (Fin.last n) = σ (Fin.last n)
        · obtain rfl : τ = σ := funext fun i => Fin.lastCases hl (fun i => congrFun hτ i) i
          rw [hR]
          exact hA.le.trans (Subobject.le_pullback_exists _ _)
        · exact ((Subobject.pullback _).monotone inf_le_left).trans
            (H.pullback_isF_le (Term.var (σ := τ) (Fin.last n)) (Ne.symm hl) _)
      · rw [hRt _ hτ, Subobject.pullback_top]
        exact le_top
    · rw [← Subobject.pullback_comp, ← hπ, Subobject.pullback_comp, ← hA]
      exact (Subobject.pullback _).monotone (Subobject.le_pullback_exists _ _)

/-- An encoding is a model of the typing theory. -/
theorem isModel_typing : N.IsModel S.typing := by
  have := hasInitial_of_hasCoproducts.{u} E
  have hI (n : ℕ) := H.isCoproduct_incl n
  rintro _ ⟨a, rfl⟩
  cases a with
  | exh =>
    refine (hI 1).le_of_pullback_le fun σ => ?_
    exact le_top.trans ((H.pullback_isF (Term.var (σ := σ) 0)).ge.trans
      ((Subobject.pullback _).monotone ((imageSubobject_sigmaDesc_le_iff
        fun s : S.sort => N.interp (isF s (.var (0 : Fin 1)))).1 le_rfl (σ 0))))
  | disj s t hst =>
    refine (hI 1).le_of_pullback_le fun σ => ?_
    by_cases h : s = σ 0
    · exact ((Subobject.pullback _).monotone inf_le_right).trans
        (H.pullback_isF_le (Term.var (σ := σ) 0) (fun e => hst (h.trans e.symm)) _)
    · exact ((Subobject.pullback _).monotone inf_le_left).trans
        (H.pullback_isF_le (Term.var (σ := σ) 0) h _)
  | @func n dom cod f =>
    refine (hI n).le_of_pullback_le fun σ => ?_
    by_cases h : σ = dom
    · subst h
      exact le_top.trans (H.pullback_isF (Term.func f fun i => .var i)).ge
    · exact H.pullback_typed_le h _
  | @junk n dom cod f i s hs =>
    refine (hI n).le_of_pullback_le fun σ => ?_
    by_cases h : s = σ i
    · have e : sigmaIncl inj σ ≫ N.termMap (app f) =
          sigmaIncl inj σ ≫ Pi.π (fun _ => N.carrier) ⟨0, i.pos⟩ := by
        rw [termMap_app, H.map_junk f σ i (h ▸ hs)]
      refine le_top.trans (Subobject.le_of_factors ((pullback_factors_iff _ _ _).2
        ((equalizerSubobject_factors_iff _ _ _).2 ?_)))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans (Category.assoc _ _ _).symm)
    · exact H.pullback_isF_le (Term.var (σ := σ) i) h _
  | @rel n dom R =>
    refine (hI n).le_of_pullback_le fun σ => ?_
    by_cases h : σ = dom
    · subst h
      exact le_top.trans (H.pullback_typed σ).ge
    · have hm := H.mono
      let A := (Subobject.pullback (sigmaIncl inj σ)).obj
        (N.interp (.rel (relSym R) fun i => .var i))
      have hv : (Pi.lift fun j : Fin n => N.termMap (.var j)) = 𝟙 (N.pow n) := by
        ext j
        simp [CatStructure.termMap]
      have hA : (imageSubobject ((M.relMap R).hom ≫ sigmaIncl inj dom)).Factors
          (A.arrow ≫ sigmaIncl inj σ) := by
        have := (pullback_factors_iff _ _ _).1 ((pullback_factors_iff _ _ _).1
          (Subobject.factors_self A))
        rwa [H.map_rel, hv, Category.comp_id] at this
      obtain ⟨b, hb⟩ := (Subobject.mk_factors_iff _ _).1 (Subobject.factors_of_le _
        (imageSubobject_le_of_factors _ ((Subobject.mk_factors_iff _ _).2
          ⟨(M.relMap R).hom, rfl⟩ : (Subobject.mk (sigmaIncl inj dom)).Factors _)) hA)
      exact (hI n).le_of_ne h A.arrow b hb.symm _

/-- **Models correspond**: the encoding of `M` is a model of the one-sorted theory of `T` exactly
when `M` is a model of `T`. -/
theorem isModel_iff (T : Theory S) : N.IsModel T.enc ↔ M.IsModel T := by
  constructor
  · intro h τ hτ
    have := (Subobject.pullback (sigmaIncl inj τ.ctx)).monotone (h _ (.inr ⟨τ, hτ, rfl⟩))
    change (Subobject.pullback _).obj (N.interp (typed τ.ctx) ⊓ N.interp τ.lhs.enc) ≤
      (Subobject.pullback _).obj (N.interp τ.rhs.enc) at this
    rwa [Subobject.inf_pullback, H.pullback_typed, top_inf_eq, H.interp_enc, H.interp_enc] at this
  · rintro h _ (hτ | ⟨τ, hτ, rfl⟩)
    · exact H.isModel_typing _ hτ
    · refine (H.isCoproduct_incl τ.n).le_of_pullback_le fun σ => ?_
      change (Subobject.pullback _).obj (N.interp (typed τ.ctx) ⊓ N.interp τ.lhs.enc) ≤
        (Subobject.pullback _).obj (N.interp τ.rhs.enc)
      by_cases hσ : σ = τ.ctx
      · subst hσ
        rw [Subobject.inf_pullback, H.interp_enc, H.interp_enc]
        exact inf_le_right.trans (h τ hτ)
      · exact ((Subobject.pullback _).monotone inf_le_left).trans (H.pullback_typed_le hσ _)

/-! ### Homomorphisms -/

variable {M' : MCatStructure S E} {N' : CatStructure S.language E}
  {inj' : ∀ s, M'.carrier s ⟶ N'.carrier} (H' : IsEncoding M' N' inj')

include H'

omit [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E] in
/-- A homomorphism of many-sorted structures gives a homomorphism of their encodings. -/
theorem exists_isHom (φ : M ⟶ M') : ∃ h : N.carrier ⟶ N'.carrier,
    (∀ s, inj s ≫ h = φ.toHom s ≫ inj' s) ∧ N.IsHom N' h := by
  obtain ⟨h, hh⟩ := H.isCoproduct.exists_desc fun s => φ.toHom s ≫ inj' s
  have hσ {n : ℕ} (σ : Fin n → S.sort) : sigmaIncl inj σ ≫ Limits.Pi.map (fun _ => h) =
      Limits.Pi.map (fun i => φ.toHom (σ i)) ≫ sigmaIncl inj' σ := by
    ext i
    simp [hh]
  have hm := H'.mono
  refine ⟨h, hh, ⟨fun {k} F => ?_, fun {k} R => ?_⟩⟩
  · obtain ⟨dom, cod, f⟩ := F
    change N.funMap (funcSym f) ≫ h = _ ≫ N'.funMap (funcSym f)
    refine (H.isCoproduct_incl k).hom_ext fun σ => ?_
    rw [← Category.assoc (sigmaIncl inj σ) (Limits.Pi.map _), hσ]
    by_cases e : σ = dom
    · subst e
      rw [← Category.assoc, H.map_fun, Category.assoc, hh, Category.assoc (Limits.Pi.map _),
        H'.map_fun, ← Category.assoc, φ.map_fun, Category.assoc]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 e
      rw [← Category.assoc, H.map_junk f σ i hi,
        Category.assoc (Limits.Pi.map _) (sigmaIncl inj' σ), H'.map_junk f σ i hi,
        ← Category.assoc (Limits.Pi.map _) (sigmaIncl inj' σ), ← hσ]
      simp
  · cases R with
    | is s =>
      change imageSubobject (N.relMap (isSym s)).hom ≤
        (Subobject.pullback _).obj (imageSubobject (N'.relMap (isSym s)).hom)
      refine Subobject.le_of_factors ((pullback_factors_iff _ _ _).2 ((H'.map_is s _).2 ?_))
      obtain ⟨b, hb⟩ := (H.map_is s _).1 (Subobject.factors_self _)
      exact ⟨b ≫ φ.toHom s, by
        rw [Category.assoc b, ← hh, ← Category.assoc, hb]
        simp⟩
    | rel dom R =>
      have e := H.map_rel R
      have e' := H'.map_rel R
      change imageSubobject (N.relMap (relSym R)).hom ≤ _
      rw [e]
      refine imageSubobject_le_of_factors _ ((pullback_factors_iff _ _ _).2 ?_)
      rw [Category.assoc, hσ, ← Category.assoc, ← pullback_factors_iff]
      refine (congrArg (fun A => ((Subobject.pullback (sigmaIncl inj' dom)).obj A).Factors
        ((M.relMap R).hom ≫ Limits.Pi.map fun i => φ.toHom (dom i))) e').mpr ?_
      rw [pullback_imageSubobject_comp_mono, ← pullback_factors_iff]
      exact Subobject.factors_of_le _ (φ.map_rel R) (imageSubobject_factors_self _)

omit [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E] in
/-- A homomorphism of encodings restricts to the sorts. -/
theorem exists_hom {h : N.carrier ⟶ N'.carrier} (hh : N.IsHom N' h) :
    ∃ φ : M ⟶ M', ∀ s, inj s ≫ h = φ.toHom s ≫ inj' s := by
  have hm := H.mono
  have hm' := H'.mono
  have hs (s : S.sort) : ∃ b, b ≫ inj' s = inj s ≫ h := by
    have h1 : (imageSubobject (N.relMap (isSym s)).hom).Factors
        (inj s ≫ Pi.lift fun _ => 𝟙 _) := (H.map_is s _).2 ⟨𝟙 _, by simp⟩
    obtain ⟨b, hb⟩ := (H'.map_is s _).1 ((pullback_factors_iff _ _ _).1
      (Subobject.factors_of_le _ (hh.relMap _) h1))
    exact ⟨b, by simpa using hb⟩
  choose φ hφ using hs
  have hσ {n : ℕ} (σ : Fin n → S.sort) : sigmaIncl inj σ ≫ Limits.Pi.map (fun _ => h) =
      Limits.Pi.map (fun i => φ (σ i)) ≫ sigmaIncl inj' σ := by
    ext i
    simp [hφ]
  refine ⟨⟨φ, fun {n dom cod} f => ?_, fun {n dom} R => ?_⟩, fun s => (hφ s).symm⟩
  · rw [← cancel_mono (inj' cod), Category.assoc, hφ, ← Category.assoc, ← H.map_fun, Category.assoc,
      hh.funMap, ← Category.assoc, hσ, Category.assoc, H'.map_fun, Category.assoc]
  · refine imageSubobject_le_of_factors _ ((pullback_factors_iff _ _ _).2 ?_)
    rw [← pullback_imageSubobject_comp_mono _ (sigmaIncl inj' dom), ← H'.map_rel,
      pullback_factors_iff, Category.assoc, ← hσ, ← Category.assoc, ← pullback_factors_iff]
    refine Subobject.factors_of_le _ (hh.relMap _) ?_
    rw [H.map_rel]
    exact imageSubobject_factors_self _

/-- The homomorphisms of many-sorted structures are the homomorphisms of their encodings. -/
noncomputable def homEquiv : (M ⟶ M') ≃ {h : N.carrier ⟶ N'.carrier // N.IsHom N' h} :=
  Equiv.ofBijective (fun φ => ⟨_, (H.exists_isHom H' φ).choose_spec.2⟩) <| by
    have hm := H'.mono
    have key (φ : M ⟶ M') := (H.exists_isHom H' φ).choose_spec.1
    constructor
    · intro φ ψ e
      refine MCatStructure.Hom.ext (funext fun s => ?_)
      rw [← cancel_mono (inj' s), ← key φ, ← key ψ]
      exact congrArg (inj s ≫ ·) (congrArg Subtype.val e)
    · rintro ⟨h, hh⟩
      obtain ⟨φ, hφ⟩ := H.exists_hom H' hh
      exact ⟨φ, Subtype.ext (H.isCoproduct.hom_ext fun s => (key φ s).trans (hφ s).symm)⟩

omit [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E] in
theorem inj_homEquiv (φ : M ⟶ M') (s : S.sort) :
    inj s ≫ (H.homEquiv H' φ).1 = φ.toHom s ≫ inj' s :=
  (H.exists_isHom H' φ).choose_spec.1 s

omit [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E] in
/-- Two many-sorted structures are isomorphic exactly when their encodings are. -/
theorem nonempty_iso_iff : Nonempty (M ≅ M') ↔ N.Isomorphic N' := by
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨(H.homEquiv H' e.hom).1, (H'.homEquiv H e.inv).1, ?_, ?_⟩,
      (H.homEquiv H' e.hom).2, (H'.homEquiv H e.inv).2⟩
    · refine H.isCoproduct.hom_ext fun s => ?_
      rw [← Category.assoc, inj_homEquiv, Category.assoc, inj_homEquiv, ← Category.assoc,
        ← MCatStructure.comp_toHom, e.hom_inv_id, MCatStructure.id_toHom, Category.id_comp,
        Category.comp_id]
    · refine H'.isCoproduct.hom_ext fun s => ?_
      rw [← Category.assoc, inj_homEquiv, Category.assoc, inj_homEquiv, ← Category.assoc,
        ← MCatStructure.comp_toHom, e.inv_hom_id, MCatStructure.id_toHom, Category.id_comp,
        Category.comp_id]
  · rintro ⟨e, h, h'⟩
    have hm := H.mono
    have hm' := H'.mono
    obtain ⟨φ, hφ⟩ := H.exists_hom H' h
    obtain ⟨ψ, hψ⟩ := H'.exists_hom H h'
    refine ⟨⟨φ, ψ, MCatStructure.Hom.ext (funext fun s => ?_),
      MCatStructure.Hom.ext (funext fun s => ?_)⟩⟩
    · rw [← cancel_mono (inj s), MCatStructure.comp_toHom, Category.assoc, ← hψ,
        ← Category.assoc, ← hφ]
      simp
    · rw [← cancel_mono (inj' s), MCatStructure.comp_toHom, Category.assoc, ← hφ,
        ← Category.assoc, ← hψ]
      simp

end IsEncoding

/-! ### The encoding of a many-sorted structure -/

namespace MCatStructure

variable [ExtensiveCoproducts S.sort E] (M : MCatStructure S E)

open Classical in
/-- The value of a function symbol on a product of summands: its value in `M` on the product of its
argument sorts, the first argument elsewhere. -/
noncomputable def encFunComp {k : ℕ} {dom : Fin k → S.sort} {cod : S.sort} (f : S.func k dom cod)
    (σ : Fin k → S.sort) : M.ctx σ ⟶ ∐ M.carrier :=
  if h : ∀ i, σ i = dom i then
    Limits.Pi.map (fun i => eqToHom (congrArg M.carrier (h i))) ≫ M.funMap f ≫
      Sigma.ι M.carrier cod
  else sigmaIncl (Sigma.ι M.carrier) σ ≫
    Pi.π (fun _ => ∐ M.carrier) ⟨0, (not_forall.1 h).choose.pos⟩

omit [HasImages E] in
theorem exists_encFunMap {k : ℕ} {dom : Fin k → S.sort} {cod : S.sort} (f : S.func k dom cod) :
    ∃ F : (∏ᶜ fun _ : Fin k => ∐ M.carrier) ⟶ ∐ M.carrier,
      ∀ σ, sigmaIncl (Sigma.ι M.carrier) σ ≫ F = M.encFunComp f σ :=
  have := hasInitial_of_hasCoproducts.{u} E
  (isCoproduct_sigmaIncl (isCoproduct_ι M.carrier) k).exists_desc (M.encFunComp f)

/-- The function symbols of the encoding. -/
noncomputable def encFunMap :
    {k : ℕ} → EncFunc S k → ((∏ᶜ fun _ : Fin k => ∐ M.carrier) ⟶ ∐ M.carrier)
  | _, .mk _ _ f => (M.exists_encFunMap f).choose

/-- The relation symbols of the encoding. -/
noncomputable def encRelMap : {k : ℕ} → EncRel S k → Over (∏ᶜ fun _ : Fin k => ∐ M.carrier)
  | _, .is s => Over.mk (Sigma.ι M.carrier s ≫ Pi.lift fun _ => 𝟙 _)
  | _, .rel dom R => Over.mk ((M.relMap R).hom ≫ sigmaIncl (Sigma.ι M.carrier) dom)

/-- **The encoding** of a many-sorted structure on the coproduct of its sorts. -/
noncomputable def enc : CatStructure S.language E where
  carrier := ∐ M.carrier
  funMap := M.encFunMap
  relMap := M.encRelMap

theorem isEncoding_enc : IsEncoding M M.enc (Sigma.ι M.carrier) where
  isCoproduct := isCoproduct_ι _
  map_fun {n dom cod} f := by
    refine ((M.exists_encFunMap f).choose_spec dom).trans ?_
    rw [encFunComp, dite_eq_left fun _ => rfl]
    simp
    rfl
  map_junk {n dom cod} f σ i hi := by
    refine ((M.exists_encFunMap f).choose_spec σ).trans ?_
    rw [encFunComp, dite_eq_right fun h => hi (h i)]
    rfl
  map_is s {W} a := by
    have := hasInitial_of_hasCoproducts.{u} E
    have hm := (isCoproduct_ι M.carrier).mono s
    exact imageSubobject_point_factors_iff (Sigma.ι M.carrier s) a
  map_rel _ := rfl

end MCatStructure

/-! ### The many-sorted structure of a model of the typing theory -/

section Decode

variable (N : CatStructure S.language E)

omit [HasCoproducts.{u} E] in
/-- The elements of sort `s` of a one-sorted structure. -/
noncomputable def sortSub (s : S.sort) : Subobject N.carrier :=
  (Subobject.pullback (Pi.lift fun _ : Fin 1 => 𝟙 N.carrier)).obj
    (imageSubobject (N.relMap (isSym s)).hom)

theorem isF_factors {n : ℕ} (s : S.sort) (t : S.language.Term (Fin n)) {W : E}
    (a : W ⟶ N.pow n) :
    (N.interp (isF s t)).Factors a ↔ (sortSub N s).Factors (a ≫ N.termMap t) := by
  refine (pullback_factors_iff _ _ _).trans ((iff_of_eq ?_).trans
    (pullback_factors_iff _ _ _).symm)
  congr 1
  ext j
  simp

omit [HasCoproducts.{u} E] in
theorem sortSub_factors_var {n : ℕ} (σ : Fin n → S.sort) (i : Fin n) :
    (sortSub N (σ i)).Factors
      (sigmaIncl (fun s => (sortSub N s).arrow) σ ≫ N.termMap (.var i)) := by
  have e : sigmaIncl (fun s => (sortSub N s).arrow) σ ≫ N.termMap (.var i) =
      Pi.π (fun i => (sortSub N (σ i) : E)) i ≫ (sortSub N (σ i)).arrow := by
    simp [CatStructure.termMap]
  rw [e]
  exact Subobject.factors_comp_arrow _

variable {N} (hN : N.IsModel S.typing)

include hN

theorem sortSub_factors_funMap {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort}
    (f : S.func n dom cod) : (sortSub N cod).Factors
      (sigmaIncl (fun s => (sortSub N s).arrow) dom ≫ N.funMap (funcSym f)) := by
  have h : N.interp (typed dom) ≤ N.interp (isF cod (app f)) := hN _ ⟨.func dom cod f, rfl⟩
  have := (isF_factors N cod (app f) _).1 (Subobject.factors_of_le
    (sigmaIncl (fun s => (sortSub N s).arrow) dom) h (interp_bigAnd_factors N _ _ fun i =>
      (isF_factors N _ _ _).2 (sortSub_factors_var N dom i)))
  rwa [termMap_app] at this

theorem exists_relMap {n : ℕ} {dom : Fin n → S.sort} (R : S.rel n dom) :
    ∃ c, c ≫ sigmaIncl (fun s => (sortSub N s).arrow) dom = (N.relMap (relSym R)).hom := by
  have h : N.interp (.rel (relSym R) fun i => .var i) ≤ N.interp (typed dom) :=
    hN _ ⟨.rel dom R, rfl⟩
  have hv : (Pi.lift fun j : Fin n => N.termMap (.var j)) = 𝟙 (N.pow n) := by
    ext j
    simp [CatStructure.termMap]
  have h1 : (N.interp (.rel (relSym R) fun i => .var i)).Factors (N.relMap (relSym R)).hom := by
    refine (pullback_factors_iff _ _ _).2 ?_
    rw [hv, Category.comp_id]
    exact imageSubobject_factors_self _
  have h2 (i : Fin n) : (sortSub N (dom i)).Factors
      ((N.relMap (relSym R)).hom ≫ Pi.π (fun _ => N.carrier) i) :=
    (isF_factors N _ (.var i) _).1 (Subobject.factors_of_le _
      (h.trans (interp_bigAnd_le N _ i)) h1)
  exact ⟨Pi.lift fun i => (sortSub N (dom i)).factorThru _ (h2 i), by ext i; simp⟩

/-- **The decoding** of a model of the typing theory: each sort is the subobject of the elements of
that sort. -/
noncomputable def decodeCat : MCatStructure S E where
  carrier s := (sortSub N s : E)
  funMap {_ _ cod} f := (sortSub N cod).factorThru _ (sortSub_factors_funMap hN f)
  relMap R := Over.mk (exists_relMap hN R).choose

/-- The sorts present the carrier as their coproduct. -/
theorem isCoproduct_sortSub [ExtensiveCoproducts S.sort E] [HasInitial E]
    [HasStrictInitialObjects E] : IsCoproduct fun s => (sortSub N s).arrow := by
  have hv {W : E} (a : W ⟶ N.carrier) :
      (a ≫ Pi.lift fun _ : Fin 1 => 𝟙 N.carrier) ≫ N.termMap (.var 0) = a := by
    simp [CatStructure.termMap]
  refine isCoproduct_arrow _ (fun s t hst => ?_) fun R hR => ?_
  · have h : N.interp (isF s (.var (0 : Fin 1))) ⊓ N.interp (isF t (.var (0 : Fin 1))) ≤
        N.interp .bot := hN _ ⟨.disj s t hst, rfl⟩
    have h1 : (N.interp (.bot : GeometricFormula.{u} S.language 1)).Factors
        ((sortSub N s ⊓ sortSub N t).arrow ≫ Pi.lift fun _ : Fin 1 => 𝟙 N.carrier) := by
      refine Subobject.factors_of_le _ h ((Subobject.inf_factors _).2 ⟨?_, ?_⟩) <;>
        rw [isF_factors, hv]
      exacts [Subobject.inf_arrow_factors_left _ _, Subobject.inf_arrow_factors_right _ _]
    have h2 : (⊥ : Subobject (N.pow 1)).Factors
        ((sortSub N s ⊓ sortSub N t).arrow ≫ Pi.lift fun _ : Fin 1 => 𝟙 N.carrier) :=
      Subobject.factors_of_le _
        ((imageSubobject_sigmaDesc_le_iff _).2 fun i : PEmpty => i.elim) h1
    exact Subobject.le_of_comm ((Subobject.factorThru _ _ h2 ≫ Subobject.botCoeIsoInitial.hom) ≫
      Subobject.botCoeIsoInitial.inv) ((IsInitial.ofStrict (Subobject.factorThru _ _ h2 ≫
        Subobject.botCoeIsoInitial.hom) initialIsInitial).hom_ext _ _)
  · have h : (⊤ : Subobject (N.pow 1)) ≤
        N.interp (.iSup fun s : S.sort => isF s (.var (0 : Fin 1))) := hN _ ⟨.exh, rfl⟩
    have h1 : (⊤ : Subobject (N.pow 1)) ≤
        (Subobject.pullback (N.termMap (.var (0 : Fin 1)))).obj R := by
      refine h.trans ((imageSubobject_sigmaDesc_le_iff _).2 fun s => Subobject.le_of_factors ?_)
      exact (pullback_factors_iff _ _ _).2 (Subobject.factors_of_le _ (hR s)
        ((isF_factors N s _ _).1 (Subobject.factors_self _)))
    refine top_unique (Subobject.le_of_factors ?_)
    rw [← hv (⊤ : Subobject N.carrier).arrow, ← pullback_factors_iff]
    exact Subobject.factors_of_le _ h1 (Subobject.top_factors _)

/-- A model of the typing theory is an encoding of its decoding. -/
theorem isEncoding_decodeCat [ExtensiveCoproducts S.sort E] [HasInitial E]
    [HasStrictInitialObjects E] :
    IsEncoding (decodeCat hN) N fun s => (sortSub N s).arrow where
  isCoproduct := isCoproduct_sortSub hN
  map_fun f := (Subobject.factorThru_arrow _ _ (sortSub_factors_funMap hN f)).symm
  map_junk {n dom cod} f σ i hi := by
    have h : N.interp (isF (σ i) (.var i)) ≤
        N.interp (.equal (app f) (.var ⟨0, i.pos⟩)) := hN _ ⟨.junk dom cod f i (σ i) hi, rfl⟩
    have := (equalizerSubobject_factors_iff _ _ _).1 (Subobject.factors_of_le
      (sigmaIncl (fun s => (sortSub N s).arrow) σ) h ((isF_factors N _ _ _).2
        (sortSub_factors_var N σ i)))
    rw [termMap_app] at this
    exact this
  map_is s {W} a := by
    have e : (a ≫ Pi.π (fun _ => N.carrier) 0) ≫ (Pi.lift fun _ : Fin 1 => 𝟙 N.carrier) = a := by
      refine Limits.Pi.hom_ext _ _ fun j => ?_
      obtain rfl := Subsingleton.elim j 0
      simp
    have := pullback_factors_iff (Pi.lift fun _ : Fin 1 => 𝟙 N.carrier)
      (imageSubobject (N.relMap (isSym s)).hom) (a ≫ Pi.π (fun _ => N.carrier) 0)
    rw [e] at this
    refine this.symm.trans ⟨fun h => ⟨Subobject.factorThru _ _ h,
      Subobject.factorThru_arrow _ _ h⟩, ?_⟩
    rintro ⟨b, hb⟩
    rw [← hb]
    exact Subobject.factors_comp_arrow _
  map_rel R := congrArg (fun r => imageSubobject r) (exists_relMap hN R).choose_spec.symm

end Decode

/-! ### The two constructions are inverse to each other -/

section RoundTrip

variable [ExtensiveCoproducts S.sort E] [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E]

/-- The encoding of `M` is a model of the one-sorted theory of `T` exactly when `M` is a model of
`T`. -/
theorem isModel_enc_iff (M : MCatStructure S E) (T : Theory S) :
    M.enc.IsModel T.enc ↔ M.IsModel T :=
  M.isEncoding_enc.isModel_iff T

/-- Decoding the encoding of `M` gives back `M`. -/
theorem nonempty_decodeCat_enc_iso [HasInitial E] [HasStrictInitialObjects E]
    (M : MCatStructure S E) :
    Nonempty (decodeCat M.isEncoding_enc.isModel_typing ≅ M) :=
  ((isEncoding_decodeCat _).nonempty_iso_iff M.isEncoding_enc).2 (CatStructure.Isomorphic.refl _)

omit [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E] in
/-- Encoding the decoding of `N` gives back `N`. -/
theorem isomorphic_enc_decodeCat [HasInitial E] [HasStrictInitialObjects E]
    {N : CatStructure S.language E} (hN : N.IsModel S.typing) :
    (decodeCat hN).enc.Isomorphic N :=
  ((decodeCat hN).isEncoding_enc.nonempty_iso_iff (isEncoding_decodeCat hN)).1 ⟨Iso.refl _⟩

/-- The decoding of a model of the one-sorted theory of `T` is a model of `T`. -/
theorem isModel_decodeCat [HasInitial E] [HasStrictInitialObjects E]
    {N : CatStructure S.language E} {T : Theory S} (hN : N.IsModel T.enc) :
    (decodeCat fun τ hτ => hN τ (.inl hτ)).IsModel T :=
  ((isEncoding_decodeCat _).isModel_iff T).1 hN

end RoundTrip

end Encoding

/-! ### Naturality along inverse images -/

section Map

variable {E' : Type w'} [Category.{v'} E']

/-- The image of a many-sorted structure under a functor preserving finite products. -/
noncomputable def MCatStructure.map [HasFiniteProducts E] [HasFiniteProducts E']
    (M : MCatStructure S E) (F : E ⥤ E') [PreservesFiniteProducts F] : MCatStructure S E' where
  carrier s := F.obj (M.carrier s)
  funMap {_ dom _} f := inv (piComparison F fun i => M.carrier (dom i)) ≫ F.map (M.funMap f)
  relMap {_ dom} R := Over.mk (F.map (M.relMap R).hom ≫ piComparison F fun i => M.carrier (dom i))

theorem sigmaIncl_map [HasFiniteProducts E] [HasFiniteProducts E'] (F : E ⥤ E')
    [PreservesFiniteProducts F] {ι : Type*} {X : ι → E} {Y : E} (inj : ∀ i, X i ⟶ Y) {n : ℕ}
    (σ : Fin n → ι) :
    (piComparison F fun i => X (σ i)) ≫ sigmaIncl (fun i => F.map (inj i)) σ =
      F.map (sigmaIncl inj σ) ≫ piComparison F fun _ => Y := by
  refine Limits.Pi.hom_ext _ _ fun i => ?_
  simp only [sigmaIncl, Category.assoc, Limits.Pi.map_π, piComparison_comp_π,
    piComparison_comp_π_assoc, ← F.map_comp]

theorem sigmaIncl_map_inv [HasFiniteProducts E] [HasFiniteProducts E'] (F : E ⥤ E')
    [PreservesFiniteProducts F] {ι : Type*} {X : ι → E} {Y : E} (inj : ∀ i, X i ⟶ Y) {n : ℕ}
    (σ : Fin n → ι) :
    sigmaIncl (fun i => F.map (inj i)) σ ≫ inv (piComparison F fun _ : Fin n => Y) =
      inv (piComparison F fun i => X (σ i)) ≫ F.map (sigmaIncl inj σ) := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, sigmaIncl_map]

variable [HasFiniteLimits E] [HasImages E] [HasCoproducts.{u} E] [HasFiniteLimits E']
  [HasImages E'] [HasCoproducts.{u} E'] [StrongEpiCategory E'] (F : E ⥤ E')
  [PreservesFiniteLimits F] [F.PreservesEpimorphisms]
  [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F] [ExtensiveCoproducts S.sort E]

omit [HasCoproducts.{u} E'] in
/-- A functor preserving finite limits, epimorphisms and coproducts preserves encodings. -/
theorem IsEncoding.map {M : MCatStructure S E} {N : CatStructure S.language E}
    {inj : ∀ s, M.carrier s ⟶ N.carrier} (H : IsEncoding M N inj) :
    IsEncoding (M.map F) (N.map F) fun s => F.map (inj s) where
  isCoproduct := by
    obtain ⟨h⟩ := H.isCoproduct
    exact ⟨isColimitCofanMkObjOfIsColimit F _ _ h⟩
  map_fun {n dom cod} f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map (N.funMap (funcSym f)))
      (sigmaIncl_map_inv F inj dom)).trans ?_)
    change _ = (inv (piComparison F _) ≫ F.map (M.funMap f)) ≫ F.map (inj cod)
    rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, H.map_fun]
  map_junk {n dom cod} f σ i hi := by
    have k := sigmaIncl_map_inv F inj σ
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map (N.funMap (funcSym f)))
      k).trans ?_)
    rw [Category.assoc, ← F.map_comp, H.map_junk f σ i hi, F.map_comp, ← Category.assoc, ← k,
      Category.assoc]
    exact congrArg (_ ≫ ·) ((IsIso.inv_comp_eq _).2 (piComparison_comp_π F _ _).symm)
  map_is s {W} a := by
    have hm := H.mono s
    have e : imageSubobject (N.relMap (isSym s)).hom =
        imageSubobject (inj s ≫ Pi.lift fun _ : Fin 1 => 𝟙 N.carrier) :=
      le_antisymm
        (Subobject.le_of_factors ((imageSubobject_point_factors_iff _ _).2
          ((H.map_is s _).1 (Subobject.factors_self _))))
        (Subobject.le_of_factors ((H.map_is s _).2
          ((imageSubobject_point_factors_iff _ _).1 (Subobject.factors_self _))))
    have e' : F.map (inj s ≫ Pi.lift fun _ : Fin 1 => 𝟙 N.carrier) ≫
        (piComparison F fun _ : Fin 1 => N.carrier) =
          F.map (inj s) ≫ Pi.lift fun _ : Fin 1 => 𝟙 (F.obj N.carrier) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp only [Category.assoc, piComparison_comp_π, Pi.lift_comp_π, Category.comp_id,
        ← F.map_comp]
    have e'' : imageSubobject ((N.map F).relMap (isSym s)).hom =
        imageSubobject (F.map (inj s) ≫ Pi.lift fun _ : Fin 1 => 𝟙 (F.obj N.carrier)) :=
      (imageSubobject_map_comp _ _).trans ((congrArg (mapSubobject F _) e).trans
        ((imageSubobject_map_comp _ _).symm.trans (congrArg (fun r => imageSubobject r) e')))
    rw [e'']
    exact imageSubobject_point_factors_iff (F.map (inj s)) a
  map_rel {n dom} R := by
    refine (imageSubobject_map_comp _ _).trans ((congrArg (mapSubobject F _) (H.map_rel R)).trans
      ((imageSubobject_map_comp _ _).symm.trans (congrArg (fun r => imageSubobject r) ?_)))
    rw [F.map_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) (sigmaIncl_map F inj dom).symm).trans (Category.assoc _ _ _).symm

variable [ExtensiveCoproducts S.sort E']

/-- **Encoding commutes with inverse images.** -/
theorem isomorphic_map_enc (M : MCatStructure S E) : (M.enc.map F).Isomorphic (M.map F).enc :=
  ((M.isEncoding_enc.map F).nonempty_iso_iff (M.map F).isEncoding_enc).1 ⟨Iso.refl _⟩

/-- **Decoding commutes with inverse images.** -/
theorem nonempty_map_decodeCat_iso [HasInitial E] [HasStrictInitialObjects E] [HasInitial E']
    [HasStrictInitialObjects E'] {N : CatStructure S.language E} (hN : N.IsModel S.typing) :
    Nonempty ((decodeCat hN).map F ≅ decodeCat (hN.map_of_preserves F)) :=
  (((isEncoding_decodeCat hN).map F).nonempty_iso_iff (isEncoding_decodeCat _)).2
    (CatStructure.Isomorphic.refl _)

/-- An inverse image maps the many-sorted models of a theory to models. -/
theorem MCatStructure.IsModel.map [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E]
    [∀ n : ℕ, ExtensiveCoproducts (Fin n → S.sort) E'] {M : MCatStructure S E} {T : Theory S}
    (hM : M.IsModel T) : (M.map F).IsModel T :=
  ((M.isEncoding_enc.map F).isModel_iff T).1
    (((M.isEncoding_enc.isModel_iff T).2 hM).map_of_preserves F)

end Map

/-! ### Sheaf topoi -/

section Sheaf

variable {S : Signature.{u}} {C D : Type u} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

attribute [local instance high] Sheaf.instHasColimitsOfShape

/-- In a sheaf topos, a one-sorted structure is a model of the theory encoding `T` exactly when it
is isomorphic to the encoding of a many-sorted model of `T`. -/
theorem isModel_enc_iff_exists_sheaf {T : Theory S}
    {N : CatStructure S.language (Sheaf J (Type u))} :
    N.IsModel T.enc ↔
      ∃ M : MCatStructure S (Sheaf J (Type u)), M.IsModel T ∧ M.enc.Isomorphic N :=
  ⟨fun hN => ⟨_, isModel_decodeCat hN, isomorphic_enc_decodeCat fun τ hτ => hN τ (.inl hτ)⟩,
    fun ⟨M, hM, h⟩ => h.isModel ((isModel_enc_iff M T).2 hM)⟩

/-- The inverse image of a geometric morphism of sheaf topoi maps many-sorted models to models, and
commutes with the encoding. -/
theorem isModel_map_sheaf {T : Theory S} {M : MCatStructure S (Sheaf J (Type u))}
    (hM : M.IsModel T) (F : Sheaf J (Type u) ⥤ Sheaf K (Type u)) [PreservesFiniteLimits F]
    [F.IsLeftAdjoint] : (M.map F).IsModel T ∧ (M.enc.map F).Isomorphic (M.map F).enc :=
  ⟨hM.map F, isomorphic_map_enc F M⟩

end Sheaf


end ManySorted

end LeanPool.ClassifyingTopoi
