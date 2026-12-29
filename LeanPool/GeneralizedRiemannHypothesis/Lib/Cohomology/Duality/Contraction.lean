/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.ConnectedComponents
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Hodge.HodgeSite
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as
Ext. Only the formal set-up is given here, for Ext on test rings, namely ℓ-torsion coefficient
theories with closed supports cut out by families of ideals, and a degree-two class between flat
functors tensored with every functor. No Chern class, Künneth formula, Gysin map or Poincaré duality
is stated here. Source: for the setting, Milne, Étale Cohomology, Ch. VI.

Known result: The Leray–Hirsch theorem in Ext form, stating that a local basis of cohomology classes
is a global basis. Here it takes an abstract form for Ext groups of functors and finitely many
classes. If the Leray–Hirsch map is bijective on every representable functor, it is bijective on
every functor. Source: Leray, Hirsch; Hatcher, Algebraic Topology, Thm 4D.1; SGA 5 VII (projective
bundle formula).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: A degree-two Ext class between flat functors tensors naturally with every functor.
Leray–Hirsch map on Ext groups: degree truncation, long exact ladders, local to global. Coefficient
theories on test rings, closed supports, pushforward from zero loci, slices. Semilinear contraction
on exterior algebras and its derivation rule. -/

@[expose] public section

namespace GRH

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section

section

open CategoryTheory Abelian TotalH AddCommGrpCat Function DirectSum Finsupp H
variable {C} [Category C] {N K : AbFunctor C}


/-- The constant functor on C with value the one-point set. -/
abbrev pointFunctor C [Category C] := Functor.const C PUnit.{2}

/-- For elements s(c) of K(c) compatible with all morphisms of C, the natural transformation N →
N⊗K, x ↦ x⊗s(c), from the identity functor to −⊗K. -/
def tensorPoint (ρ : freeAb (pointFunctor C) ⟶ K) : 𝟭 _ ⟶ abTensor.flip K where app _ :=
  ⟨fun c ↦ ofHom ((TensorProduct.mk
  ℤ ..).flip (ρ c (.of ⟨⟩))).toAddMonoidHom, fun _ _ ↦ (ρ.naturality_apply · (.of ⟨⟩) ▸ rfl)⟩

/-- For N, K flat and ξ in Ext²(N, K) there are classes in Ext²(S⊗φ^*N, S⊗φ^*K), for all φ and
S, that commute with every class from S to S', equal S⊗φ^*ξ when S is flat, and are
compatible with restriction along functors.

Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as
Ext. -/
lemma exists_tensor_class [HasFlatValues N] [HasFlatValues K] ξ : ∃ h : ∀ D [Category D] φ S,
  H _ (abTensor.flip (φ ⋙ K) S) 2, ∀ D [Category D] φ S,
  (∀ S' y, TotalH.comp (TotalH.map (abTensor.flip (φ ⋙ N)) y) (h D φ S').toTotalH = .comp (h D φ
  S).toTotalH (TotalH.map _ y)) ∧ (∀ [HasFlatValues S], (h D φ S).toTotalH =
  TotalH.map (abTensor S) (.map (restrictAlong φ) (.of _ 2 ξ))) ∧ ∀ E [Category E] (ψ : E ⥤ D),
  TotalH.map (restrictAlong ψ) (h D φ S).toTotalH = (h E (ψ ⋙ φ) (ψ ⋙ S)).toTotalH := by
  have cover : ∀ M : AbFunctor C, ∃ (ι : Type 1) (c : ι → C)
      (g : freeAb.obj (sigma fun i : ι ↦ reprBy (c i)) ⟶ M) (exactness : (kerComplex g).ShortExact),
      ∀ (F : AbFunctor C) (n : ℕ),
        Function.Surjective ((LongExactSeq.contravariant exactness F).δ n) :=
    fun M ↦ exists_acyclic_cover M
  choose ι c g exactness onto using cover
  have flatKernel (M : AbFunctor C) : HasFlatValues (kerComplex (g M)).X₁ :=
    ⟨fun A ↦
      have := HasFlatValues.flat A (F := freeAb.obj (sigma fun i ↦ reprBy (c M i)))
      inferInstanceAs (Module.Flat ℤ ((g M).app A).hom.toIntLinearMap.ker)⟩
  let N₁ : AbFunctor C := (kerComplex (g N)).X₁
  obtain ⟨u, rfl⟩ : ∃ u : (kerComplex (g N₁)).X₁ ⟶ K,
      (exactness N).extClass.comp ((exactness N₁).extClass.comp (.mk₀ u) rfl) rfl = ξ :=
    (onto N K 1).comp ((onto N₁ K 0).comp (Ext.mk₀_bijective _ K).surjective) ξ
  have tensorExact {D : Type 1} [Category.{0} D] (φ : D ⥤ C) (M : AbFunctor C)
      [HasFlatValues M] (S : AbFunctor D) :
      (ShortComplex.mk ((abTensor.flip.map (φ.whiskerLeft (kerComplex (g M)).f)).app S)
        ((abTensor.flip.map (φ.whiskerLeft (g M))).app S)
        (((kerComplex (g M)).map (restrictAlong φ)).map (abTensor.obj S)).zero).ShortExact :=
    abTensor_shortExact (G := φ ⋙ M) (G' := φ ⋙ (kerComplex (g M)).X₁)
      ((exactness M).map_of_exact (restrictAlong φ)) S
  refine ⟨fun D _ φ S ↦ (tensorExact φ N S).extClass.comp
      ((tensorExact φ N₁ S).extClass.comp
        (.mk₀ ((abTensor.flip.map (φ.whiskerLeft u)).app S)) rfl) rfl,
    fun D _ φ S ↦ ⟨?_, ?_, ?_⟩⟩
  · intro S' y
    induction y using DirectSum.induction_on with
    | of a y =>
      simp only [Nat.add_zero, ← comp_of,
        comp_assoc_of_eq (extClass_sign_comm (tensorExact φ _) _), Int.reduceNeg, map_zsmul,
        AddMonoidHom.smul_apply, TotalH.comp_assoc, smul_smul, ← mul_pow, mul_neg, mul_one,
        neg_neg, one_pow, one_smul, N₁]
      rw [TotalH.naturality (abTensor.flip.map (φ.whiskerLeft u))]
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']
  · intro flat
    simp only [Ext.toTotalH]
    erw [TotalH.map_of, TotalH.map_of]
    apply congrArg (DirectSum.of _ 2)
    repeat erw [Ext.mapExactFunctor_comp]
    repeat erw [Ext.mapExactFunctor_extClass]
    repeat erw [Ext.mapExactFunctor_mk₀]
    rfl
  · intro E _ ψ
    simp only [Ext.toTotalH, TotalH.map_of, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_mk₀]
    rfl

variable {A} {C : _} [Category A] [Category C] {Φ} [@IsExactFunctor A C _ _ Φ] {G S S' n e F} {N :
  _} {M I} {d
  : I → ℕ} (θ : ∀ i, H (Φ G) F (d i)) {X : ShortComplex (AbFunctor A)} (h : X.ShortExact)

attribute [local simp] mapThenComp lof_eq_of comp_of LinearMap.restrict_apply comp_homClass_eq
  funext_iff

/-- For classes θ_i in Ext^{d_i}(ΦG, F), the Leray–Hirsch map w ↦ Σ θ_i∘Φ(w_i) from finitely
supported families in total Ext(S, G) to total Ext(ΦS, F). -/
def lerayHirsch S : (I →₀ TotalH S G) →ₗ[ℤ] TotalH (Φ S) F := lsum ℤ fun i ↦
  (mapThenComp Φ (θ i).toTotalH).toIntLinearMap

/-- The Leray–Hirsch property for S: the map w ↦ Σ θ_i∘Φ(w_i) (`lerayHirsch`) from finitely
supported families in total Ext(S, G) to total Ext(ΦS, F) is bijective. -/
abbrev IsLerayHirschBasis S := Bijective (lerayHirsch θ S)

lemma lerayHirsch_single i x : lerayHirsch θ S (.single i x) =
  .comp (.map Φ x) (θ i).toTotalH := by simp [lerayHirsch]

lemma lerayHirsch_naturality {A' C'} [Category A'] [Category C'] {Φ'} [@IsExactFunctor A' C' _ _ Φ']
  {G' T F' θ'} (r : TotalH S G →+ TotalH T G') {r' : _ →+ TotalH _ F'} (h : ∀ i x,
  mapThenComp Φ' (DirectSum.of _ (d i) (θ' i)) (r x) = r' (mapThenComp Φ (θ i).toTotalH x)) w :
  lerayHirsch θ' T (w.mapRange r r.map_zero) = r' (lerayHirsch θ S w) := by
  simp_all [lerayHirsch, sum_mapRange_index, map_finsuppSum]

lemma lerayHirsch_mapRange_comp {ξ ζ} (k : TotalH.map Φ ξ = ζ) w :
  lerayHirsch θ S' (w.mapRange _ (TotalH.comp ξ).map_zero) =
  .comp ζ (lerayHirsch θ S w) := lerayHirsch_naturality _ _ (by simp [map_comp_assoc, k]) w

/-- The truncation of finitely supported families (w_i) in total Ext(S, G) to total degree below
n: in w_i, keep the components of degree e with e + d_i < n. -/
@[aesop simp] def degreeTrunc (d : I → ℕ) n := (finsuppLequivDFinsupp (M := TotalH S G) ℤ).symm.conj
  (DFinsupp.mapRange.linearMap fun i ↦ lmap (if · + d i < n then .id else 0))

lemma degreeTrunc_comp_precomp (ξ : @H C _ M N e) : have φ := mapRange.linearMap (TotalH.comp (F :=
    F) ξ.toTotalH).toIntLinearMap; φ ∘ₗ degreeTrunc d n =
    degreeTrunc d (n + e) ∘ₗ φ := by aesop (add safe (by omega))

lemma degreeTrunc_comp_lerayHirsch S n : have φ := lsingle () ∘ₗ lerayHirsch θ S; φ ∘ₗ degreeTrunc d
    n = degreeTrunc 0 n ∘ₗ φ := by aesop (add simp lerayHirsch)

/-- For a linear map φ of families commuting with the truncations `degreeTrunc`, its
restriction from families of total degree below n to families of total degree below m. -/
def truncMap {J b m φ} (h : φ ∘ₗ @degreeTrunc A _ G S I d n = @degreeTrunc C _ F N J b m ∘ₗ φ) :=
  show (.of (degreeTrunc d n).range : Ab) →+ (.of (degreeTrunc b m).range : Ab) from
  (φ.restrict (by simp_all [LinearMap.ext_iff])).toAddMonoidHom

variable {θ}

lemma bijective_lerayHirsch_iff : IsLerayHirschBasis θ S ↔ AllBijective (truncMap <|
  degreeTrunc_comp_lerayHirsch θ S ·) := by simpa [AllBijective, Bijective, truncMap,
  injective_iff_map_eq_zero, Surjective] using ⟨fun h n ↦ ⟨by tauto, fun z ↦ (h.2 (z ⟨⟩)).imp
  fun _ _ ↦ congr($(degreeTrunc_comp_lerayHirsch ..) _).trans (by aesop)⟩, fun h ↦ ⟨fun a e ↦
  by ext i m; simpa [degreeTrunc] using congr($((h (m + d i).succ).1 a (by
  simpa [e] using congr($(degreeTrunc_comp_lerayHirsch θ ..) a))) i m),
  (·.induction_on ⟨0, by simp⟩ (fun n z ↦ ((h n.succ).2 (single ⟨⟩ z.toTotalH)).imp' _ fun _
  e ↦ by simpa [degreeTrunc] using congr($e ⟨⟩)) @(LinearMap.range _).add_mem)⟩⟩

lemma truncMap.exact_of_exact {ξ ζ} (h : Exact (TotalH.comp (DirectSum.of _ _ ξ)) (@TotalH.comp C _
  S M F (DirectSum.of _ n ζ))) m : Exact (truncMap (@degreeTrunc_comp_precomp C _ m e F N M I d ξ))
  (truncMap (degreeTrunc_comp_precomp ζ)) := by simpa [Exact, truncMap] using fun a ↦ ⟨fun k ↦
  ((range_mapRange ..).ge ((h _).1 congr($k ·))).imp fun _ _ ↦ congr($(degreeTrunc_comp_precomp ..)
  _).trans (by aesop), fun ⟨_, k⟩ ↦ k ▸ Finsupp.ext (by simp [h _])⟩

/-- For a short exact sequence X, the long exact sequence whose n-th terms are the finitely
supported families in total Ext(X₃, G), Ext(X₂, G), Ext(X₁, G) of total degree below n. -/
def truncMap.longExact := LongExactSeq.mk _ _ _ (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ _; ext; aesop)
  (exact_of_exact (d := d) (exact_triangle h G).1) (exact_of_exact (exact_triangle h _).2.1)
  (exact_of_exact (exact_triangle ..).2.2)

/-- For a short exact sequence X, the Leray–Hirsch maps of θ, truncated to total degree below n,
form a morphism from the long exact sequence `truncMap.longExact` of families in Ext(X, G) to
that of total Ext(ΦX, F), truncated likewise. -/
lemma lerayHirsch.longExact_hom : have t {S} n := truncMap (degreeTrunc_comp_lerayHirsch θ S
    n); (truncMap.longExact h).Hom (truncMap.longExact (h.map_of_exact Φ)) t t t :=
  by constructor <;> intros <;> apply_rules [Subtype.ext, Eq.trans _ mapRange_single.symm,
  congrArg (single _), lerayHirsch_mapRange_comp] <;> aesop

/-- The Leray–Hirsch maps of θ, truncated to total degree below n, satisfy `Devissage`: the
five lemma and the four lemmas hold for them along short exact sequences of functors S. -/
lemma lerayHirsch.devissage : Devissage (truncMap <| degreeTrunc_comp_lerayHirsch θ · ·) :=
  ⟨⟨(longExact_hom · |>.four_lemma)⟩, fun _ h ↦ bijective_lerayHirsch_iff.1 (by
  obtain _ := subsingleton_of_id_eq_zero h, subsingleton_of_id_eq_zero
    (by simpa using Φ.congr_map h); aesop), fun _ e ↦ (longExact_hom e).five_lemma⟩

lemma isClosedClass_lerayHirsch : IsClosedClass (IsLerayHirschBasis
  θ ·) := by simp [bijective_lerayHirsch_iff, lerayHirsch.devissage.isClosedClass]

/-- Dévissage: if maps f(S, n) satisfy `Devissage` and are bijective in all degrees for S =
ℤ[Y], Y any disjoint union of representable functors, then they are bijective in all degrees
for every S. -/
lemma Devissage.bijective_of_sigma_repr {A B f} (h : @Devissage C _ A B f) (k : ∀ ι (c : ι → C),
  AllBijective (f (freeAb.obj (sigma (reprBy <| c ·))))) S : AllBijective (f S) :=
  forall_bijective_iff_bijectiveUpTo.2 (·.rec (by tauto) (fun _ _ S ↦
  by choose _ _ _ e _ using
  exists_acyclic_cover S; apply_rules [h.step e, forall_bijective_iff_bijectiveUpTo.1]) S)

/-- Let θ be a finite family of classes in Ext(G∘φ, F), for a functor φ. If the Leray–Hirsch map
`lerayHirsch` is bijective at ℤ[h_c] for every object c of the target of φ, it is
bijective at every S.

Known result: Leray–Hirsch theorem: a local basis of cohomology classes is a global basis (Ext
form). -/
lemma lerayHirsch_bijective_of_repr [Finite I] {φ} {θ : ∀ i, H (restrictAlong φ G) F (d i)} (h :
  ∀ c, IsLerayHirschBasis θ (freeAb
  (reprBy c))) S : IsLerayHirschBasis θ S := bijective_lerayHirsch_iff.2
  (lerayHirsch.devissage.bijective_of_sigma_repr (fun _ X ↦ bijective_lerayHirsch_iff.1
  (have j {D} [Category D] N {F} : Injective fun x c ↦
    pullbackAlong (G := F) (freeAb.map (@sigma.ι D _ _ N c)) x :=
    fun _ _ e ↦ DirectSum.ext fun m ↦ (sigma_bijective ..).1 (by simpa using congr(($e · m)))
  .of_comp_left (by exact (funext₂ fun x c ↦
    lerayHirsch_mapRange_comp θ map_homClass x).subst ((Bijective.piMap (h ∘'
    X)).comp ⟨fun x y e ↦ Finsupp.ext fun i ↦ j _ congr(($e · i)), fun w ↦ by
    choose y _ using fun i ↦ (sigma_bijective ..).2 (w · i 0)
    use equivFunOnFinite.symm (y · |>.toTotalH)
    ext _ _ ⟨⟩ <;> aesop_cat⟩)) (j (φ.comp ∘ reprBy ∘ X)))) S)

end

open CategoryTheory Function QuotientAddGroup AddCommGrpCat ObjectProperty Abelian.Ext
  CategoryOfElements Ideal CommAlgCat CartesianMonoidalCategory TotalH Comparison H Subtype

export CartesianMonoidalCategory (toUnit)


variable {C C'} [Category C] [Category C'] {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1}
  (φ : C' ⥤ C) {F' N' : AbFunctor C'} {c : Comparison F F'}

/-- Let φ be fully faithful, R the sieve of f on A with φf factoring through q: φA → b, uniquely,
and H(h_b, F) → H(h_b∘φ, F∘φ) bijective. If F(q) is onto, H^n(h_A, F∘φ) surjects onto H^n(R, F∘φ);
sections killed by R are killed by q. -/
lemma surjective_and_dies_of_quotient_sieve {A} {R :
  Subfunctor (reprBy A)} [φ.Full] [φ.Faithful] {b} (q : φ A ⟶ b) (r : ∀ {d} f,
  ⟨f⟩ ∈ R d → ∃! g, q ≫ g = φ.map f) (z : ∀ {d} f g, q ≫ g = φ.map f → ⟨f⟩ ∈ R d) (h : IsAcyclicAt φ
  F b) : (Surjective (F.map q) → ∀ n, Surjective (H.map (φ ⋙ F) (freeAb.map R.ι) n)) ∧ ∀ x, (∀ d f,
    ⟨f⟩ ∈ R d → (φ ⋙ F).map f x = 0) → F.map q x = 0 := by
  obtain ⟨B, vanish⟩ := isBijective_reprBy_iff.1 h
  let v : φ ⋙ reprBy b ⟶ R.toFunctor :=
    ⟨fun _ ↦ ↾(⟨_, z _ ·.down (φ.map_preimage _).symm⟩), by
      intros
      ext
      simp [reprBy, reprFunctor, ← Category.assoc]⟩
  constructor
  · intro onto n
    have equivalence : IsCohomEquiv (φ ⋙ F) (freeAb.map v) :=
      .of_bijective fun _ ↦
        .of_existsUnique _ ((Equiv.ulift.existsUnique_congr (by aesop)).2 <| r _ ·.property)
    refine Surjective.of_comp_left ?_ (equivalence n).injective
    cases n with
    | zero =>
      intro y
      obtain ⟨x, rfl⟩ := (mk₀_bijective _ _).surjective.comp (B.surjective.comp onto) y
      refine ⟨.mk₀ ((homReprEquiv A (φ ⋙ F)).symm x), ?_⟩
      have generators (d : C') (g : (φ ⋙ reprBy b).obj d) :
          F.map (φ.map (φ.preimage (q ≫ g.down))) x = F.map g.down (F.map q x) := by simp
      have maps :
          freeAb.map v ≫ freeAb.map R.ι ≫ (homReprEquiv A (φ ⋙ F)).symm x =
            (Comparison.restrict φ F).homOfValue (𝟙 (φ ⋙ reprBy b)) (F.map q x) :=
        freeAb.hom_ext fun d g ↦ (add_left_inj 0).2 (generators d g)
      simpa [H.map] using congrArg mk₀ maps
    | succ n =>
      have := vanish n
      exact surjective_to_subsingleton _
  · intro value killed
    apply B.1
    apply freeAb.hom_ext
    intro a generator
    simp only [homOfValue_app, NatTrans.app_zero, map_zero]
    change _ = (0 : (F.obj (φ.obj a)))
    simpa using congrArg ((Comparison.restrict φ F).coeffHom.app a)
      (killed a _ (v.app a generator).property)

/-- For φ: C' → C and a section q of X∘φ, the functor a ↦ (φ(a), q(a)) from C' to the category
of elements of X. -/
def sectionLift (q : (φ ⋙ X).sections) : C' ⥤ X.Elements :=
  .mk (X.elementsMk _ <| q.val ·) (⟨_, q.property ·⟩)

/-- For a section q of a set-valued functor X, the morphism from the constant one-point functor
to X sending the point at c to q(c). -/
def sectionMap (q : X.sections) : pointFunctor C ⟶ X := X.sectionsEquivHom _ q

/-- For a set-valued functor X on C, the projection (c, x) ↦ c from the category of elements of
X, pairs with x ∈ X(c), to C. -/
abbrev elementsProj (X : C ⥤ Type 1) := Functor.Elements.π X

lemma Comparison.HasUnivPoints.on_elements {E'} {u : E' ⟶ _} (h : c.HasUnivPoints u) :
  HasUnivPoints (F := _root_.GRH.elementsProj X ⋙ F)
    ⟨Functor.Elements.precomp _ X, (_root_.GRH.elementsProj _).whiskerLeft c.coeffHom⟩
    (Y := _root_.GRH.elementsProj X ⋙ E) ((_root_.GRH.elementsProj _).whiskerLeft u) :=
  (h ·.obj · |>.elim fun b ⟨x, s, e, k, B⟩ ↦ ⟨(c.φ ⋙ X).elementsMk b _, x, ⟨s, rfl⟩, e,
  fun _ w f l ↦
  (k _ w f.hom l).elim fun g m _ ↦ ⟨⟨g, X.map_comp_apply .. ▸ m.2 ▸ f.map_val⟩, by bound⟩, B⟩)

/-- For an element a = (c, x) of E, the forgetful map from morphisms out of a to morphisms out
of c has universal points (`Comparison.HasUnivPoints`) for the restriction of G to the category of
elements of E. -/
lemma hasUnivPoints_reprBy_elements (a : E.Elements) :
  HasUnivPoints (.restrict (elementsProj E) G) (Y := reprBy a.obj) (Y' := reprBy a) {app _
  := ↾(⟨·.down.hom⟩)} := (⟨E.elementsMk · _, ⟨⟨·.down, rfl⟩⟩, 𝟙 _, by aesop, by
  rintro _ ⟨_, e⟩ f ⟨⟩; use ⟨f, E.map_comp_apply .. ▸ e⟩; aesop, by simpa using! bijective_id⟩)

/-- The tautological section (c, x) ↦ x of the pull-back of X to its own category of elements. -/
def tautSection : pointFunctor _ ⟶ elementsProj X ⋙ X := sectionMap ⟨_, (·.map_val)⟩

/-- For the restriction of a coefficient G to the category of elements (c, x) of X, the map from
the one-point functor to the pull-back of X given by the tautological section (c, x) ↦ x has
universal points (`Comparison.HasUnivPoints`). -/
lemma hasUnivPoints_elements : HasUnivPoints (.restrict (elementsProj X) G) tautSection :=
  (⟨X.elementsMk · ·, ⟨⟩, 𝟙 _, by aesop, fun _ _ ↦ (⟨⟨·, ·.symm⟩, by aesop⟩),
    by simpa using! bijective_id⟩)

lemma isBijective_relFreeAb_taut U : IsBijective (.restrict (elementsProj X) G) (N :=
  _root_.GRH.relFreeAb U) (relFreeAb.map (U := U.whisker _) tautSection le_rfl) :=
  ((pull_hom_contravariant (relFreeAb.shortExact U).2 (relFreeAb.shortExact _).2 _ ⟨_, _, _,
  freeAb.hom_ext, rfl⟩).five_lemma (hasUnivPoints_elements.isBijective_subfunctor _)).1
  hasUnivPoints_elements.isBijective

lemma bijective_total_iff_isBijective {α : N' ⟶ c.φ ⋙ N} :
  (Bijective fun x ↦ pullbackAlong α (.mapThenComp (restrictAlong _) (.homClass c.coeffHom) x)) ↔
  c.IsBijective α := by
  have total_eq_sum :
      (TotalH.comp (.homClass α)).comp
          (TotalH.mapThenComp (N := N) (restrictAlong c.φ) (.homClass c.coeffHom)) =
        DirectSum.map (c.pull α) := by
    ext n x : 2
    calc
      TotalH.comp (.homClass α)
          (TotalH.comp (TotalH.map (restrictAlong c.φ) (.of _ n x)) (.homClass c.coeffHom))
        = TotalH.comp (.homClass α)
          (.of _ n (H.push _ c.coeffHom n (x.mapExactFunctor (restrictAlong c.φ)))) := by
            rw [TotalH.map_of, of_comp_homClass]
            rfl
      _ = .of _ n (c.pull α n x) := homClass_comp_of ..
      _ = DirectSum.map (c.pull α) (.of _ n x) := by rw [DirectSum.map_of]
  change Bijective ((TotalH.comp (.homClass α)).comp
    (TotalH.mapThenComp (N := N) (restrictAlong c.φ) (.homClass c.coeffHom))) ↔ _
  rw [total_eq_sum]
  exact .trans (.and (DirectSum.map_injective _) (DirectSum.map_surjective _)) forall_and.symm

alias ⟨_, Comparison.IsBijective.bijective_totalH⟩ := bijective_total_iff_isBijective

/-- The additive isomorphism from total Ext(N ⊗ ℤ[X], F) to total Ext(N, F) on the category of
elements of X: restrict, then precompose with n ↦ n ⊗ [tautological point]. -/
def sliceEquiv : TotalH (abTensor N (freeAb X)) F ≃+ TotalH (elementsProj X ⋙ N)
  (elementsProj X ⋙ F) := .ofBijective
  ((pullbackAlong ((tensorPoint (freeAbMap (tautSection (X := X)))).app
      (elementsProj X ⋙ N))).comp (map (restrictAlong (elementsProj X))))
  (by simpa [mapThenComp] using! IsBijective.bijective_totalH ((devissage (.restrict ..)
  (abTensor.flip (freeAb X)) ((restrictAlong _).whiskerLeft
  (tensorPoint (freeAbMap tautSection)))).bijective_of_sigma_repr (fun _ _ ↦ (IsCohomEquiv.of_isIso
  (freeAb.prod ..)).bij.trans (hasUnivPoints_elements.isBijective_of_isPullback (v :=
  lift (𝟙 _) (toUnit _ ≫ tautSection)) (toUnit (_ ⋙ sigma _)) (snd ..) (isPullback_iff.2
  ⟨by tauto, fun _ _ _ ↦ (⟨_, ⟨rfl, Prod.ext rfl ·.symm⟩, by bound⟩)⟩))) N))

variable (A : Type) [CommRing A]

/-- A is an absolutely integrally closed local domain (`IsAICLocal`) in which the prime
number ℓ is invertible; a class that determines ℓ from A. -/
class InvertsPrime (ℓ : outParam ℕ) extends ThePrime ℓ,
  IsAICLocal A where isUnit_prime : IsUnit (ℓ : A)

/-- The category of tests over A: the full subcategory of commutative A-algebras whose
underlying rings are test rings. -/
abbrev TestOver := @FullSubcategory (CommAlg A) _ (IsTest ·)

/-- The functor from tests over A to test rings that forgets the A-algebra structure. -/
def TestOver.toTest : TestOver A ⥤ TestRing := lift _ (ι _ ⋙ forget₂ ..) (·.property)

variable {A}

/-- For g from C to tests over A, the functor sending c to the abelian group of locally constant
functions Spec g(c) → ℤ/ℓ. -/
abbrev locConstAlong {ℓ} (g : C ⥤ TestOver A) [InvertsPrime A ℓ] :=
  g ⋙ TestOver.toTest A ⋙ locConstCoeff ⟨ZMod ℓ⟩

variable {ℓ} [InvertsPrime A ℓ] (g : C ⥤ TestOver A) (ι : C ⥤ CommRingCat.{0})

/-- For a functor g from C to tests over A, the functor sending c to the commutative ring
underlying g(c). -/
abbrev ringOf := g ⋙ TestOver.toTest A ⋙ testIncl

/-- A coefficient along g: a functor F to abelian groups, killed by ℓ, that satisfies Zariski
descent (`HasZariskiDescent`) for the rings g(c). -/
structure TorsionCoeff [InvertsPrime A ℓ] where
  /-- The underlying abelian-group-valued functor. -/
  F : AbFunctor C
  killed c (x : F c) : ℓ • x = 0
  zariski_descent : HasZariskiDescent (ringOf g) F

/-- For a functor ι from C to commutative rings, ideals I_c of ι(c) such that I_b is generated
by the image of I_a for every morphism a → b. -/
structure IdealFamily where
  /-- The ideal in the ring assigned to the object `c`. -/
  I c : Ideal (ι c)
  map_eq {a b} f : (I a).map (ι.map f).hom = I b

/-- For an ideal I of ι(c), the subfunctor of Hom(c, −) of the morphisms f: c → d such that ι(f)
sends I to zero. -/
def killingMaps {c} (I : Ideal (ι c)) : Subfunctor (reprFunctor ⟨c⟩) :=
  ⟨fun _ ↦ {f | I.map (ι.map f.down).hom = ⊥}, by simp_all [reprFunctor, ← I.map_map]⟩

/-- A coefficient F such that H^n(Hom(c, −), F) surjects onto the cohomology of the maps killing
an ideal I, and sections dying on those maps vanish near maximal ideals containing I. -/
structure Theory extends TorsionCoeff g where
  restrict_surjective c I n :
    Surjective (H.map F (freeAb.map (@killingMaps _ _ (ringOf g) c I).ι) n)
  dies_near c I x : (∀ d f, ⟨f⟩ ∈ killingMaps _ I d → F.map f x = 0) → ∀ m, m.IsMaximal → I ≤ m →
    ∃ a ∉ m, ∀ d f, IsUnit ((ringOf g).map f a) → @F.map c d f x = 0

variable {g ι} (I : IdealFamily ι) (G)

/-- The pull-back of a compatible family of ideals I along a functor φ: C' → C, with ideal
I_{φ(c')} at the object c'. -/
def IdealFamily.whisker φ : @IdealFamily C' _ (φ ⋙ ι) := ⟨_, fun _ ↦ I.map_eq _⟩

/-- For a compatible family of ideals I, the subfunctor of the one-point functor that is
non-empty exactly at the objects c with I_c = 0. -/
def IdealFamily.botLocus : Subfunctor (pointFunctor C) :=
  ⟨({_x | I.I · = ⊥}), (by simp_all [← I.map_eq ·])⟩

/-- For a compatible family of ideals I, the subfunctor of the one-point functor that is
non-empty exactly at the objects c where I_c is the unit ideal. -/
def IdealFamily.topLocus : Subfunctor (pointFunctor C) :=
  ⟨({_x | I.I · = ⊤}), (by grind [I.map_eq ·, Ideal.map_top])⟩

lemma IdealFamily.exists_notMem_eq_top {c m} (h : ¬I.I c ≤ m) : ∃ a ∉ m, ∀ d f,
  IsUnit (@ι.map c d f a) → I.I d = ⊤ := (Set.not_subset.1 h).imp fun _ ⟨a, b⟩ ↦
  ⟨b, (eq_top_of_isUnit_mem _ <| @I.map_eq c · · ▸ mem_map_of_mem _ a)⟩

/-- The quotient of G whose value at c is G(c) modulo the sections killed by every map c → d with
I_d = 0. -/
def IdealFamily.zerosCoeff : AbFunctor C := .mk (fun c ↦ .of (_ ⧸ AddSubgroup.ofSub {x | ∀ d f,
  I.I d = ⊥ → @G.map c d f x = 0} ⟨0, by simp⟩ (by simp_all))) fun f ↦
  ofHom (QuotientAddGroup.map _ _ (G.map f).hom fun _ ↦ (by simpa using · · <| f ≫ ·))

/-- The quotient morphism from G to `IdealFamily.zerosCoeff`, sending each section to its class. -/
def IdealFamily.toZerosCoeff : G ⟶ I.zerosCoeff G where app _ := ofHom (mk' _)

lemma IdealFamily.bijective_toZerosCoeff d (h : I.I d = ⊥) : Bijective (I.toZerosCoeff G d) :=
  ⟨fun _ _ ↦ (by simpa using eq_iff_sub_mem.1 · d (𝟙 _) h), mk_surjective⟩

lemma IsCohomDense.isCohomEquiv_of_bijective_on {V} (h : @IsCohomDense C _ (pointFunctor C) F V)
  (k : ∀ c, ⟨⟩ ∈ V c → Bijective (α c)) : IsCohomEquiv F α := by
  apply LocalIso.isCohomEquiv
  constructor
  · intro c s hs
    refine h.of_preimage_le (toUnit _) fun b f hb ↦ ?_
    refine (k b hb).injective (?_ : α b (M.map f.down s) = α b 0)
    exact (α.naturality_apply f.down s).trans
      ((congrArg (N.map f.down) hs).trans ((map_zero _).trans (map_zero _).symm))
  · intro c s
    exact h.of_preimage_le (toUnit _) fun b _ hb ↦ (eq_zero_iff _).2 ((k b hb).surjective _)

lemma TestOver.exists_quotient (B : TestOver A)
    (I : Ideal ((ringOf (𝟭 (TestOver A))).obj B)) :
    ∃ (D : TestOver A) (π : B ⟶ D),
      RingHom.ker ((ringOf (𝟭 (TestOver A))).map π).hom = radical I ∧ Surjective π.hom.hom' ∧
        (∀ (E : TestOver A) (f : B ⟶ E), ⟨f⟩ ∈ killingMaps _ I E → ∃! k : D ⟶ E, π ≫ k = f) ∧
        I.map π.hom.hom'.toRingHom = ⊥ := by
  change Ideal B.obj at I
  let quotientIdeal : Ideal B.obj := radical I
  let : quotientIdeal.IsTwoSided := ⟨fun b hx ↦ mul_comm b _ ▸ quotientIdeal.smul_mem b hx⟩
  let D : TestOver A := ⟨.of A (B.obj ⧸ quotientIdeal), B.property.quotient I.radical_isRadical⟩
  let projection : B.obj →ₐ[A] D.obj := Quotient.mkₐ A quotientIdeal
  let π : B ⟶ D := ⟨CommAlgCat.ofHom projection⟩
  have kernel : RingHom.ker ((ringOf (𝟭 (TestOver A))).map π).hom = radical I := by
    change RingHom.ker (Ideal.Quotient.mk quotientIdeal) = quotientIdeal
    exact Ideal.mk_ker
  have kills : I.map π.hom.hom'.toRingHom = ⊥ := by
    change I.map (Ideal.Quotient.mk quotientIdeal) = ⊥
    exact map_mk_eq_bot_of_le le_radical
  refine ⟨D, π, kernel, mk_surjective, fun E f hf ↦ ?_, kills⟩
  have killed : I.map ((ringOf (𝟭 (TestOver A))).map f).hom = ⊥ := hf
  have reduced : (⊥ : Ideal ((ringOf (𝟭 (TestOver A))).obj E)).IsRadical :=
    Ideal.isRadical_bot_iff.2 E.property.isReduced
  have radicalKilled : radical I ≤ comap ((ringOf (𝟭 (TestOver A))).map f).hom ⊥ :=
    (radical_mono (le_comap_of_map_le killed.le)).trans (reduced.comap _)
  let factor : D ⟶ E := ⟨ofHom (Quotient.liftₐ _ f.hom.hom' radicalKilled)⟩
  refine ⟨factor, rfl, fun k hk ↦ ?_⟩
  have equality : π ≫ k = π ≫ factor := hk
  exact hom_ext _ (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _
    (congrArg (fun u : B ⟶ E ↦ u.hom.hom') equality)))

/-- For a locally constant s: Spec g(c) → ℤ/ℓ and a prime P there is a ∉ P such that s becomes
the constant s(P) along every map c → d making a invertible. -/
lemma exists_locConst_eq_const {c} (s : locConstAlong g c) P : ∃ a ∉ P.asIdeal, ∀ d f,
  IsUnit ((ringOf g).map (Y := d) f a) →
  (locConstAlong g).map f s = ⟨.const _ (s.down.toFun P)⟩ :=
    have ⟨_, e⟩ :=
      s.down.isLocallyConstant {_}
  (Set.not_subset.1 (e.le · rfl)).imp fun _ h ↦ ⟨h.2, fun _ _ u ↦
               congr(⟨⟨$(funext (of_not_not <| mt (e.ge · h.1) <| ·.asIdeal.notMem_of_isUnit u)),
                   _⟩⟩)⟩

/-- The theory (`Theory`) on the category of tests over A whose coefficient sends B to
the locally constant functions Spec B → ℤ/ℓ. -/
def Theory.locallyConstant : Theory (𝟭 (TestOver A)) where
  F := locConstAlong (𝟭 (TestOver A))
  killed _ _ := congr(⟨⟨$(by aesop), _⟩⟩)
  zariski_descent := by
    refine HasPartitions.hasZariskiDescent ⟨fun B e he _ ↦ ?_, fun _ _ ↦ by
      apply hasPartitions_locConstCoeff.bijective_prod⟩ (𝟙 _) (by simp)
          (·.property.isComparableRing)
    obtain ⟨D, π, kernel, surjective, universal, killed⟩ := B.exists_quotient (span {e})
    refine ⟨D, π, ?_, ?_, surjective, kernel.le.trans (B.property.isRadical_span_idempotent he)⟩
    · exact RingHom.mem_ker.1
        (kernel.ge (le_radical (Ideal.subset_span (Set.mem_singleton e))))
    · simpa [killingMaps, map_span] using universal
  restrict_surjective B I := by
    obtain ⟨D, π, _, surjective, universal, killed⟩ := B.exists_quotient I
    refine (surjective_and_dies_of_quotient_sieve (𝟭 _) π @universal ?_
      (IsCohomEquiv.of_isIso _).bij).1 ?_
    · rintro E _ f rfl
      exact (killingMaps ..).map f killed
    · exact ULift.map_surjective.2 (locConst_comap_surjective _
        (B.property.isComparableRing_of_associated (surjective.forall.2 fun x ↦
        ⟨x, Associated.refl _⟩)))
  dies_near B I s hs m hm hIm := by
    change Ideal B.obj at I m
    let : m.IsMaximal := hm
    let : m.IsTwoSided := ⟨fun b hx ↦ mul_comm b _ ▸ m.smul_mem b hx⟩
    let D : TestOver A := ⟨CommAlgCat.of A (B.obj ⧸ m), B.property.quotient hm.isPrime.isRadical⟩
    let projection : B.obj →ₐ[A] D.obj := Quotient.mkₐ A m
    let π : B ⟶ D := ⟨CommAlgCat.ofHom projection⟩
    have kills : ⟨π⟩ ∈ killingMaps (ringOf (𝟭 (TestOver A))) I D := by
      change I.map (Ideal.Quotient.mk m) = ⊥
      exact map_mk_eq_bot_of_le hIm
    have vanishes : (locConstAlong (𝟭 (TestOver A))).map π s = 0 := hs D π kills
    have residuePrime : (⊥ : Ideal (B.obj ⧸ m)).IsPrime := Ideal.isPrime_bot
    let basePrime := PrimeSpectrum.comap (Ideal.Quotient.mk m) ⟨⊥, residuePrime⟩
    obtain ⟨a, ha, localValue⟩ := exists_locConst_eq_const (g := 𝟭 (TestOver A)) s basePrime
    have kernel : RingHom.ker (Ideal.Quotient.mk m) = m := Ideal.mk_ker
    refine ⟨a, fun h ↦ ha (kernel.ge h), fun d f hf ↦ (localValue d f hf).trans ?_⟩
    exact congr(⟨.const _ (($vanishes).down.toFun _)⟩)

variable (Θ : Theory g) (I : IdealFamily (ringOf g)) (M : TorsionCoeff g)

/-- The morphism from ℤ[pt], the constant functor ℤ, to the locally constant ℤ/ℓ-valued
functions on Spec g(c), sending the generator to the constant function 1. -/
def oneLocConst : freeAb (pointFunctor C) ⟶ locConstAlong g :=
  freeAb.desc (fun _ _ ↦ ⟨.const _ 1⟩) (by tauto)

/-- For a coefficient M along g and a set-valued functor X on C, the restriction of M to the
category of elements of X along the projection (c, x) ↦ c. -/
protected def TorsionCoeff.onElements : TorsionCoeff (elementsProj X ⋙ g) := ⟨_, (M.killed ·.obj),
  fun Y U k a y ↦ ((hasUnivPoints_reprBy_elements a).isCohomEquiv_incl_iff ⟨fun b ↦ {f |
  ⟨⟨_, rfl⟩⟩ ∈ U.preimage (pointMap y) (X.elementsMk b (X.map f.down a.val))}, fun g _ ↦
  ((U.preimage _).map
  (Functor.Elements.homMk (y := X.elementsMk _ _) g (by simp [reprBy, reprFunctor])) ·)⟩
  (by ext @⟨d, x⟩ ⟨_ : _ ⟶ d, rfl : X.map _ _ = x⟩; rfl)).1
  (IsCohomDense.isCohomEquiv (M.zariski_descent fun b f ↦ (k (X.elementsMk b (X.map f.down a.val))
  (Y.map ⟨_, rfl⟩ y) · · |>.imp fun _ ↦ .imp_right fun h b f ↦ congr($(Y.map_comp ..) _ ∈ _).ge ∘
  h (X.elementsMk b _) ⟨f, by simp [reprBy, reprFunctor]⟩)))⟩

/-- The restriction of a theory Θ on C to the category of elements of a set-valued functor X on
C, along the projection to C. -/
def Theory.onElements : Theory (_root_.GRH.elementsProj X ⋙ g) := ⟨.onElements _, fun a I n ↦
  (((hasUnivPoints_reprBy_elements a).isBijective_subfunctor ..).2.comp (Θ.restrict_surjective _
  I n)).forall.2 (⟨Equiv.ofBijective _ ((hasUnivPoints_reprBy_elements a).isBijective n) ·,
  map_pull_eq_pull_map ..⟩), fun a I x h m hm hI ↦ by
    obtain ⟨b, hb, vanishes⟩ := Θ.dies_near _ I x
      (fun d f ↦ h (X.elementsMk d (X.map f a.val)) ⟨f, rfl⟩) m hm hI
    exact ⟨b, hb, fun d f ↦ vanishes d.obj f.hom⟩⟩

/-- Let x in F(c), F the coefficient of Θ, be killed by every c → d with I_d = 0. Each maximal
ideal of g(c) misses some a such that every c → d making a invertible kills x or has I_d the
unit ideal. -/
lemma Theory.isLocallyEverything_ker_toZerosCoeff : IsLocallyEverything (ringOf g) (zeroSection
  (kerComplex (I.toZerosCoeff Θ.F)).X₁ ⊔ I.topLocus.preimage (toUnit _)) := by
  rintro c ⟨s, hs⟩ m hm
  have vanishes : ∀ (d : C) (f : c ⟶ d), I.I d = ⊥ → Θ.F.map f s = 0 := (eq_zero_iff s).1 hs
  by_cases hI : I.I c ≤ m
  · obtain ⟨a, ha, near⟩ := Θ.dies_near c (I.I c) s
      (fun d f hf ↦ vanishes d f ((I.map_eq f).symm.trans hf)) m hm hI
    exact ⟨a, ha, fun d f hf ↦ .inl (Subtype.ext (near d f hf))⟩
  · obtain ⟨a, ha, top⟩ := I.exists_notMem_eq_top hI
    exact ⟨a, ha, fun d f hf ↦ .inr (top d f hf)⟩

/-- Let I.zerosCoeff Θ.F be the coefficient F of Θ modulo the sections at c killed by every map
c → d with I_d = 0. For it, the locus where I_c = 0 (`IdealFamily.botLocus`) is cohomologically
dense. -/
lemma Theory.isCohomDense_botLocus : IsCohomDense (I.zerosCoeff Θ.F) I.botLocus := by
  intro c y n
  constructor
  · cases n with
    | zero =>
      refine (injective_iff_map_eq_zero _).2 fun a hx ↦ ?_
      obtain ⟨u, rfl⟩ : ∃ u : freeAb (reprBy c) ⟶ I.zerosCoeff Θ.F, Abelian.Ext.mk₀ u = a :=
        (Abelian.Ext.mk₀_bijective _ _).surjective a
      obtain ⟨z, rfl⟩ : ∃ z : (I.zerosCoeff Θ.F).obj c,
          (homReprEquiv c (I.zerosCoeff Θ.F)).symm z = u :=
        (homReprEquiv c (I.zerosCoeff Θ.F)).symm.surjective u
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      simp only [H.map, Abelian.Ext.bilinearComp_apply_apply, Abelian.Ext.mk₀_comp_mk₀,
        Abelian.Ext.mk₀_eq_zero_iff] at hx ⊢
      have dies : ∀ (d : C) (f : c ⟶ d), I.I d = ⊥ → Θ.F.map f x = 0 := by
        intro d f hd
        apply (I.bijective_toZerosCoeff Θ.F d hd).injective
        exact (add_zero _).symm.trans (congrArg (fun w ↦ w.app d (.of ⟨⟨f⟩, hd⟩)) hx)
      have quotientZero : I.toZerosCoeff Θ.F c x = 0 := (eq_zero_iff x).2 dies
      change (homReprEquiv c (I.zerosCoeff Θ.F)).symm (I.toZerosCoeff Θ.F c x) = 0
      rw [quotientZero]
      exact map_zero _
    | succ n => exact injective_of_subsingleton _
  · let R : Subfunctor (reprBy c) := I.botLocus.preimage (pointMap y)
    have sieve : killingMaps (ringOf g) (I.I c) = R :=
      Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ (I.map_eq _).congr_left)
    have onto : Surjective (H.map Θ.F (freeAb.map R.ι) n) := by
      rw [← sieve]
      exact Θ.restrict_surjective c (I.I c) n
    have bij : Bijective (H.push (freeAb R.toFunctor) (I.toZerosCoeff Θ.F) n) :=
      push_bijective_of_points _ (fun d f ↦ I.bijective_toZerosCoeff _ d (Subtype.prop f)) n
    exact (bij.surjective.comp onto).forall.2 fun x ↦ ⟨_, map_push _ _ x⟩

/-- The coefficient obtained from the theory Θ by dividing by the sections at c that are killed by
every map c → d with I_d = 0 (`IdealFamily.zerosCoeff`). -/
def Theory.onZeros : TorsionCoeff g :=
  ⟨_, (Quot.ind <| congrArg _ ∘' Θ.killed ·), fun _ _ hU ↦ ((Θ.isCohomDense_botLocus I).preimage
  (toUnit _)).trans fun _ z n ↦ (fun b ↦ (bijective_iff_of_comm_sq (map_push _ _)
  (push_bijective_of_points _ b n) (push_bijective_of_points _ (b ·
  ∘ val) n)).1 (Θ.zariski_descent hU ..)) (I.bijective_toZerosCoeff _ _ <| pointMap z · ·
      |>.property)⟩

lemma TorsionCoeff.nsmul_totalH_eq_zero (y : TotalH N M.F) :
  ℓ • y = 0 := let := CoeffAction.mk (.id (End M.F))
  smul_one_smul (End M.F) ℓ y ▸ smul_eq_zero_of_left (End.ext (by bound [M.killed])) y

variable [NeZero ℓ] [HasFlatValues N]

lemma shortExact_nsmul_abCoker : ∃ w,
  ShortComplex.ShortExact ⟨ℓ • 𝟙 N, abCoker.π (ℓ • 𝟙 N), w⟩ := have := @HasFlatValues.flat
  shortExact_of_app (fun _ ↦ (HasUniqueDiv.of_isTorsionFree ℤ _).nsmul_right_injective NeZero.out)
                         (fun _ ↦ eq_zero_iff) fun _ ↦ mk_surjective

lemma TorsionCoeff.comp_abCoker_surjective : Surjective (pullbackAlong (G :=
  M.F) (abCoker.π (ℓ • 𝟙 N))) := ((exact_triangle shortExact_nsmul_abCoker.2 _).1 · |>.1 (by
  simp_rw [pullbackAlong, TotalH.homClass, ← addEquiv₀_symm_apply,
    map_nsmul]; apply M.nsmul_totalH_eq_zero))

/-- The map from (ℤ[pt]/ℤ[O])/ℓ, O the locus where I is the unit ideal, to locally constant
ℤ/ℓ-valued functions modulo those dying where I = 0, sending the point to 1. -/
def IdealFamily.constToZeros : abCoker (ℓ • 𝟙 (_root_.GRH.relFreeAb I.topLocus)) ⟶ zerosCoeff
  (locConstAlong g) I := abCoker.desc (abCoker.desc (oneLocConst ≫ I.toZerosCoeff _) (freeAb.hom_ext
  fun _ u ↦ (eq_zero_iff _).2 fun _ f e ↦ congr(⟨$(funext (·.isPrime.ne_top'.elim
      (eq_top_mono bot_le
  (e ▸ I.topLocus.map f u.property)))), _⟩))) (relFreeAb.hom_ext fun c
  x ↦ congr(⟦$(by
    change (oneLocConst (g := g)).app c (ℓ • (FreeAddCommGroup.of x : _)) = 0
    erw [map_nsmul]
    exact Theory.locallyConstant.killed _ _)⟧))

omit [NeZero ℓ] in
lemma IdealFamily.isCohomEquiv_constToZeros (e : Θ.F = locConstAlong g) (hF :
  HasZariskiDescent (ringOf (φ ⋙ g)) F') : IsCohomEquiv F' (φ.whiskerLeft I.constToZeros) :=
  have a c (n : ℤ) : I.constToZeros c ⟦n • relFreeAb.mk I.topLocus ⟨⟩⟧ = ⟦⟨.const _ n⟩⟧ :=
    by
      change ⟦(oneLocConst (g := g)).app c (n • FreeAddCommGroup.of PUnit.unit)⟧ = _
      refine congrArg (⟦·⟧) ?_
      show (oneLocConst (g := g)).app c (n • FreeAddCommGroup.of PUnit.unit) = _
      have generator : (oneLocConst (g := g)).app c (.of PUnit.unit) =
          ⟨LocallyConstant.const _ (1 : ZMod ℓ)⟩ := freeAb.desc_of ..
      erw [map_zsmul, generator, ← zsmul_one]
      rfl
  LocalIso.isCohomEquiv ⟨fun c ↦ Quot.ind ((Surjective.forall (relFreeAb.mem_of_mk_mem (.zmultiples
    _) (by simp))).2 fun n k ↦ (hF ((e ▸ Θ.isLocallyEverything_ker_toZerosCoeff I :).whisker
    φ)).of_preimage_le (pointMap ⟨_, a .. ▸ k⟩) fun B f u ↦ by_cases
    (congr(⟦$(relFreeAb.mem_of_mk_mem (s := _) ⊥ fun _ ↦ relFreeAb.mk_eq_zero ·)⟧)) fun k ↦ by
    obtain ⟨r, rfl⟩ := (exists_le_maximal _ k).elim ((CharP.intCast_eq_zero_iff ..).1
      congr($(u.resolve_right k).val.down.toFun ⟨·, ·.1.isPrime⟩))
    use (eq_zero_iff _).2 ⟨_, by simp [mul_smul]; rfl⟩), fun c t ↦ (hF (by
    rintro _ ⟨⟨s₀⟩⟩ m M
    obtain ⟨t₀, ht₀, localValue⟩ :=
      exists_locConst_eq_const (g := φ ⋙ g) s₀ ⟨m, M.isPrime⟩
    exact ⟨t₀, ht₀, fun d f hf ↦ (eq_zero_iff _).2 ⟨_, by
      erw [a, ZMod.coe_valMinAbs, ← localValue d f hf]
      rfl⟩⟩)).preimage _⟩

/-- For a coefficient M, pull-back along `oneLocConst` from total Ext(L, M) to total Ext(ℤ, M)
is surjective, where L(c) is the group of locally constant functions Spec g(c) → ℤ/ℓ. -/
lemma TorsionCoeff.comp_oneLocConst_surjective : Surjective (@pullbackAlong _ _ _ (locConstAlong g)
  M.F oneLocConst) := let I := IdealFamily.mk ⊥ (by simp); (((isCohomEquiv_quotient_of_acyclic
    (relFreeAb.shortExact (I.whisker g).topLocus).2 fun n _ ↦ ((M.zariski_descent (U := ⊥) fun _ y _
  ↦ (·.out.1.elim (eq_top_mono bot_le (prop y)))).isCohomEquiv n).1
    ((subsingleton_of_id_eq_zero (freeAb.hom_ext nofun) ..).allEq ..)).bijective_totalH.2.comp
    M.comp_abCoker_surjective).comp (I.isCohomEquiv_constToZeros g .locallyConstant rfl
    M.zariski_descent).bijective_totalH.2).forall.2 (fun x ↦
      ⟨pullbackAlong (g.whiskerLeft (I.toZerosCoeff _)) x, .symm (by
        change pullbackAlong (relFreeAb.π (I.whisker g).topLocus)
          (pullbackAlong (abCoker.π (ℓ • 𝟙 (relFreeAb (I.whisker g).topLocus)))
            (pullbackAlong (g.whiskerLeft I.constToZeros) x)) =
          pullbackAlong oneLocConst (pullbackAlong (g.whiskerLeft (I.toZerosCoeff _)) x)
        erw [homClass_comp_homClass_comp, homClass_comp_homClass_comp,
          homClass_comp_homClass_comp]
        apply congrArg (fun f ↦ pullbackAlong f x)
        exact freeAb.hom_ext fun _ _ ↦ rfl)⟩)

open ExteriorAlgebra CliffordAlgebra
variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (φ : M →ₛₗ[a] T' × M')

attribute [local simp] Algebra.algebraMap_eq_smul_one mul_add add_mul sub_mul mul_assoc

lemma algebraMapInv_exteriorMap (m : M →ₛₗ[a] M') x : algebraMapInv (exteriorMap m x) =
  a (algebraMapInv x) := by induction x using left_induction <;> simp_all [algebraMapInv]

/-- For semilinear φ = (φ₀,φ₁): M → T' × M', contraction with φ₀: the map ⋀M → ⋀(T' × M')
followed by contraction with the first projection and projection to ⋀M'. -/
def contraction : ExteriorAlgebra T M →ₛₗ[a] ExteriorAlgebra T' M' :=
  ⟨⟨ExteriorAlgebra.map (.snd ..) ∘ contractLeft (.fst ..) ∘ exteriorMap φ, by simp⟩, by simp⟩

@[simp] lemma contraction_one : contraction φ 1 = 0 := by simp [contraction]

/-- For semilinear φ: M→T'×M', the map of exterior algebras ΛM→ΛM' induced by the second
component M→M' of φ. -/
abbrev exteriorMapSnd := exteriorMap (.snd .. ∘ₛₗ φ)

@[simp] lemma contraction_iota_mul m x : contraction φ (ExteriorAlgebra.ι T m * x) =
  (φ m).1 • exteriorMapSnd φ x - ExteriorAlgebra.ι T' (φ m).2 * contraction φ x := by
    simp [contraction, contractLeft_ι_mul]; congr 1; induction x using left_induction <;> simp_all

lemma contraction_mul {s : _ →ₗ[_] _} (h : ∀ m, s m = -m) x y : contraction φ (x * y) =
  exteriorMap s (exteriorMapSnd φ x) * contraction φ y + contraction φ x * exteriorMapSnd φ
  y := by induction x using left_induction <;> simp_all <;> abel

end

end GRH
