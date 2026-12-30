/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.ProperBaseChange.SubringSplitting
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.ProperFunctors

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Proper base change and invariance under extension of algebraically closed fields.
Here the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring,
and properness of a functor is expressed by valuative lifting. The proof reduces to spaces of places
of a field, then uses Zorn's lemma on subrings with a Mayer–Vietoris splitting and Kummer theory.
Source: Artin, SGA 4 Exp. XII 5.1, 5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of
places as in Scholze, Étale cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber,
Math. Ann. 295 (1993).

This file: Proper base change: closed fibre over an absolutely integrally closed valuation ring, F_l
coefficients. -/

@[expose] public section

namespace GRH

open CategoryTheory CommRingCat Subfunctor IsLocalRing Ideal Quotient ResiduePlace aicSubrings
  Filter Comparison ULift Functor Subring RingHom

private lemma closedFibre_killingPlaces {ℓ : ℕ} [ThePrime ℓ] {A : Type} [CommRing A]
    [IsAICLocal A] [PreValuationRing A] {Y : CommRingCat ⥤ Type 1} {P : CommRingCat}
    {s : Y ⟶ reprBy ⟨A⟩} {ξ : Y.obj P} (z : ValuativeLift s ξ) (u : IsUnit (ℓ : A))
    (q : Ideal P) [q.IsMaximal] :
    Components ⟨ZMod ℓ⟩ ((killingPlaces z q).fromPreimage
      ((zeroPoints s (maximalIdeal A)).preimage (placeSpaceMap z)).ι) := by
  have := z.isAlgClosed_residueField
  let γ := (algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom
  let φ {C} (y : killingPlaces z q C) : finiteSubring z y →+* C :=
    .liftOfSurjective _ (rangeRestrict_surjective _) ⟨.domRestrict (snd ..) _, fun v k ↦
    placeGraph_unique v.property (y.property _ ((ker_algebraMap_residueField _).le
        congr($(k).val)))⟩
  have hφ {C y} v : @φ C y ⟨_, v, rfl⟩ = v.val.2 := liftOfSurjective_comp_apply ..
  let ς {J} B : (placesFiniteOn z J B.val).toFunctor ⟶ reprBy (quotientFunctor J γ B) :=
    ⟨fun C ↦ ↾fun x ↦
        ⟨ofHom (lift _ ((φ _).comp (B.val.inclusion x.property.2)) (map_le_of_le_comap (K :=
    ker _) fun a ↦ (hφ ⟨_, baseRingMap_mem_placeGraph a⟩).trans ∘ x.property.1 a))⟩, by
    intros; ext x; congrm ⟨?_⟩; ext ⟨_, h⟩; obtain ⟨v, rfl⟩ := x.property.2 h
    exact hφ ⟨(_, _), placeGraph_map (hφ v ▸ v.property)⟩⟩
  let σ {J} B : ((placesFiniteOn ..).whisker testIncl).toFunctor ⟶ _ := mapOnTests (@ς J B)
  have G J [p : IsPrime J] B : IsAcyclicOver (@σ J B) ⟨ZMod ℓ⟩ := by
    have a : Antitone (placesFiniteOn z J ·.val : aicSubrings γ → _) :=
        antitone_const.inf (by tauto)
    have hκ n {B B'} l x : (HV.antitoneFamily a ..).map l (locConstClass (σ B) n x) =
      locConstClass (σ B') n ((_ ⋙ locConstSpec ⟨ZMod
      ℓ⟩).map l x) := map_locConstClass (by intros; erw [← map_comp_apply]; congr 3 with ⟨⟩; rfl) n
    have V B {Λ} : _ ∨
      IsAcyclicOver (σ B) Λ := let π := ofHom (Ideal.Quotient.mk (extendedIdeal J γ B))
      (em' _).imp (exists_split_mayer_vietoris J γ u B)
        fun n ↦ let j := ResiduePlace.mk ⟨q, _⟩ ⟨_, n⟩ (B.property.1 ⟨·, rfl⟩)
        .of_bijective (.quotient (@isTest_of_preValuationRing j.valSubring _ _ _ _)
          ((Ideal.isRadical_iff_pow_one_lt 2 .refl).2 fun x i ↦
          (exists_map_dvd_of_mem_map i).rec fun i ⟨m, k⟩ ↦ (IsAIC.exists_pow_eq 2 i).rec fun c e ↦
          mem_of_dvd _ (by simpa [← e] using k) (mem_map_of_mem _ (p.isRadical ⟨_, e ▸ m⟩)))) <|
          have c {C x φ} (e : x.val.val = ⟨⟦j.projRing ≫ φ⟧⟩) : π ≫ @baseRingMap _ _ (ς B) C x =
              φ := by
            ext ⟨_, h⟩; obtain ⟨v, rfl⟩ :=
              x.property.2 h; exact hφ ⟨_, e.substr (mem_fractionGraph_projRing ..)⟩
          Equiv.bijective ⟨_, ((placesFiniteOn ..).toFunctor.map ·.down ⟨⟨_,
            projRing_mem_killingPlaces j π⟩, fun a i ↦ (placeGraph_unique
          (baseRingMap_mem_placeGraph a) (by apply mem_fractionGraph_projRing)).trans
            (mk_ker.ge (mem_map_of_mem _ i)), q.algebraMap_residueField_surjective.forall.2
            (⟨⟨_, j.mem_fractionGraph_projRing · ·⟩, rfl⟩)⟩), fun x ↦ SetCoe.ext
          (SetCoe.ext (isProperOver_placeSpace.ext_of_jointly_injective (ofHom <| algebraMap _ <|
            Localization.AtPrime <| MaximalSpectrum.asIdeal ·) (eq_zero_of_localization · fun _
            k ↦ · ⟨_, k⟩) fun _ ↦ let y := (placesFiniteOn ..).toFunctor.map _ x
            (((finiteSubring_total_and_exists_place y.val.property).2 j.valSubring _
            y.property.2).elim fun φ e ↦
              .symm (by rwa [← c e, baseRingMap_map] at e)
          : _ = y.val.val))), fun φ ↦ down_injective (hom_ext (ringHom_ext congr($(c rfl).hom')))⟩
    have K n := zorn_injective_and_surjective (G :=
      quotientFunctor .. ⋙ locConstSpec _) (hκ n) @fun c hc ⟨o⟩ ↦ let φ (a : c) := a.val.val
      have E (x : ↥(iSup φ)) : ∀ᶠ b in atTop, x.val ∈ φ b :=
        mem_atTop_sets.2 (.imp (by tauto) ((mem_iSup_of_directed hc.directed).1 x.property))
      ⟨⟨⟨_, le_iSup_of_le o o.val.property.1, ⟨fun P ↦
      (P.coeffs.eventually_all.2 fun y _ ↦ E y).exists.rec fun b k ↦
        b.val.property.2.exists_root_of_coeffs_subset_range (f := inclusion (le_iSup φ b)) (⟨⟨_,
            k · ·⟩,
        rfl⟩)⟩⟩, .mk (⟨⟨le_iSup φ ·⟩⟩)⟩, isFilteredColimit_locConstSpec (c :=
        (quotientFunctor ..).mapCocone _)
        (Quot.ind (E · |>.exists.imp fun _ ↦ (⟨⟦⟨_, ·⟩⟧, rfl⟩))) (by
      rintro j ⟨⟩ k
      obtain ⟨o, i, f, e⟩ := exists_map_dvd_of_mem_map (eq_zero_iff_mem.1 k)
      exact ((E f).and (mem_atTop j)).exists.imp fun b ⟨h, l⟩ ↦ ⟨l.hom, eq_zero_iff_mem.2
        (mem_of_dvd _ ⟨⟨_, h⟩, by congrm ⟨$(e).val, _⟩⟩ (mem_map_of_mem _ i))⟩),
        (isProperOver_placeSpace.isCohomContinuous.of_isRelAffine
      (isRelAffine_killingPlaces _)).isFilteredColimit_antitoneFamily a (fun _ ↦
        isRelAffine_placesFiniteOn) (by simp [placesFiniteOn, forall_and]; tauto)⟩
    have i := (K 0).1 fun B _ _ _ ↦ (V B).elim (by tauto) (·.1 (by simpa))
    refine ⟨i B, (·.strongRecOn (fun m ih ↦ (K m).2 fun B y g ↦ (V B).rec ?_ (·.2 ..)) B)⟩
    rintro ⟨B₁, B₂, C, l₁, l₂, k₁, k₂, u, v, _, k, o⟩
    obtain ⟨⟨x₁, e₁⟩, x₂, e₂⟩ := g _ l₁, g _ l₂
    have t := (HV.mayer_vietoris_injective (a l₁.le) (a l₂.le) (.of_affine_cover
      (isRelAffine_placesFiniteOn (B := cond · B₁.val B₂.val) |>.preimage (placesFiniteOn ..).ι)
      fun _ ⟨_, i, j⟩ ↦ (v ⟨_, (finiteSubring_total_and_exists_place _).1⟩ j).elim
        (⟨⊤, by tauto, i, ·⟩) (⟨⊥, by tauto, i, ·⟩)) m (T := placesFiniteOn z J C)
      (by ext; simp [placesFiniteOn, u]; tauto)).1
      (ih · · _ |>.forall.2 (o · |>.rec fun _ ⟨_, e⟩ ↦ by
        erw [e, _root_.map_sub, ← hκ, ← hκ]
        tauto))
    let L := quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩
    let H n := HV.antitoneFamily a ⟨ZMod ℓ⟩ n
    cases m with
    | zero =>
      have agree : L.map k₁.hom x₁ = L.map k₂.hom x₂ := by
        apply i C
        have sameRestriction : (H 0).map k₁.hom (locConstClass (σ B₁) 0 x₁) =
            (H 0).map k₂.hom (locConstClass (σ B₂) 0 x₂) := by
          calc
            _ = (H 0).map k₁.hom ((H 0).map l₁.le.hom y) :=
              congrArg (fun x ↦ (H 0).map k₁.hom x) e₁
            _ = (H 0).map k₂.hom ((H 0).map l₂.le.hom y) :=
              ((H 0).map_comp_apply l₁.le.hom k₁.hom y).symm.trans
                ((H 0).map_comp_apply l₂.le.hom k₂.hom y)
            _ = _ := (congrArg (fun x ↦ (H 0).map k₂.hom x) e₂).symm
        exact (hκ 0 k₁.hom x₁).symm.trans (sameRestriction.trans (hκ 0 k₂.hom x₂))
      obtain ⟨x, first, second⟩ := k x₁ x₂ agree
      refine ⟨x, t (Prod.ext ?_ ?_)⟩
      · exact ((hκ 0 l₁.le.hom x).trans (congrArg (locConstClass (σ B₁) 0) first)).trans e₁
      · exact ((hκ 0 l₂.le.hom x).trans (congrArg (locConstClass (σ B₂) 0) second)).trans e₂
    | succ m =>
      exact ⟨0, t (Prod.ext ((hκ _ l₁.le.hom _).trans e₁) ((hκ _ l₂.le.hom _).trans e₂))⟩
  have S := γ.rangeRestrict_surjective
  let B : aicSubrings γ := ⟨_, le_rfl, .of_surjective S⟩
  have T (C : CommRingCat) (x : (killingPlaces z q).toFunctor.obj C) :
      x ∈ placesFiniteOn z ⊥ B.val C := by
    refine ⟨?_, fun _ ⟨a, e⟩ ↦ ⟨⟨_, baseRingMap_mem_placeGraph a⟩, e⟩⟩
    intro a zero
    have equal : a = 0 := Ideal.mem_bot.1 zero
    rw [equal, map_zero]
  let locus (I : Ideal A) := (placesFiniteOn z I B.val).whisker testIncl
  have below : locus (maximalIdeal A) ≤ locus ⊥ := fun _ x _ ↦ T _ x
  have primeBot : (extendedIdeal ⊥ γ B).IsPrime := by
    rw [extendedIdeal, Ideal.map_bot]
    exact Ideal.isPrime_bot
  have primeMax : (extendedIdeal (maximalIdeal A) γ B).IsPrime :=
    map_isPrime_of_surjective S (le_maximalIdeal (ker_ne_top _))
  have cohomBelow : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) (freeAb.map (homOfLe below)) :=
    (G ⊥ B).isCohomEquiv (isDomain (hI := primeBot)) (isDomain (hI := primeMax))
      (homOfLe below) (G _ B)
  have cohomTop : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) (freeAb.map (locus ⊥).ι) :=
    IsCohomDense.isCohomEquiv (.of_top_le fun _ x _ ↦ T _ x)
  refine (isCohomEquiv_iff_range (hg := mono_of_app_injective ?_) (U := locus (maximalIdeal A))
    ?_).2 ?_
  · rintro _ ⟨⟨_⟩⟩ ⟨_⟩ ⟨⟩
    rfl
  · ext C x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.property, (T _ _).2⟩
    · rintro ⟨closed, -⟩
      exact ⟨⟨⟨x.val, closed⟩, x.property⟩, rfl⟩
  · rw [← homOfLe_ι below, Functor.map_comp]
    exact cohomBelow.comp_iff.2 cohomTop

private lemma placeSpace_closedFibre {ℓ : ℕ} [ThePrime ℓ] {A : Type} [CommRing A]
    [IsAICLocal A] [PreValuationRing A] {Y : CommRingCat ⥤ Type 1} {P : CommRingCat}
    {s : Y ⟶ reprBy ⟨A⟩} {ξ : Y.obj P} (z : ValuativeLift s ξ) (u : IsUnit (ℓ : A)) :
    Components ⟨ZMod ℓ⟩ ((zeroPoints s (maximalIdeal A)).preimage (placeSpaceMap z)).ι := by
  have := z.isAlgClosed_residueField
  refine Components.isCohomEquiv_of_connected
    (isProperOver_placeSpace.isCohomContinuous.of_isRelAffine ((isRelAffine_zeroPoints ..).preimage
    _)) isProperOver_placeSpace.isCohomContinuous _ (by tauto) isRelAffine_killingPlaces (placeGraph
    · |>.toAddSubmonoid.comap (.inl .. : _ →+ _)) .rfl (⟨eq_of_zero_eq_one <| placeGraph_unique ·
    (one_mem _)⟩) (fun e i ↦ .of_affine_cover (isRelAffine_killingPlaces <|
    span {cond · e (1 - e)}) fun _ x ↦ (exists_place_of_isLocalRing x).elim
    fun j ⟨_, _, H⟩ ↦ have := H _ _ le_rfl ▸ projRing_mem_killingPlaces j _; by
      cases @j.prime.isPrime.mem_or_mem' e (1 - e) (by simp [i]) <;>
        [use ⊤; use ⊥] <;> rw [← span_singleton_le_iff_mem] at * <;> tauto) fun q T g ↦ ?_
  have M := isMaximal_iff.2 ⟨q.ne_top_iff_one.1 T, fun J t ↦ by grind [z.absolutely_flat t,
    IsIdempotentElem, mul_mem_right, mul_mem_left, J.sub_mem_iff_left, le_iff_mem_imp_mem]⟩
  exact closedFibre_killingPlaces z u q

private abbrev cechClosedFibreMap {A : Type} [CommRing A] [IsLocalRing A]
    {X Y : PointFunctor}
    (cover : X ⟶ Y) (s : Y ⟶ reprBy ⟨A⟩) (m : ℕ) :=
  let closed := zeroPoints s (maximalIdeal A)
  (cechFunctor m).map
    (Arrow.homMk' (f := mapOnTests (closed.fromPreimage cover)) (g := mapOnTests cover)
      (mapOnTests (closed.preimage cover).ι) (mapOnTests closed.ι) rfl)

private lemma cechClosedFibreMap_factors {A : Type} [CommRing A] [IsLocalRing A]
    {X Y : PointFunctor}
    (cover : X ⟶ Y) (s : Y ⟶ reprBy ⟨A⟩) (m : ℕ) :
    let structureMap := cech.proj cover m 0 ≫ cover ≫ s
    let fibre := (zeroPoints structureMap (maximalIdeal A)).whisker testIncl
    ∃ inclusion : _ ⟶ fibre.toFunctor, inclusion ≫ fibre.ι = cechClosedFibreMap cover s m ∧
      ∀ C, Function.Bijective (inclusion.app C) := by
  intro structureMap fibre
  let closed := zeroPoints s (maximalIdeal A)
  have memberOfFibre : range (cechClosedFibreMap cover s m) ≤ fibre := by
    rintro _ _ ⟨x, rfl⟩
    exact (x.val 0).prop
  let inclusion := fibre.lift (cechClosedFibreMap cover s m) memberOfFibre
  refine ⟨inclusion, fibre.lift_ι _ _, fun C ↦ ?_⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦
    ⟨fun i ↦ ⟨x.val.val i, ?_⟩, fun i j ↦ Subtype.ext (x.val.prop i j)⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  have first : cover.app _ (x.val.val 0) ∈ closed.obj _ := x.prop
  change cover.app _ (x.val.val i) ∈ closed.obj _
  exact x.val.prop 0 i ▸ first

private lemma bijectiveUpTo_precompose {D : Type 1} [Category.{0} D] {X Y S : D ⥤ Type 1}
    (F : AbFunctor D) (f : Y ⟶ S) (inclusion : X ⟶ Y)
    (hinclusion : ∀ C, Function.Bijective (inclusion.app C)) (r : ℕ) :
    let comparison : Comparison F F := ⟨𝟭 _, 𝟙 _⟩
    BijectiveUpTo (fun n ↦ comparison.pull (N := freeAb S) (freeAbMap f) n) r →
      BijectiveUpTo (fun n ↦ comparison.pull (N := freeAb S)
        (freeAbMap (inclusion ≫ f)) n) r := by
  intro comparison hypothesis
  exact (bijectiveUpTo_congr (c := comparison) (p := 𝟙 _) (u := f) (v := inclusion ≫ f)
    (p' := inclusion) (by simp) (.of_isIso _) (.of_bijective hinclusion)).1 hypothesis

private lemma cech_closedFibre_bijectiveUpTo {ℓ : ℕ} [ThePrime ℓ] {A : Type}
    [CommRing A] [IsAICLocal A] {X Y : PointFunctor} (cover : X ⟶ Y)
    (s : Y ⟶ reprBy ⟨A⟩) (m r : ℕ) :
    let coefficients := locConstCoeff ⟨ZMod ℓ⟩
    let comparison : Comparison coefficients coefficients := ⟨𝟭 _, 𝟙 _⟩
    let structureMap := cech.proj cover m 0 ≫ cover ≫ s
    let baseMap := mapOnTests (zeroPoints structureMap (maximalIdeal A)).ι
    BijectiveUpTo (fun n ↦ comparison.pull (N := freeAb (testIncl ⋙ cech cover m))
      (freeAbMap baseMap) n) r →
      BijectiveUpTo (fun n ↦ comparison.pull
        (N := freeAb ((cechFunctor m).obj (Arrow.mk (mapOnTests cover))))
        (freeAbMap (cechClosedFibreMap cover s m)) n) r := by
  intro coefficients comparison structureMap baseMap hypothesis
  obtain ⟨inclusion, agrees, bijective⟩ := cechClosedFibreMap_factors cover s m
  change inclusion ≫ baseMap = cechClosedFibreMap cover s m at agrees
  exact agrees ▸ bijectiveUpTo_precompose coefficients baseMap inclusion bijective r hypothesis

/-- Proper base change: for a functor Y proper over an absolutely integrally closed valuation
ring A and ℓ a prime invertible in A, restriction from Y to its closed fibre is bijective on
all cohomology groups with coefficients ℤ/ℓ.

Known result: Proper base change; invariance under extension of algebraically closed fields. -/
lemma IsProperOver.proper_base_change {ℓ} [ThePrime ℓ] {Y A} [CommRing A] [IsAICLocal A]
  [PreValuationRing A] {s} (h : @IsProperOver Y ⟨A⟩ s) (u : IsUnit (ℓ : A)) :
  Components ⟨ZMod ℓ⟩ (zeroPoints s (maximalIdeal A)).ι := by
  refine (show IsBijective _ (freeAbMap (Y := _ ⋙ Y) _) from
    forall_bijective_iff_bijectiveUpTo.2 fun r ↦ ?_).eqv
  induction r generalizing Y with
  | zero =>
    exact fun n ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨P, ξ, z, dense⟩ := h.exists_placeSpace_cover
    have := z.isAlgClosed_residueField
    have proper : IsProperOver (placeSpaceMap z ≫ s) := isProperOver_placeSpace
    refine bijectiveUpTo_of_cech_pred (p' := mapOnTests (fromPreimage _ (placeSpaceMap z)))
      (v := mapOnTests (ι _)) rfl dense.isCohomEquiv
      (dense.of_preimage_le (mapOnTests (ι _)) ?_).isCohomEquiv ?closedFiber
      (fun m ↦ ?power)
    · rintro _ ⟨_, hy⟩ ⟨x, ⟨⟩⟩
      exact ⟨⟨x, hy⟩, rfl⟩
    case power =>
      let structureMap := cech.proj (placeSpaceMap z) m 0 ≫ placeSpaceMap z ≫ s
      have properPower : IsProperOver structureMap := by
        induction m with
        | zero =>
          exact proper.of_isPullback proper (.of_vert_isIso (g := 𝟙 _) ⟨rfl⟩) proper (𝟙 _) rfl
        | succ m hm => exact proper.of_isPullback h isPullback_cech hm (𝟙 _) rfl
      exact cech_closedFibre_bijectiveUpTo (ℓ := ℓ) (placeSpaceMap z) s m r (ih properPower)
    case closedFiber => exact (placeSpace_closedFibre z u).bij

end GRH
