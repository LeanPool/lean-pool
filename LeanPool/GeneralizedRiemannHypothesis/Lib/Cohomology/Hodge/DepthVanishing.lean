/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.Regular.Flat
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.ChartedSchemes

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Local cohomology vanishes below the depth; Zariski descent for Hodge tests. -/

@[expose] public section

namespace GRH

open Localization CategoryTheory Fin Function Ideal IsLocalizedModule LinearMap MvPolynomial RingHom
  ConcreteCategory CategoryTheory.Functor IsLocalization.Away RingTheory.Sequence

variable {k ι : Type} [CommRing k] {c : HodgeTest k} {n} [Finite ι] {f : ι → c.baseAlg} {d}

/-- For a pair c = (A,M) and a family (f_i) in A, the subfunctor of h_c of morphisms whose ring
map sends some f_i to a unit. -/
def someUnitLocus (f : ι → c.baseAlg) : Subfunctor (reprBy c) :=
    ⟨fun _ ↦ {y | ∃ i, IsUnit (y.down.1 (f i))}, fun a _ ↦ .imp fun _ ↦ .map a.1.hom'⟩

/-- Depth vanishing (Rees, Grothendieck): suppose each H^n(M) is I-power torsion elementwise,
and each M-regular r is regular on H^n(M) once H^m(M/rM) = 0 for m < n. Then H^n(M) = 0 if I
contains a weakly M-regular sequence longer than n. -/
lemma depth_vanishing (H : ℕ → _ → ModuleCat k) {I l} (hI : ∀ n M x, I ≤
    (torsionOf k (H n M) x).radical) (hδ : ∀ n (M : ModuleCat k) (r : k), IsSMulRegular M r → (∀ m <
    n, Subsingleton (H m (.of k (QuotSMulTop r M)))) → IsSMulRegular (H n M) r) (hl : ofList l ≤ I)
    (hn : n < l.length) (M : ModuleCat k) (h : IsWeaklyRegular M l) : Subsingleton (H n M) := by
  induction l generalizing M n with
  | nil => simp at hn
  | cons r l inductionHypothesis =>
    simp only [ofList_cons, sup_le_iff, Submodule.span_singleton_le_iff_mem, List.length_cons,
      Order.lt_add_one_iff, isWeaklyRegular_cons_iff] at hl hn h
    exact subsingleton_of_forall_eq 0 (fun x ↦ (hI _ _ x hl.1).elim
      ((hδ _ _ _ h.1 (fun m hm ↦ inductionHypothesis hl.2 (lt_of_lt_of_le hm hn) _ h.2)).pow ·
        |>.right_eq_zero_of_smul))

seal exteriorMap in
/-- For a pair c = (A,M) and finitely many f_i in A whose ideal contains a weakly A-regular
sequence l, the cohomology with coefficients ⋀M of h_c relative to the locus where some f_i
is a unit vanishes below the length of l. -/
lemma DepthVanishing.subsingleton_of_isWeaklyRegular l (hl : ofList l ≤ span (.range f)) (hn :
  n < l.length) (h : IsWeaklyRegular c.baseAlg l) :
  Subsingleton (H (relFreeAb (someUnitLocus f)) hodgeCoeff n) := by
  let _ := Fintype.ofFinite ι
  let L {C} [Category C] (φ : C ⥤ _) x s : C ⥤ Comma (𝟭 _) (coyoneda ⟨c⟩) :=
    .mk (⟨x ⟶ ·, _, ↾(s ≫ φ.map ·)⟩) fun a ↦ .mk (↾(· ≫ a)) (φ.map a)
  let ψ := L (𝟭 _) c (𝟙 _); let P := ObjectProperty.ι fun B : CommAlg c.baseAlg ↦
    Module.Flat c.baseAlg B
  let U g : Subfunctor (Comma.fst (𝟭 _) (coyoneda ⟨c⟩) ⋙ uliftFunctor) := ⟨fun X ↦ {t |
    IsUnit ((X.hom t.down).1 g)}, fun a _ ↦ congr(IsUnit (($a.w _).1 g)).mpr ∘ .map a.right.1.hom'⟩
  have bij B (b : P B) := (@pointMap_bijective_of_existsUnique _ _ B ⟨_, B.property.trans ..⟩)
      ⟨fun _ ↦
    {x | IsUnit (x.down.hom b)}, fun a _ ↦ .map a.hom.hom'⟩ ⟨⟨⟨B.obj.toAway b⟩⟩,
        algebraMap_isUnit _⟩ fun _ _
    h ↦ ⟨⟨ofHom (liftAlgHom _ h)⟩, by aesop (add simp Algebra.algHom)⟩; let W := ⨆ i, U (f i)
  have ind {Q} (hP : IsClosedClass Q) (h : ∀ g, Q (freeAb (U g).toFunctor)) :=
    (hP.2 _ (relFreeAb.shortExact W).2 (hP.freeAb_iSup
    (.range U) (by simpa [h] using (⟨· * ·, by ext; simp [U]⟩)) (by simp))).1
    ((hP.iff_of_isIso (freeAb.map (Subfunctor.ι ⊤))).1 (by simpa [U] using! h 1))
  let γ : Comparison hodgeCoeff (piAbFunctor fun _ ↦ moduleCoeff (asModules P ⋙ tensorWith c.baseAlg
    _)) := ⟨P ⋙ restrictAlg k _ ⋙ HodgeTest.withIndex c.Index, fun B ↦ (AddEquiv.ulift.trans
    ((Pi.basisFun B.obj c.Index).ExteriorAlgebra.equivFun.toAddEquiv.trans (.piCongrRight fun _ ↦
    .symm (.trans .ulift (TensorProduct.lid ..).toAddEquiv)))).toAddCommGrpIso.hom,
    fun B D a ↦ by ext; congrm (⟨1 ⊗ₜ $(HodgeTest.repr_withIndex_map a.hom _ ·)⟩)⟩
  let ψ' := L γ.φ ⟨.of .., .self⟩ ⟨ofHom { toRingHom := .id _, commutes' := by tauto }, .id⟩
  let η : ψ' ⟶ γ.φ ⋙ ψ := .mk fun B ↦ .mk (ψ' B).hom (𝟙 _)
  refine (by ext; simp [W, Subfunctor.whisker]; rfl : W.whisker ψ = someUnitLocus f) ▸ have :=
      (depth_vanishing (fun n M ↦ .of _ (H (ψ' ⋙ relFreeAb W) (moduleCoeff (asModules P ⋙ tensorWith
      _ M)) n)) (fun n M _ ↦ span_le.2 (fun | _, ⟨i, rfl⟩ => exists_exists_eq_and.1 (mem_ker_iff
      (.powers _) (g := TensorProduct.mk _ (Away (f i)) _ 1).1 ((ind (FP.isClosedClass.comap
      (restrictAlong ψ')) (bij ⟨.of .., _⟩ · |> FP.isClosedClass.of_bijective _ <|
      hasFlatBaseChange_reprFunctor _) _ c.baseAlg ..).1 (((relFreeAb.isCohomEquiv_iff_subsingleton
      (W.whisker _)).1 (IsCohomDense.isCohomEquiv (.mono (U := (U _).whisker ψ') ?_ fun _ ↦ le_iSup
      (U ∘ f) i _)) n).allEq ..))))) (fun _ M r h i _ _ ↦
      eq_of_tensorPush_eq (exact_lsmul_mkQ_smul_top
      M r) Quot.exists_rep (·.property.rTensor_preserves_injective_linearMap _ h) i) hl hn
          (.of ..) h)
    ((H.pi_bijective ..).comp (ind (γ.isClosedClass η) (fun g ↦ ((γ.isBijective_congr (pointMap_comp
      _ (whiskerRight η (U g).toFunctor)) (.of_bijective (pointMap_bijective_of_existsUnique
      ((U g).whisker ψ) _ (HodgeTest.existsUnique_lift_away _ g
      isLocalization.toIsLocalizationMap)))
      (.of_bijective (bij ⟨.of .., .self⟩ g))).2 (γ.isBijective_of_repr (u :=
      pointMap ⟨𝟙 _⟩) ⟨𝟙 _⟩ (pointMap_id_bijective_of_fullyFaithful (𝟭 _) _) (.comp
      (AddEquiv.bijective _) (bijective_of_isIso (hodgeCoeff.map (_ ≫ _))))) :)) n)).1.subsingleton
  rintro B ⟨⟨y⟩⟩; cases show y = structureMap by ext
  exact (Comparison.isBijective_of_repr _ (bij B _) (ULift.map_bijective.2 (congr(Bijective $(show _
    = lTensor .. by ext; simp [TensorProduct.smul_tmul']; rfl)).mp (isBaseChange (.powers (f i)) _
    ((TensorProduct.assoc ..).toLinearMap ∘ₗ TensorProduct.map (TensorProduct.mk c.baseAlg _ _ 1)
    (IsScalarTower.toAlgHom _ B.obj (Away (algebraMap _ _ (f i)))).toLinearMap))))).eqv

lemma isCohomEquiv_someUnitLocus (h : span (.range f) = ⊤) : IsCohomEquiv hodgeCoeff
  (freeAb.map (someUnitLocus f).ι) := (relFreeAb.isCohomEquiv_iff_subsingleton _).2 fun n ↦
  DepthVanishing.subsingleton_of_isWeaklyRegular
  (.replicate n.succ 1) (by aesop) (by simp) ⟨by simp⟩

/-- For a pair c = (R, M) over k and étale coordinates x_1, …, x_{2d} on R, the cohomology of
h_c with coefficients ⋀M and supports in the common zeros of the x_i − x_{d+i} vanishes in
degrees below d. -/
lemma hodge_vanishing_along_diagonal {x : _ → c.baseAlg} (hx : (polyEval x).Etale) (hn : n < d) :
  Subsingleton (H (relFreeAb (someUnitLocus (x ∘ castAdd d - x ∘ natAdd d))) hodgeCoeff n) :=
  DepthVanishing.subsingleton_of_isWeaklyRegular _ (by simp [ofList, Set.range, algebraMap])
  (by simpa) (@.of_flat _ _ _ _ (_) (Flat.comp (.of_bijective (f := (aeval (append (X ∘ castAdd d
  - X ∘ natAdd d) (-X ∘ natAdd d))).toRingHom) (Involutive.bijective (by
  apply ·.induction_on <;> simp_all
  [forall_fin_add, -natAdd_eq_addNat]))) (Etale.iff_flat_and_formallyUnramified.1 hx).1)
  (.ofFn (X ∘ castAdd d)) ⟨fun i _ ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem ..).2 fun p h ↦ by
  rw [smul_eq_mul, mul_top, ofList, show {r | r ∈ _} = X '' castAdd d '' {j | j < i} by
    grind [List.mem_take_iff_getElem], mem_ideal_span_X_image] at *
  exact fun m _ ↦ (h (.single ⟨i, by grind⟩ 1 + m) (by simp_all)).imp (by simp; grind)⟩)

/-- Open covers are dense for Hodge cohomology: the coefficients (A,M) ↦ ⋀_A M satisfy Zariski
descent `HasZariskiDescent` for the rings A ⊕ M. -/
lemma hasZariskiDescent_hodgeCoeff : HasZariskiDescent (@HodgeTest.sqZeroExt k _ ⋙ forget₂ _ _)
  hodgeCoeff := by
  intro Y U h X y
  let rings := @HodgeTest.sqZeroExt k _ ⋙ forget₂ (CommAlg k) CommRingCat
  let witnesses : Set (rings.obj X) :=
    {r | ∀ B (f : X ⟶ B), IsUnit (rings.map f r) → Y.map f y ∈ U.obj B}
  have covers : Ideal.span witnesses = ⊤ := by
    apply ne_top_iff_exists_maximal.not_right.2
    rintro ⟨m, maximal, contains⟩
    obtain ⟨r, outside, covering⟩ := h X y m maximal
    exact outside (contains (Ideal.subset_span covering))
  obtain ⟨s, supported, spans⟩ := (span_eq_top_iff_finite _).1 covers
  refine (IsCohomDense.mono (U := someUnitLocus fun i : s ↦ X.baseProj i.val) (fun _ g ↦
    isCohomEquiv_someUnitLocus (by
      erw [← Set.image_eq_range (X.baseProj ≫ _), ← Ideal.map_span, spans, Ideal.map_top]))
    ?_).isCohomEquiv
  rintro B f ⟨i, unit⟩
  exact supported i.property _ _ (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 unit)

end GRH
