/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Hodge.DiagonalClass

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols). The setting here is smooth separated varieties with a finite atlas in characteristic 0,
with cohomology taken as Ext of functors. These files give only surjectivity of the Künneth map for
X×X, and the pull-back of the diagonal class along reduced coincidences as a weighted sum of point
classes. Source: Stacks Project, tags 0BEC (Künneth) and 0G82 (Gysin maps); A. Chatzistamatiou, K.
Rülling, Higher direct images of the structure sheaf in positive characteristic, Algebra & Number
Theory 5 (2011) 693-775, sections 2-3; V. Srinivas, Gysin maps and cycle classes for Hodge
cohomology, Proc. Indian Acad. Sci. Math. Sci. 103 (1993) 209-247; Hartshorne, Residues and Duality
(1966) III.9 for the symbol.

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Pull-back of the diagonal class is a weighted sum of point classes. -/

@[expose] public section

namespace GRH

open CategoryTheory CommAlgCat Field H HodgeTest Ideal RingHom CartesianMonoidalCategory
  MonoidalCategory

variable {k} [Field k] [CharZero k] {d} {W X : CommAlg k ⥤ Type 1}

/-- For t in k and u, c: W → X, the map W(A ⊕ M) → (X × X)(A ⊕ M), w ↦ (u(s_t w), c(w)), with
s_t induced by (a,m) ↦ (a,tm). -/
def scaledGraph t (u c : W ⟶ X) :=
  lift (scaleModule t _ ≫ sqZeroExt.whiskerLeft u) (sqZeroExt.whiskerLeft c)

/-- For a k-point z of X, the constant map W → X sending every A-point of W to the image of z in
X(A). -/
def constMap (z : X (of k k)) : W ⟶ X where
  app A := ↾fun _ ↦ X.map structureMap z
  naturality _ _ f := by ext y; exact (map_map_structureMap ..).symm

seal H.map

omit [CharZero k] in
private lemma preimage_lift_le_preimage_scaledGraph {U : Subfunctor (X ⊗ X)}
    (hU : IsOpenSub U) (t : k) (u c : W ⟶ X) :
    (U.preimage (lift u c)).whisker sqZeroExt ≤
      (U.whisker sqZeroExt).preimage (scaledGraph t u c) := by
  intro C x hx
  have base_eq : (X ⊗ X).map C.baseProj ((scaledGraph t u c).app C x) =
      (X ⊗ X).map C.baseProj ((lift u c).app (sqZeroExt.obj C) x) := by
    refine Prod.ext ?_ rfl
    change X.map C.baseProj (u.app _ (W.map ((scaleModule t sqZeroExt).app C) x)) = _
    have scale_base : (scaleModule t sqZeroExt).app C ≫ C.baseProj = C.baseProj := by rfl
    calc
      _ = u.app C.baseAlg (W.map C.baseProj (W.map ((scaleModule t sqZeroExt).app C) x)) :=
        (u.naturality_apply C.baseProj _).symm
      _ = u.app C.baseAlg (W.map C.baseProj x) := by rw [← W.map_comp_apply, scale_base]
      _ = _ := u.naturality_apply C.baseProj x
  exact hU.mem_of_isSquareZero C.baseProj fst_surjective_and_kerIdeal_sq _
    ((congrArg (fun p ↦ p ∈ U C.baseAlg) base_eq).mpr (U.map C.baseProj hx))

omit [CharZero k] in
private lemma offPoints_whisker_le_preimage_scaledGraph [IsSepFunctor X] {E : Type} [Field E]
    [Algebra k E] {W : CommAlg E ⥤ Type 1} (u c : W ⟶ restrictAlg k E ⋙ X)
    (s : Finset (W.obj (of E E))) (t : E)
    (h_field : ∀ K : CommAlg E, IsField K.carrier → ∀ x : W.obj K, c.app K x = u.app K x →
      ∃ w ∈ s, x = W.map structureMap w) :
    (offPoints (s : Set (W.obj (of E E)))).whisker sqZeroExt ≤
      (((offDiagonal X).whisker (restrictAlg k E)).whisker sqZeroExt).preimage
        (scaledGraph t u c) := by
  have off_open : IsOpenSub ((offDiagonal X).whisker (restrictAlg k E)) :=
    (isOpenSub_offDiagonal (X := X)).whisker_restrictAlg
  intro C x hx
  refine preimage_lift_le_preimage_scaledGraph off_open t u c C ?_
  refine (off_open.preimage _).fieldLocus_le _ fun K α hK ↦ ?_
  exact mem_offDiagonal_of_ne (X := X) hK fun h_eq ↦
    hx K α hK (h_field K hK _ h_eq.symm)

omit [CharZero k] in
private noncomputable def diagonalGraphMap [IsSepFunctor X] {E : Type} [Field E]
    [Algebra k E]
    {W : CommAlg E ⥤ Type 1} (u c : W ⟶ restrictAlg k E ⋙ X) (s : Finset (W.obj (of E E)))
    (t : E) (hs : IsCoincidenceSet u c s) :
    sqZeroExt ⋙ relFreeAb (offPoints (X := W) s) ⟶
      sqZeroExt ⋙ restrictAlg k E ⋙ relFreeAb (offDiagonal X) := by
  let domain := (offPoints (X := W) s).whisker sqZeroExt
  let complement := (((offDiagonal X).whisker (restrictAlg k E)).whisker sqZeroExt)
  let graph := scaledGraph t u c
  have respects : domain ≤ complement.preimage graph :=
    offPoints_whisker_le_preimage_scaledGraph u c s t hs.2.2
  exact relFreeAb.map (U' := domain) (U := complement) graph respects

private noncomputable def pullDiagonalClass [IsSepFunctor X] {E : Type} [Field E]
    [Algebra k E]
    {W : CommAlg E ⥤ Type 1} (u c : W ⟶ restrictAlg k E ⋙ X) (s : Finset (W.obj (of E E)))
    (t : E) (hs : IsCoincidenceSet u c s) (δ : HodgeH (relFreeAb (offDiagonal X)) d) :
    HodgeH (relFreeAb (offPoints (X := W) s)) d :=
  H.map hodgeCoeff (diagonalGraphMap u c s t hs) d δ.baseChange

omit [CharZero k] in
private lemma map_chart_point {E : Type} [Field E] [Algebra k E] {dimension : ℕ}
    {W : CommAlg E ⥤ Type 1} {A : EtaleChart dimension X} {v : W ⟶ restrictAlg k E ⋙ X}
    {B C : CommAlg E}
    {χ : A.R ⟶ (restrictAlg k E).obj B} {y : W.obj B}
    (h_map : X.map χ A.point = v.app B y) (α : B ⟶ C) :
    X.map (χ ≫ (restrictAlg k E).map α) A.point = v.app C (W.map α y) := by
  rw [v.naturality_apply, ← h_map]
  exact X.map_comp_apply ..

omit [CharZero k] in
private lemma apply_tangent_sub_sum_eq_zero {E : Type} {dimension : ℕ} [Field E] [Algebra k E]
    {W : CommAlg E ⥤ Type 1} {u c : W ⟶ restrictAlg k E ⋙ X} {t : E} {A : EtaleChart dimension X}
    {a : EtaleChart dimension W} {ζ : a.R ⟶ of E E}
    {φ ψ : A.R ⟶ (restrictAlg k E).obj a.R}
    (hφ : X.map φ A.point = u.app a.R a.point)
    (hψ : X.map ψ A.point = c.app a.R a.point) {f : Fin dimension → a.R}
    (hf : f = (φ ∘ A.coordinate : Fin dimension → a.R) - (ψ ∘ A.coordinate : Fin dimension → a.R))
    (ν : a.R ⟶ sqZeroExt.obj (⟨a.R, Fin dimension⟩ : HodgeTest E))
    (ν_fst : Function.LeftInverse TrivSqZeroExt.fst ν)
    {Q : Matrix (Fin dimension) (Fin dimension) E}
    (hQ_tan : ∀ (v : W.obj (of E (DualNumber E)))
      (α γ : A.R ⟶ (restrictAlg k E).obj (of E (DualNumber E))),
      W.map SqZeroExt.fst v = W.map ζ a.point → X.map α A.point = u.app (of E (DualNumber E)) v →
        X.map γ A.point = c.app (of E (DualNumber E)) v →
          t • (fun i : Fin dimension ↦ (α (A.coordinate i)).snd) -
              (fun i : Fin dimension ↦ (γ (A.coordinate i)).snd) =
            Q.mulVec ((fun i : Fin dimension ↦ (α (A.coordinate i)).snd) -
              (fun i : Fin dimension ↦ (γ (A.coordinate i)).snd)))
    (i j : Fin dimension) :
    ζ (t • (ν (φ (A.coordinate i))).snd j - (ν (ψ (A.coordinate i))).snd j -
      ∑ l : Fin dimension, Q.map (algebraMap E a.R) i l * (ν (f l)).snd j) = 0 := by
  -- Apply `hQ_tan` to the `j`-th coordinate tangent vector `ν ≫ μ` at `w`.
  let P : HodgeTest E := ⟨a.R, Fin dimension⟩
  let μ := (withIndex _ ⋙ sqZeroExt).map ζ ≫ ofHom (TrivSqZeroExt.map (.proj j))
  have μ_snd (x : sqZeroExt.obj P) : (μ x).2 = ζ (x.snd j) := zero_add _
  have h_base : W.map SqZeroExt.fst (W.map (ν ≫ μ) a.point) = W.map ζ a.point := by
    refine (W.map_comp_apply (_ ≫ μ) ..).symm.trans ?_
    congr with x
    exact (add_zero _).trans (congrArg ζ (ν_fst x))
  have h_tan := congrFun (hQ_tan _ (φ ≫ (restrictAlg k E).map (ν ≫ μ))
    (ψ ≫ (restrictAlg k E).map (ν ≫ μ)) h_base
    (map_chart_point hφ (ν ≫ μ)) (map_chart_point hψ (ν ≫ μ))) i
  -- `using!` lets `simpa` unfold `P`, `μ` and the components of `TrivSqZeroExt.map`.
  simpa [sub_eq_zero, ← μ_snd, hf, P] using! h_tan

omit [CharZero k] in
private lemma symbolClass_baseChange {E : Type} [Field E] [Algebra k E] {degree : ℕ} :
    (symbolClass (k := k) (d := degree)).baseChange (k := E) = symbolClass := by
  refine witnessed.pull_cocycleClass exists_jouanolouRel_of_unimodular
    exists_jouanolouRel_of_unimodular _ (𝟙 _) { app _ := ↾Prod.snd } ?_ ?_ ?_
  all_goals tauto

omit [CharZero k] in
private lemma map_scaledGraph_localSymbol [IsSepFunctor X] {E : Type} {dimension : ℕ}
    [Field E] [Algebra k E] {W : CommAlg E ⥤ Type 1} {u c : W ⟶ restrictAlg k E ⋙ X}
    {s : Finset (W.obj (of E E))} {t m : E} {δ : HodgeH (relFreeAb (offDiagonal X)) dimension}
    {A : EtaleChart dimension X} {O : Subfunctor (X ⊗ X)} (hO : IsOpenSub O)
    (localSymbol : ∀ (B : CommAlg k), ∀ p ∈ O B, ∃ φ ψ, X.map φ A.point = p.1 ∧
      X.map ψ A.point = p.2 ∧ IsLocalSymbol δ p (fun _ x ↦ x.1 = x.2)
        (fun i ↦ φ (A.coordinate i) - ψ (A.coordinate i)) 1)
    (hs : IsCoincidenceSet u c s)
    {a : EtaleChart dimension W} {ζ : a.R ⟶ of E E}
    (ha_O : a.point ∈
      ((O.whisker (restrictAlg k E)).preimage (CartesianMonoidalCategory.lift u c)).obj a.R)
    {φ ψ : A.R ⟶ (restrictAlg k E).obj a.R}
    (hφ : X.map φ A.point = u.app a.R a.point)
    (hψ : X.map ψ A.point = c.app a.R a.point) {f : Fin dimension → a.R}
    (hf : f = (φ ∘ A.coordinate : Fin dimension → a.R) - (ψ ∘ A.coordinate : Fin dimension → a.R))
    (ker_le : ker ζ.hom.toRingHom ≤ span (.range f))
    (f_cut : CutsOutLocus W (ComesFromPoints {W.map ζ a.point}) a.point f)
    (V_le : (offPoints {W.map ζ a.point}).preimage (pointMap a.point) ≤
      (offPoints (s : Set (W.obj (of E E)))).preimage (pointMap a.point))
    {Q : Matrix (Fin dimension) (Fin dimension) E} (hQ_det : Q.det = m)
    (hQ_tan : ∀ (v : W.obj (of E (DualNumber E)))
      (α γ : A.R ⟶ (restrictAlg k E).obj (of E (DualNumber E))),
      W.map SqZeroExt.fst v = W.map ζ a.point → X.map α A.point = u.app (of E (DualNumber E)) v →
        X.map γ A.point = c.app (of E (DualNumber E)) v →
          t • (fun i : Fin dimension ↦ (α (A.coordinate i)).snd) -
              (fun i : Fin dimension ↦ (γ (A.coordinate i)).snd) =
            Q.mulVec ((fun i : Fin dimension ↦ (α (A.coordinate i)).snd) -
              (fun i : Fin dimension ↦ (γ (A.coordinate i)).snd))) :
    HodgeH.map (relFreeAb.map (pointMap a.point) V_le)
        (pullDiagonalClass u c s t hs δ) =
      m • HodgeH.map (relFreeAb.map (U := unimodular) (pointMap (A := a.R) ⟨f⟩)
        f_cut.preimage_fieldLocus_not.le) symbolClass := by
  let r : CommAlg E ⥤ CommAlg k := restrictAlg k E
  let q : sqZeroExt ⋙ relFreeAb (offPoints (s : Set (W.obj (of E E)))) ⟶
      sqZeroExt ⋙ r ⋙ relFreeAb (offDiagonal X) := diagonalGraphMap u c s t hs
  let V := (offPoints {W.map ζ a.point}).preimage (pointMap a.point)
  -- The two classes on the chart are compared at its universal point
  -- `ν : a.R → a.R ⊕ a.R ^ dimension`: pull-back along `e` is injective on
  -- cohomology.
  obtain ⟨ν, ν_fst, hν⟩ := a.isCohomEquiv_univPoint
  obtain ⟨h_unit, h_eqv⟩ := hν f_cut.preimage_fieldLocus_not
  refine (h_eqv dimension).injective ?_
  let P : HodgeTest E := ⟨a.R, Fin dimension⟩
  let e : relFreeAb (someUnitLocus (c := P) f) ⟶ sqZeroExt ⋙ relFreeAb V :=
    (relFreeAb.map (𝟙 _) h_unit ≫
      relFreeAb.map (U := V.whisker sqZeroExt) (pointMap ⟨ν⟩) le_rfl :)
  let ρ := relFreeAb.map (U := offPoints s) (pointMap a.point) V_le
  let τ := relFreeAb.map (U := unimodular) (pointMap (A := a.R) ⟨f⟩)
    f_cut.preimage_fieldLocus_not.le
  -- At the image `y` of the universal point, `δ` is the symbol of `F`, which lifts `f`.
  let S : CommAlg k := r.obj (sqZeroExt.obj P)
  let y : (X ⊗ X).obj S := (scaledGraph t u c).app P (W.map ν a.point)
  let φ' : A.R ⟶ S := (φ ≫ r.map ν) ≫ r.map ((scaleModule t sqZeroExt).app P)
  let ψ' : A.R ⟶ S := ψ ≫ r.map ν
  let F : Fin dimension → S := fun i ↦ φ' (A.coordinate i) - ψ' (A.coordinate i)
  have hy_O : y ∈ O.obj S :=
    preimage_lift_le_preimage_scaledGraph (X := restrictAlg k E ⋙ X)
      hO.whisker_restrictAlg t u c _ (Subfunctor.map _ ν ha_O)
  have local_at_y : IsLocalSymbol δ y (fun _ x ↦ x.1 = x.2) F 1 := by
    obtain ⟨φ₀, ψ₀, eq₁, eq₂, symb⟩ := localSymbol S y hy_O
    have eqφ : φ' = φ₀ := A.injective _ ((map_chart_point (map_chart_point hφ _) _).trans eq₁.symm)
    have eqψ : ψ' = ψ₀ := A.injective _ ((map_chart_point hψ _).trans eq₂.symm)
    simpa only [F, eqφ, eqψ] using symb
  obtain ⟨F_cut, h_refl, δ_eq⟩ := local_at_y
  have F_fst (i : Fin dimension) : TrivSqZeroExt.fst (F i) = f i := by
    rw [hf]
    exact congrArg₂ Sub.sub (ν_fst (φ (A.coordinate i))) (ν_fst (ψ (A.coordinate i)))
  let V' := (offDiagonal X).preimage (pointMap y)
  have unit_le : someUnitLocus (c := P) f ≤
      ((V'.whisker r).whisker sqZeroExt).preimage (pointMap (A := P) ⟨𝟙 S⟩) := by
    intro C σ ⟨i, hi⟩
    rw [← F_fst i] at hi
    exact F_cut.preimage_fieldLocus_not.ge _
      (projSpace.span_eq_top_of_isUnit i (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 hi))
  let β : relFreeAb (someUnitLocus (c := P) f) ⟶ sqZeroExt ⋙ r ⋙ relFreeAb V' :=
    (relFreeAb.map _ unit_le :)
  let γ := relFreeAb.map (U := offDiagonal X) (pointMap y) h_refl
  let γ' := relFreeAb.map (U := unimodular) (pointMap (A := S) ⟨F⟩)
    F_cut.preimage_fieldLocus_not.le
  have h_square : (e ≫ sqZeroExt.whiskerLeft ρ) ≫ q =
      β ≫ sqZeroExt.whiskerLeft (r.whiskerLeft γ) := by
    refine relFreeAb.hom_ext fun C σ ↦ congrArg (relFreeAb.mk _) ?_
    exact (congrArg _ (W.map_comp_apply ν (sqZeroExt.map σ.down) a.point)).trans
      ((scaledGraph t u c).naturality_apply σ.down (W.map ν a.point))
  have δ_bc : HodgeH.map (r.whiskerLeft γ) δ.baseChange =
      HodgeH.map (r.whiskerLeft γ') symbolClass :=
    calc _ = HodgeH.baseChange (k := E) (δ.map γ) := (HodgeH.baseChange_map ..).symm
      _ = HodgeH.baseChange (symbolClass.map γ') := congrArg _ (δ_eq.trans (one_smul ..))
      _ = _ := (HodgeH.baseChange_map ..).trans (congrArg _ symbolClass_baseChange)
  -- The transformation law: `F = (f, t du - dc)`, `ν ∘ f = (f, du - dc)`, and modulo `f` the
  -- second components are related by `Q`, whose determinant is `m`.
  have h_symbol : H.map _ (β ≫ sqZeroExt.whiskerLeft (r.whiskerLeft γ')) dimension symbolClass =
      m • H.map _ (e ≫ sqZeroExt.whiskerLeft τ) dimension symbolClass := by
    refine symbolClass_transformation (f := F) (g := fun l ↦ ν (f l)) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (funext F_fst) 1 (Q.map (algebraMap ..)) _ ?_ (fun i j ↦ ker_le ?_) ?_
    · rw [Matrix.one_mulVec]
      exact funext fun l ↦ (ν_fst (f l)).symm
    · change ζ (t • (ν _).snd j - (ν _).snd j - _) = 0
      exact apply_tangent_sub_sum_eq_zero hφ hψ hf ν ν_fst hQ_tan i j
    · simp [← hQ_det, map_det]
  calc H.map _ e dimension (HodgeH.map ρ (H.map _ q dimension δ.baseChange))
    _ = H.map _ ((e ≫ sqZeroExt.whiskerLeft ρ) ≫ q) dimension δ.baseChange :=
      (map_comp ..).symm.trans (map_comp ..).symm
    _ = H.map _ (β ≫ sqZeroExt.whiskerLeft (r.whiskerLeft γ)) dimension δ.baseChange := by
      rw [h_square]
    _ = H.map _ (β ≫ sqZeroExt.whiskerLeft (r.whiskerLeft γ')) dimension symbolClass :=
      (map_comp ..).trans ((congrArg _ δ_bc).trans (map_comp ..).symm)
    _ = m • H.map _ (e ≫ sqZeroExt.whiskerLeft τ) dimension symbolClass := h_symbol
    _ = H.map _ e dimension (m • HodgeH.map τ symbolClass) :=
      (congrArg _ (map_comp ..)).trans (map_push ..).symm

omit [CharZero k] in
private lemma diagonal_point_sum [IsSepFunctor X] {E : Type} {dimension : ℕ}
    [Field E] [Algebra k E] {W : CommAlg E ⥤ Type 1} [IsSepFunctor W]
    [IsChartCovered dimension W] (u c : W ⟶ restrictAlg k E ⋙ X)
    (s : Finset (W.obj (of E E))) (t : E) (n : W.obj (of E E) → E)
    (hs' : IsCoincidenceSet u c s) (hJ : ∀ w ∈ s, HasJacobianRatio u c dimension t (n w) w)
    (δ : HodgeH (relFreeAb (offDiagonal X)) dimension)
    (hδ : ∀ K (z : X.obj K), IsField K.carrier →
      ∃ (a : EtaleChart dimension X) (O : Subfunctor (X ⊗ X)), IsOpenSub O ∧
      (z, z) ∈ O K ∧ ∀ B, ∀ p ∈ O B, ∃ φ ψ, X.map φ a.point = p.1 ∧
      X.map ψ a.point = p.2 ∧ IsLocalSymbol δ p (fun _ x ↦ x.1 = x.2)
        (fun i ↦ φ (a.coordinate i) - ψ (a.coordinate i)) 1) :
    IsPointSum s n (pullDiagonalClass u c s t hs' δ) := by
  have hr := hs'.1
  have h := hs'.2.1
  have hs := hs'.2.2
  refine fun w hw ↦ (hδ _ (c _ w) (toIsField E)).elim fun A ⟨O, hO, hw', L⟩ ↦ ?_
  obtain ⟨⟨Q, hQ, hT⟩, a, ⟨⟨ζ : _ ⟶ _⟩, rfl⟩, ha, v⟩ := hJ w hw A (by have := L _ _ hw'; tauto),
    ((hO.whisker_restrictAlg.preimage (lift u c :)).inf (isOpenSub_offPoints (s :=
    s \ {w}))).exists_chart_le (toIsField E)
    ⟨congr(($(h w hw), _)) ▸ hw', by simp [mem_offPoints_iff, toIsField, ComesFromPoints]⟩
  obtain ⟨φ, ψ, hφ, hψ, Z, -⟩ := L _ _ ha
  let f := (φ ∘ A.coordinate : _ → a.R) - by exact ψ ∘ A.coordinate
  have Z {C} (α : a.R ⟶ C) : span _ ≤ ker α.hom.toRingHom ↔ _ := (Z ..).trans (eq_comm.trans
    ((c.naturality_apply α a.point).congr (u.naturality_apply α a.point) :).symm)
  obtain ⟨b, o, hb⟩ := exists_mem_colon_of_tangent rfl ((Z ζ).2 (by tauto)) fun p _ l r ↦
    congr(($(a.eq_comp_of_map_point_eq _ (hr _ ((Z _).1 l))) r).2)
  have hk := by simpa using (map_eq_top_iff_fields _ (𝟙 _)).2 fun K κ i l ↦ v K κ i ((hs
    K i _ ((Z _).1 (le_colon.trans l))).imp fun z ⟨m, e⟩ ↦ ⟨⟨m, fun q ↦ hb (by
    simpa [a.eq_comp_of_map_point_eq _ (q ▸ e), i.nontrivial] using l o)⟩, e⟩)
  have D : CutsOutLocus W (ComesFromPoints {W.map ζ a.point}) a.point f :=
    fun C α ↦ ⟨(by simp [ComesFromPoints, eq_comp_structureMap_of_ker_le <| hk.trans ·]), by
      intro local_point
      have point_eq : W.map α a.point = W.map structureMap (W.map ζ a.point) := by
        simpa [ComesFromPoints] using local_point
      have eqα := a.eq_comp_of_map_point_eq structureMap point_eq
      apply (Z α).2
      rw [eqα, W.map_comp_apply]
      have at_point := h (W.map ζ a.point) hw
      exact (c.naturality_apply structureMap (W.map ζ a.point)).trans
        ((congrArg (X.map ((restrictAlg k E).map structureMap)) at_point).trans
          (u.naturality_apply structureMap (W.map ζ a.point)).symm)⟩
  have V_le : (offPoints {W.map ζ a.point}).preimage (pointMap a.point) ≤
      (offPoints (s : Set (W.obj (of E E)))).preimage (pointMap a.point) :=
    fun C p l K κ hK ⟨z, hz, e⟩ ↦ (offPoints _).map _ v K κ hK
      ⟨z, ⟨hz, (l K κ hK ⟨z, ·, e⟩)⟩, e⟩
  exact ⟨a, f, ⟨_, rfl⟩, D, V_le,
    map_scaledGraph_localSymbol hO L hs' ha hφ hψ rfl hk D V_le hQ hT⟩

omit [CharZero k] in
/-- Fixed point formula: X with an atlas of dimension d has δ in Hdg^d(X × X) such that for E
over k, W separated and covered by charts, u, c: W → X_E with finite reduced coincidence set
s and ratios n_w as in `HasJacobianRatio`, (u s_t, c)^*δ = ∑_{w∈s} n_w cl(w).

Known result: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols). -/
lemma exists_diagonal_local_terms {d} (hX : HasAtlas d X) :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d,
      ∀ {E : Type} [Field E] [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1}
        [IsSepFunctor W] [IsChartCovered d W] (u c : W ⟶ restrictAlg k E ⋙ X)
        (s : Finset (W.obj (of E E))) (t : E) (n : W.obj (of E E) → E),
        IsCoincidenceSet u c s → (∀ w ∈ s, HasJacobianRatio u c d t (n w) w) →
          (∃ ξ : HodgeH (relFreeAb (offPoints s)) d, IsPointSum s n ξ) ∧
          H.map hodgeCoeff (freeAb.map (scaledGraph t u c)) d δ.baseChange =
            ∑ w ∈ s, n w • pointClass d w := by
  let _ : IsSepFunctor X := hX.toIsSepFunctor
  obtain ⟨δ, hδ⟩ := exists_diagonal_class hX
  let diagonal : HodgeH (freeAb.obj (X ⊗ X)) d := HodgeH.map (relFreeAb.π (offDiagonal X)) δ
  refine ⟨diagonal, ?_⟩
  intro E _ _ _ W _ _ u c s t n hs' hJ
  let r : CommAlg E ⥤ CommAlg k := restrictAlg k E
  suffices localSum : IsPointSum s n (pullDiagonalClass u c s t hs' δ) by
    refine ⟨⟨_, localSum⟩, ?_⟩
    rw [← localSum.map_eq_sum_pointClass rfl]
    have forget := HodgeH.baseChange_map (k := E) (relFreeAb.π (offDiagonal X)) δ
    change H.map hodgeCoeff (freeAb.map (scaledGraph t u c)) d
      (HodgeH.map (relFreeAb.π (offDiagonal X)) δ).baseChange = _
    rw [forget]
    erw [← map_comp, eq_comm, ← map_comp]
    rfl
  exact diagonal_point_sum u c s t n hs' hJ δ hδ

variable [HasAtlas d X]

lemma exists_diagonal_pointClass : ∃ δ, ∀ z, (∃ ξ : HodgeH (_root_.GRH.relFreeAb (offPoints {z})) d,
  IsPointSum {z} 1 ξ) ∧ .map (freeAb.map (lift (constMap z) (𝟙 X))) δ = pointClass d z ∧
  ∀ {W} [IsSepFunctor W] [IsChartCovered d W] (u : W ⟶ X) s, IsCoincidenceSet (constMap z) u
  s → .map (freeAb.map u) (pointClass d z) = ∑ w ∈ s, pointClass d w := by
  obtain ⟨δ, hδ⟩ := exists_diagonal_local_terms (d := d) ‹HasAtlas d X›
  refine ⟨δ.baseChange, fun z ↦ ?_⟩
  -- The fixed point formula for the constant map `constMap z` with `t = 1`: all ratios are `1`.
  have formula {W : CommAlg k ⥤ Type 1} [IsSepFunctor W] [IsChartCovered d W] (u : W ⟶ X)
      (s : Finset (W.obj (of k k))) (hs : IsCoincidenceSet (constMap z) u s) :
      (∃ ξ : HodgeH (relFreeAb (offPoints s)) d, IsPointSum (X := W) s 1 ξ) ∧
        H.map _ (freeAb.map (scaledGraph 1 (constMap z) u)) d (δ.baseChange (k := k)) =
          ∑ w ∈ s, pointClass d w := by
    -- The identity matrix has determinant `1` and relates `du - dc` to itself.
    have ratio_one (w : W.obj (of k k)) : HasJacobianRatio (E := k) (constMap z) u d 1 1 w :=
      fun A _ ↦ ⟨1, Matrix.det_one, fun v α γ _ _ _ ↦ by rw [one_smul, Matrix.one_mulVec]⟩
    obtain ⟨h_pts, h_sum⟩ := hδ (E := k) (constMap z) u s 1 1 hs fun w _ ↦ ratio_one w
    exact ⟨h_pts, h_sum.trans (Finset.sum_congr rfl fun w _ ↦ one_smul _ _)⟩
  -- For `u = 𝟙 X` the only coincidence is `z`.
  have coin_id : IsCoincidenceSet (constMap z) (𝟙 X) {z} := by
    refine ⟨?_, by simp [constMap]⟩
    rintro _ (rfl : _ = X.map structureMap z)
    exact (map_map_structureMap ..).symm
  obtain ⟨h_pts, h_cl⟩ := formula (𝟙 X) {z} coin_id
  rw [Finset.sum_singleton] at h_cl
  rw [Finset.coe_singleton] at h_pts
  refine ⟨h_pts, h_cl, ?_⟩
  intro W hW_sep hW_cov u s hs
  -- Pull the formula for `𝟙 X` back along `u`.
  have pr_comp : sqZeroExt.whiskerLeft (freeAb.map u) ≫
      freeAb.map (scaledGraph 1 (constMap z) (𝟙 X)) = freeAb.map (scaledGraph 1 (constMap z) u) :=
    freeAb.hom_ext (Y := _ ⋙ _)
  rw [← (formula u s hs).2, ← h_cl, ← pr_comp]
  exact (map_comp ..).symm

/-- If X has an atlas of dimension d and the k-points z, z' take the same value under every map
from X to the affine line, then cl(z) = cl(z') in Hdg^d(X). -/
lemma pointClass_eq_of_functions_eq {z z'} (e : ∀ g : X ⟶ affineSpace k 1, (g _ z).down 0 =
  (g _ z').down 0) : pointClass d z = pointClass d z' := by
  repeat rw [← (exists_diagonal_pointClass.choose_spec _).2.1]
  apply AddMonoidHom.eqOn_closureM _ (kunneth _)
  rintro _ ⟨a, n, h, x, y, rfl⟩
  have ⟨_, r⟩ := @projective_and_eval_bijective _ _ (@sqZeroExt k _ ⋙ 𝟙_ _) hodgeCoeff ⟨_, Empty⟩ ⟨⟩
    fun _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ _ ↦ congrArg _ (hom_ext (by ext) nofun), fun _ ↦ ⟨⟨structureMap, 0⟩, rfl⟩⟩
  repeat erw [← map_comp, cup_map _ x y h (freeAb.map (sqZeroExt.whiskerLeft (constMap _))) (𝟙 _)
    (γ' := freeAb.map (λ_ _).inv ≫ freeAb.prod (_ ⋙ 𝟙_ _) (_ ⋙ X)) freeAb.hom_ext]
  congr 2; cases a <;> [rw [← x.mk₀_homEquiv₀_apply]; subsingleton]
  repeat erw [H.map, Abelian.Ext.bilinearComp_apply_apply, Abelian.Ext.mk₀_comp_mk₀]
  exact congrArg _ (r.1 (ULift.down_injective (formBasis.ext_elem fun i ↦
    e (freeAb.homEquiv X _ ((𝟭 _).whiskerRight (H := _ ⋙ sqZeroExt) ⟨fun _ ↦
    ofHom (TrivSqZeroExt.inlAlgHom ..), by intros; ext; exact TrivSqZeroExt.ext rfl (by ext ⟨⟩)⟩
    (freeAb X) ≫ (withIndex _).whiskerLeft (Abelian.Ext.homEquiv₀ x)) ≫ ⟨fun A ↦ ↾(⟨fun _ ↦
    formBasis.repr ·.down i⟩), by intros; ext; congrm ⟨fun _ ↦ $(repr_withIndex_map ..)⟩⟩))))

end GRH
