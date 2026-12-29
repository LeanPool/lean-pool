/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.Uniformisation.ModelAlongArc

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `exists_isAbelianScheme` adapts `AlgebraicGeometry.Smooth.of_smooth_fiberToSpecResidueField` from
-- `Mathlib/AlgebraicGeometry/Morphisms/SmoothFiber.lean`.

/-! Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Closure of theta points is an abelian scheme with action and theta structure. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  ThetaObject Obj LineBundle PointFn AddObj Scheme ThetaTorus PeriodMap Category Over Spec
  IsLocalRing Fint
attribute [local simp] pullback.lift_fst pullback.lift_snd IsHomogCoords.pull_iff paddingTuple
  doubledCoeffs thetaProduct pull_pi coordSection
  landsIn_iInf AddChar.map_add_eq_mul Finset.prod_ne_zero_iff Int.cast_smul_eq_zsmul funext_iff
attribute [-simp] map_smul
variable {V ι κ : Type} [FinComplexSpace V] {S} [IsReduced S] [IsLocallyNoetherian S] [Finite ι]
  {η : κ → _} (j : ι → κ) (hη : @IsDenseFamily ι S (η <| j ·))

omit [Finite ι] in
lemma LineBundle.IsHomogCoords.pi {K X t V} [Fintype K] {M : K → LineBundle X ι} {θ : ι →
  V → ℂ} {w : K → V} (h : ∀ l, (M l).IsHomogCoords (A := ⟨ℂ⟩) t (θ · (w l))) :
  (LineBundle.pi M).IsHomogCoords t fun μ ↦ ∏ l, θ (μ l) (w l) := by simp_all [IsHomogCoords]

include hη

/-- Let A be flat and proper over S with reduced closed fibres, with maps e_i: V → A(ℂ) dense in
reduced fibres over dense points. If addition, zero and an O-action on V extend to morphisms
of A, then A is an abelian scheme with O-action. -/
lemma exists_isAbelianScheme {O A} [CommRing O] {e : ∀ i, V → (Over.mk (η i) ⟶ A)} (he : ∀ i,
  IsSeparatingFamily fun v ↦
  (lift (e i v) (𝟙 _)).left) (s : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left) [Flat A.hom]
  [IsProper A.hom] (red : AllSpecializeTo S fun t ↦ IsReduced (pullback A.hom t)) {f : O → _} {F :
  κ → O →+* V →L[ℂ] V} (q : ∀ d i z, e i z ≫ f d = e i (F i d z)) m o (hm : ∀ i y z, e i (y + z) =
  lift (e i y) (e i z) ≫ m) (ho : ∀ i, toUnit _ ≫ o = e i 0) : ∃ (_ : IsAbelianScheme A) (_ :
  ModuleObj O A) (ε : ∀ _, V →+ _), e = (ε · ·) ∧ ∀ c i z, c • e i z = e i (F i c z) := by
  obtain ⟨t, _ : Flat (A ⊗ A).hom⟩ := s.prod hη s.1 (he ·.1), Flat.comp (pullback.fst ..) _
  have := t.prod hη s.1 (he ·.1.1)
  refine let _ : AddObj A := { AddGrpObj.mk (toAddMonObj := ⟨o, m, (λ_ A).inv_comp_eq_id.1 (?_ :
      lift (toUnit A) (𝟙 A) ≫ _ = _), (ρ_ A).inv_comp_eq_id.1 (?_ : lift (𝟙 A) (toUnit A) ≫ _ = _),
      (α_ A A A).inv_comp_eq.1 ?_⟩) (f (-1)) ?_ ?_ with add_comm := ?_ }
    let _ := @ModuleObj.mk _ O _ A _ (fun T ↦ @.ofMinimalAxioms _ _ _ _ ⟨flip (· ≫ f ·)⟩
      (have := isAdditive_of_universal (f := f ·) ?_; (add_comp · · _)) (fun _ _ ↦
      (· ≫= ?_ |>.trans (comp_add ..)))
      (fun _ _ ↦ (· ≫= (?_ : _ = _ ≫ _))) (· ≫= (?_ : _ = 𝟙 A))) fun _ _ _ ↦ (assoc ..).symm
    ⟨.mk (toSmooth := open HasRingHomProperty RingHom MorphismProperty Hom Pullback in
    smoothLocus_eq_top_iff.1 (top_unique fun y _ ↦ have ⟨k, _, _, t, a, H⟩ := red (A.hom y)
      have ⟨⟨x, b, a⟩, U', u, n⟩ :=
        And.intro ((isClosedMap _).specializingMap a) (exists_isAffineOpen_landsIn t)
      let ⟨W, v, m, e⟩ := exists_isAffineOpen_mem_and_subset ((mem_preimage _).2 (a ▸ n ⟨⟩))
      let := (appLE _ U' W e).hom'.toAlgebra
      b.mem_open (smoothLocus _).is_open' ((formallySmooth_stalkMap_iff U' u W v e m).2
        (@.of_formallySmooth_fiber _ _ _ _ _ (flat_appLE _ u v _) (finitePresentation_appLE _ u v _)
        _ _ _ _ ⟨rfl⟩ (smooth_algebraMap.1 (Spec_iff.1 (of_isPullback (.paste_horiz (.of_horiz_isIso
        ⟨(fiberToSpecResidueFieldIso ..).inv.w⟩) (isPullback_fiberToSpecResidueField_of_isPullback
        (.of_horiz_isIso_mono ⟨id_comp _⟩) (Spec.map _ _))) (by
      erw [← Hom.comp_apply, u.SpecMap_appLE_fromSpec _ v, Hom.comp_apply, v.fromSpec_primeIdealOf,
        a]
      exact instDescendsAlongSchemeSmoothMinMorphismPropertySurjectiveFlatQuasiCompact.of_isPullback
        (isPullback_fiberToSpecResidueField_of_isPullback (.paste_vert (.of_hasPullback ..)
        (.of_hasPullback _ t)) (id (closedPoint k))).flip (by and_intros <;> infer_instance)
        (of_isPullback (.of_hasPullback ..) (comp_mem _ _ _ inferInstance ((pullbackAddObj
        t).of_chart _ (Opens.ι _) ((pullback.snd _ t).dense_smoothLocus_of_perfectField
        |>.nonempty_iff.2 (exists_preimage_pullback x _ a).nonempty).to_subtype (by
        simp [← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq])))))))).formallySmooth))))
    fun m hm ↦ m.cast_smul_eq_nsmul O (𝟙 A) ▸ s.2.surjective _ _ fun z ↦ congr($(q m _ ((m⁻¹
    : ℂ) • z.2)).left).trans (by simp [← smul_assoc, hm]), ‹_›, (.mk' _ <| hm ·), rfl, q⟩
  all_goals apply IsSeparatingFamily.hom_ext ‹_›
  all_goals simp +zetaDelta [← hm, q, ← assoc, Hom.add_def, AddMonObj.add]
  all_goals grind

omit hη [IsReduced S] [IsLocallyNoetherian S] in
private lemma riemann_coefficient_identity {E : Type} [Field E] [CMBase E] {D : PEL E}
    {R : CommRingCat} (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.T : R))
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ i, ThetaTorus D (g i) (ℓ i) V} (L : LineBundle S D.T)
    (hcoords : ∀ i, L.IsHomogCoords (η i) ((x i).thetaCoord · 0))
    {K : Type} [Fintype K] [Fintype D.T] {p q : Bool ⊕ K → 𝓞 E × 𝓞 E}
    (hp : IsRiemannTuple p D) (hq : IsRiemannTuple q D) (hq₀ : ∀ l, q (.inl l) = (1, 0))
    (μ : (Bool ⊕ K) ⊕ Bool ⊕ K → D.T) (o : D.T) (i : κ) (u v : V) :
    let y := ∑ l, star (p l).1 • μ (.inr l) -
      ∑ l, star (q (.inr l)).1 • μ (.inl (.inr l))
    let ν := Sum.elim (cond · (y - o) o) (μ ∘ .inl ∘ .inr)
    let τ : Γ(S, ⊤) :=
      ↑(hT.map (toSpecΓ R ≫ π.appTop).hom).unit⁻¹ * ↑(D.rTorsion.relIndex D.T).sqrt
    LandsIn (η i) ((L.mul L).opens (o, y - o) ⊓ ⊤) →
    ((L.mul L).transition (o, y - o) (μ (.inl (.inl true)), μ (.inl (.inl false))) *
      ofSection τ) _ (η i) *
      ∑ s, (x i).thetaProduct (doubledCoeffs q p)
        (Sum.elim (μ ∘ .inr - (·.1 • s) ∘ p) (ν + (·.1 • s) ∘ q)) u v =
      (x i).thetaProduct (doubledCoeffs p q) μ u v := by
  intro y ν τ lands
  have coordinates := (hcoords i).mul (hcoords i)
  have unit := (coordinates (o, y - o)).1.1 (landsIn_inf.1 lands).1
  have nonzero := mul_ne_zero_iff.1 unit.ne_zero
  have leftNonzero : (x i).thetaCoord o 0 ≠ 0 := nonzero.1
  have rightNonzero : (x i).thetaCoord (y - o) 0 ≠ 0 := nonzero.2
  have leftTransition := (hcoords i o).2 (μ (.inl (.inl true)))
    (isUnit_iff_ne_zero.2 nonzero.1)
  have rightTransition := (hcoords i (y - o)).2 (μ (.inl (.inl false)))
    (isUnit_iff_ne_zero.2 nonzero.2)
  have relation := (x i).riemann_relation (w := u) hp rfl hq (μ := μ ∘ .inr)
    (μ' := ν) (by simp [ν, y, hq₀]) v
  simp [τ, ofSection_eq, leftTransition, rightTransition, ν, hq₀, mul_assoc,
    ← by simpa [ν, hq₀, mul_assoc] using relation, mul_left_comm ((x i).thetaCoord o 0)⁻¹, field,
    leftNonzero, rightNonzero]

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
private lemma riemann_maps {E : Type} [Field E] [CMBase E] {D : PEL E}
    {R : CommRingCat} (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.T : R))
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ i, ThetaTorus D (g i) (ℓ i) V} (L : LineBundle S D.T) (hL : L.IsLinearSystem)
    (hTheta : ∀ i, L.IsHomogCoords (η i) ((x i).thetaCoord · 0))
    (charts : ∀ t s, ∃ o, ∀ (l k : D.T), l = 0 → l + k ∈ [o, -o, s - o] → t ∈ L.opens k)
    {K : Type} [Fintype K] [Finite D.T] (P : Bool → Bool ⊕ K → 𝓞 E × 𝓞 E)
    (hP : ∀ b, IsRiemannTuple (P b) D) (hHead : ∀ b l, P b (.inl l) = (1, 0))
    {A : Over S} {N : LineBundle A.left D.T} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (hCoords : ∀ i z, N.IsHomogCoords (e i z).left ((x i).thetaCoord · z))
    (separating : IsSeparatingFamily (fun a : (κ × V) × V ↦
      (lift (e a.1.1 a.2) (e a.1.1 a.1.2)).left))
    (ψ : 𝓞 E × 𝓞 E → (A ⊗ A ⟶ A))
    (hProjection : ∀ (a : (κ × V) × V) l,
      (N.pull (ψ (doubledCoeffs (P false) (P true) l)).left).IsHomogCoords
        (lift (e a.1.1 a.2) (e a.1.1 a.1.2)).left
        (fun k ↦ (x a.1.1).thetaCoord k
          ((x a.1.1).intAction (doubledCoeffs (P false) (P true) l).1 a.2 +
            (x a.1.1).intAction (doubledCoeffs (P false) (P true) l).2 a.1.2))) :
    ∃ d : A ⊗ A ⟶ ∏ᶜ (fun _ : (Bool ⊕ K) ⊕ Bool ⊕ K ↦ A),
      (∀ i (u v : V), lift (e i v) (e i u) ≫ d = Pi.lift fun l ↦
        e i ((x i).intAction (doubledCoeffs (P true) (P false) l).1 v +
          (x i).intAction (doubledCoeffs (P true) (P false) l).2 u)) ∧
      (LineBundle.pull
        (LineBundle.pi fun l ↦ N.pull (Pi.π (fun _ : (Bool ⊕ K) ⊕ Bool ⊕ K ↦ A) l).left)
        d.left).picClass =
        (LineBundle.pi fun l ↦ N.pull (ψ (doubledCoeffs (P false) (P true) l)).left).picClass := by
  let : Fintype D.T := Fintype.ofFinite _
  have : IsProper A.hom := hN.2.1
  obtain ⟨M, hM, hM_coords, hM_class⟩ := exists_isLinearSystem
    (J := ((Bool ⊕ K) ⊕ Bool ⊕ K) → D.T) (Q := D.T) (X := (κ × V) × V)
    (fun b (a : (κ × V) × V) μ ↦
      (x a.1.1).thetaProduct (doubledCoeffs (P b) (P !b)) μ a.1.2 a.2)
    separating (.pi fun l ↦ hN.1.pull (ψ (doubledCoeffs (P false) (P true) l)).left)
    (fun a ↦ .pi (hProjection a)) fun b μ t ↦ by
      let y := ∑ l, star (P b l).1 • μ (.inr l) -
        ∑ l, star (P (!b) (.inr l)).1 • μ (.inl (.inr l))
      obtain ⟨o, ho⟩ := charts ((A ⊗ A).hom t) y
      let ν := Sum.elim (cond · (y - o) o) (μ ∘ .inl ∘ .inr)
      let U : (A ⊗ A).left.Opens := (A ⊗ A).hom ⁻¹ᵁ ((L.mul L).opens (o, y - o) ⊓ ⊤)
      let τ : Γ(S, ⊤) := (hT.map (toSpecΓ R ≫ π.appTop).hom).unit⁻¹.val *
        ↑(D.rTorsion.relIndex D.T).sqrt
      have regular := ((hL.mul hL).1 (o, y - o) (μ (.inl (.inl true)),
        μ (.inl (.inl false)))).1.mul (isRegularOn_ofSection τ)
      refine ⟨U, ?_, fun q ↦ Sum.elim (μ ∘ .inr - (·.1 • q) ∘ P b) (ν + (·.1 • q) ∘ P !b),
        _, regular.pull (A ⊗ A).hom, ?_⟩
      · change (A ⊗ A).hom t ∈ (L.mul L).opens (o, y - o) ⊓ ⊤
        exact ⟨⟨ho 0 _ rfl (by simp), ho 0 _ rfl (by simp)⟩, ⟨⟩⟩
      · rintro ⟨⟨i, u⟩, v⟩ inside
        have base : (lift (e i v) (e i u)).left ≫ (A ⊗ A).hom = η i := Over.w _
        have lands : LandsIn (η i) ((L.mul L).opens (o, y - o) ⊓ ⊤) := by
          simpa only [U, landsIn_preimage, base] using inside
        have coefficients := riemann_coefficient_identity π hT L hTheta
          (hP b) (hP !b) (hHead !b) μ o i u v lands
        simpa only [PointFn.pull, base, Bool.not_not] using coefficients
  obtain ⟨d, point, pulls⟩ := separating.exists_map_of_coords hM
    (isProjEmbedding_pi _ (fun _ ↦ hN) (Pi.hom_ext _ _)) hM_coords fun z ↦ by
      exact .pi (t := (Pi.lift fun l ↦ e _ _).left) fun l ↦ by
        simpa [← comp_left] using hCoords z.1.1 _
  exact ⟨d, fun i u v ↦ point ⟨⟨i, u⟩, v⟩, pulls ▸ hM_class⟩

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
private lemma riemann_class_relation {E : Type} [Field E] [CMBase E] {D : PEL E}
    {A T : Over S} [AddObj A] [ModuleObj (𝓞 E) A] (c : Pic A.left)
    (a : Fin (D.r - 3) → 𝓞 E) (pad : 𝓞 E) (y z : T ⟶ A) :
    let P := paddingTuple a pad
    let Q := paddingTuple (1 : Fin (D.r - 3) → 𝓞 E) 0
    let ψ (pair : 𝓞 E × 𝓞 E) := pair.1 • fst A A + pair.2 • snd A A
    (∑ l, c.atPoint (lift y z ≫ ψ (doubledCoeffs P Q l)) =
      ∑ l, c.atPoint (lift y z ≫ ψ (doubledCoeffs Q P l))) →
    c.atPoint (pad • y + z) + c.atPoint (y - star pad • z) +
      ∑ l : Fin (D.r - 3), c.atPoint (a l • y) + c.atPoint (0 : T ⟶ A) =
      c.atPoint z + c.atPoint (-(star pad • z)) + c.atPoint y + (D.r - 3) • c.atPoint y := by
  intro P Q ψ relation
  simp [ψ, P, Q, doubledCoeffs, paddingTuple, comp_add, ← sub_eq_add_neg] at relation
  linear_combination (norm := abel) relation

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
private lemma class_laws_of_riemann_relation {E : Type} [Field E] [CMBase E] {D : PEL E}
    {A : Over S} [AddObj A]
    [ModuleObj (𝓞 E) A] {c : Pic A.left}
    (h_riemann : ∀ (a : Fin (D.r - 3) → 𝓞 E) (d : 𝓞 E),
      star d * d + 3 + ∑ l : Fin (D.r - 3),
        star (a l) * a l = D.r → ∀ (T : Over S) (y z : T ⟶ A),
        c.atPoint (d • y + z) + c.atPoint (y - star d • z) +
          ∑ l : Fin (D.r - 3), c.atPoint (a l • y) +
            c.atPoint (0 : T ⟶ A) =
          c.atPoint z + c.atPoint (-(star d • z)) + c.atPoint y + (D.r - 3) • c.atPoint
            y) :
    D.HasClassLaws c := by
  -- `a` and `b` are paddings of `1` and `β`.
  obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := D.exists_padding
  -- Subtract the relation at `(y, 0)` for a `d'` of the same norm: the padding terms cancel.
  have h_diff {a : Fin (D.r - 3) → 𝓞 E} {d' : 𝓞 E}
      (ha : star d' * d' + 3 + ∑ l : Fin (D.r - 3), star (a l) * a l = D.r)
        (d : 𝓞 E)
      (hd : star d * d = star d' * d') {T : Over S} (y z : T ⟶ A) :
      c.atPoint (d • y + z) + c.atPoint (y - star d • z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (d' • y) + c.atPoint y + c.atPoint z + c.atPoint (-(star d • z)) := by
    have h_at_zero : c.atPoint (d' • y) + c.atPoint y +
          ∑ l : Fin (D.r - 3), c.atPoint (a l • y) + c.atPoint (0 : T ⟶ A) =
        c.atPoint (0 : T ⟶ A) + c.atPoint (0 : T ⟶ A) + c.atPoint y + (D.r - 3) • c.atPoint
          y := by
      simpa only [add_zero, smul_zero, sub_zero, neg_zero] using h_riemann a d' ha T y 0
    linear_combination (norm := abel) h_riemann a d (by rw [hd, ha]) T y z - h_at_zero
  refine ⟨fun T y z ↦ ?_, fun T y z ↦ ⟨?_, ?_⟩⟩
  · -- The parallelogram law is the case `d = -1`, `d' = 1` at the point `(z, y)`.
    have h_par : c.atPoint (y - z) + c.atPoint (y + z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint z + c.atPoint z + c.atPoint y + c.atPoint y := by
      simpa [neg_add_eq_sub, add_comm z y] using h_diff ha (-1) (by simp) z y
    linear_combination (norm := abel) h_par
  · -- Take `d = β` at `(y, z)` and `d = 1` at `(y, z - β • z)`. As `star β = 1 - β`, both
    -- relations contain the point `y - (z - β • z)`.
    have h_β : c.atPoint (D.β • y + z) + c.atPoint (y - (z - D.β • z)) +
          2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (D.β • y) + c.atPoint y + c.atPoint z + c.atPoint (-(z - D.β • z)) := by
      simpa [D.star_beta, sub_smul] using h_diff hb D.β rfl y z
    have h_one : c.atPoint (y + (z - D.β • z)) + c.atPoint (y - (z - D.β • z)) +
          2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint y + c.atPoint y + c.atPoint (z - D.β • z) + c.atPoint (-(z - D.β • z)) := by
      simpa using h_diff ha 1 rfl y (z - D.β • z)
    simp only [Pic.pairing, sub_smul, one_smul]
    linear_combination (norm := abel) h_β - h_one
  · -- Take `d = -star β` at `(z, z)`: as `star β = 1 - β`, `-star β • z + z = β • z`.
    have h_ev : c.atPoint (D.β • z) + c.atPoint (z + D.β • z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (D.β • z) + c.atPoint z + c.atPoint z + c.atPoint (D.β • z) := by
      simpa [D.star_beta, sub_smul, add_comm z] using
        h_diff hb (-star D.β) (by simp [mul_comm]) z z
    rw [Pic.pairing, add_comm (D.β • z) z]
    linear_combination (norm := abel) -h_ev

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
private noncomputable def complexFibrePointMap {E : Type} [Field E]
    (A : Over S) [AddObj A] [ModuleObj (𝓞 E) A] (z : Spec ⟨ℂ⟩ ⟶ S) :
    (Over.mk z ⟶ A) →ₗ[𝓞 E] ComplexPoint ((Over.pullback z).obj A) :=
  ((isGroupBaseChange_counit (A := A) z).pointEquiv (T := 𝟙_ _)).symm.toLinearMap

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
private lemma uniformisation_fibre_of_theta_coords {E : Type} [Field E] [CMBase E]
    {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    (x : ThetaTorus D g ℓ V) {z : Spec ⟨ℂ⟩ ⟶ S}
    {A : Over S} [IsAbelianScheme A] [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.T}
    (hN : N.IsProjEmbedding A.hom) (w : N.picClass.ParallelogramLaw)
    {e : V →+ (Over.mk z ⟶ A)}
    (coords : ∀ v, N.IsHomogCoords (e v).left (x.thetaCoord · v))
    (separates : IsSeparatingFamily fun v : V ↦ (lift (e v) (𝟙 (Over.mk z))).left)
    (lattice : ∀ l ∈ x.periodLattice, e l = 0) (d : ℕ)
    (smooth : SmoothOfRelativeDimension d ((Over.pullback z).obj A).hom) :
    ∃ u : Uniformisation ((Over.pullback z).obj A) V,
      HasThetaCoords u.L (atGeneric u.expMap) (N.pull ((mapPullbackAdj z).counit A).left)
        x.B x.multiplier (flip x.thetaCoord) ∧
      u.expMap = .comp (complexFibrePointMap (E := E) A z) e ∧ u.L = x.periodLattice ∧
      d = abelianDim E D.Index := by
  have hp := isGroupBaseChange_counit (A := A) (O := 𝓞 E) z
  have H (u : Over.mk z ⟶ A) :
      (complexFibrePointMap (E := E) A z u).left = (lift u (𝟙 (Over.mk z))).left :=
    pullback.hom_ext (by simpa using! hp.isPullback.lift_fst ..)
      (by simpa using! (complexFibrePointMap (E := E) A z u).w)
  refine x.exists_uniformisation_of_dense d smooth (hN.of_isPullback hp.isPullback)
    ?_ (.comp (complexFibrePointMap (E := E) A z) e) ?_ ?_ ?_
  · simp [Pic.ParallelogramLaw, ↓hp.atPoint_picClass_pull, w _]
  · simpa [H] using separates
  · simp [H, coords]
  · simp +contextual [lattice]

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
private lemma exists_linear_level_map {E : Type} [Field E] [CMBase E] {D : PEL E}
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ i, ThetaTorus D (g i) (ℓ i) V}
    (separates : IsSeparatingFamily fun i ↦ (toUnit (Over.mk (η i))).left)
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A] [IsSeparated A.hom]
    {e : ∀ i, V →+ (Over.mk (η i) ⟶ A)}
    (he : ∀ (d : 𝓞 E) i v, d • e i v = e i ((x i).intAction d v))
    (lattice : ∀ i l, l ∈ (x i).periodLattice → e i l = 0)
    {σ : D.levelTorsion → (𝟙_ (Over S) ⟶ A)}
    (sections : ∀ l i, toUnit (Over.mk (η i)) ≫ σ l = e i ((x i).torsionLift l)) :
    ∃ ς : D.levelTorsion →ₗ[𝓞 E] (𝟙_ (Over S) ⟶ A), ⇑ς = σ := by
  have add (l m : D.levelTorsion) : σ (l + m) = σ l + σ m := by
    refine separates.hom_ext fun i ↦ sub_eq_zero.1 ?_
    simp only [sections, torsionLift, Submodule.coe_add, comp_add, ← map_add, ← map_sub]
    exact lattice i _ ⟨_, by simp, rfl⟩
  have smul (d : 𝓞 E) (l : D.levelTorsion) : σ (d • l) = d • σ l := by
    refine separates.hom_ext fun i ↦ sub_eq_zero.1 ?_
    simp only [sections, torsionLift, SetLike.val_smul, ModuleObj.comp_smul, he, intAction,
      RingHom.coe_comp, Function.comp_apply, IsPeriodMap.complexMul_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, ← toRealVectors_smul, ← map_sub]
    exact lattice i _ ⟨_, by simp, rfl⟩
  exact ⟨⟨⟨σ, add⟩, smul⟩, rfl⟩

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
private lemma theta_law_of_dense_coords {E : Type} [Field E] [CMBase E] {D : PEL E}
    {R : CommRingCat} (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.T : R))
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ i, ThetaTorus D (g i) (ℓ i) V}
    {c : D.levelTorsion → LineBundle S D.T} (hc : ∀ ω, (c ω).IsLinearSystem)
    (hx : ∀ i ω, (c ω).IsHomogCoords (η i) ((x i).thetaCoord · ((x i).torsionLift ω)))
    (cv : ∀ t s, ∃ o, ∀ (l : D.T) k, l + k ∈ [o, -o, s - o] →
      t ∈ (c ⟨l, D.T_le_levelTorsion l.property⟩).opens k)
    (s₀ : IsSeparatingFamily fun i ↦ (toUnit (Over.mk (η i))).left)
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.T}
    (hN : N.IsProjEmbedding A.hom) {e : ∀ i, V →+ (Over.mk (η i) ⟶ A)}
    (hl : ∀ i v, N.IsHomogCoords (e i v).left ((x i).thetaCoord · v))
    (s₁ : IsSeparatingFamily fun p : κ × V ↦ (e p.1 p.2).left)
    (σ : D.levelTorsion →ₗ[𝓞 E] (𝟙_ (Over S) ⟶ A))
    (hσ : ∀ l i, toUnit (Over.mk (η i)) ≫ σ l = e i ((x i).torsionLift l))
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec ⟨B⟩ ⟶ S)
    {T : Over (Spec ⟨B⟩)} [AddObj T] [ModuleObj (𝓞 E) T] {q}
    (h : IsGroupBaseChange t (B := T) q) :
    ∃ c, IsThetaStructure (D.lagrangian.addSubgroupOf _)
      (.comp (h.pullSection ∘ₗ σ) (AddSubgroup.inclusion D.T_le_levelTorsion))
      (hN.1.pull q.left) c := by
  have hn := hN.1
  have L i l k := by simpa [thetaShift_apply, ← eq_inv_mul_iff_mul_eq₀,
    ← PeriodMap.torsionLift.eq_1]
    using ((x i).thetaShift_thetaCoord (s := l) (frameTorsionClass_ratLift _) k)
  choose W r hr hW v using fun l m ↦ ((cv _ m).elim fun o H ↦ ⟨_, _, (((hc _).mul (hc 0)).1
    (-o - l, m - o) (m - o - l, -o)).1, landsIn_iff_mem.2 ⟨H l _ (by simp), H 0 _
    (by simp)⟩, by simp +contextual [hx .., sub_eq_add_neg, field, zero_add (_ : V) ▸ L ..]⟩ :
    ∃ W r, IsRegularOn r W ∧ LandsIn t W ∧ ∀ i, LandsIn (η i) W → r _ (η i) =
    (x i).bicharacter (torsionLift_mem ..) m)
  have F f g (h := by simp +contextual [v, bicharacter_neg_eq_swap]) (a : IsRegularOn f _ ∧
    IsRegularOn g (iInf W.uncurry) :=
    by simp +contextual [IsRegularOn, hr _ _ _]) := a.elim s₀.pointFn_ext h _ t (by simp [hW])
  refine ⟨fun s ↦ ⟨(r s · _ t), F _ 1, fun _ _ ↦ F _ (_ * _)⟩, fun s u ↦ F .., fun u s ↦
    exists_isSectionLift_coordSection _ _ fun l m B y a b ↦ ⟨⟨u.val • l - s, by
        simp [N.transition_self,
    landsIn_preimage.1 a, ↓H0_smul, smul_smul, AddChar.val_isUnit, IsUnit.map,
    -AddChar.coe_mk]⟩, fun j ↦ ?_⟩, fun s h ↦ H0_ext fun _ _ _ _ a ↦ s₁.pointFn_ext
    (hn.1 ..).1 (hn.1 ..).1 (by simp +contextual [hl .., thetaCoord_eq_of_mem_lagrangian _ s
    h]) _ _ a, by simpa using hT.map (preimage (t ≫ π)).hom,
    fun s h ↦ by simpa using! F (∑ l : D.lagrangian.addSubgroupOf D.T, r s l ^ 2) 0 (by
    simp +contextual only [tensorUnit_left, toUnit_left, mk_hom, landsIn_iInf, Prod.forall,
      Function.uncurry_apply_pair, Subtype.forall, Finset.sum_apply, Pi.pow_apply, v, Pi.zero_apply]
    exact fun i _ ↦ (((x i).bicharacter _ ^ 2).compAddMonoidHom
    (AddSubgroup.subtype _)).sum_eq_zero_iff_ne_zero.2
      (h ∘ (x i).mem_lagrangian_of_bicharacter_sq s ∘ DFunLike.congr_fun))⟩
  let f := translation (σ ⟨s, D.T_le_levelTorsion s.property⟩)
  have w := by simpa [f, ← h.translation_comp] using h.smul_id_comp u.val =≫ f.left
  have R m := ((hr s m).pull A.hom).mul (hn.1 l (u.val • (s + m))).1
  choose _ H using (x · |>.exists_thetaCoord_sign_smul u)
  simpa [↓H0_smul, ← hr _ _ _, hW, f, ← w, -comp_add] using! s₁.pointFn_ext ((R j).mono
    inf_le_left) (((R m).mul ((hn.1 ..).1.pull ((u.val • 𝟙 A) ≫ f).left)).mono inf_le_right) (by
    simp +contextual [v, hl .., L, H, ← comp_left, field, f, hσ, ← map_zsmul, ← map_add])
    _ (y ≫ q.left) (by simp [f, ← w, LandsIn.comp, hW, -comp_add]; tauto)

omit [IsLocallyNoetherian S] in
private lemma signature_of_complex_uniformisations {E : Type} [Field E] [CMBase E] {D : PEL E}
    {R : CommRingCat} {π : S ⟶ Spec R} {φ : 𝓞 E →+* R}
    (ho : ∀ i c, (preimage (η i ≫ π ≫ specMap φ)).hom c = Φ v₀ c.val)
    (hβ : IsUnit (φ (star D.β - D.β))) {g : κ → GL D.Index (𝔸f E)}
    {ℓ : κ → Matrix D.Index D.Index ℂ} {x : ∀ i, ThetaTorus D (g i) (ℓ i) V}
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    (dim : SmoothOfRelativeDimension (abelianDim E D.Index) A.hom)
    {e : ∀ i, V →+ (Over.mk (η i) ⟶ A)}
    (hA : ∀ (d : 𝓞 E) i z, d • e i z = e i ((x i).intAction d z))
    {u : ∀ i, Uniformisation ((Over.pullback (η i)).obj A) V}
    (t : ∀ i, (u i).expMap = .comp (complexFibrePointMap (E := E) A (η i)) (e i))
    (b : ℤ) {B : CommRingCat} (s : Spec B ⟶ S) [IsLocalRing B] :
    ∃ W z m, IsLieChart A (ι := Fin (abelianDim E D.Index)) s W z m ∧
      HasSignature (preimage (s ≫ π ≫ specMap φ)).hom (star D.β - b) (D.β - b) m :=
  Spec_stalkClosedPointTo_fromSpecStalk s ▸ by
    have hp i := isGroupBaseChange_counit (A := A) (O := 𝓞 E) (η i)
    simpa using (exists_isLieChart dim _).imp fun W ⟨z, m, J⟩ ↦ ⟨z, _,
      J rfl, .of_points (stalk_eq_zero_of_dense hη) (fun ⟨i, _, chart⟩ ↦
      (x (j i)).exists_std_equiv.elim fun ε he ↦
      ((u _).hasSignature_iff (F := (x (j i)).intAction) (by
        intro a w
        simpa only [t, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, ← hA] using!
          (complexFibrePointMap (E := E) A (η (j i))).map_smul a (e (j i) w)) (J chart) (hp _)
        (x (j i)).isPeriodMap.finrank_eq_abelianDim).2 (by
      use ε.symm ((1, 0), 0), ?_, ?_,
        Φ v₀ (star D.β.val - D.β) • .fst .. ∘ₗ .fst .. ∘ₗ ε.toLinearMap <;>
        simp +contextual [by simpa [← chart] using ho (j i),
          ← ε.injective.eq_iff, D.emb_beta_eq_of_ne,
          fun a z ↦ by simpa using congr($(he a) (ε z)), Prod.ext_iff, sub_mul, map_smul])) _
      (.map _ (by simpa [← assoc] using hβ.map (preimage
        (S.fromSpecStalk (s (closedPoint _)) ≫ π)).hom))⟩

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
unseal ThetaObject.groupScheme ThetaObject.toFamily in
private lemma exists_torusModel_of_fibre_uniformisation {E : Type} [Field E] [CMBase E]
    {D : PEL E} {b : S ⟶ Spec ⟨𝓞 E⟩} {X : ThetaFamily D S b} {z : Spec ⟨ℂ⟩ ⟶ S}
    {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V)
    (base : ∀ d, (preimage (z ≫ b)).hom d = Φ v₀ d.val)
    {e : V →+ (Over.mk z ⟶ X.A)} (action : ∀ (d : 𝓞 E) v, d • e v = e (x.intAction d v))
    (level : ∀ l, toUnit (Over.mk z) ≫ X.η l = e (x.torsionLift l))
    (u : Uniformisation ((Over.pullback z).obj X.A) V)
    (coords : HasThetaCoords u.L (atGeneric u.expMap)
      (X.N.pull ((mapPullbackAdj z).counit.app X.A).left) x.B x.multiplier (flip x.thetaCoord))
    (points : u.expMap = .comp (complexFibrePointMap (E := E) X.A z) e)
    (periods : u.L = x.periodLattice) :
    ∃ m : TorusModel (X := X) z x.toPeriodMap, m.θ = fun v k ↦ x.thetaCoord k v := by
  let L := complexFibrePointMap (E := E) X.A z
  refine ⟨⟨base, u, _, _, coords, ?_, ?_, periods⟩, rfl⟩
  · intro d v
    rw [points]
    change L (e (x.Q (cmEmbedding d.val • v))) = d • L (e (x.Q v))
    have vector : x.Q (cmEmbedding d.val • v) = x.intAction d (x.Q v) := by simp [intAction]
    rw [vector, ← action]
    exact L.map_smul d (e (x.Q v))
  · intro l
    rw [points]
    change L (toUnit (Over.mk z) ≫ X.η l) = L (e (x.torsionLift l))
    exact congrArg L (level l)

omit hη [Finite ι] [IsReduced S] [IsLocallyNoetherian S] in
private lemma class_relation_of_pi_map {K J : Type} [Fintype K]
    {A T : Over S} {N : LineBundle A.left J}
    (g : A ⊗ A ⟶ ∏ᶜ (fun _ : K ↦ A))
    (p q : K → (A ⊗ A ⟶ A)) (proj : ∀ l, g ≫ Pi.π _ l = p l)
    (sameClass : (LineBundle.pull (LineBundle.pi fun l ↦ N.pull
      (Pi.π (fun _ : K ↦ A) l).left) g.left).picClass =
      (LineBundle.pi fun l ↦ N.pull (q l).left).picClass) (y z : T ⟶ A) :
    (∑ l, N.picClass.atPoint (lift y z ≫ p l)) =
      ∑ l, N.picClass.atPoint (lift y z ≫ q l) := by
  simpa [Pic.atPoint, proj, -lift_left, ← pull_comp, ← comp_left]
    using congrArg (Pic.pull (lift y z).left) sameClass

unseal ThetaObject.groupScheme ThetaObject.toFamily in
/-- Let S be reduced, locally Noetherian, embedded over R (Spec R → Spec O_E mono, βBar − β and
|T| units) by systems c lifting level coordinates of theta tori x_k at points η_k over
Φ_{v₀}, finitely many dense. Under cl (`IsCutOutAt`) and cv, S carries a family
modelled on x_k at η_k.

Known result: Moduli of abelian varieties by theta values (theta-null embedding, universal
family). -/
theorem exists_thetaFamily_of_points {E} [Field E] [CMBase E] {D : PEL E} {R} {π : S ⟶ Spec R}
  {φ : 𝓞 E →+* R} (hd : Mono (specMap φ)) (ho : ∀ i c, (preimage (η i ≫ π ≫ specMap φ)).hom c = Φ v₀
  c.val) {g ℓ : κ → _} {c : D.levelTorsion → LineBundle S D.T} {x : ∀ k, ThetaTorus D (g k) (ℓ k) V}
  (hc : ∀ ω, (c ω).IsLinearSystem) [Fintype D.levelTorsion] (hπ : (pi c).IsProjEmbedding π) (hx :
  ∀ i ω, (c ω).IsHomogCoords (η i) ((x i).thetaCoord · ((x i).torsionLift ω))) (hβ :
  IsUnit (φ (star D.β - D.β))) (hT : IsUnit (Nat.card D.T : R)) (cl : AllSpecializeTo S fun t ↦ ∃ 𝔭,
  IsCutOutAt D.r D.i (thetaRanks D.T D.r) c t 𝔭) (cv : ∀ t s, ∃ o, ∀ (l : D.T) k, l + k ∈ [o, -o,
  s - o] → t ∈ (c ⟨l, D.T_le_levelTorsion l.property⟩).opens k) : ∃ X : ThetaFamily D S
  (π ≫ specMap φ),
  ∀ i, ∃ m : TorusModel (X := X) (η i) (x i).toPeriodMap, m.θ = fun μ v ↦ (x i).thetaCoord v μ := by
  have u := @Valuation.one_apply_le_one ℂ NNReal
  have ⟨A, N, e, hN@⟨hn, _, _⟩, _, hl, he, red, s₁⟩ := exists_flat_closure j hη hc
    (Nat.le_of_lt D.three_le_r) D.degree_spec.1 (x · |>.thetaCoord_vector_ne_zero)
    (fun i ↦ have k z : IsIntegralCoords _ fun _ ↦ ⟨_, u _⟩ := ⟨1, by
                                simpa using (x i).thetaCoord_vector_ne_zero z⟩
    (x i).isCutOutAt_reduction (φ :=
      algebraMap ..) (by tauto) (x i).hasGoodReduction_trivial k (fun _ ↦ k _) (hx i)) cl
  have s₀ : IsSeparatingFamily fun i ↦ (toUnit (Over.mk (η i))).left := ⟨‹_›, hη.of_comp⟩
  obtain ⟨s₂, ⟨a, hA, h₁⟩, b, -, h₂⟩ := s₁.prod hη s₁.1 (he ·.1), D.exists_padding
  choose σ hσ hσ' using (s₀.exists_map_of_coords (hW := hc ·) hN (hx · _) (hl · _))
  -- Riemann's relation has regular coefficients where suitable theta constants are units
  have H (a : Fin (D.r - 3) → 𝓞 E) (pad : 𝓞 E)
    (h : star pad * pad + 3 + ∑ l, star (a l) * a l = D.r)
    (ψ := fun c : _ × _ ↦ ite (c.1 = 1) (fst ..) (ite (c.2 = 1) (snd ..) (toUnit _ ≫ σ 0))) (b := by
    simp +zetaDelta [← comp_left, -lift_left, hσ, hl, hA]) :=
    let P b := paddingTuple (cond b a 1) (cond b pad 0)
    have q b :
      IsRiemannTuple (P b) D := by cases b <;> simp [IsRiemannTuple, P, D.three_le_r, ← h] <;> ring
    riemann_maps π hT (c 0) (hc 0) (fun i ↦ by simpa using hx i 0)
      (fun t s ↦ (cv t s).imp fun o ho l k hl hk ↦ by
        subst l
        have zero : (⟨(0 : D.T), D.T_le_levelTorsion (zero_mem _)⟩ : D.levelTorsion) = 0 :=
          Subtype.ext rfl
        simpa only [zero] using ho 0 k hk)
      P q (fun _ _ ↦ by simp [P]) hN hl s₂ ψ b
  obtain ⟨g, hg, -⟩ := H a (-1) (by simp [← h₁])
  let μ k := g ≫ Pi.π _ (.inr (.inr k))
  have subtraction (i : κ) (y z : V) :
      lift (e i z) (e i y) ≫ μ (.inl true) = e i (y - z) := by
    simp [μ, hg, ← assoc, neg_add_eq_sub]
  have generators (l : Fin (D.r - 3)) (i : κ) (z : V) :
      e i z ≫ lift (𝟙 A) (𝟙 A) ≫ μ (.inr l) = e i ((x i).intAction (a l) z) := by
    simp [μ, hg, ← assoc]
  have extended (d : 𝓞 E) : ∃ f : A ⟶ A, ∀ i z, e i z ≫ f = e i ((x i).intAction d z) := by
    let P : Set (𝓞 E) := {d | ∃ f : A ⟶ A, ∀ i z, e i z ≫ f = e i ((x i).intAction d z)}
    have sub (d : 𝓞 E) (hd : d ∈ P) (d' : 𝓞 E) (hd' : d' ∈ P) : d + -d' ∈ P := by
      obtain ⟨f, hf⟩ := hd
      obtain ⟨f', hf'⟩ := hd'
      refine ⟨lift f' f ≫ μ (.inl true), fun i z ↦ ?_⟩
      simp [hf, hf', subtraction, ← assoc, ← sub_eq_add_neg]
    let O : AddSubgroup (𝓞 E) := .ofSub P ⟨1, 𝟙 A, by simp⟩ sub
    have span_le : Submodule.span ℤ (Set.range a) ≤ O.toIntSubmodule :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun l ↦ ⟨_, generators l⟩)
    exact hA.ge.trans span_le Submodule.mem_top
  choose f q using extended
  obtain ⟨_, _, e, rfl, hA⟩ := exists_isAbelianScheme j hη he s₁ red
    q (μ (.inl false)) (σ 0) (by simp [μ, hg, ← assoc]) (by simp [hσ])
  let ψ (c : 𝓞 E × 𝓞 E) := c.1 • fst A A + c.2 • snd A A
  have G i l h := by simpa using (OverMorphism.ext (hN.eq_of_isHomogCoords (by simp)
    (funext ((x i).thetaCoord_mem_thetaSpace · |>.2 l h 0) ▸ hl i _)
    ((hl i 0).smul (by simp [(x i).isAppellHumbert_periodLattice.ne_zero h]))) :)
  have w : D.HasClassLaws N.picClass := by
    apply class_laws_of_riemann_relation
    intro a pad norm T y z
    obtain ⟨g, point, sameClass⟩ := H a pad norm ψ
    let P := paddingTuple a pad
    let Q := paddingTuple (1 : Fin (D.r - 3) → 𝓞 E) 0
    have projection l : g ≫ Pi.π _ l = ψ (doubledCoeffs P Q l) := by
      apply s₂.hom_ext
      rintro ⟨⟨i, u⟩, v⟩
      simp [P, Q, point i u v, ψ, hA, ← assoc, map_add]
    exact riemann_class_relation N.picClass a pad y z
      (class_relation_of_pi_map g (ψ ∘ doubledCoeffs P Q) (ψ ∘ doubledCoeffs Q P)
        projection sameClass y z)
  have U (i : κ) := uniformisation_fibre_of_theta_coords (x i) hN w.1
    (hl i) (he i) (fun l h ↦ G i l h)
  have dim := smoothOfRelativeDimension_of_fibres s₁.2 (U ·.1 · · |>.choose_spec.2.2.2)
  choose u t using (U · (abelianDim E D.Index) (by
    simp only [pullback_obj_left, pullback_obj_hom]
    infer_instance))
  obtain ⟨ς, rfl⟩ := exists_linear_level_map s₀ hA (fun i l h ↦ G i l h) hσ
  let X : ThetaFamily D S (π ≫ specMap φ) := {
    A := A, N := N, class_laws := w, relative_dim := dim, embeds := hN, η := ς
    theta_law t T _ _ q h :=
      theta_law_of_dense_coords π hT hc hx cv s₀ hN hl s₁ ς hσ t h
    signature b _ s _ :=
      signature_of_complex_uniformisations j hη ho hβ dim hA (fun i ↦ (t i).2.1) b s
    eq_of_list_eq _ _ h b := hπ.ext (by
    simpa [← hσ'] using! congr(pi $(funext b))) (hd.right_cancellation _ _ h) }
  exact ⟨X, fun i ↦ exists_torusModel_of_fibre_uniformisation (X := X) (x i) (ho i)
    (fun d v ↦ hA d i v) (fun l ↦ hσ l i) (u i) (t i).1 (t i).2.1 (t i).2.2.1⟩

end GRH
