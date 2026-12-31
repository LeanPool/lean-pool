/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Primitive.TiltedTheory
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.ProjectiveLine.PerfectLine
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Duality.IntegrationOverLine
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Kunneth.LerayHirschBasis
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.PointClass.LocusEquations
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.PointClass.HomogeneousCoords

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: The Kummer sequence, the Chern class of O(1) and the projective line formula
(tilted O/p coefficients). Here the formula H(P¹×S) = H(S) ⊕ H(S)·η is given in Leray–Hirsch form
for a coefficient theory on test rings. For tilted O/p coefficients it comes from the perfected
projective line, glued from two perfect discs. Source: SGA 4½; SGA 5 VII (Jouanolou); Milne, Étale
Cohomology VI.10; Scholze, p-adic Hodge theory for rigid-analytic varieties.

Comparison of cohomology theories by duality, using a diagonal kernel on products of P¹. For torsion
coefficient theories in which the projective line is computed, a class supported on the diagonal of
(P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
Source: for the known theorems, SGA 4, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
comparison; the route is in the spirit of Dold–Puppe dualisability.

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Projective line formula for tilted O/p coefficients via a left inverse of cup with η.
Projective line formula for mod-l cohomology over bases mapping to fields or C_p. Loci keeping
coincidences among finitely many maps to a proper functor form a cover. Comparison property for
opens of affine space in (P¹)^d and standard étale charts. Pull-back along a finite linear
projection to projective space is injective (transfer). -/

@[expose] public section

namespace GRH

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section

section

open AddMonoidAlgebra CategoryTheory projLine TotalH TensorProduct Limits ShortComplex


attribute [-simp] Bool.cond_eq_ite

attribute [local simp] Bool.cond_true Bool.cond_false

/-- Take two exact triangles of additive groups through I: W → I → B → W (maps b, c, a) and K →
I → P → K (maps f, d, e). If d∘b is bijective, so is c∘f. -/
lemma TotalH.bijective_of_two_triangles {K P I W B a e} [AddGroup K] [AddGroup P] [AddGroup I]
  [AddGroup W] [AddGroup B] {b : W →+ I} {c : I →+ B} {d : I →+ P} {f : K →+ I} (h : Function.Exact
  a b ∧ Function.Exact b c ∧ Function.Exact c a) (k : Function.Exact d e ∧ Function.Exact e f ∧
  Function.Exact f d) (t : Function.Bijective (d.comp b)) : Function.Bijective (c.comp f) := by
  obtain ⟨hab, hbc, hca⟩ := h
  obtain ⟨hde, hef, hfd⟩ := k
  obtain ⟨h_inj, h_surj⟩ := t
  -- As `d ∘ b` is onto, `d` is onto, so `e = 0` and `f` is injective; as `d ∘ b` is injective,
  -- `a = 0` and `c` is onto.
  have h_e_zero (p : P) : e p = 0 := by
    obtain ⟨w, rfl⟩ := h_surj p
    exact (hde (d (b w))).2 ⟨b w, rfl⟩
  have h_zero_of_db (w : W) (hw : d (b w) = 0) : w = 0 := (injective_iff_map_eq_zero _).1 h_inj w hw
  constructor
  · -- If `c (f x) = 0` then `f x = b w` with `d (b w) = d (f x) = 0`; so `w = 0` and `f x = 0`.
    refine (injective_iff_map_eq_zero (c.comp f)).2 fun x hx ↦ ?_
    obtain ⟨w, hw⟩ : ∃ w : W, b w = f x := (hbc (f x)).1 hx
    obtain rfl : w = 0 := h_zero_of_db w (by rw [hw, hfd.apply_apply_eq_zero x])
    obtain ⟨p, rfl⟩ := (hef x).1 (by rw [← hw, map_zero])
    exact h_e_zero p
  · -- Write `y = c r` and correct `r` by some `b w` so that it lies in the kernel of `d`.
    intro y
    obtain ⟨r, rfl⟩ : ∃ r : I, c r = y :=
      (hca y).1 (h_zero_of_db (a y) (by rw [hab.apply_apply_eq_zero y, map_zero]))
    obtain ⟨w, hw⟩ : ∃ w : W, d (b w) = d r := h_surj (d r)
    obtain ⟨x, hx⟩ : ∃ x : K, f x = r - b w := (hfd (r - b w)).1 (by simp [hw])
    exact ⟨x, by simp [hx, hbc.apply_apply_eq_zero]⟩

variable {C} [Category C] {W' W Z₀ : AbFunctor C} {S T : ShortComplex (AbFunctor C)}

/-- Let i be injective, iδ' = δi, δz = 0, with f, α, α₁, κ compatible with S, T, and η ∈
Ext²(S₃, T₁) the product of their classes along n. There are j: B → S₃, y: Z₀ → K, ω ∈
Ext(B, K) such that sj lifts along r whenever gi = gδ = 0 and rg is f followed by S₂ → S₃
and s; and, after any exact Φ with Φ(coker i) acyclic for F, s ↦ ωs is onto and j^*(ηm) = ωs
implies (κz)^*m = y^*s. -/
lemma toda_squares {i : W' ⟶ W} [Mono i] {δ' δ} (w : δ' ≫ i = i ≫ δ) (z : _ ⟶ W) (o : z ≫ δ = 0)
  (k₁ : S.ShortExact) (k₂ : T.ShortExact) f α κ n α₁ (e₁ : α₁ ≫ S.f = i ≫ f) (e₂ : δ ≫ f = 0) (e₃ :
  δ' ≫ α = i ≫ κ ≫ T.f) (n₁ : α₁ ≫ n = α ≫ T.g) : ∃ B K, ∃ (j : B ⟶ S.X₃) (y : Z₀ ⟶ K), ∃ ω,
  (∀ Q R g (r : Q ⟶ R) s, i ≫ g = 0 → δ ≫ g = 0 → g ≫ r = f ≫ S.g ≫ s → ∃ t, t ≫ r = j ≫ s) ∧ ∀ E
  [Category E] (Φ : _ ⥤ AbFunctor E) [IsExactFunctor Φ] F, (∀ n, Subsingleton (H (Φ (cokernel i)) F
  n)) → (∀ N (τ : N ⟶ _) m s, comp (F := F) (.homClass (Φ.map j)) (comp (.map Φ (k₁.extClass.comp
  (H.map _ n 1 k₂.extClass) rfl).toTotalH) m) = comp (.map Φ ω) s → comp (.homClass (τ ≫ Φ.map (z ≫
  κ))) m = comp (.homClass (τ ≫ Φ.map y)) s) ∧ Function.Surjective (comp (F := F) (.map Φ ω)) := by
  let D := pushout.desc i δ w
  obtain ⟨c₁, c₂, _⟩ := ShortExact.mk (exact_cokernel (Abelian.factorThruCoimage D)),
    ShortExact.mk (exact_cokernel (kernel.ι D)), k₁.mono_f, k₂.mono_f
  have s : CommSq (pushout.desc α₁ 0 (by simp [← cancel_mono S.f, reassoc_of% w, *]))
    (cokernel.π _) S.f (Abelian.factorThruCoimage D ≫ f) := ⟨by ext1 <;> simp [D, *]⟩
  have q : pushout.desc α _ e₃ ≫ T.g = cokernel.π _ ≫ s.lift ≫ n := by ext1 <;> simp [*]
  have ⟨u, h⟩ := k₂.exact.lift' (kernel.ι D ≫ pushout.desc α _ e₃) (by
      simp [*, -CommSq.fac_left_assoc])
  refine ⟨_, _, cokernel.desc _ (f ≫ S.g) (by simp [← reassoc_of% s.fac_right]), kernel.lift D
    (z ≫ pushout.inr ..) (by simpa [D]), comp c₁.extClass.toTotalH c₂.extClass.toTotalH, by
      intros; use cokernel.desc _ ‹_› ?_ <;> simp [coequalizer.hom_ext_iff, pushout.hom_ext_iff, D,
      *], fun _ _ Φ _ F e ↦ (?_ : Function.Bijective _).imp_left fun b _ τ m _ a ↦ by
    simp [← b ((comp_assoc_of_sq (y := TotalH.homClass (Φ.map u))
      (by simp [← map_homClass, H.map, c₂.extClass_naturality k₂ ⟨_, _, _, h, q⟩, ← TotalH.map_comp,
      ← Abelian.Ext.comp_assoc (h₁₂ := zero_add 1), ← c₁.extClass_naturality k₁ ⟨_, f, _,
      s.fac_right, (cokernel.π_desc ..).symm⟩, -map_of, comp_of]) m).trans a),
      homClass_comp_homClass_comp, ← Functor.map_comp]; congr 5; simp [← cancel_mono T.f, *]⟩
  simpa [funext (map_comp_assoc _)] using! bijective_of_two_triangles (exact_triangle (c₁.map Φ) F)
    (exact_triangle (c₂.map Φ) _) ((funext (homClass_comp_homClass_comp
    _)).symm.subst (((isCohomEquiv_iff_subsingleton (.map ⟨exact_cokernel _⟩ Φ)).2
    (IsCohomEquiv.of_isIso (Φ.map (inv _ (I := isIso_cokernel_map_of_isPushout (.flip
    (.of_hasPushout ..))))) · |>.2.subsingleton)).comp_iff.1 (by simpa [← Φ.map_comp, D] using
    (isCohomEquiv_iff_subsingleton (.map ⟨exact_cokernel i⟩ Φ)).2 e)).bijective_totalH)

variable {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} (M : TorsionCoeff g) (Θ :
  Theory g) {S : AbFunctor C} [HasFlatValues S]

lemma TorsionCoeff.sliceEquiv_mulClass (v : TotalH S _) : sliceEquiv
  (M.mulClass (etaClass g).toTotalH v) = comp (.map (restrictAlong _) v) M.cupClass.toTotalH := by
  erw [← M.onElements.mulClass_eq_comp_etaAt (S := _ ⋙ S) _ _ rfl, ← comp_id (x := TotalH.map _ v),
    ← map_restrictAlong_etaClass (elementsProj _), ← M.mulClass_naturality, comp_id]; rfl

/-- Let S be flat and x a class on S ⊗ ℤ[P¹] with coefficients in the theory Θ whose pull-back
along the base point (1:1) vanishes. Then (q^*x)·η_r = (r^*x)·η_q for all sections q, r of
P¹, η_r the pull-back of `etaClass` along r. -/
lemma etaAt_swap x : let t q : S ⟶ abTensor S _ := tensorPoint (freeAbSectionMap q) S
  let o q r := comp (pullbackAlong (t q) x) (Θ.etaAt (freeAbSectionMap r)).toTotalH
  pullbackAlong (t (basePt g)) x = 0 → ∀ q r, o q r = o r q := by
  intro t o k
  have D q r := (exists_etaClass_supported_diagonal ..).elim fun J ⟨z, ξ, e⟩ ↦ have c a :=
      (Θ.mulClass_congr_of_eq_on_zeros J ξ (a := t a) (a' := t r) · x ▸ Θ.mulClass_eq_comp_etaAt _ _
      e _); c q (by ext; exact congr(_ ⊗ₜ .of $(z · ·))) ▸ c r (by simp)
  simpa [by simpa [k, Θ.comp_etaAt_basePt] using (D · (basePt _))] using D

/-- Let S be flat. Suppose v ↦ v·η (`TorsionCoeff.mulClass`) is injective on total Ext(S, Θ), and
its image contains every x for which, over the points of P¹, (`sliceEquiv` x)·η is x
followed by `TorsionCoeff.cupClass`. Then the projective line formula holds at S. -/
lemma line_formula_of_mulClass_injective (i : Function.Injective (Θ.mulClass (S :=
  S) (etaClass g).toTotalH)) (s : ∀ x, Θ.onElements.mulClass (S := _ ⋙
  S) (etaClass _).toTotalH (sliceEquiv x) = comp (.map (restrictAlong _) x) Θ.cupClass.toTotalH →
  x ∈ (Θ.mulClass (etaClass g).toTotalH).range) : IsLerayHirschBasis Θ.lineBasis
  S := by
  have h_inj := i
  have h_image := s
  -- The product with `η` and evaluation `at_inf` at the base point form a short exact sequence.
  -- It is split by `pull`, the pull-back to the points of the line read through `sliceEquiv`,
  -- and its splitting is the Leray–Hirsch map.
  let at_inf : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.F →+ TotalH S Θ.F :=
    pullbackAlong (tensorPoint (freeAbSectionMap (basePt g)) S)
  let pull : TotalH S Θ.F →+ TotalH (abTensor S (freeAb (projLineAlong g))) Θ.F :=
    sliceEquiv.symm.toAddMonoidHom.comp
      (TotalH.map (restrictAlong (elementsProj (projLineAlong g))))
  have h_exact : Function.Exact (Θ.mulClass (S := S) (etaClass g).toTotalH).toIntLinearMap
      at_inf.toIntLinearMap := by
    -- One inclusion holds as `η` vanishes at the base point.
    have h_comp (v : TotalH S Θ.F) : at_inf (Θ.mulClass (etaClass g).toTotalH v) = 0 :=
      (Θ.mulClass_eq_comp_etaAt _ _ rfl v).trans (Θ.comp_etaAt_basePt v)
    refine .of_comp_of_mem_range (funext h_comp) fun x h_inf ↦ h_image x (sliceEquiv.injective ?_)
    -- If `x` vanishes at the base point, `etaAt_swap` over pairs of points of the line exchanges
    -- the two tautological points `a`, `b`; this is the criterion `h_image`.
    let π₁ : (projLineAlong g).Elements ⥤ C := elementsProj (projLineAlong g)
    let π₂ : (projLineAlong (π₁ ⋙ g)).Elements ⥤ (projLineAlong g).Elements :=
      elementsProj (projLineAlong (π₁ ⋙ g))
    let a : (projLineAlong (π₂ ⋙ π₁ ⋙ g)).sections :=
      ⟨fun X ↦ (π₂.obj X).val, fun f ↦ (π₂.map f).map_val⟩
    let b : (projLineAlong (π₂ ⋙ π₁ ⋙ g)).sections := ⟨fun X ↦ X.val, fun f ↦ f.map_val⟩
    let x' : TotalH (abTensor (π₂ ⋙ π₁ ⋙ S) (freeAb (projLineAlong (π₂ ⋙ π₁ ⋙ g))))
        Θ.onElements.onElements.F :=
      TotalH.map (restrictAlong π₂) (TotalH.map (restrictAlong π₁) x)
    -- Evaluation at the base point commutes with the two restrictions, and it kills `x`.
    have h_inf' : pullbackAlong
        (tensorPoint (freeAbSectionMap (basePt (π₂ ⋙ π₁ ⋙ g))) (π₂ ⋙ π₁ ⋙ S)) x' = 0 := by
      have h_restrict :
          TotalH.map (restrictAlong π₂) (TotalH.map (restrictAlong π₁) (at_inf x)) = 0 := by
        rw [show at_inf x = 0 from h_inf, map_zero, map_zero]
      -- `using!`: the restricted base point and evaluation there agree with those of the
      -- restricted line only up to unfolding definitions.
      simpa -dsimp [at_inf, map_homClass_comp] using! h_restrict
    -- Restriction respects products, and it takes `η` at a point to `η` at that point.
    have h_cup : TotalH.map (restrictAlong π₂)
          (comp (TotalH.map (restrictAlong π₁) x) Θ.cupClass.toTotalH) =
        comp x' (Θ.onElements.onElements.etaAt (freeAbSectionMap a)).toTotalH :=
      by
        erw [TotalH.map_comp, Θ.onElements.map_etaAt_onElements]
        rfl
    have sliceRestriction :
        TotalH.map (restrictAlong π₂) (sliceEquiv x) =
          pullbackAlong (tensorPoint (freeAbSectionMap a) (π₂ ⋙ π₁ ⋙ S)) x' := by
      erw [sliceEquiv, map_homClass_comp]
      rfl
    refine (Θ.onElements.sliceEquiv_mulClass (S := π₁ ⋙ S) (sliceEquiv x)).trans ?_
    refine (congrArg (fun ξ ↦ comp ξ Θ.onElements.cupClass.toTotalH) sliceRestriction).trans ?_
    refine (etaAt_swap Θ.onElements.onElements x' h_inf' a b).trans ?_
    change comp (pullbackAlong (tensorPoint (freeAbSectionMap b) (π₂ ⋙ π₁ ⋙ S)) x')
      (Θ.onElements.onElements.etaAt (freeAbSectionMap a)).toTotalH =
      pullbackAlong (tensorPoint (freeAbSectionMap b) (π₂ ⋙ π₁ ⋙ S))
        (TotalH.map (restrictAlong π₂)
          (comp (TotalH.map (restrictAlong π₁) x) Θ.cupClass.toTotalH))
    rw [h_cup]
    exact (comp_assoc (x := homClass (tensorPoint (freeAbSectionMap b) (π₂ ⋙ π₁ ⋙ S)))
      x' (Θ.onElements.onElements.etaAt (freeAbSectionMap a)).toTotalH)
  -- Restriction `r` from the points of the line to the base point undoes the pull-back, and it
  -- corresponds to `at_inf` under `sliceEquiv`.
  let r {N : AbFunctor C} : TotalH (elementsProj (projLineAlong g) ⋙ N)
      (elementsProj (projLineAlong g) ⋙ Θ.F) →+ TotalH N Θ.F :=
    TotalH.map (restrictAlong (sectionLift (𝟭 C) (X := projLineAlong g) (basePt g)))
  have h_res {N : AbFunctor C} (x : TotalH N Θ.F) :
      r (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) x) = x :=
    (x.map_map (restrictAlong (elementsProj (projLineAlong g)))
      (restrictAlong (sectionLift (𝟭 C) (X := projLineAlong g) (basePt g)))).trans x.map_id
  have h_base (x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.F) :
      r (sliceEquiv x) = at_inf x := by
    change TotalH.map (restrictAlong (sectionLift (𝟭 C) (X := projLineAlong g) (basePt g)))
      (sliceEquiv x) = at_inf x
    erw [sliceEquiv, map_homClass_comp, h_res x]
    rfl
  have h_section (x : TotalH S Θ.F) : at_inf (pull x) = x := by
    rw [← h_base]
    exact (congrArg r (sliceEquiv.apply_symm_apply _)).trans (h_res x)
  let split : (TotalH S Θ.F × TotalH S Θ.F) ≃ₗ[ℤ]
      TotalH (abTensor S (freeAb (projLineAlong g))) Θ.F :=
    (Function.Exact.splitSurjectiveEquiv h_exact h_inj
      ⟨pull.toIntLinearMap, LinearMap.ext h_section⟩).val.symm
  -- A family indexed by `Bool` is a pair: first the coefficient of `η`, then that of `1`.
  let pair : (Bool →₀ TotalH S Θ.F) ≃ TotalH S Θ.F × TotalH S Θ.F :=
    Finsupp.equivFunOnFinite.trans (.boolArrowEquivProd _)
  refine (Comparison.bijective_iff_of_comm_sq (fun p ↦ ?_) pair.symm.bijective
    sliceEquiv.bijective).1 split.bijective
  -- Both sides are the sum of `π^* p.2` and `π^* p.1 · η`, with `π^*` the restriction to the points
  -- of the line, in opposite orders (`using!` unfolds `restrictAlong` in the type of the groups).
  have decomposition : split p = Θ.mulClass (etaClass g).toTotalH p.1 + pull p.2 := rfl
  change lerayHirsch Θ.lineBasis S (pair.symm p) = sliceEquiv (split p)
  rw [decomposition, map_add, Θ.sliceEquiv_mulClass]
  have sectionValue : sliceEquiv (pull p.2) =
      TotalH.map (restrictAlong (elementsProj (projLineAlong g))) p.2 :=
    sliceEquiv.apply_symm_apply _
  rw [sectionValue]
  simpa [pair, lerayHirsch, Finsupp.sum_fintype, mapThenComp, TorsionCoeff.lineBasis] using!
    add_comm (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) p.2)
      (comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) p.1) Θ.cupClass.toTotalH)

/-- Projective line formula H(P¹ × N) = H(N) ⊕ ηH(N), for all N, in the theory `tiltTheory`
of ℓ-adic tests S with coefficients S^♭ ⊗ M; here A maps to ℂ_ℓ, and M is an O^♭-module
satisfying the acyclicity hypothesis of that theory.

Known result: Kummer sequence, Chern class of O(1), projective line formula (tilted O/p
coefficients). -/
private def swap_last_tensor {C : Type 1} [Category C] (S L Q : AbFunctor C) :
    abTensor (abTensor S L) Q ≅ abTensor (abTensor S Q) L := by
  let left := abTensor (abTensor S L) Q
  let right := abTensor (abTensor S Q) L
  let component (c : C) : left.obj c ≅ right.obj c :=
    (rightComm ℤ (S.obj c) (L.obj c) (Q.obj c)).toAddCommGrpIso
  refine NatIso.ofComponents component fun {c d} f ↦ ?_
  let lhs : left.obj c ⟶ right.obj d := left.map f ≫ (component d).hom
  let rhs : left.obj c ⟶ right.obj d := (component c).hom ≫ right.map f
  change lhs = rhs
  apply addCommGrp_tensor_hom_ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact fun _ ↦ rfl
  | add a b ha hb =>
    intro z
    change lhs.hom ((a + b) ⊗ₜ z) = rhs.hom ((a + b) ⊗ₜ z)
    have tensorAdd : (a + b) ⊗ₜ[ℤ] z = a ⊗ₜ[ℤ] z + b ⊗ₜ[ℤ] z :=
      TensorProduct.add_tmul a b z
    exact (congrArg lhs.hom tensorAdd).trans ((lhs.hom.map_add _ _).trans
      ((congrArg₂ (· + ·) (ha z) (hb z)).trans
        ((rhs.hom.map_add _ _).symm.trans (congrArg rhs.hom tensorAdd).symm)))

private lemma slice_tensor_subsingleton {C : Type 1} [Category.{0} C]
    {X : C ⥤ Type 1} (S Q F : AbFunctor C)
    (vanishes : ∀ n, Subsingleton (H (abTensor (abTensor S (freeAb X)) Q) F n))
    (n : ℕ) :
    Subsingleton (H (abTensor (elementsProj X ⋙ S) (elementsProj X ⋙ Q))
      (elementsProj X ⋙ F) n) := by
  let (k : ℕ) := vanishes k
  let swap := swap_last_tensor S (freeAb X) Q
  have equiv : IsCohomEquiv F swap.hom := IsCohomEquiv.of_isIso _
  let slice := sliceEquiv (F := F) (X := X) (N := abTensor S Q)
  exact (equiv.bijective_totalH.1.comp
    (slice.symm.injective.comp (DirectSum.of_injective _))).subsingleton

seal addCommGroupH in
private lemma line_formula_of_cancellation {C : Type 1} [Category.{0} C]
    {g : C ⥤ TestOver A} (Θ : Theory g) {W' W B K : AbFunctor C}
    (i : W' ⟶ W) (j : B ⟶ freeAb (projLineAlong g))
    (y : freeAb (pointFunctor C) ⟶ K) (ω : TotalH B K)
    (acyclic : ∀ (S : AbFunctor C) [HasFlatValues S] (n : ℕ),
      Subsingleton (H (abTensor S (cokernel i)) Θ.F n))
    (cancel : ∀ (D : Type 1) [Category.{0} D] (Φ : AbFunctor C ⥤ AbFunctor D)
      [IsExactFunctor Φ] (F : AbFunctor D),
      (∀ n, Subsingleton (H (Φ (cokernel i)) F n)) →
      (∀ (N : AbFunctor D) (τ : N ⟶ Φ (freeAb (pointFunctor C)))
        (m : TotalH (Φ (tateModule g)) F) (w : TotalH (Φ K) F),
        pullbackAlong (Φ.map j) (comp (TotalH.map Φ (etaClass g).toTotalH) m) =
          comp (TotalH.map Φ ω) w →
        pullbackAlong (τ ≫ Φ.map (tateGen g)) m = pullbackAlong (τ ≫ Φ.map y) w) ∧
      Function.Surjective (comp (F := F) (TotalH.map Φ ω))) : Θ.HasLineFormula := by
  refine lerayHirsch_bijective_of_repr fun c ↦
    line_formula_of_mulClass_injective Θ ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_)
      fun x hx ↦ ?_
  · let S : AbFunctor C := freeAb (reprBy c)
    let Φ : AbFunctor C ⥤ AbFunctor C := abTensor S
    let m : TotalH (Φ (tateModule (g))) Θ.F :=
      comp (TotalH.map (abTensor.flip _) v) Θ.tateAction.toTotalH
    have zeroImage : comp (TotalH.map Φ (etaClass (g)).toTotalH) m = 0 := hv
    have comparison : pullbackAlong (Φ.map j)
        (comp (TotalH.map Φ (etaClass (g)).toTotalH) m) =
          comp (TotalH.map Φ ω) (0 : TotalH (Φ K) Θ.F) := by
      simp only [zeroImage, map_zero]
    have pull : pullbackAlong (tensorPoint (tateGen (g)) S) m = 0 :=
      ((cancel _ Φ Θ.F (acyclic S)).1 S (tensorPoint (𝟙 _) S) m 0 comparison).trans
        ((pullbackAlong (tensorPoint y S)).map_zero)
    exact (Θ.tateGen_comp_tateAction v).symm.trans pull
  · let S : AbFunctor C := freeAb (reprBy c)
    let X : C ⥤ Type 1 := projLineAlong (g)
    let L : AbFunctor C := freeAb X
    obtain ⟨w, hw⟩ :=
      (cancel _ (abTensor S) Θ.F (acyclic S)).2 (pullbackAlong ((abTensor S).map j) x)
    refine ⟨pullbackAlong (tensorPoint y S) w, sliceEquiv.injective ?_⟩
    let π := elementsProj X
    let Φ := restrictAlong π ⋙ abTensor (π ⋙ S)
    let m : TotalH (Φ (tateModule (g))) Θ.onElements.F :=
      comp (TotalH.map (abTensor.flip (tateModule (π ⋙ g))) (sliceEquiv x))
        Θ.onElements.tateAction.toTotalH
    let v : TotalH (Φ K) Θ.onElements.F := comp (TotalH.map (restrictAlong π) w) Θ.cupClass.toTotalH
    let Q : AbFunctor C := cokernel i
    have vanishes (n : ℕ) : Subsingleton (H (abTensor (abTensor S L) Q) Θ.F n) :=
      acyclic (abTensor S L) n
    have pointAcyclic (n : ℕ) : Subsingleton (H (Φ Q) Θ.onElements.F n) :=
      slice_tensor_subsingleton (X := X) S Q Θ.F vanishes n
    have eta : comp (TotalH.map Φ (etaClass (g)).toTotalH) m =
        comp (TotalH.map (restrictAlong π) x) Θ.cupClass.toTotalH := by
      dsimp only [Φ, m]
      erw [← TotalH.map_map, map_restrictAlong_etaClass, hx]
    have comparison : pullbackAlong (Φ.map j)
        (comp (TotalH.map Φ (etaClass (g)).toTotalH) m) =
          comp (TotalH.map Φ ω) v := by
      rw [eta]
      calc
        _ = comp (TotalH.map (restrictAlong π) (pullbackAlong ((abTensor S).map j) x))
              Θ.cupClass.toTotalH := by
          erw [map_homClass_comp, comp_assoc]
          rfl
        _ = comp (TotalH.map (restrictAlong π) (comp (TotalH.map (abTensor S) ω) w))
              Θ.cupClass.toTotalH :=
          congrArg (fun z ↦ comp (TotalH.map (restrictAlong π) z) Θ.cupClass.toTotalH) hw.symm
        _ = _ := by
          erw [map_comp_assoc, TotalH.map_map]
          rfl
    let identityPoint : π ⋙ S ⟶ Φ (freeAb (pointFunctor C)) := tensorPoint (𝟙 _) (π ⋙ S)
    let generatorPoint : π ⋙ S ⟶ Φ (tateModule (g)) :=
      identityPoint ≫ Φ.map (tateGen (g))
    let kernelPoint : π ⋙ S ⟶ Φ K := identityPoint ≫ Φ.map y
    have applied : pullbackAlong generatorPoint m = pullbackAlong kernelPoint v :=
      (cancel _ Φ Θ.onElements.F pointAcyclic).1 (π ⋙ S) identityPoint m v comparison
    have source : sliceEquiv (Θ.mulClass (S := S) (etaClass (g)).toTotalH
        (pullbackAlong (tensorPoint y S) w)) =
        pullbackAlong kernelPoint v := by
      dsimp only [kernelPoint, identityPoint]
      erw [Θ.sliceEquiv_mulClass, map_homClass_comp, comp_assoc]
      rfl
    have target : pullbackAlong generatorPoint m = sliceEquiv x :=
      Θ.onElements.tateGen_comp_tateAction (S' := π ⋙ S) (sliceEquiv x)
    exact source.trans (applied.symm.trans target)


private lemma tilt_line_of_squares M [Algebra A ℂ_[ℓ]] ac
    (χ : Multiplicative ℚ →* OFlat)
    (f : freeAb twoDiscs ⟶ (cocycle (genericTestOver A)).extension.X₂)
    (α : freeAb (tiltPointsSum pointOrTorus) ⟶ (kummerSeq (genericTestOver A)).X₂)
    (κ : freeAb twoDiscs ⟶ (kummerSeq (genericTestOver A)).X₁)
    (generator : origin ⟨true⟩ ≫ κ = tateGen (genericTestOver A))
    (originZero : origin ⟨true⟩ ≫
      oneSub (charTwist χ <| cond ·.down (NNRat.coeHom : ℚ≥0 →+ ℚ) (-NNRat.coeHom)) = 0)
    (torusSquare : (α ≫ (kummerSeq (genericTestOver A)).g) ≫
      (cocycle (genericTestOver A)).extension.f = gluing ≫ f)
    (discSquare :
      oneSub (charTwist χ <| cond ·.down (NNRat.coeHom : ℚ≥0 →+ ℚ) (-NNRat.coeHom)) ≫ f = 0)
    (kummerSquare : oneSub (fun ⟨b⟩ ↦ b.rec (𝟙 _) (charTwist χ (.id _))) ≫ α =
      gluing ≫ κ ≫ (kummerSeq (genericTestOver A)).f) : (tiltTheory A M ac).HasLineFormula := by
  let Θ := tiltTheory A M ac
  have l := @subsingleton_coker_gluing _ _ Θ.F (isCohomEquiv_gluing_tilt · ac |>.2.2)
  obtain ⟨B, K, j, y, ω, -, t⟩ :=
    toda_squares (oneSub_comp_gluing χ) (origin ⟨true⟩) originZero
      (cocycle _).shortExact_extension (shortExact_kummerSeq (genericTestOver A)) f α κ
      _ _ torusSquare discSquare kummerSquare (Category.comp_id _)
  erw [H.map_id, ← etaClass, generator] at t
  exact line_formula_of_cancellation Θ _ j y ω (fun S _ n ↦ l S n) t

private def tiltedDiscMap [Algebra A ℂ_[ℓ]]
    (F : ∀ c : PadicTest, c.GenericRing × c.GenericRing →
      (cocycle (genericTestOver A)).extension.X₂ c)
    (ρ : ∀ c : PadicTest, PadicTest.tilt c →*₀ c.GenericRing)
    (hF : ∀ (c d : PadicTest) (f : c ⟶ d) (x : c.GenericRing × c.GenericRing),
      (cocycle (genericTestOver A)).extension.X₂.map f (F c x) =
        F d ((ringOf (genericTestOver A)).map f x.1, (ringOf (genericTestOver A)).map f x.2))
    (n : ∀ (c d : PadicTest) (f : c ⟶ d) (x : PadicTest.tilt c),
      (ringOf (genericTestOver A)).map f (ρ c x) = ρ d (tiltMap f.toRingHom x)) :
    freeAb twoDiscs ⟶ (cocycle (genericTestOver A)).extension.X₂ := by
  let R := ringOf (genericTestOver A)
  exact freeAb.desc (fun c y ↦ F c (0, 0) -
      F c (cond y.1.down (· - 1, 1) (0, ·) (ρ c (y.2.down.hom (single 1 1))))) (by
        rintro c d ψ ⟨⟨_ | _⟩, y⟩
        · let x := y.down.hom (single 1 1)
          let source : c.GenericRing := ρ c x
          let target : d.GenericRing := ρ d (tiltMap ψ.toRingHom x)
          let mapper : c.GenericRing →+* d.GenericRing := (R.map ψ).hom
          change F d (0, 0) - F d (0, target) =
            (ConcreteCategory.hom ((cocycle (genericTestOver A)).extension.X₂.map ψ))
              (F c (0, 0) - F c (0, source))
          erw [map_sub, hF, hF]
          have zero : mapper 0 = 0 := (R.map ψ).hom.map_zero
          have image : mapper source = target := n c d ψ x
          change _ = F d (mapper 0, mapper 0) - F d (mapper 0, mapper source)
          exact congrArg₂ (fun a b ↦ F d (a, a) - F d (a, b)) zero image |>.symm
        · let x := y.down.hom (single 1 1)
          let source : c.GenericRing := ρ c x
          let target : d.GenericRing := ρ d (tiltMap ψ.toRingHom x)
          let mapper : c.GenericRing →+* d.GenericRing := (R.map ψ).hom
          change F d (0, 0) - F d (target - 1, 1) =
            (ConcreteCategory.hom ((cocycle (genericTestOver A)).extension.X₂.map ψ))
              (F c (0, 0) - F c (source - 1, 1))
          erw [map_sub, hF, hF]
          have zero : mapper 0 = 0 := (R.map ψ).hom.map_zero
          have one : mapper 1 = 1 := (R.map ψ).hom.map_one
          have image : mapper source = target := n c d ψ x
          have difference : mapper (source - 1) = target - 1 := by
            exact (mapper.map_sub source 1).trans (congrArg₂ (· - ·) image one)
          change _ = F d (mapper 0, mapper 0) -
            F d (mapper (source - 1), mapper 1)
          exact (congrArg₂ (· - ·)
            (congrArg (fun a ↦ F d (a, a)) zero)
            (congrArg₂ (fun a b ↦ F d (a, b)) difference one)).symm)

private def tiltedTate [Algebra A ℂ_[ℓ]] :
    freeAb twoDiscs ⟶ (kummerSeq (genericTestOver A)).X₁ :=
  projFirst ≫ freeAb.map (toUnit _) ≫ tateGen _

private lemma tiltedTate_app [Algebra A ℂ_[ℓ]] (c : PadicTest) (x : twoDiscs.obj c) :
    (tiltedTate (A := A)).app c (.of x) =
      if x.1.down then (tateGen (genericTestOver A)).app c (.of PUnit.unit) else 0 := by
  rcases x with ⟨⟨_ | _⟩, y⟩
  · let x : twoDiscs.obj c := ⟨⟨false⟩, y⟩
    let projection := projFirst (B := fun _ ↦ monoidAlg ℚ≥0)
    let collapse := freeAb.map (toUnit (PadicTest.tilt ⋙ reprBy (monoidAlg ℚ≥0)))
    have vanishes : projection.app c (.of x) = 0 := freeAb.desc_of ..
    change (tateGen (genericTestOver A)).app c (collapse.app c (projection.app c (.of x))) = 0
    rw! (transparency := .all) [vanishes, (collapse.app c).hom.map_zero,
      ((tateGen (genericTestOver A)).app c).hom.map_zero]
    rfl
  · let x : twoDiscs.obj c := ⟨⟨true⟩, y⟩
    let projection := projFirst (B := fun _ ↦ monoidAlg ℚ≥0)
    let collapse := freeAb.map (toUnit (PadicTest.tilt ⋙ reprBy (monoidAlg ℚ≥0)))
    have survives : projection.app c (.of x) = .of y := freeAb.desc_of ..
    have collapses : collapse.app c (.of y) = .of PUnit.unit := rfl
    change (tateGen (genericTestOver A)).app c (collapse.app c (projection.app c (.of x))) = _
    rw! (transparency := .all) [survives, collapses]
    rfl

private lemma tiltedTate_gluing [Algebra A ℂ_[ℓ]] (c : PadicTest)
    (p : (tiltPointsSum pointOrTorus).obj c) :
    (tiltedTate (A := A)).app c ((gluing (𝟭 (CommAlg OFlat))).app c (.of p)) =
      if p.1.down then -(tateGen (genericTestOver A)).app c (.of PUnit.unit) else 0 := by
  rcases p with ⟨⟨_ | _⟩, y⟩
  · let a : twoDiscs.obj c := ⟨⟨false⟩, ⟨evalZero _ ≫ y.down⟩⟩
    have glue : (gluing (𝟭 (CommAlg OFlat))).app c (.of ⟨⟨false⟩, y⟩) = .of a :=
      freeAb.desc_of ..
    rw! (transparency := .all) [glue, tiltedTate_app]
    rfl
  · let a : twoDiscs.obj c := ⟨⟨false⟩, ⟨discToTorus (-NNRat.coeHom) ≫ y.down⟩⟩
    let b : twoDiscs.obj c := ⟨⟨true⟩, ⟨discToTorus NNRat.coeHom ≫ y.down⟩⟩
    have glue : (gluing (𝟭 (CommAlg OFlat))).app c (.of ⟨⟨true⟩, y⟩) = .of a - .of b :=
      freeAb.desc_of ..
    rw! (transparency := .all) [glue, ((tiltedTate (A := A)).app c).hom.map_sub,
      tiltedTate_app, tiltedTate_app]
    exact zero_sub _

lemma hasLineFormula_tiltTheory M [Algebra A ℂ_[ℓ]] ac : (tiltTheory A M ac).HasLineFormula := by
  have root := (@cyclotomicRootSystem _ A).property
  have ⟨χ, hχ⟩ := exists_tilt_lift_of_character ((algebraMap A _).toMonoidHom.comp
    ((Units.coeHom _).comp cyclotomicRootSystem.val)) (by aesop)
  choose ε h using @exists_unit_smul_unimodularRow
  let R := ringOf (genericTestOver A)
  let F (c : PadicTest) (x : R.obj c × R.obj c) :
      (cocycle (genericTestOver A)).extension.X₂ c := (⟨ε x⟩, .of ⟨⟦x⟧⟩)
  have hF c d f x : (cocycle _).extension.X₂.map f (F c x) = F d _ :=
    Prod.ext (add_rowUnit_eq _ _ (.trans (by simp -dsimp [← h]) (h _))) rfl
  let ρ c : PadicTest.tilt c →*₀ c.GenericRing :=
    .comp (.ofClass (algebraMap ..)) (Perfection.teichmuller₀ ..)
  have n c d f x : (ringOf (genericTestOver A)).map f (ρ c x) = ρ d _ :=
    untilt_tiltMap f.toRingHom x ▸ c.mapGeneric_algebraMap ..
  have G c (s : OFlat) : ρ c (algebraMap _ _ s) = _ :=
    (untilt_tiltMap c.structureMap s ▸ c.structMap_coe _).symm
  let f := tiltedDiscMap F ρ hF n
  have fGenerator (c : PadicTest) (y : twoDiscs.obj c) :
      f.app c (.of y) = F c (0, 0) -
        F c (cond y.1.down (· - 1, 1) (0, ·) (ρ c (y.2.down.hom (single 1 1)))) := by
    unfold f tiltedDiscMap
    exact freeAb.desc_of ..
  let power (c : PadicTest) (t : (PadicTest.tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
      (kummerSeq (genericTestOver A)).X₂ c :=
    .comp (.mk' .up (by tauto))
      ((ρ c).toMonoidHom.comp (t.down.hom.toRingHom.toMonoidHom.comp
          (of ..))).toHomUnits.toAdditiveRight
  let powerHom : freeAb (PadicTest.tilt ⋙ reprBy (monoidAlg ℚ)) ⟶
      (kummerSeq (genericTestOver A)).X₂ :=
    freeAb.desc power fun _ _ _ _ ↦ AddMonoidHom.ext fun _ ↦ Gm.ext.2 (n ..).symm
  let α : freeAb (tiltPointsSum pointOrTorus) ⟶ (kummerSeq (genericTestOver A)).X₂ :=
    projFirst ≫ powerHom
  let κ := tiltedTate (A := A)
  let disc : freeAb twoDiscs ⟶ freeAb twoDiscs :=
    oneSub (charTwist χ <| cond ·.down (NNRat.coeHom : ℚ≥0 →+ ℚ) (-NNRat.coeHom))
  let torus : freeAb (tiltPointsSum pointOrTorus) ⟶ freeAb (tiltPointsSum pointOrTorus) :=
    oneSub (fun ⟨b⟩ ↦ b.rec (𝟙 _) (charTwist χ (.id _)))
  have originZero : origin ⟨true⟩ ≫ disc = 0 := by
    apply freeAb.hom_ext
    intro c y
    change (disc.app c).hom (((origin ⟨true⟩).app c).hom (FreeAddCommGroup.of y)) = 0
    erw [freeAb.desc_of]
    change ((oneSub (charTwist χ <| cond ·.down (NNRat.coeHom : ℚ≥0 →+
        ℚ) (-NNRat.coeHom))).app c).hom
      (.of ⟨⟨true⟩, ⟨evalZero _⟩⟩) = 0
    erw [freeAb.desc_of]
    simp only [charTwist_comp_evalZero]
    exact sub_self _
  have torusSquare : (α ≫ (kummerSeq (genericTestOver A)).g) ≫
      (cocycle (genericTestOver A)).extension.f = gluing ≫ f := by
    apply freeAb.hom_ext
    rintro c ⟨⟨_ | _⟩, y⟩
    · have origin : (gluing (𝟭 (CommAlg OFlat))).app c (FreeAddCommGroup.of ⟨⟨false⟩, y⟩) =
          FreeAddCommGroup.of ⟨⟨false⟩, ⟨evalZero _ ≫ y.down⟩⟩ := freeAb.desc_of ..
      have projection : (projFirst (B := pointOrTorus)).app c
          (FreeAddCommGroup.of ⟨⟨false⟩, y⟩) = 0 := freeAb.desc_of ..
      change ((cocycle (genericTestOver A)).extension.f.app c).hom
        (((kummerSeq (genericTestOver A)).g.app c).hom
          (powerHom.app c ((projFirst (B := pointOrTorus)).app c (.of ⟨⟨false⟩, y⟩)))) =
        f.app c ((gluing (𝟭 (CommAlg OFlat))).app c (.of ⟨⟨false⟩, y⟩))
      have powerZero : powerHom.app c 0 = 0 := (powerHom.app c).hom.map_zero
      erw [projection, origin, powerZero, ((kummerSeq (genericTestOver A)).g.app c).hom.map_zero,
        ((cocycle (genericTestOver A)).extension.f.app c).hom.map_zero]
      rw! (transparency := .all) [fGenerator]
      have zeroCoordinate : ((evalZero _ ≫ y.down).hom : OFlat[ℚ≥0] →ₐ[OFlat] _)
          (single 1 1) = 0 := by simp
      change (0 : (cocycle (genericTestOver A)).extension.X₂ c) =
        F c (0, 0) - F c (0, ρ c ((evalZero _ ≫ y.down).hom (single 1 1)))
      rw [zeroCoordinate, (ρ c).map_zero]
      exact (sub_self _).symm
    · let X : (ringOf (genericTestOver A)).obj c := ρ c (y.down.hom (single 1 1))
      let X' : (ringOf (genericTestOver A)).obj c := ρ c (y.down.hom (single (-1) 1))
      let v : (cocycle (genericTestOver A)).extension.X₂ c :=
        ((cocycle (genericTestOver A)).extension.f.app c).hom
          (((kummerSeq (genericTestOver A)).g.app c).hom (power c y))
      have row : (v + F c (0, X')).1.down.val • unimodularRow ⟨⟦(0, X')⟧⟩ =
          (F c (X - 1, 1)).1.down.val • unimodularRow ⟨⟦(X - 1, 1)⟧⟩ := by
        change (_ * (ε (0, X')).val) • unimodularRow ⟨⟦(0, X')⟧⟩ =
          (ε (X - 1, 1)).val • unimodularRow ⟨⟦(X - 1, 1)⟧⟩
        erw [mul_smul, ← h, ← h]
        simpa using ⟨rfl, Units.mul_inv _⟩
      have frame : v + F c (0, X') = F c (X - 1, 1) :=
        Prod.ext (ULift.ext_iff.2 (smul_unimodularRow_inj row).1)
          ((zero_add _).trans (congrArg FreeAddCommGroup.of (smul_unimodularRow_inj row).2))
      change ((cocycle (genericTestOver A)).extension.f.app c).hom
        (((kummerSeq (genericTestOver A)).g.app c).hom
          (powerHom.app c ((projFirst (B := pointOrTorus)).app c (.of ⟨⟨true⟩, y⟩)))) =
        f.app c ((gluing (𝟭 (CommAlg OFlat))).app c (.of ⟨⟨true⟩, y⟩))
      let negative := (discToTorus (-NNRat.coeHom) ≫ y.down)
      let positive := (discToTorus NNRat.coeHom ≫ y.down)
      have glue : (gluing (𝟭 (CommAlg OFlat))).app c (.of ⟨⟨true⟩, y⟩) =
          .of ⟨⟨false⟩, ⟨negative⟩⟩ - .of ⟨⟨true⟩, ⟨positive⟩⟩ := freeAb.desc_of ..
      have first : (projFirst (B := pointOrTorus)).app c (.of ⟨⟨true⟩, y⟩) = .of y :=
        freeAb.desc_of ..
      have powers : powerHom.app c (.of y) = power c y := freeAb.desc_of ..
      erw [glue, first, powers]
      change v = (f.app c).hom (.of ⟨⟨false⟩, ⟨negative⟩⟩ - .of ⟨⟨true⟩, ⟨positive⟩⟩)
      have negativeValue : f.app c (.of ⟨⟨false⟩, ⟨negative⟩⟩) = F c (0, 0) - F c (0, X') := by
        rw! (transparency := .all) [fGenerator]
        have coordinate : negative.hom (single 1 1) = y.down.hom (single (-1) 1) := by
          change y.down.hom (AddMonoidAlgebra.mapDomain (-(NNRat.coeHom : ℚ≥0 →+ ℚ)) (single 1 1)) =
              _
          rw [AddMonoidAlgebra.mapDomain_single]
          rfl
        change _ - F c (0, ρ c (negative.hom (single 1 1))) = _
        exact congrArg (fun x ↦ F c (0, 0) - F c (0, ρ c x)) coordinate
      have positiveValue :
          f.app c (.of ⟨⟨true⟩, ⟨positive⟩⟩) = F c (0, 0) - F c (X - 1, 1) := by
        rw! (transparency := .all) [fGenerator]
        have coordinate : positive.hom (single 1 1) = y.down.hom (single 1 1) := by
          change y.down.hom (AddMonoidAlgebra.mapDomain NNRat.coeHom (single 1 1)) = _
          rw [AddMonoidAlgebra.mapDomain_single]
          rfl
        let value : R.obj c := ρ c (positive.hom (single 1 1))
        change _ - F c (value - 1, 1) = _
        have same : value = X := congrArg (ρ c) coordinate
        exact congrArg (fun a ↦ F c (0, 0) - F c (a - 1, 1)) same
      calc
        v = (F c (0, 0) - F c (0, X')) - (F c (0, 0) - F c (X - 1, 1)) := by
          rw [eq_sub_of_add_eq frame]
          abel
        _ = _ := (congrArg₂ (· - ·) negativeValue positiveValue).symm.trans
          ((f.app c).hom.map_sub _ _).symm
  have discSquare : disc ≫ f = 0 := by
    apply freeAb.hom_ext
    rintro c ⟨⟨_ | _⟩, y⟩ <;>
      simp only [disc, Function.comp_def, NatTrans.comp_app, AddCommGrpCat.hom_comp,
        Functor.id_obj, Functor.comp_obj, AddMonoidHom.coe_comp, zero_app,
        AddCommGrpCat.hom_zero] <;>
      erw [freeAb.desc_of, map_sub, fGenerator, fGenerator] <;>
      simp [charTwist, G, hχ, root.1, -coe_algebraMap, -Functor.comp_obj] <;> rfl
  have kummerSquare : torus ≫ α = gluing ≫ κ ≫ (kummerSeq (genericTestOver A)).f := by
    apply freeAb.hom_ext
    rintro c ⟨⟨_ | _⟩, y⟩
    · have bottom : κ.app c ((gluing (𝟭 (CommAlg OFlat))).app c
          (.of ⟨⟨false⟩, y⟩)) = 0 := tiltedTate_gluing c _
      change α.app c (torus.app c (.of ⟨⟨false⟩, y⟩)) =
        (kummerSeq (genericTestOver A)).f.app c (κ.app c ((gluing (𝟭 _)).app c (.of ⟨⟨false⟩, y⟩)))
      rw! (transparency := .all) [bottom, ((kummerSeq (genericTestOver A)).f.app c).hom.map_zero]
      rfl
    · let p : (tiltPointsSum pointOrTorus).obj c := ⟨⟨true⟩, y⟩
      let twisted : (PadicTest.tilt ⋙ reprBy (monoidAlg ℚ)).obj c :=
        ⟨charTwist χ (.id _) ≫ y.down⟩
      let p' : (tiltPointsSum pointOrTorus).obj c := ⟨⟨true⟩, twisted⟩
      have twistImage : torus.app c (.of p) = .of p - .of p' := freeAb.desc_of ..
      have alpha (t : (PadicTest.tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
          α.app c (.of ⟨⟨true⟩, t⟩) = power c t := by
        have projection : (projFirst (B := pointOrTorus)).app c (.of ⟨⟨true⟩, t⟩) =
            .of t := freeAb.desc_of ..
        change powerHom.app c ((projFirst (B := pointOrTorus)).app c (.of ⟨⟨true⟩, t⟩)) = _
        erw [projection]
        exact freeAb.desc_of ..
      let adjoint : (kummerSeq (genericTestOver A)).X₁ c :=
        (tateGen (genericTestOver A)).app c (.of PUnit.unit)
      have bottom : κ.app c ((gluing (𝟭 (CommAlg OFlat))).app c (.of p)) =
          -adjoint := tiltedTate_gluing c p
      let rootImage : (kummerSeq (genericTestOver A)).X₂ c :=
        (kummerSeq (genericTestOver A)).f.app c adjoint
      have powers : power c twisted = power c y + rootImage := by
        refine AddMonoidHom.ext fun s ↦ Gm.ext.2 ?_
        have evaluation : ρ c (y.down.hom (lift OFlat OFlat[ℚ] ℚ
              (((algebraMap OFlat OFlat[ℚ] : OFlat →* OFlat[ℚ])).comp χ * of OFlat ℚ)
              (of OFlat ℚ (.ofAdd s)))) =
            ρ c (algebraMap OFlat _ (χ (.ofAdd s))) *
              ρ c (y.down.hom (of OFlat ℚ (.ofAdd s))) := by
          erw [lift_of, MonoidHom.mul_apply, map_mul, map_mul, AlgHom.commutes]
          rfl
        have generator : adjoint = _ := freeAb.desc_of ..
        change _ = _
        refine evaluation.trans ?_
        unfold rootImage
        rw! (transparency := .all) [generator]
        rw [G, hχ]
        simp only [MonoidHom.comp_apply, Units.coeHom_apply]
        exact mul_comm _ _
      change α.app c (torus.app c (.of p)) =
        (kummerSeq (genericTestOver A)).f.app c (κ.app c ((gluing (𝟭 _)).app c (.of p)))
      erw [twistImage, bottom, (α.app c).hom.map_sub,
        ((kummerSeq (genericTestOver A)).f.app c).hom.map_neg, alpha, alpha, powers]
      abel
  have generator : origin ⟨true⟩ ≫ κ = tateGen (genericTestOver A) :=
    freeAb.hom_ext fun _ _ ↦ rfl
  exact tilt_line_of_squares M ac χ f α κ generator originZero torusSquare discSquare kummerSquare

end

section

open CategoryTheory CommAlgCat Finsupp Ideal TotalH MonoidalCategory

section

seal locConstCoeff projLine


variable {C} [Category C] {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A}
  {M : TorsionCoeff g}

/-- Let θ be a family of self-extension classes of the coefficient of Θ over the points of P¹,
one of them `TorsionCoeff.cupClass`. If `lerayHirsch` for θ is bijective at ℤ[pt] and at
ℤ[P¹], the projective line formula holds at ℤ[pt]. -/
lemma line_formula_of_basis (Θ : Theory g) {I} {d : I → ℕ} (θ : ∀ i, H (restrictAlong _ Θ.F) _ (d
  i)) i (hi : (θ i).toTotalH = Θ.cupClass.toTotalH) (h : IsLerayHirschBasis θ (freeAb (pointFunctor
  _))) (h' : IsLerayHirschBasis θ (freeAb (projLineAlong g))) : IsLerayHirschBasis Θ.lineBasis
  (freeAb (pointFunctor _)) := line_formula_of_mulClass_injective Θ (fun v w k ↦ single_injective i
  (h.1 (by simp only [lerayHirsch_single, hi, ← Θ.sliceEquiv_mulClass, k]; rfl))) fun x k ↦
  (h.2 _).imp' (· i) fun w e ↦ (Finsupp.ext_iff.1 (((isClosedClass_lerayHirsch.iff_of_isIso
  (freeAb.map (λ_ _).inv ≫ freeAb.prod (pointFunctor _) _)).1 h').1 ((lerayHirsch_naturality θ _
  (fun _ _ ↦ Θ.mulClass_naturality ..) w).trans (by rwa [lerayHirsch_single,
  map_restrictAlong_etaClass, e, hi]))) i).trans (by simp)

/-- For a test c over A, the class η·1 in H² with locally constant ℤ/ℓ coefficients, pulled back
to the functor (B, x ∈ P¹(B)) ↦ Hom(c, B). -/
def etaOneClass c := H.map _ (freeAb.map (toUnit (testOfPoint A _ ⋙ reprBy c))) 2
  (.map _ oneLocConst 2 Theory.locallyConstant.cupClass)

private lemma comp_restrict_pull_map {D D' : Type 1} [Category D] [Category D']
    (φ : D' ⥤ D) {N N₁ F : AbFunctor D} {N' K : AbFunctor D'}
    (α : N' ⟶ (restrictAlong φ).obj N) (f : N ⟶ N₁)
    {n : ℕ} (x : H N₁ F n) (T : TotalH ((restrictAlong φ).obj F) K) :
    comp ((Comparison.restrict φ F).pull α n (H.map F f n x)).toTotalH T =
      pullbackAlong (α ≫ (restrictAlong φ).map f)
        (mapThenComp (restrictAlong φ) T x.toTotalH) := by
  have functorial : (H.map F f n x).mapExactFunctor (restrictAlong φ) =
      H.map ((restrictAlong φ).obj F) ((restrictAlong φ).map f) n
        (x.mapExactFunctor (restrictAlong φ)) := by
    simp [H.map, Abelian.Ext.precomp, Abelian.Ext.bilinearComp_apply_apply,
      Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  have pulled : (Comparison.restrict φ F).pull α n (H.map F f n x) =
      H.map ((restrictAlong φ).obj F) (α ≫ (restrictAlong φ).map f) n
        (x.mapExactFunctor (restrictAlong φ)) := by
    rw [H.map_comp, ← functorial]
    exact congrArg (H.map ((restrictAlong φ).obj F) α n) (Abelian.Ext.comp_mk₀_id _)
  have total :
      (H.map ((restrictAlong φ).obj F) (α ≫ (restrictAlong φ).map f) n
        (x.mapExactFunctor (restrictAlong φ))).toTotalH =
      pullbackAlong (α ≫ (restrictAlong φ).map f) (TotalH.map (restrictAlong φ) x.toTotalH) := by
    rw [Abelian.Ext.toTotalH, TotalH.map_of, homClass_comp_of]
  exact (congrArg (fun h : H N' ((restrictAlong φ).obj F) n ↦ comp h.toTotalH T) pulled).trans
    ((congrArg (fun h ↦ comp h T) total).trans (comp_assoc ..))

lemma pull_etaOneClass {T c} (u : pointFunctor C ⟶ g ⋙ reprBy c) :
    comp ((Comparison.restrict (Functor.Elements.precomp g _) _).pull
      (freeAbMap ((elementsProj _).whiskerLeft u)) 2 (etaOneClass c)).toTotalH T =
    pullbackAlong (oneLocConst (g := elementsProj _ ⋙ g)) (comp T M.cupClass.toTotalH) := by
  let Y : TestOver A ⥤ Type 1 := ringOf (𝟭 (TestOver A)) ⋙ projLine
  let φ := Functor.Elements.precomp g Y
  let f : freeAb (testOfPoint A projLine ⋙ reprBy c) ⟶ locConstAlong (testOfPoint A projLine) :=
    freeAb.map (toUnit (testOfPoint A projLine ⋙ reprBy c)) ≫ oneLocConst
  have eta : etaOneClass c = H.map _ f 2 Theory.locallyConstant.cupClass := (H.map_comp ..).symm
  have one : freeAbMap ((elementsProj (g ⋙ Y)).whiskerLeft u) ≫ (restrictAlong φ).map f =
      oneLocConst (g := elementsProj (g ⋙ Y) ⋙ g) := freeAb.hom_ext fun _ _ ↦ rfl
  have natural :
      mapThenComp (restrictAlong φ) T
          (Theory.locallyConstant (A := A)).cupClass.toTotalH =
        comp T M.cupClass.toTotalH :=
    Theory.locallyConstant.onElements.etaAt_naturality φ M.onElements T _
  rw [eta]
  refine (comp_restrict_pull_map φ _ f _ T).trans ?_
  exact (congrArg _ natural).trans
    (congrArg (fun f ↦ pullbackAlong f (comp T M.cupClass.toTotalH)) one)

variable (A) (k : Type) [Field k] [Algebra A k]

/-- For an A-algebra k that is a field, the restriction of scalars functor from test k-algebras to
test A-algebras. -/
def TestOver.resScalars : TestOver k ⥤ TestOver A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ restrictAlg ..) (·.property)

/-- On test k-algebras B, the map from the point to the functor B ↦ Hom_A(k, B) that picks the
structure map k → B. -/
def TestOver.structurePt [IsAlgClosed k] :
    pointFunctor _ ⟶ resScalars A k ⋙ reprBy ⟨of A k, isTest_of_preValuationRing⟩ := by
  refine sectionMap ⟨fun (B : TestOver k) ↦
    ⟨⟨CommAlg.homOfRingHom (algebraMap k B.obj) (fun _ ↦ rfl)⟩⟩, ?_⟩
  intro B B' f
  exact congr(⟨⟨$(by ext x; exact f.hom.hom.commutes x)⟩⟩)

lemma hasUnivPoints_structurePt [IsAlgClosed k] :
    (Comparison.restrict (TestOver.resScalars A k) Theory.locallyConstant.F).HasUnivPoints
      (TestOver.structurePt A k) := by
  intro B y
  let φ : k →ₐ[A] B.obj := y.down.hom.hom
  let algebra : Algebra k B.obj := φ.toRingHom.toAlgebra
  let B' : TestOver k := ⟨of k B.obj, B.property⟩
  let s : B ⟶ (TestOver.resScalars A k).obj B' :=
    ⟨CommAlg.homOfRingHom (RingHom.id B.obj) fun x ↦ (φ.commutes x).symm⟩
  refine ⟨B', ⟨⟩, s, rfl, ?_, ?_⟩
  · intro D z f e
    have linear (x : k) : f.hom.hom (algebraMap k B.obj x) = algebraMap k D.obj x :=
      (congrArg (fun a ↦ a.down.hom.hom x) e).symm
    refine ⟨⟨CommAlg.homOfRingHom f.hom.hom.toRingHom linear⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro other ⟨-, composite⟩
    ext x
    exact congrArg (fun a ↦ a.hom.hom x) composite
  · exact ConcreteCategory.bijective_of_isIso ((locConstCoeff _).map (𝟙 _))

/-- The absolutely integrally closed valuation ring A, viewed as a test over itself. -/
abbrev TestOver.ofSelf (A) [CommRing A] [IsAICLocal A] [PreValuationRing A] : TestOver A :=
  ⟨of A A, isTest_of_preValuationRing⟩

lemma pointMap_ofSelf_bijective {A} [CommRing A] [IsAICLocal A] [PreValuationRing A] :
  AllBijective (@pointMap _ _ (pointFunctor _) (TestOver.ofSelf A) ⟨⟩
  ·) := fun _ ↦ ⟨fun _ _ _ ↦ congr(⟨⟨$(by ext)⟩⟩), (⟨⟨⟨structureMap⟩⟩, .refl ·⟩)⟩

variable [PreValuationRing A]

/-- Let A be a valuation ring whose non-zero elements are units in all g(d), and M a coefficient
along g with multiplication by η non-zero on the cohomology of the point. Then the
projective line formula holds for locally constant ℤ/ℓ-valued functions on tests over A. -/
lemma hasLineFormula_of_cupClass_ne_zero (hg : ∀ d, ∀ a ≠ 0, IsUnit (algebraMap A (g d).obj a)) (M :
  TorsionCoeff g) (ne : ¬∀ y, lerayHirsch M.lineBasis (freeAb (pointFunctor C)) (.single false
  y) = 0) : Theory.locallyConstant (A := A).HasLineFormula := lerayHirsch_bijective_of_repr fun _ ↦
  lerayHirsch_bijective_of_fields isDetectedAtPoints_projLine fun ⟨k, o⟩ _ hc ↦ let := hc.toField
  have := o.isAlgClosed
  have := InvertsPrime.mk (map_natCast (algebraMap A k) ℓ ▸ InvertsPrime.isUnit_prime.map _)
  have z (c : TestOver k) : (@IdealFamily.ofMaximalIdeal k _ _).I c = ⊥ :=
    (congrArg (Ideal.map _) IsLocalRing.maximalIdeal_eq_bot).trans Ideal.map_bot
  let Θ : Theory (TestOver.resScalars A k ⋙ 𝟭 _) := {Theory.locallyConstant with}
  (exists_lerayHirsch_basis Theory.locallyConstant.toTorsionCoeff.onElements
      isDetectedAtPoints_projLine
    .of_top_le ⟨2, Θ.cupClass⟩).elim fun b t ↦
    (TorsionCoeff.HasLineFormula.bijective_iff_of_hasUnivPoints _ (hasUnivPoints_structurePt A k)).2
    (line_formula_of_basis Θ _ ⟨_, t.1 fun e ↦ ne (M.comp_oneLocConst_surjective.forall.2 fun T ↦ by
  let l Q {T} h h' : (residueTest (.ofSelf A) Q).right ⟶ T :=
    ⟨ofHom (ResidueField.liftₐ _ structureMap.hom' h h')⟩
  have z : etaOneClass _ = 0 := (H.map_map ..).symm.trans (((PrimeSpectrum.le_iff_specializes
    ..).1 bot_le).mem_open (isDetectedAtPoints_projLine.1 _ 2 (etaOneClass _)).1 ((H.map_map
    ..).trans ((isDetectedAtPoints_projLine.2 _ ⟨k, o⟩ (l (.comap _ ⊥) le_rfl fun _ ↦ .mk0 _)
    (Field.toIsField (ResidueField _)) hc 2).1 ((H.map_map ..).trans (((hasUnivPoints_structurePt A
    k).on_elements.isBijective 2).1 (DirectSum.of_injective _ (((comp_id.congr
    (congrArg _ id_comp)).1 (pull_etaOneClass (M := Θ.toTorsionCoeff) _)).trans
      (by rw! (transparency := .all) [e]
          let Y := ringOf (𝟭 (TestOver A)) ⋙ projLine
          let φ := Functor.Elements.precomp (TestOver.resScalars A k) Y
          let p := (Comparison.restrict φ (Theory.locallyConstant (A := A)).onElements.F).pull
            (freeAbMap (φ := φ) (Y := testOfPoint A projLine ⋙ reprBy
              ⟨CommAlgCat.of A k, isTest_of_preValuationRing⟩)
              ((elementsProj (TestOver.resScalars A k ⋙ Y)).whiskerLeft
              (TestOver.structurePt A k))) 2
          with_unfolding_all simp only [map_zero]
          change 0 = (p 0).toTotalH
          rw [p.map_zero]
          exact (map_zero (DirectSum.of _ 2)).symm))))))))
  erw [lerayHirsch_single, map_comp_assoc, map_homClass, ← pull_etaOneClass (sectionMap
    ⟨(⟨l ⊥ bot_le <| hg ·⟩), fun _ ↦ congr(⟨⟨ofHom $(ResidueField.algHom_ext (by ext))⟩⟩)⟩), z]
  rw! (transparency := .all) [Abelian.Ext.toTotalH, map_zero, map_zero]
  exact (TotalH.comp.flip _).map_zero)⟩ rfl
      (isClosedClass_lerayHirsch.of_bijective _ pointMap_ofSelf_bijective (t.2 _ (z _)))
    (isClosedClass_lerayHirsch.of_bijective (E := _ ⋙ projLinePow Unit) {app _ := ↾_} (fun _ ↦
    (Equiv.funUnique ..).bijective)
    (bijective_lerayHirsch_iff.2 (isAffinelyCovered_projLinePow.devissage_bijective
    lerayHirsch.devissage (bijective_lerayHirsch_iff.1 <| t.2 · (z _))) :)))

/-- Known result: projective line formula, here for locally constant coefficients. -/
lemma hasLineFormula_locallyConstant [Algebra A ℂ_[ℓ]] [FaithfulSMul A ℂ_[ℓ]] :
  Theory.locallyConstant (A := A).HasLineFormula :=
  have m := isAcyclicAt_almostCoeff (N := _ ⧸ span {pFlat}) (by simp [Algebra.smul_def])
  hasLineFormula_of_cupClass_ne_zero A (fun d _ k ↦ .map d.structMap (by simpa)) (tiltTheory A _
    m).toTorsionCoeff fun z ↦ by simpa [Submodule.mem_smul_top_iff, mem_span_singleton_mul,
    pFlat_ne_zero] using
    (LinearMap.ker_tensorProductMk _).le ((TensorProduct.lid OFlat _).symm.injective
    (ULift.up_injective ((sectionEquiv ..).injective
    ((m _).bijective_totalH.1 ((IsCohomEquiv.of_bijective (p := toUnit (_ ⋙ reprBy _)) fun _ ↦
    ⟨fun _ _ _ ↦ congr(⟨$(isInitialSelf.hom_ext ..)⟩), (⟨⟨structureMap⟩,
    .refl ·⟩)⟩).bijective_totalH.2.forall₂.2 (fun v w ↦ congrArg _ (single_injective _
    ((hasLineFormula_tiltTheory ..).1 (by erw [z, z])))) ..)))) : _ ⊗ₜ ⟨_, not_isUnit_pFlat⟩ = 0)

/-- Let P_i: Y → Z be finitely many maps, Z proper. U ⊂ Y is dense for Λ if it contains each
point x in a test ring for which some geometric point z has P_i(z) = P_j(z) ⇒ P_i(x) =
P_j(x) for all i, j. -/
lemma IsProperOver.isCohomDense_of_coincidences {Λ Y Z D s} (h : @IsProperOver Z D s) {U J}
  [Finite.{1} J] (P : J → (Y ⟶ Z)) (H : ∀ {k} [Field k] [IsAlgClosed k] z B x,
  (P · B.obj x).FactorsThrough (P · ⟨k⟩ z) → x ∈ U B) : IsCohomDense (Y := testIncl.comp Y)
  (locConstCoeff Λ) U := by
  let V (ε : J → Set J) : Subfunctor Y :=
    ⟨fun A ↦ {y | ∀ i, ∀ j ∈ ε i, P i A y = P j A y},
      fun f y hy i j hij ↦ by simpa using congrArg (Z.map f) (hy i j hij)⟩
  refine .of_affine_cover (V := V) (fun ε ↦ isRelAffine_of_zero_unit_locus fun {R} y ↦ ?_)
    fun {K} _ _ O y ↦ ?_
  · choose I hI using h.diagonal_closed
    refine ⟨⋃ (i) (j ∈ ε i), I _ (P i _ y) (P j _ y), ∅, fun B f ↦ ?_⟩
    have pair (i j : J) : Z.map f ((P i).app R y) = Z.map f ((P j).app R y) ↔
        ∀ a ∈ I R ((P i).app R y) ((P j).app R y), f a = 0 :=
      (hI R _ _ B f).trans le_iff_mem_imp_mem
    aesop (add simp [V, pair])
  · let z : Y.obj (CommRingCat.of K) := Y.map (CommRingCat.ofHom O.subtype) y
    refine ⟨fun i ↦ {j | P i _ z = P j _ z}, ?_, fun i j hij ↦ ?_⟩
    · intro B x hx
      exact H z B x (fun _ _ e ↦ hx _ _ e)
    · have generic : Z.map (CommRingCat.ofHom O.subtype) ((P i).app _ y) =
          Z.map (CommRingCat.ofHom O.subtype) ((P j).app _ y) := by
        simpa [z, CategoryTheory.NatTrans.naturality_apply] using hij
      exact h.injective_map_valuationSubring O generic

end

open CartesianMonoidalCategory Finset IsLocalRing projLine Subfunctor relFreeAb

open Polynomial hiding comp


variable {Γ} [Category Γ] {ℓ d} {A B R T : Type} [CommRing A] {g : Γ ⥤ TestOver A} [CommRing B]
  [CommRing R] {E Y : TestOver A ⥤ Type 1} {U V : Subfunctor Y} [CommRing T] [Algebra A T]
  (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

/-- For rows r_i = (a_i, b_i), the ideal of B generated by φ(J) and (∏ b_i)·Σ_m φ(Φ_m) ∏
a_i^{m_i} b_i^{deg_i Φ − m_i}, the multihomogenised Φ times all b_i. -/
def multihomIdeal (Φ : MvPolynomial _ A) J (φ : A →+* B) (r : Fin d → B × B) :=
  span {(∑ m ∈ Φ.support, φ
  (Φ.coeff m) * ∏ i, (r i).1 ^ m i * (r i).2 ^ (Φ.degreeOf i - m i)) * ∏ i, (r i).2} ⊔ .map φ J

lemma map_multihomIdeal Φ {J} {φ : A →+* _} (f : B →+* R) {r r'} {l : Fin d → Rˣ} (h : ∀ i, .map f f
  (r i) = (l i).val • r' i) : (multihomIdeal Φ J φ r).map f = multihomIdeal Φ J (f.comp φ) r' := by
  erw [Ideal.map_sup, multihomIdeal,
    ← span_singleton_mul_right_unit (∏ i, l i * l i ^ Φ.degreeOf i).isUnit]
  simp_all only [map_span, Set.image_singleton, map_mul, map_sum, map_prod,
    map_pow, RingHom.coe_comp, Function.comp_apply, Units.val_mul, Units.coe_prod,
    Units.val_pow_eq_pow_val, J.map_map, Finset.sum_mul, Prod.ext_iff, mul_assoc,
    ← prod_mul_distrib]
  congr! 6
  rename_i exponent support i _
  have first := (h i).1
  have second := (h i).2
  change f (r i).1 = (l i : R) * (r' i).1 at first
  change f (r i).2 = (l i : R) * (r' i).2 at second
  rw [first, second, mul_pow, mul_pow, ← pow_mul_pow_sub _ (Φ.monomial_le_degreeOf _ support)]
  ring

variable (A T) in
/-- For an A-algebra T, its functor of points c ↦ Hom_A(T, c) on tests over A. -/
abbrev testSpec := (ObjectProperty.ι _ : TestOver A ⥤ _) ⋙ reprBy (of A T)

/-- A point ψ of Spec T with values in a test A-algebra c, viewed as an A-algebra homomorphism T
→ c. -/
abbrev testSpec.asAlgHom {c} (ψ : testSpec A T c) : T →ₐ[A] c.obj := ψ.down.hom

/-- For a in T, the subfunctor of Spec T (on tests over A) of the points ψ at which ψ(a) is a
unit. -/
def testUnitLocus (a : T) : Subfunctor (testSpec A T) :=
  ⟨fun _ ↦ {ψ | IsUnit (testSpec.asAlgHom ψ a)}, fun f _ ↦ .map f.hom.hom'⟩

open IsLocalization Away Algebra in
lemma testUnitLocus.nonempty_iso_away (a : T) (L :=
  Localization.Away a) [CommRing L] [Algebra A L] [Algebra T L] [IsScalarTower A T L] [Away a L] :
  Nonempty (testSpec A L ≅ (testUnitLocus a).toFunctor) :=
  ⟨NatIso.ofComponents fun c ↦ Equiv.toIso
    { toFun φ := ⟨⟨ofHom (algHom A T L) ≫ φ.down⟩, (algebraMap_isUnit a).map φ.down.hom⟩
      invFun ψ := ⟨ofHom (liftAlgHom a ψ.property)⟩
      left_inv φ := ULift.down_injective <| CommAlgCat.hom_ext <|
        algHom_ext (.powers a) (AlgHom.ext (lift_eq (S := L) _))
      right_inv ψ := Subtype.ext <| ULift.down_injective <| CommAlgCat.hom_ext <|
        AlgHom.ext fun _ ↦ IsLocalization.lift_eq .. }⟩

/-- For e: A[X_1,…,X_d] ≅ T, the map from Spec T to (P¹)^d on tests over A sending ψ to the
points (ψ(e X_i) : 1). -/
def affineToLines : testSpec A T ⟶ ringOf (𝟭 _) ⋙ projLinePow (Fin d) :=
  ⟨fun _ ↦ ↾fun ψ i ↦ affinePt (testSpec.asAlgHom ψ (e (.X i))), fun _ _ _ ↦
  congr(↾fun _ _ ↦ $(.symm (map_affinePt ..)))⟩

seal Finset.sum in
instance : Mono (affineToLines e) := mono_of_app_injective fun c ψ χ
  h ↦ congr(⟨$((cancel_epi (isoMk e).hom).1 (by ext; exact affinePt_injective congr($h _)))⟩)

lemma multihomIdeal_eq_top_iff {a : T} {c : TestOver A}
    {q : (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d)).obj c} :
    multihomIdeal (e.symm a) ⊥ (algebraMap A c.obj)
  (unimodularRow <| q ·) = ⊤ ↔ q ∈ range ((testUnitLocus a).ι ≫ affineToLines e) c := by
  have atPoint (ψ : testSpec A T c) :
      multihomIdeal (e.symm a) ⊥ (algebraMap A c.obj)
        (fun i ↦ unimodularRow ((affineToLines e).app c ψ i)) = ⊤ ↔
      ψ ∈ (testUnitLocus a).obj c := by
    let χ : MvPolynomial (Fin d) A →+* c.obj :=
      ((testSpec.asAlgHom (A := A) (T := T) ψ).comp e.toAlgHom).toRingHom
    have rows (i : Fin d) : ∃ ε : ((ringOf (𝟭 (TestOver A))).obj c)ˣ,
        Prod.map χ χ (MvPolynomial.X i, 1) =
          ε.val • unimodularRow ((affineToLines e).app c ψ i) := by
      refine (exists_unit_smul_unimodularRow (B := (ringOf (𝟭 (TestOver A))).obj c)
        ((χ (.X i) - 1 : c.obj), 1)).imp fun ε hε ↦ ?_
      rw [show (affineToLines e).app c ψ i =
        affinePt (B := (ringOf (𝟭 (TestOver A))).obj c) (χ (.X i)) from rfl]
      change _ = ε.val • unimodularRow
        (⟨⟦((χ (.X i) - 1 : c.obj), 1)⟧⟩ : projLine.obj ((ringOf (𝟭 (TestOver A))).obj c))
      change (χ (.X i), χ 1) = _
      have scalar : (1 + (χ (.X i) - 1) * 1, (1 : c.obj)) = (χ (.X i), 1) :=
        Prod.ext (by ring) rfl
      change (1 + (χ (.X i) - 1) * 1, (1 : c.obj)) = _ at hε
      rw [scalar] at hε
      simpa only [map_one] using hε
    choose ε hε using rows
    have scalar : χ.comp (algebraMap A (MvPolynomial (Fin d) A)) = algebraMap A c.obj :=
      ((testSpec.asAlgHom (A := A) (T := T) ψ).comp e.toAlgHom).comp_algebraMap
    rw [← scalar, ← map_multihomIdeal (J := ⊥) (e.symm a) χ hε]
    simp [χ, multihomIdeal, ← MvPolynomial.eval₂_eq', map_span, testUnitLocus]
  constructor
  · intro top
    have unit (i : Fin d) : IsUnit (unimodularRow (q i)).2 := by
      rw! (transparency := .all) [multihomIdeal, Ideal.map_bot, sup_bot_eq,
        Ideal.span_singleton_eq_top] at top
      exact isUnit_of_dvd_unit (dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun j ↦ (unimodularRow (q j)).2) (mem_univ i)) _) top
    have affine (i : Fin d) : ∃ x : c.obj, affinePt x = q i := by
      obtain ⟨x, hx⟩ := (unit i).dvd.imp (affinePt_eq_map (𝟙 _) (q := q i))
      refine ⟨x, hx.trans ?_⟩
      simp
    choose x hx using affine
    let eval : MvPolynomial (Fin d) A →ₐ[A] c.obj := MvPolynomial.aeval x
    let ψ : testSpec A T c := ⟨ofHom (eval.comp e.symm)⟩
    have image : (affineToLines e).app c ψ = q := by
      funext i
      change affinePt (B := (ringOf (𝟭 (TestOver A))).obj c)
        (eval (e.symm (e (MvPolynomial.X i)))) = q i
      simpa only [eval, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X] using hx i
    exact ⟨⟨ψ, (atPoint ψ).1 (image.symm ▸ top)⟩, image⟩
  · rintro ⟨⟨ψ, mem⟩, rfl⟩
    exact (atPoint ψ).2 mem


variable [InvertsPrime A ℓ] (D : ComparedTheory g)

/-- For a local ring A, the subfunctor of Y of all points over those tests c in which the
maximal ideal of A generates the unit ideal. -/
abbrev offClosedFibre Y := (@IdealFamily.ofMaximalIdeal A _ _).topLocus.preimage (toUnit Y)

namespace ComparedTheory

/-- Excision: suppose that, Zariski locally, every point of Y lies in U or the image of u: E →
Y, and points with equal image agree or lie in u⁻¹U. Then `ComparedTheory.IsGood` holds for
ℤ[E]/ℤ[u⁻¹U] exactly when it holds for ℤ[Y]/ℤ[U]. -/
lemma isGood_iff_of_locally_bijective (u : E ⟶ Y) (s : IsLocallyEverything (ringOf (𝟭 _)) (.range
  u ⊔ U)) (i : IsLocallyEverything (ringOf (𝟭 _)) (Y := fibreProd u u)
  ⟨fun c ↦ {x : (fibreProd u u).obj c |
    relFreeAb.mk (U.preimage u) ((fibreProd.fst u u).app c x) =
      relFreeAb.mk (U.preimage u) ((fibreProd.snd u u).app c x)},
    fun f _ ↦ congrArg ((relFreeAb (U.preimage u)).map f)⟩ := by
  exact fun _ ⟨(a, b), e⟩ m _ ↦ ⟨1, m.one_notMem, by cases (by apply_rules [Subtype.ext] : a = b)
    <;> tauto⟩) : D.IsGood (relFreeAb (U.preimage u)) ↔ D.IsGood (relFreeAb U) :=
  D.isGood_iff_of_isCohomEquiv (map u le_rfl) fun g z ↦
  LocalIso.isCohomEquiv ⟨fun c ↦ Quot.ind (mem_of_map_eq_zero u (π _) _ (fun x y e ↦ (z (i.whisker
  g)).of_preimage_le (pointMap ⟨(_, _), e⟩) fun _ _ ↦ sub_eq_zero.2) (by simp_all [mk_eq_zero])),
  fun c ↦ mem_of_mk_mem (U := .whisker ..) (.comap _ (locallyZero ..)) fun y ↦ (z
  (s.whisker g)).of_preimage_le (pointMap y) fun _ _ ↦ (QuotientAddGroup.eq_zero_iff _).2 ∘ Or.rec
  (.imp' (relFreeAb.mk _) fun _ ↦ congrArg (relFreeAb.mk U)) (⟨0, mk_eq_zero · |>.symm⟩)⟩

/-- For N flat and ξ in total Ext(P, T), T the Tate module, the operation y ↦ p^*((π^*y)·ξ) from
Ext(K∘g, Θ) to Ext(N'∘g, Θ), natural in the theory Θ. -/
def mulClassOp {N N' K P : AbFunctor (TestOver A)} [HasFlatValues N] (ξ :
  TotalH P (tateModule (𝟭 _))) (p : N' ⟶ abTensor N P) (π : N ⟶ K) : NaturalOp 0 K N' :=
  ⟨fun t ↦ (pullbackAlong (t.g.whiskerLeft p)).comp ((t.Θ.mulClass (.map (restrictAlong _) ξ)).comp
  (pullbackAlong (t.g.whiskerLeft π))), by
  intros; erw [mapThenComp_comp map_homClass, TorsionCoeff.mulClass_naturality (S := _ ⋙ N) (P :=
    _ ⋙ P), map_restrictAlong_restrictAlong _ _ ξ, map_comp_assoc, map_homClass]; rfl⟩

/-- Let V ⊂ Y and S ⊂ P¹ the complement of (0 : 1). If `ComparedTheory.IsGood` holds for the pair (Y
× P¹, V × P¹ ∪ Y × S), it holds for the pair (Y, V). -/
lemma isGood_of_prod_projLine : D.IsGood (relFreeAb (V.preimage (fst ..) ⊔ (affineChart.whisker
  (ringOf (𝟭 _))).preimage (snd ..))) → D.IsGood (relFreeAb V) := by
  intro productGood
  let chart : Subfunctor (projLineAlong (𝟭 (TestOver A))) := affineChart.whisker _
  let product := V.preimage (fst Y (projLineAlong (𝟭 _))) ⊔
    chart.preimage (snd Y (projLineAlong (𝟭 _)))
  have ⟨ξ, liftEta⟩ : ∃ ξ : TotalH (relFreeAb chart) (tateModule (𝟭 _)),
      pullbackAlong (relFreeAb.π chart) ξ = (etaClass (𝟭 _)).toTotalH :=
    ((TotalH.exact_triangle (shortExact chart).2 _).1 _).1
      (comp_etaClass_eq_zero_of_isUnit chart.ι fun _ ↦ (·.property))
  let restrict : NaturalOp 1 (relFreeAb product) (relFreeAb V) :=
    ⟨fun t ↦ pullbackAlong (map (U := product.whisker t.g) (U' := V.whisker t.g)
      (CartesianMonoidalCategory.lift (𝟙 _)
        (toUnit _ ≫ sectionMap (projLinePow.component t.points 0)))
      (by tauto)), by intros; exact mapThenComp_comp map_homClass⟩
  refine D.isGood_of_retract ![mulClassOp ξ (relFreeAb.prod V chart) (abCoker.π _)]
    ![restrict.integrate] (fun t x ↦ ?_) productGood
  rw [Fin.sum_univ_one]
  refine .trans (congrArg t.line_formula.integrate ?_) (t.line_formula.integrate_mul_cupClass _ 0)
  refine (congrArg _ map_homClass_comp).trans ?_
  conv_rhs => erw [map_zero, add_zero, ← TorsionCoeff.sliceEquiv_mulClass,
    ← map_restrictAlong_etaClass (g := 𝟭 _), ← liftEta, map_homClass_comp, map_comp_assoc,
    map_homClass]
  simp only [sliceEquiv, AddEquiv.ofBijective_apply, restrict]
  conv_rhs =>
    rw! (transparency := .all) [AddMonoidHom.comp_apply, TotalH.map_comp, map_homClass]
  refine comp_assoc_of_sq ?_ _
  rw! (transparency := .all) [← homClass_comp, ← homClass_comp]
  exact congrArg homClass (relFreeAb.hom_ext (U := .whisker ..))

variable (L : D.IsGood (relFreeAb IdealFamily.ofMaximalIdeal.topLocus)) [Algebra A R] (P :
  StandardEtalePair R)

open AdjoinRoot Ideal.Quotient testSpec Finsupp

/-- For a standard étale pair (f, g) over R: the pairs (y, x) over one point of R with f(y) = 0,
g(y) and g(x) units, and f(x) an associate of x − y. -/
def rootPairs : Subfunctor ((testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
    (testUnitLocus P.g).toFunctor) where
  obj c := {pair |
    Associated (asAlgHom (c := c) pair.2.val P.f)
      (asAlgHom pair.2.val X - asAlgHom pair.1.val (root P.f)) ∧
      ∀ r : R, asAlgHom pair.1.val (AdjoinRoot.of P.f r) = asAlgHom pair.2.val (C r)}
  map f := by
    rintro ⟨w, ψ⟩ ⟨h_assoc, h_const⟩
    refine ⟨?_, fun r ↦ congrArg f.hom.hom (h_const r)⟩
    change Associated (f.hom.hom (asAlgHom ψ.val P.f))
      (f.hom.hom (asAlgHom ψ.val X) - f.hom.hom (asAlgHom w.val (root P.f)))
    simpa only [map_sub] using h_assoc.map f.hom.hom

lemma exists_notMem_of_rootPairs {P : StandardEtalePair R} {c : TestOver A} {t ε : c.obj}
    {m : Ideal c.obj} (w : AdjoinRoot P.f →ₐ[A] c.obj) (ψ : R[X] →ₐ[A] c.obj) [IsPrime m]
    (n : IsUnit (w (.mk _ P.g)) ∨ IsUnit (ψ P.g)) {S : ∀ d, (c ⟶ d) → _} (o :
  ε ∉ m) (k : t ∈ m) (s : ∀ d f h i, IsUnit (f.hom.hom ε) → (⟨⟨ofHom w ≫ f.hom⟩, h⟩,
  ⟨⟨ofHom ψ ≫ f.hom⟩, i⟩) ∈ rootPairs P d → S d f) (j : ψ X = w (root
  _) + t ∧ ∀ r : R, w r = ψ (C r) := by simp_all) : ∃ a ∉ m, ∀ d f, IsUnit (f.hom.hom a) →
  S d f := by
  have T p : ∃ r, ψ p = w (.mk _ p) + r * t ∧ r - ψ p.derivative ∈ m := p.recOnHorner ⟨0, by simp⟩
    (by simp; grind) fun p _ ↦ .imp' (· * w (root _) + ψ p) (by simp_all [← eq_zero_iff_mem]; grind)
  obtain ⟨⟨r⟩, ⟨⟩, ⟨_, _, _, e⟩⟩ := T P.f, T P.g, P.cond,
      n.imp m.notMem_of_isUnit m.notMem_of_isUnit
  replace e := congr(Ideal.Quotient.mk m (ψ $e.symm))
  use w (.mk _ P.g) * ψ P.g * ε * r, fun _ ↦ by simp_all [← eq_zero_iff_mem]
  simpa using! (s · · · · · ∘ fun _ ↦ by
    constructor <;> simp [asAlgHom, *, associated_unit_mul_left])

private def principalIdeal (a : T) (J : Ideal A) :
    IdealFamily (elementsProj (projLinePow (Fin d) ⊗ reprBy (.of A))) :=
  ⟨fun x ↦ multihomIdeal (e.symm a) J x.val.2.down.hom' (unimodularRow ∘ x.val.1),
    (·.map_val ▸ map_multihomIdeal _ _ fun _ ↦ unimodularRow_map ..)⟩

private lemma principalOpen_le (a : T) :
    .range ((testUnitLocus a).ι ≫ affineToLines e) ⊔ offClosedFibre _ ≤
      (principalIdeal e a (maximalIdeal A)).pullToTests.topPoints := by
  intro c q h
  change multihomIdeal (e.symm a) (maximalIdeal A) (algebraMap A c.obj)
    (fun i ↦ unimodularRow (q i)) = ⊤
  rcases h with h | h
  · have form : multihomIdeal (e.symm a) ⊥ (algebraMap A c.obj)
        (fun i ↦ unimodularRow (q i)) = ⊤ :=
      (multihomIdeal_eq_top_iff e).2 h
    unfold multihomIdeal at form ⊢
    exact eq_top_mono (sup_le_sup_left (Ideal.map_mono bot_le) _) form
  · change Ideal.map (algebraMap A c.obj) (maximalIdeal A) = ⊤ at h
    unfold multihomIdeal
    rw [h, sup_top_eq]

private lemma principalOpen_descent (a : T) :
    D.IsGood (relFreeAb (.range ((testUnitLocus a).ι ≫ affineToLines e) ⊔ offClosedFibre _)) ↔
      D.IsGood (relFreeAb (principalIdeal e a (maximalIdeal A)).pullToTests.topPoints) := by
  let Q := @IdealFamily.ofMaximalIdeal A _ _
  let W := (principalIdeal e a (maximalIdeal A)).pullToTests.topPoints
  let U := Subfunctor.range ((testUnitLocus a).ι ≫ affineToLines e) ⊔ offClosedFibre _
  refine D.isGood_iff_of_isCohomEquiv (relFreeAb.map (𝟙 _) (principalOpen_le e a)) fun g z ↦
    isCohomEquiv_of_le (U := W.whisker g) (U' := U.whisker g) (fun _ ↦ principalOpen_le e a _)
      (z fun c q m M ↦ ?_)
  exact by_cases (fun k ↦ ((principalIdeal e a ⊥).pullToTests.exists_notMem_eq_top
    (c := ⟨q.val⟩) fun h ↦ M.ne_top (eq_top_mono (sup_le (le_sup_left.trans h) k) q.property)).imp
    fun _ ↦ .imp_right fun H c f u ↦ .inl <| (multihomIdeal_eq_top_iff e).1 <|
    H (.mk (obj := g c) _) ⟨g.map f, rfl⟩ u)
    (fun h ↦ ((Q.whisker g).exists_notMem_eq_top h).imp fun _ ha ↦
      ⟨ha.1, fun c f hu ↦ .inr (ha.2 c f hu)⟩)

include L

seal lerayHirsch in
/-- Let O be the locus where 𝔪_A generates the unit ideal, and a ∈ T ≅ A[X_1,…,X_d]. If
`ComparedTheory.IsGood` holds for ℤ[pt]/ℤ[O], it holds for ℤ[(P¹)^d]/ℤ[U], U the union of (P¹)^d × O
and the locus in Spec T ⊂ (P¹)^d where a is a unit. -/
lemma isGood_principal_open a :
  D.IsGood (relFreeAb (.range ((testUnitLocus a).ι ≫ affineToLines e) ⊔ offClosedFibre _)) := by
  let I := principalIdeal e a
  let Q := @IdealFamily.ofMaximalIdeal A _ _
  have γ := Theory.locallyConstant.onElements.isCohomDense_botLocus (I (maximalIdeal A)).pullToTests
  have δ := γ.mono (V := Q.botLocus.whisker (testOfPoint ..)) fun _ _ ↦ eq_bot_mono le_sup_right
  obtain ⟨ι, -, h⟩ :=
    exists_lerayHirsch_basis (Theory.onZeros ..) ((I _).isDetectedAtPoints_of_proper
    (isProperOver_projLinePow _) _ (IdealFamily.bijective_toZerosCoeff _ _) γ) δ ⟨0, 0⟩
  choose θ l using fun i : ι ↦ (δ.isCohomEquiv_of_bijective_on (α :=
    (restrictAlong _).map (Q.toZerosCoeff _)) (fun _ ↦ Q.bijective_toZerosCoeff _ _) _).2 i.val.2
  have t {E Y : TestOver A ⥤ Type 1} (u : E ⟶ Y)
      (h : ∀ c, Q.I c = ⊥ → Function.Bijective (u.app c)) :
      IsLerayHirschBasis θ (freeAb E) → IsLerayHirschBasis θ (freeAb Y) := by
    as_aux_lemma =>
      have b c k : Function.Bijective ((freeAb.map u).app c) :=
        (FreeAddCommGroup.equivOfEquiv (.ofBijective (u.app c) (h c k))).bijective
      have source := (Theory.locallyConstant.isCohomDense_botLocus Q).isCohomEquiv_of_bijective_on b
      have target := δ.isCohomEquiv_of_bijective_on
        (α := (restrictAlong (testOfPoint A (projLinePow (Fin d)))).map (freeAb.map u))
        (fun c hc ↦ b c.obj hc)
      exact (Comparison.bijective_iff_of_comm_sq
        (lerayHirsch_mapRange_comp θ (map_homClass (f := freeAb.map u)))
        (mapRange_bijective _ _ source.bijective_totalH) target.bijective_totalH).2
  have fibreBasis (c : TestOver A) (idealZero : Q.I c = ⊥) :
      IsLerayHirschBasis θ (freeAb (reprBy c)) := by
    as_aux_lemma =>
      let r : TotalH (freeAb (reprBy c)) (locConstAlong (𝟭 _)) →+
          TotalH (freeAb (reprBy c)) (Q.zerosCoeff (locConstAlong (𝟭 _))) :=
        comp.flip (.homClass (Q.toZerosCoeff _))
      have onto : Function.Surjective r := by
        refine (sectionEquiv ..).surjective.forall.2 (Quot.ind fun u ↦ ⟨sectionEquiv _ _ u, ?_⟩)
        erw [of_comp_homClass, push_homReprEquiv_symm]
        rfl
      have factor : lerayHirsch θ _ ∘ mapRange r r.map_zero =
          lerayHirsch (fun i : ι ↦ i.val.2) _ := by
        refine _root_.funext (lerayHirsch_naturality _ r (r' := .id _) fun i x ↦ ?_)
        erw [map_comp_assoc, map_homClass, homClass_comp_of, l]
        rfl
      have bijective : (lerayHirsch θ _ ∘ mapRange r r.map_zero).Bijective :=
        factor.symm ▸ h c idealZero
      exact ⟨bijective.1.of_comp_right (mapRange_surjective _ _ onto), bijective.2.of_comp⟩
  have represented (c : TestOver A) : IsLerayHirschBasis θ (freeAb (reprBy c)) := by
    as_aux_lemma =>
      obtain ⟨c', q, -, -, universal, killed⟩ := TestOver.exists_quotient c (Q.I c)
      have idealZero : Q.I c' = ⊥ := (Q.map_eq q).symm.trans killed
      refine t (reprMap q) (fun d hd ↦ ULift.map_bijective.2 ?_) (fibreBasis c' idealZero)
      exact .of_existsUnique _ (universal d · ((Q.map_eq _).trans hd))
  have R {Y} (cover : IsAffinelyCovered (ObjectProperty.ι _ : TestOver A ⥤ _) Y) :
      IsLerayHirschBasis θ (freeAb (ObjectProperty.ι _ ⋙ Y)) :=
    bijective_lerayHirsch_iff.2 (@IsAffinelyCovered.devissage_bijective _ _ _ _ _ _ _
      TestOver.hasCoveringPoints Y _ _ _ lerayHirsch.devissage
      (fun c ↦ bijective_lerayHirsch_iff.1 (represented c)) cover)
  let W := (I (maximalIdeal A)).pullToTests
  have topBasis : IsLerayHirschBasis θ (freeAb W.topPoints.toFunctor) := by
    as_aux_lemma =>
      refine t (homOfLe (le_sup_left.trans (principalOpen_le e a)))
        (fun c k ↦ ⟨injective_of_mono _, ?_⟩) ?_
      · exact (⟨⟨_, (multihomIdeal_eq_top_iff e).1 <|
          eq_top_mono (sup_le_sup_left (k.le.trans bot_le) _) ·.property⟩, rfl⟩)
      · obtain ⟨iso⟩ := testUnitLocus.nonempty_iso_away (A := A) a
        exact (isClosedClass_lerayHirsch.iff_of_isIso (freeAb.map (iso.hom ≫ toRange _))).1
          (R (isAffinelyCovered_reprBy _))
  have linesBasis : IsLerayHirschBasis θ
      (freeAb (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d))) :=
    R isAffinelyCovered_projLinePow
  have surj := ((isClosedClass_lerayHirsch.2 _ (shortExact _).2 topBasis).1 linesBasis).2
  have coeffGood := (D.isGood_iff_of_isCohomEquiv _ (Q.isCohomEquiv_constToZeros ·
    .locallyConstant rfl)).1
      ((D.isClosedClass_isGood.2 _ (shortExact_nsmul_abCoker (N := relFreeAb _)).2 L).1 L)
  exact (principalOpen_descent e D a).2 (D.isGood_topPoints_of_surjective W surj coeffGood)

/-- Let O be the locus where 𝔪_A generates the unit ideal, R[X] ≅ A[X_1,…,X_d], and (f, g) a
standard étale pair over R. If `ComparedTheory.IsGood` holds for ℤ[pt]/ℤ[O], it holds for
ℤ[Y]/ℤ[Y × O], Y = Spec (R[X]/f)[1/g].

Step in comparing cohomology theories by duality, using a diagonal kernel on products of P¹. -/
lemma isGood_standard_etale (e : MvPolynomial (Fin d) A ≃ₐ[A] R[X]) :
  D.IsGood (relFreeAb (offClosedFibre (testUnitLocus (AdjoinRoot.mk P.f P.g)).toFunctor)) := by
  let v : (rootPairs P).toFunctor ⟶ _ ⊗ projLineAlong (𝟭 (TestOver A)) :=
    ⟨fun c ↦ ↾fun ⟨(w, ψ), _⟩ ↦ (w, affinePt (asAlgHom ψ.val X - asAlgHom w.val (root _))),
    fun _ _ f ↦ congr(↾fun _ ↦ (_, $(by erw [map_affinePt, map_sub]; rfl)))⟩
  have n c : (⇑(v c)).Injective := fun ⟨⟨_, ⟨_⟩, _⟩, _, j⟩ ⟨_, _, i⟩ e ↦ by
    cases congr($(e).1)
    congr
    simp only [ObjectProperty.ι_obj, yoneda_obj_obj]
    ext
    · simp only [ObjectProperty.ι_obj, AlgHom.coe_comp, Function.comp_apply, CAlgHom_apply,
        ← i, Functor.comp_obj, toFunctor_obj, j, yoneda_obj_obj]
    have equal := affinePt_injective congr($(e).2)
    have x_eq := sub_left_inj.mp equal
    exact x_eq
  refine D.isGood_of_prod_projLine (Iff.mp (D.isGood_iff_of_locally_bijective v
    (fun c ⟨w, (q : projLine (.of c.obj))⟩ m M ↦ by
      let m' : Ideal c.obj := m
      let : m'.IsPrime := M.isPrime
      by_cases h : (unimodularRow q).1 ∈ m'
      · have other : (unimodularRow q).2 ∉ m' := fun h₂ ↦ by
          simp only [unimodularRow] at h h₂
          exact m'.one_notMem (by
            have sub := m'.sub_mem h (m'.mul_mem_left q.down.out.1 h₂)
            simpa only [add_sub_cancel_right] using sub)
        obtain ⟨ε, ne, idem, z, row⟩ :=
          exists_idempotent_dvd_of_notMem c.property.isComparableRing M (g :=
              (unimodularRow q).2) other
        let y : AdjoinRoot P.f →ₐ[A] c.obj := asAlgHom w.val
        let ψ : R[X] →ₐ[A] c.obj :=
          aevalTower (y.comp (ofAlgHom ..)) (y (root P.f) + z * (unimodularRow q).1)
        have point : ψ X = y (root P.f) + z * (unimodularRow q).1 := aevalTower_X ..
        refine exists_notMem_of_rootPairs (m := m') y ψ (.inl w.property) ne (m'.mul_mem_left z h)
          (j := ⟨point, fun r ↦ by
            change y (AdjoinRoot.of P.f r) =
              aevalTower (y.comp (ofAlgHom ..)) _ (C r)
            rw [Polynomial.aevalTower_C]
            rfl⟩) fun _ f _ _ u k ↦ .inl ?_
        have one : f.hom.hom ε = 1 := u.mul_eq_left.1 (idem.map _)
        have eval :
            f.hom.hom (unimodularRow q).1 =
              f.hom.hom (unimodularRow q).2 * (f.hom.hom (ψ X) - f.hom.hom (y (root P.f))) := by
          rw [point, map_add, add_sub_cancel_left, map_mul, ← mul_assoc, ← map_mul,
            ← row, one, one_mul]
        exact ⟨⟨_, k⟩, Prod.ext rfl (affinePt_eq_map _ _ _ eval)⟩
      · exact ⟨_, h, fun _ _ ↦ .inr ∘ .inr ∘ isUnit_unimodularRow_map _ _⟩)) (cast
    (by congr 2 with c ψ; exact .or .rfl (ψ.property.1.isUnit_iff.trans (.symm
    isUnit_unimodularRow_affinePt_iff))) ((D.isGood_iff_of_locally_bijective (U :=
    (offClosedFibre _ ⊔ testUnitLocus P.f).preimage (ι _)) ((rootPairs P).ι ≫ snd ..) (fun c ψ m M ↦
    by
      let m' : Ideal c.obj := m
      let : m'.IsPrime := M.isPrime
      let χ : R[X] →ₐ[A] c.obj := asAlgHom ψ.val
      by_cases k : χ P.f ∈ m'
      · have rootMod :
            (P.f.map (χ.comp CAlgHom).toRingHom).eval₂ (Ideal.Quotient.mk m')
              (Ideal.Quotient.mk m' (χ X)) = 0 := by
          erw [eval₂_map, ← hom_eval₂, ← hom_eval₂, eval₂_C_X, eq_zero_iff_mem.2 k]
        obtain ⟨y, hy, equal⟩ :=
          c.property.exists_root_map_eq (P.monic_f.map _) rootMod
        let w := liftAlgHom P.f (χ.comp CAlgHom) y ((eval₂_eq_eval_map _).trans hy)
        have diff : χ X - y ∈ m' := Ideal.Quotient.eq.1 equal.symm
        refine exists_notMem_of_rootPairs (m := m') w χ (.inr ψ.property) m'.one_notMem diff
          (j := ⟨by simp [w], by simp [w]⟩) fun _ _ _ _ _ h ↦ .inl ⟨⟨_, h⟩, rfl⟩
      · exact ⟨_, k, by tauto⟩) fun c ⟨⟨⟨(w, ψ), a, j⟩, (χ, _), b, i⟩, rfl⟩ m M ↦
    let : (show Ideal c.obj from m).IsPrime := M.isPrime
    by_cases (fun n ↦
    exists_notMem_of_rootPairs (m := m) _ ((asAlgHom w.val).comp (.restrictScalars A (mkₐ _)))
      (.inl χ.property) m.one_notMem (m.mem_of_dvd (b.dvd.sub a.dvd) n)
      fun _ _ _ _ _ k ↦ congr(relFreeAb.mk _ ⟨(⟨⟨ofHom
        $(by ext; exacts [(k.2 _).symm, by simpa [asAlgHom] using! k.1.dvd])⟩,
          _⟩, _), _⟩)) (⟨_, ·,
    fun _ _ h ↦ .trans (relFreeAb.mk_eq_zero (.inr h)) (.symm (relFreeAb.mk_eq_zero (.inr h)))⟩)).2
    (Eq.mpr ?_ (D.isGood_of_shortExact (shortExact_triple ((testUnitLocus P.g).ι ≫ affineToLines e)
    _).2 (D.isGood_principal_open e L (P.g * P.f)) (cast ?_ (D.isGood_principal_open e L P.g)))))))
  all_goals congr 2 with c x
  all_goals
    simp only [testUnitLocus, Functor.comp_obj, ObjectProperty.ι_obj, toFunctor_obj, preimage_obj,
      ι_app, Set.mem_ofPred_eq, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, max_obj,
      Functor.const_obj_obj, Set.preimage_union, Set.preimage_ofPred_eq, range_comp, range_ι,
      map_mul, IsUnit.mul_iff, Functor.id_obj, NatTrans.comp_app, image_obj, Set.mem_union,
      Set.mem_image, Set.mem_preimage]
  · constructor
    · rintro (outside | unit)
      · exact Or.inr outside
      · exact Or.inl ⟨x.val, ⟨x.property, unit⟩, rfl⟩
    · rintro (⟨z, units, eq⟩ | outside)
      · have hz : z = x.val := (injective_of_mono ((affineToLines e).app c)) eq
        subst z
        exact Or.inr units.2
      · exact Or.inl outside
  · grind

end ComparedTheory

end

open MvPolynomial CategoryTheory Ideal Function MonoidalCategory CartesianMonoidalCategory

/-- Let L embed Y, g be coordinates of a field point, Λ a Noether normalisation of g. If O ⊂ Γ ⊂
Y × P^d contains (x,[Λ(v)]) whenever coordinates v of x satisfy the homogeneous equations of
g, pull-back along O → P^d is injective on H^n on p-adic tests with coefficient
`genericCoeff`. -/
lemma CutsOutLocus.IsNoetherNormalization.pullback_injective {p k ι F} [Field k] [EmbeddedInQpBar p
  k] [Field F] {R} [Algebra R.carrier k] [Finite ι] [Algebra k F] {g d n Y Λ} {L : LineBundle _ ι}
  [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (.of k F)} (hξ : IsUnimodCoords L ξ g) (h :
  IsNoetherNormalization (k := k) Λ g) {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d)} {O :
  Subfunctor _} (E : ∀ {A x v h}, IsHomogSolution k g v → IsUnimodCoords L x v → ∃ a,
  ⟨(x, projSpace.mk (evalForms Λ v) h), a⟩ ∈ O A) :
  Injective (H.map genericCoeff (genericOver.whiskerLeft (freeAb.map (O.ι ≫ Γ.ι ≫ snd ..))) n) := by
  choose G B _ f b N i₁ i₂ M using h.exists_galois_closure
  let W := genericOver ⋙ .mk (fun A ↦ {x : (G → _) × (B ⟶ A) // (∀ σ,
    IsUnimodCoords L (x.1 σ) (x.2 ∘ b σ)) ∧ span (.range (x.2 ∘ f ∘ X)) = ⊤}) fun φ ↦ ↾fun x ↦
    ⟨(_, _ ≫ φ), (x.property.1 · |>.comp φ), unimodular.map φ (a := ⟨_⟩) x.property.2⟩
  let t σ : W ⟶ genericOver ⋙ O.toFunctor := .mk fun _ ↦ ↾fun x ↦ ⟨_, show ∃ a, ⟨(x.val.1 σ,
    projSpace.mk _ x.property.2), a⟩ ∈ _ by
    convert E ((N _).1.map _) (x.property.1 σ) <;> simp [*, x.property].2⟩
  let π := genericOver.whiskerLeft (O.ι ≫ Γ.ι ≫ snd ..)
  choose _ _ _ _ _ _ e D using exists_transfer_map (by tauto : ∀ i, t i ≫ π = t 1 ≫ π)
  refine .of_comp ((funext (congr($(e ▸ map_nsmul (H.mapHom ..) ..) ·).symm.trans (H.map_comp
    ..))).subst (((HasUniqueDiv.of_isTorsionFree k _).nsmul_right_injective (by
    simp)).comp (D _ ?_ ?_ n).1))
  all_goals
    refine hasZariskiDescent_genericOver (𝟭 _) (hasPartitions_periodAlg _
      exists_periodAlg_iso_genericAlg.choose) fun c x (m : Ideal (genericOver c)) hm ↦ ?_
    have I : IsTest (genericOver c) := c.isTest.localization
    choose _ _ _ _ _ O i _ using I.exists_valuationSubring_atPrime m
    algebraize [(O.subtype.comp i.algebraMap).comp (algebraMap k _)]
    let κ : _ →ₐ[k] _ := { toRingHom := O.subtype.comp i.algebraMap, commutes' := fun _ ↦ rfl }
    have P {σ} [Finite σ] {r s : σ → _} (h : ∀ i, κ (r i) = κ (s i)) := (IsLocalizedModule.pi
      m.primeCompl fun _ ↦ Algebra.linearMap ..).exists_of_eq (funext (Subtype.ext <| h ·))
  · obtain ⟨⟨w⟩, hw⟩ := x
    obtain ⟨⟨_, π, surj, s, hs⟩, φ, E⟩ := RingHom.FinitePresentation.of_finiteType.1 i₁.finiteType,
      exists_algHom_comp_eq_of_integral f (κ.comp (aeval w)) i₁.to_isIntegral
      (comap_bot_le_of_injective _ i₂)
    algebraize [f.toRingHom]
    rw [aeval_unique π] at *
    choose r H using fun i ↦ I.mem_range_of_isIntegralElem (.of_comp
      (congr(($E).IsIntegralElem _).mp ((i₁.to_isIntegral _).map _)))
    obtain ⟨⟨g, n⟩, e⟩ := @P s _ _ 0 fun x ↦
        ((hom_eval₂ ..).trans (eval₂Hom_congr congr($(E.symm).toRingHom)
      (funext H) rfl)).trans ((hom_eval₂ ..).symm.trans
      (congr(φ $(hs.le (subset_span x.property))).trans
      (by simp)))
    let q := aevalTower f (π ∘ X)
    have quotientSurj : Function.Surjective q := surj
    let evaluation := aevalTower (aeval (R := k) w) r
    have liftKernel {A : CommAlg k} (ψ : genericOver.obj c →ₐ[k] A) (h : IsUnit (ψ g)) :
        RingHom.ker q.toRingHom ≤ RingHom.ker (ψ.comp evaluation).toRingHom :=
      hs ▸ span_le.2 (by simpa [h.mul_right_eq_zero, _root_.funext_iff] using! congr(ψ ∘ $e))
    let H {A : CommAlg k} (ψ : genericOver.obj c →ₐ[k] A) (h : IsUnit (ψ g)) :
        {v : B ⟶ A // v ∘ f ∘ X = ψ ∘ w} :=
      ⟨CommAlgCat.ofHom (q.liftOfSurjective quotientSurj (ψ.comp evaluation) (liftKernel ψ h)), by
        ext i
        have q_C : q (C (X i)) = f (X i) := by simp [q]
        have eval_C : evaluation (C (X i)) = w i := by simp [evaluation]
        change (q.liftOfSurjective quotientSurj (ψ.comp evaluation) (liftKernel ψ h)) (f (X i)) =
          ψ (w i)
        simpa only [q_C, AlgHom.comp_apply, eval_C] using
          q.liftOfSurjective_apply quotientSurj (ψ.comp evaluation) (liftKernel ψ h) (C (X i))⟩
    have values {A : CommAlg k} (ψ : genericOver.obj c →ₐ[k] A) (h : IsUnit (ψ g)) (a : B) :
        (H ψ h).val a = ψ (evaluation (surjInv quotientSurj a)) := by
      have value := q.liftOfSurjective_apply quotientSurj (ψ.comp evaluation) (liftKernel ψ h)
        (surjInv quotientSurj a)
      rw [surjInv_eq quotientSurj] at value
      exact value
    let residue : genericOver.obj c →ₐ[k] m.ResidueField := IsScalarTower.toAlgHom ..
    have unit : IsUnit (residue g) :=
      isUnit_iff_ne_zero.2 fun zero ↦ n (algebraMap_residueField_eq_zero.1 zero)
    let v := @H (.of k m.ResidueField) residue unit
    have someCoordinate (σ : G) : ∃ i, v.val (b σ i) ≠ 0 := by
      refine ne_iff.1 fun zero : v.val ∘ b σ = 0 ↦ ?_
      have valuesZero : ∀ j, residue (w j) = 0 := by
        simpa [_root_.funext_iff, ← zero, N, v.property] using
          evalForms_smul Λ (u := v.val 0) (v := 0)
      have inIdeal : Set.range w ⊆ (m : Set _) := by
        rintro _ ⟨j, rfl⟩
        exact algebraMap_residueField_eq_zero.1 (valuesZero j)
      exact hm.ne_top (eq_top_mono (Ideal.span_le.2 inIdeal) hw)
    choose i hi using someCoordinate
    choose _ _ _ _ _ _ _ S using (hξ.exists_universal_chart ((N _).1.map _) <| hi ·)
    let coordinates (σ : G) := evaluation (surjInv quotientSurj (b σ (i σ)))
    have residueNonzero (σ : G) : residue (coordinates σ) ≠ 0 :=
      (@values (.of k m.ResidueField) residue unit (b σ (i σ))) ▸ hi σ
    have coordinatesOutside (σ : G) : coordinates σ ∉ m := fun member ↦
      residueNonzero σ (algebraMap_residueField_eq_zero.2 member)
    refine ⟨g * ∏ σ, coordinates σ,
      mul_mem n (prod_mem (t := ⊤) fun σ _ ↦ coordinatesOutside σ), fun c' φ h ↦ ?_⟩
    let ψ : genericOver.obj c →ₐ[k] genericOver.obj c' := (genericOver.map φ).hom
    have product : IsUnit (ψ g * ∏ σ, ψ (coordinates σ)) := by
      have source : IsUnit (ψ (g * ∏ σ, coordinates σ)) := h
      exact ((map_mul ψ g _).trans (congrArg (ψ g * ·)
        (map_prod ψ coordinates Finset.univ))) ▸ source
    let rootUnit := isUnit_of_mul_isUnit_left product
    let v := H ψ rootUnit
    have coordinateUnit (σ : G) : IsUnit (v.val (b σ (i σ))) := by
      have factor := Finset.dvd_prod_of_mem (fun τ ↦ ψ (coordinates τ)) (Finset.mem_univ σ)
      have factorUnit : IsUnit (ψ (coordinates σ)) :=
        isUnit_of_dvd_unit factor (IsUnit.mul_iff.1 product).2
      exact (values ψ rootUnit (b σ (i σ))).symm ▸ factorUnit
    use ⟨(_, v), (fun σ ↦ S σ ((N σ).1.map v.val.hom') (coordinateUnit σ)),
      v.property.substr (unimodular.map _ hw)⟩, congr(projSpace.mk $(v.property) _)
  choose u e using projSpace.mk_eq_mk_iff_exists_unit.1 (x.property 0 1)
  have scaling : ((u.map κ.toMonoidHom : _) : _) •
      (⇑(κ.comp (x.val 0).val.2.hom) ∘ f ∘ X) = ⇑(κ.comp (x.val 1).val.2.hom) ∘ f ∘ X := by
    funext j
    simpa [u.smul_def, Units.smul_def, Function.comp_def] using
      congrArg κ (congrFun e j)
  choose τ q using M (κ.comp _) (κ.comp _) _ scaling
  obtain ⟨⟨g, n⟩, e⟩ := P fun l : G × ι ↦ congr($(q l.1) l.2).trans (map_mul ..).symm
  use g, n, fun _ f h ↦ ⟨.mulLeft τ, fun ρ ↦ congr(⟨⟨($(IsUnimodCoords.ext ((funext fun l ↦
    h.mul_left_cancel (by
        simpa using! congr(genericOver.map f ($e (ρ, l))))).subst (((x.val 1).property.1
    ρ).comp _)) (((x.val 0).property.1 _).map_unit_smul _ (u.map _))),
    $(((cech ..).map f x).property ..)), _⟩, _⟩)⟩

end

end GRH
