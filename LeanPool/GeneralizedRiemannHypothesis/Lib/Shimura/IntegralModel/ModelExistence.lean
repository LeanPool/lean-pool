/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finsupp.Pointwise
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.CongruenceRelation.CongruenceStep
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.ThetaModuli.UniversalFamily

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation.
Here the smooth proper base is a closure of theta values with no moduli property, and the congruence
relation at good split places is part of the statement. The covers are reduced projective closures
of tuples of isogenous points, are Galois on points in characteristic zero, and are not claimed
smooth. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura varieties, 2001,
III.4; Kottwitz, Points on some Shimura varieties over finite fields, JAMS 5 (1992), §5.

This file: Integral Kuga-Sato model with Hecke covers and congruence relation exists. -/

@[expose] public section

namespace GRH

open Algebra _root_.RingHom CategoryTheory  ReducedClosure UniversalFamily Filter Finset
  Function IsLocalRing NumberField QuotientGroup AlgebraicGeometry.Spec Category

attribute [-simp] sup_of_le_left sup_of_le_right

attribute [local simp] datumPoint_eq_iff ModuliPoint.act ModuliPoint.isLevelIso_iff QuotientGroup.eq
  ratConj mul_assoc

private lemma cancels_moebius_of_factorsThrough_sup {E n : Type} {X : Type*} [Field E]
    [NumberField E] [Fintype n] {w : FinPlace E} {W : Submodule (ResField w) (n → ResField w)}
    (hW : W ≠ ⊥) {v : Submodule (ResField w) (n → ResField w) → X}
    (hv : v.FactorsThrough (· ⊔ W)) :
    Cancels
      (fun A : Submodule (ResField w) (n → ResField w) ↦
        (-1) ^ Module.finrank (ResField w) A * w.q ^ (Module.finrank (ResField w) A).choose 2)
      v := by
  classical
  let μ (A : Submodule (ResField w) (n → ResField w)) : ℤ :=
    (-1) ^ Module.finrank (ResField w) A * w.q ^ (Module.finrank (ResField w) A).choose 2
  let F (B : Submodule (ResField w) (n → ResField w)) : ℤ := ∑ A with A ⊔ W = B, μ A
  let _ : LocallyFiniteOrder (Submodule (ResField w) (n → ResField w)) :=
    Fintype.toLocallyFiniteOrder
  have sum_F (B : Submodule (ResField w) (n → ResField w)) :
      0 = ∑ B' ∈ Finset.Iic B, F B' := by
    refine .trans ?_ (sum_fiberwise_eq_sum_filter ..).symm
    by_cases h : W ≤ B
    · simp [h, μ, ← Int.cast_inj (α := ℂ), prod_eq_zero (i := 0), q_binomial_submodule,
        ← card_ResField, pos_iff_ne_zero, ne_bot_of_le_ne_bot hW]
    · simp [h]
  have F_eq_zero (B : Submodule (ResField w) (n → ResField w)) : F B = 0 := by
    simpa using IncidenceAlgebra.moebius_inversion_bot F 0 sum_F B
  refine .mono ((FreeAddCommGroup.equivFinsupp _).injective (Finsupp.ext fun B ↦ ?_)) hv
  simpa [sum_ite, Finsupp.single_apply, filter_filter, -zsmul_eq_mul, F, μ,
    eq_comm (a := B)] using F_eq_zero B

private lemma isTangentPoly_of_translate {E : Type} [Field E] [CMBase E]
    {R : Subalgebra (𝓞 E) E} {D : PEL E} {U : UniversalFamily D R} {ν : ℕ} [NeZero ν]
    {J : Type} [Finite J] {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}
    (C : U.GraphClosure γ ν)
    {c v : C.W ⟶ (Over.map U.base.hom).obj
      (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a)
    {g : GUPlus E D.Index} {α : Fin ν → 𝓞 E}
    (hv : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ v = U.datumPoint 1 (a.act g α))
    {a : ModuliPoint E D.Index ν} {z : GL D.Index E} {μ : D.Index}
    (hz : z.val.charpoly.Separable) (hrefl : a.reflection = eigenReflection True z μ)
    (hlevel : (a.act g α).IsLevelIso (levelGU D.Index D.𝔑) z a) :
    IsTangentPoly (Fintype.card D.Index - 1 + ν * abelianDim E D.Index)
      ((algPoints ..).map c) ((algPoints ..).map v) ⟨C.point a⟩ (localTerm α z.val.charpoly μ) := by
  choose f h0 e _ hb using exists_ball_family a
  obtain ⟨⟨K, k, hdet⟩, σ, hσ⟩ := hb hz hrefl hlevel,
    (C.holomorphicAt_point a.P 0 h0).exists_isJet .id
  let τ (x : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :=
    specMap (TrivSqZeroExt.map (.applyₗ x)).toRingHom ≫ σ
  let ψ (q : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :=
    (U.datumPoint 1 (f.ballPoint a.P q)).left
  have jet (x : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      IsJet (f.ballPoint a.P · |> C.point |>.left) 0 (.applyₗ x) (τ x) := by
    intro V sectionValue lands
    simp [τ, PointFn.isRegularOn_ofSection _ _, hσ V sectionValue lands, LandsIn.comp]
  have jet_c (x : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      IsJet ψ 0 (.applyₗ x) (τ x ≫ c.left) :=
    ((jet x).comp_hom c.left).congr (.of_forall fun q ↦ by
      exact congr($(hc (f.ballPoint a.P q)).left))
  have jet_v (x : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      IsJet (ψ ∘ K) 0 (.applyₗ x) (τ x ≫ v.left) :=
    ((jet x).comp_hom v.left).congr <| k.mono fun q hq ↦ by
      have eq := (hv (f.ballPoint a.P q)).trans
        (datumPoint_eq_iff.2 ⟨z, by simpa using hq⟩ : U.datumPoint 1 ((f.ballPoint a.P q).act g α) =
          U.datumPoint 1 (f.ballPoint a.P (K q)))
      exact congr($(eq).left)
  have immersion : IsHolImmersionAt ψ 0 := U.isHolImmersionAt_datumPoint 0 h0
  refine ⟨.of ℂ _, ⟨Over.homMk σ ((hσ.comp_base_eq fun _ ↦ Over.w _).trans (map_comp ..).symm)⟩,
    K, by simp [(f.torus 0).isPeriodMap.finrank_eq_abelianDim], congr(⟨$(Over.OverMorphism.ext
    (e ▸ hσ.fst_comp :))⟩), ?_, ?_, hdet⟩
  · intro x y hxy
    refine sub_eq_zero.1 (immersion.2 _ (isFirstOrderConst_iff.2 fun V s i ↦ ?_))
    have same : τ x ≫ c.left = τ y ≫ c.left := congr($(hxy).down.left)
    have value_x := (jet_c x V s i).2
    rw [same, (jet_c y V s i).2] at value_x
    simpa [sub_eq_zero] using! congrArg TrivSqZeroExt.snd value_x.symm
  · intro x
    apply ULift.up_inj.2
    apply Over.OverMorphism.ext
    have holo : HolomorphicAt ψ (K 0) := by simpa [K.map_zero] using immersion.1
    have chain : IsJet (ψ ∘ K) 0 (.applyₗ x) (τ (K x) ≫ c.left) :=
      (isJet_comp_iff (ContinuousLinearMap.mk K).hasFDerivAt holo).2
        (by simpa using! jet_c (K x))
    exact (jet_v x).unique chain

private lemma specMap_comp_iterateFrobenius {K L : Type} [Field K] [Field L]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p] (ρ : K →+* L) (j : ℕ) :
    specMap (iterateFrobenius L p j) ≫ specMap ρ =
      specMap ρ ≫ specMap (iterateFrobenius K p j) := by
  rw [← map_comp, ← map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    ← RingHom.iterateFrobenius_comm]

private lemma graphClosure_congruenceRelation {E : Type} [Field E] [CMBase E]
    {d₀ : ℕ} [HasQuadSubfield d₀ E] {R : Subalgebra (𝓞 E) E} {D : PEL E}
    {U : UniversalFamily D R} (hβ : D.β = algebraMap _ _ (QuadField.c₀ d₀))
    {ν : ℕ} [NeZero ν] {J : Type} [Finite J] {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}
    (C : U.GraphClosure γ ν)
    {c : C.W ⟶ (Over.map U.base.hom).obj (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a)
    {w : SplitFinPlace E} (hw : IsSafe D.𝔑 w.val) (hD : D.IsGoodAt w.val.asIdeal) {𝔭 : Set R}
    (h𝔭 : ∀ a ∈ w.val.asIdeal, algebraMap (𝓞 E) R a ∈ 𝔭)
    {u : Submodule (ResField w.val) (D.Index → ResField w.val) →
        (C.W ⟶ (Over.map U.base.hom).obj (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν)))}
    (hu : ∀ A (a : ModuliPoint E D.Index ν),
      C.point a ≫ u A = U.datumPoint 1 (a.act ⟨_, heckeIsogeny_mem_GUPlus w A⟩))
    {l f : ℕ} [Fact l.Prime] (eq_q : w.val.q = l ^ f) :
    let rank (A : Submodule (ResField w.val) (D.Index → ResField w.val)) :=
      Module.finrank (ResField w.val) A
    CongruenceRelation (fun A ↦ (-1) ^ rank A * w.val.q ^ (rank A).choose 2) 𝔭 l
      (fun A ↦ (Fintype.card D.Index - rank A) * f) u := by
  intro rank k field char x hx
  obtain ⟨z, ρ, rfl, -⟩ := exists_countable_residue_point (Over.hom _) x
  obtain ⟨V, α, b, ρ', centre, along⟩ := C.exists_arc z
  have char_z : CharP (C.W.left.residueField z) l := ρ.charP ρ.injective l
  have char_V : CharP (ResidueField V) l := charP_of_injective_ringHom ρ'.injective l
  let _ : LocallyFiniteOrder (Submodule (ResField w.val) (D.Index → ResField w.val)) :=
    Fintype.toLocallyFiniteOrder
  let twist (A : Submodule (ResField w.val) (D.Index → ResField w.val)) :=
    specMap ((iterateFrobenius (ResidueField V) l ((Fintype.card D.Index - rank A) * f)).comp
      (residue V)) ≫ α ≫ (u A).left
  have exponent_eq (A : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      l ^ ((Fintype.card D.Index - rank A) * f) = w.val.q ^ (D.rank - rank A) := by
    rw [eq_q, pow_mul', Fintype.card_fin]
  obtain ⟨W, hW, factors⟩ : ∃ W ≠ ⊥, FactorsThrough twist (· ⊔ W) := by
    refine U.congruence_step hβ (along (hc b)) residue_surjective rfl ?_ hD hw exponent_eq
      fun A ↦ along (hu A b)
    refine w.val.isMaximal.eq_of_le (ker_ne_top _) fun a ha ↦ ?_
    let centreRing := (preimage (C.W.left.fromSpecResidueField z ≫ C.W.hom)).hom
    have hx_zero : ρ (centreRing (algebraMap (𝓞 E) R a)) = 0 := by
      simpa only [assoc, preimage_comp, AlgebraicGeometry.Spec.preimage_map,
        CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, specMap, centreRing] using
        hx _ (h𝔭 a ha)
    have base_zero : centreRing (algebraMap (𝓞 E) R a) = 0 :=
      ρ.injective (by simpa only [map_zero] using hx_zero)
    have reduced_zero : ρ' (centreRing (algebraMap (𝓞 E) R a)) = 0 := by
      rw [base_zero, map_zero]
    erw [ThetaObject.baseHom, ← assoc, preimage_comp, RingHom.mem_ker]
    change (preimage (specMap (algebraMap (𝓞 E) R)) ≫
      preimage (specMap (residue V) ≫ α ≫ c.left ≫
        ((Over.map U.base.hom).obj
          (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))).hom)).hom a = 0
    rw [c.w, ← reassoc_of% centre]
    simpa only [assoc, preimage_comp, AlgebraicGeometry.Spec.preimage_map, CommRingCat.hom_comp,
      CommRingCat.hom_ofHom, RingHom.comp_apply, specMap, centreRing] using reduced_zero
  refine (cancels_moebius_of_factorsThrough_sup hW factors).mono fun A B hAB ↦ ?_
  let atCentre (A : Submodule (ResField w.val) (D.Index → ResField w.val)) :=
    specMap (iterateFrobenius (C.W.left.residueField z) l ((Fintype.card D.Index - rank A) * f)) ≫
      C.W.left.fromSpecResidueField z ≫ (u A).left
  have via_arc (A) : twist A = specMap ρ' ≫ atCentre A := by
    simp only [twist, atCentre, specMap, CommRingCat.ofHom_comp, map_comp_assoc]
    erw [← reassoc_of% centre,
      reassoc_of% (specMap_comp_iterateFrobenius ρ' _)]
  have atCentre_eq : atCentre A = atCentre B := by
    rw [via_arc, via_arc] at hAB
    exact (cancel_epi (specMap ρ')).1 hAB
  let atField (A : Submodule (ResField w.val) (D.Index → ResField w.val)) :=
    specMap (iterateFrobenius k l ((Fintype.card D.Index - rank A) * f)) ≫
      (specMap ρ ≫ C.W.left.fromSpecResidueField z) ≫ (u A).left
  have via_centre (A) : atField A = specMap ρ ≫ atCentre A := by
    dsimp only [atField, atCentre]
    rw [assoc, reassoc_of% (specMap_comp_iterateFrobenius ρ _)]
  change atField A = atField B
  rw [via_centre, via_centre, atCentre_eq]

/-- Given a universal family for D over R (`UniversalFamily`), if the level 𝔑 is neat, β = (1 +
√−d₀)/2 and every safe place is good for D, then for any positive finite number of marked
points there is a model of level 𝔑 over R (`Model`).

Known result: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation. -/
lemma exists_model {E} [Field E] [CMBase E] {d₀} [HasQuadSubfield _ E]
  {R} {D : PEL E} (U : UniversalFamily D R) (hN : IsNeat D.Index D.𝔑) (hβ : D.β =
  algebraMap _ _ (QuadField.c₀ d₀))
  (hG : ∀ w, IsSafe D.𝔑 w → D.IsGoodAt w.asIdeal) ν [NeZero ν] : Nonempty (Model D.Index d₀ D.𝔑 ν
      R) := by
  choose M hM using exists_level_conj_mem (n := D.Index) hN.1
  let Q i := _ ⧸ ((levelGU _ (M i)).subgroupOf (levelGU D.Index D.𝔑)).normalCore
  let γ i (j : Q i × ↥(insert (M i, 1) (insert 1 i))) :=
    (j.2.val.1, ⟨_, mem_GUPlus_of_mem_levelGU j.1.out.property⟩ * j.2.val.2)
  obtain ⟨hs, sj, m, hm⟩ := U.fibrePower_spec ν
  let C : ∀ i, U.GraphClosure (γ i) ν := Classical.ofNonempty
  have L {i x a} k := ((C i).point_comp_proj a (⟦k⟧, x)).trans (c := datumPoint x.val.1
    (a.act (⟨_, mem_GUPlus_of_mem_levelGU k.property⟩ * x.val.2))) (datumPoint_eq_iff.2 ⟨1, by
    simpa using! hM i _ x.property _ (QuotientGroup.eq.1 (k : Q i).out_eq.symm 1)⟩)
  choose p P pp using fun {i} (κ : levelGU _ D.𝔑) ↦
    (C i).exists_lift (·.act ⟨_, mem_GUPlus_of_mem_levelGU κ⁻¹.property⟩)
    (fun j ↦ (C i).proj (κ⁻¹ * j.1, j.2)) fun _ ↦ (·.1.out_eq ▸ (L _).trans (by simp [γ]))
  choose u hu using fun i ↦ (@factorsThrough_iff (Σ' g f, ∀ a, (C i).point a ≫ f = U.datumPoint 1
    (a.act g)) (_ ⧸ levelGU D.Index D.𝔑) _ (·.1) (·.2.1) ⟨(C i).proj ⟨1, 1, by simp⟩⟩).1 fun p q e ↦
    (isSeparatingFamily _).hom_ext fun a ↦ by simpa [p.2.2, q.2.2] using ⟨1, by simpa using e.symm⟩
  let s i := {g | ∃ h, ∀ a, point _ a ≫ u i ⟦g⟧ = datumPoint 1 (a.act ⟨g, h⟩)}
  have o i : 1 ∈ s i := ⟨one_mem _, fun _ ↦ congr(_ ≫ $(hu i)
    ⟨1, (C i).proj ⟨⟦1⟧, 1, by simp⟩, by simp [↓L]⟩).symm.trans (by simp [↓L])⟩
  have hc {i} := by simpa using (o i).2
  have T {g k i j f} (h : ∀ a, (C i).point a ≫ f = (C j).point (a.act ⟨g, k⟩)) ⦃q⦄ (H : q ∈ s j) : f
    ≫ u j ⟦q⟧ = u i ⟦g * q⟧ := congr($(hu i) ⟨⟨_, mul_mem k H.1⟩, _, by simp [reassoc_of% h, H.2]⟩)
  refine ⟨_, _, s, u, o, fun j hg ↦ (eventually_all.2 fun x ↦ eventually_finset_mem_atTop ((γ j
    x).1, (⟨_, hg⟩ * (γ j x).2 :))).mono fun i h ↦ ((C j).exists_lift (·.act ⟨_, hg⟩) ((C i).proj
    ⟨⟦1⟧, _, mem_insert_of_mem <| mem_insert_of_mem <| h ·⟩ :) (by simp [↓L])).elim fun f h ↦
    ⟨⟨hg, by simp [← by simpa using T h.2 (o j), ← assoc, *]⟩, f, T h.2⟩, (.of <| Q ·), fun _ ↦
    lift _ ⟨⟨(.of <| p ·), End.ext ((isSeparatingFamily _).hom_ext (by simp [pp]))⟩, fun _ _ ↦
    End.ext ((isSeparatingFamily _).hom_ext (by simp [pp, ← assoc]))⟩ fun κ h ↦ End.ext <|
    hom_ext _ fun j ↦ by erw [P,
    mul_eq_right.2] <;> simp [h], fun _ ↦ Quot.ind (⟨·⁻¹, T (pp _)⟩), m, _, (C · |>.point_surjective
    hc), by simp [*], fun g α a h ↦ by simp [reassoc_of% h.2, *, -ModuliPoint.act], _,
    hs, fun i ↦ isGaloisCovering_of_complex_points (fun k _ _ f ↦ let := f.toAlgebra
    ((IsAlgebraic.trans _ (𝓞 E) _).tower_bot_of_injective Subtype.val_injective).injective_tower_top
      R Int.cast_injective) (Quot.ind fun _ ↦ (T (pp _) (o _)).trans (by congr 1; simp))
    (sj.surjective _ _ (congr($(hc ·).left))) (((C i).point_surjective hc).forall₂.2 fun x y e ↦
    existsUnique_of_exists_of_unique ((datumPoint_eq_iff.1 (hc x ▸ hc y ▸ e)).elim fun z r ↦
    ⟨⟦⟨_, r.mem_level.1⟩⟧, (pp ..).trans ((C i).exists_level_point_eq.choose_spec ⟨by simp,
    r.reflection_eq, by simpa using r.sub_mem_lattice⟩)⟩) (mk_surjective.forall₂.2 fun κ κ' e e' ↦
    QuotientGroup.eq.2 fun q ↦ (datumPoint_eq_iff.1 (L _ ▸ L _ ▸ (pp
    ..).symm.trans (e ▸ e' ▸ pp ..) =≫ (C i).proj ⟨⟦κ * q⁻¹⟧, _, mem_insert_self
    ..⟩)).elim fun z r ↦ ?_)), fun i g α a _ _ h x y z ↦ ?_, fun w H i _ N h l m _ f ↦ ?_⟩
  · cases hN.2 x.isSignedFrame
      (by simpa [mul_mem_cancel_left] using mul_mem r.mem_level.1 q.property) r.reflection_eq
    simpa using r.mem_level.2
  · exact isTangentPoly_of_translate (C i) hc
      (fun a ↦ ((reassoc_of% h.2) _ _).trans (hm ..)) x y z
  exact graphClosure_congruenceRelation hβ (C i) hc H (hG _ H) N
    (fun A ↦ (h A).2) f

end GRH
