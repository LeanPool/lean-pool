/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.Uniformisation.LiftedIsogenies

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Deformations of the PEL object have at most n-1 parameters. Only the upper bound
for first-order deformations is proved here, at every good place. The proof works on the finite
group scheme of w-torsion with Drinfeld's lifting lemma, without p-divisible groups or crystals.
Source: N. Katz, Serre–Tate local moduli, LNM 868 (1981), §1 (Drinfeld's lemma); J. Lubin, J. Tate,
Formal moduli for one-parameter formal Lie groups, Bull. SMF 94 (1966); M. Harris, R. Taylor, The
Geometry and Cohomology of Some Simple Shimura Varieties (2001), III.4.1. -/

@[expose] public section

namespace GRH

noncomputable section


open CategoryTheory AlgebraicGeometry TrivSqZeroExt ThetaObject Obj IsGroupBaseChange CommRingCat
  DualNumber Module Dual Spec Over OverMorphism RingHom Algebra
variable {E k M} [Field E] [CMBase E] {D : PEL E} [Field k] {Z σ} [AddCommGroup M] [Module k M] {X :
  ThetaFamily D Z σ} {x₀ : ThetaObject X _} {x} (hp : IsPullbackAlong (sqZeroReduction k (M →ₗ[k]
  k)) x₀ x) ⦃C : Type⦄ {C'} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')

instance tangentSquareZeroCommRing : CommRing (TrivSqZeroExt C (M →ₗ[k] C)) :=
  inferInstance

instance : IsLocalRing (TrivSqZeroExt k (M →ₗ[k] k)) :=
  .of_nonunits_add (by simp_all [isUnit_iff_isUnit_fst])

attribute [-simp] smul_eq_zero
attribute [local simp ←] Spec.map_comp map_comp_assoc ofHom_comp AlgHom.comp_toRingHom smul_smul
  map_smul
attribute [local simp↓] map_inj lift_def algebraMap_eq_inl'

/-- For a k-algebra map φ: C → C', the ring homomorphism C ⊕ Hom_k(M,C) → C' ⊕ Hom_k(M,C') of
trivial square-zero extensions given by φ and composition with φ. -/
@[simps] def sqZeroMap : TrivSqZeroExt C (M →ₗ[k] C) →+* TrivSqZeroExt C' (M →ₗ[k] C') := by
  refine
    { toFun := fun x ↦ inl (φ x.fst) + inr (φ ∘ₗ x.snd)
      map_one' := ?_
      map_zero' := ?_
      map_add' := ?_
      map_mul' := ?_ } <;> aesop

variable (C) in
/-- The canonical reduction map from the square-zero extension of a test algebra to the test
algebra, as a morphism of schemes over the square-zero base. -/
def toSqZeroSpec : map (sqZeroReduction k (M →ₗ[k] k)) (specOver k C) ⟶ .mk (specMap
  (sqZeroMap (ofId k C))) := homMk (sqZeroReduction ..)

lemma exists_point_lift [IsLocalRing C] y : ∃ Z, toSqZeroSpec C ≫ Z =
  hp.isGroupBaseChange.pointEquiv y :=
  let ⟨_, _, i, L⟩ := exists_isEtaleChart _ x.smoothOfRelativeDimension
  (L _ (inl ∘ _) (landsIn_iff_mem.2 i) ((Over.w _).trans (toSqZeroSpec C).w.symm) rfl).imp fun _ ↦
    (ext ·.1.1)

/-- For a k-algebra map φ: C → C', the induced morphism Spec(C' ⊕ Hom_k(M,C')) → Spec(C ⊕
Hom_k(M,C)) over Spec(k ⊕ M*), M* the dual of M. -/
def sqZeroSpecMap : Over.mk (specMap (sqZeroMap (ofId k C'))) ⟶ .mk
  (specMap (sqZeroMap (M := M) (ofId k C))) := homMk (specMap (sqZeroMap φ))

lemma sqZeroSpecMap_point_lift {y Z} (e : toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y) :
  toSqZeroSpec _ ≫ sqZeroSpecMap φ ≫ Z = hp.isGroupBaseChange.pointEquiv (specOver.map φ ≫ y) := by
  simp only [pointEquiv_apply] at e ⊢
  ext; simp [← e, toSqZeroSpec, sqZeroSpecMap,
    specOver.map]; congr 2; aesop

lemma isInfinitesimal_of_comp_eq_zero (Z : _ ⟶ x.groupScheme) : toSqZeroSpec C ≫ Z = 0 →
  IsInfinitesimal (ofHom (fstHom C ..).toRingHom) Z := by
  simp [IsInfinitesimal, ↓eq_zero_iff_factors_zero_section]; tauto

include hp in
/-- Known result: Deformations of the PEL object have at most n-1 parameters. -/
lemma tangent_bound [IsAlgClosed k] (hw : D.IsGoodAt (ker x₀.baseHom)) {V : ValuationSubring ℂ} {w}
  (e : FullStructure w) (hr : x₀.IsRigid) {χ : V →+* k} (h₀ : x₀.IsPullbackAlong (specMap χ) w)
  (hρ : x.baseHom = (algebraMap ..).comp x₀.baseHom) (h : ∀ l,
      specMap (map (eval k M l)).toRingHom ≫ x =
  specMap (algebraMap ..) ≫ x₀ → l = 0) : finrank k M ≤ Fintype.card D.Index - 1 := by
  obtain ⟨_, ⟨-, c, hc, hc0, t, ht, H⟩, b, hb, ⟨_, _, co⟩, hN⟩ := isGoodAt_ker_spec hw
  have vanishes : x.baseHom (D.β - b) = 0 := by
    rw [hρ, RingHom.comp_apply, hb, map_zero]
  choose ω L Q A F P using by simpa [hρ] using x.exists_tangent_log vanishes
  choose Y J using exists_point_lift hp
  choose N hL using fun {C} [CommRing C] [Algebra k C] [IsLocalRing C] (y : placeTorsion x₀ C) ↦
    have N := isInfinitesimal_of_comp_eq_zero (c • Y y.val) (y.rec (by
      simp_all only [AlgHom.toRingHom_eq_coe, ne_eq, mem_ker, map_sub, map_one, sub_eq_zero,
        map_intCast, coe_comp, Function.comp_apply, ↓algebraMap_eq_inl', algebraMap_self,
        Submodule.mem_torsionBySet_iff, SetLike.coe_sort_coe,
        Subtype.forall, ModuleObj.comp_smul, ← map_smul, map_zero, implies_true]))
    have hL Z (e : toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv
      y := by simp [J]) := have n := isInfinitesimal_of_comp_eq_zero (Z - Y y.val) (by
        simp only [AddGrpObj.comp_sub, sub_self, e, J]); by
      simpa only [L n, preimage_map, ConcreteCategory.hom_ofHom, hc, inl_zero, sqZeroMap_apply,
        fst_zero, ofId_apply, map_zero, snd_zero, LinearMap.comp_zero, inr_zero, add_zero, zero_mul,
        zero_add, ← smul_add, sub_add_cancel] using (A (n.smul c) N).symm
    And.intro N @hL
  refine finrank_le_of_placeTorsion hw h₀ e (fun _ ↦ ⟨⟨(snd <| ω <| c • Y ·.1), fun y
    z ↦ by
      simp only [↓hL (y + z) (Y y + Y z), smul_add, A (N y) (N z), snd_add]⟩, fun a y ↦ by
      simp [↓hL (a • y) (a • Y y), smul_comm c, L (N y)]⟩)
    (fun φ y ↦ by
      simp [hL (placeTorsionMap φ y) _ (sqZeroSpecMap_point_lift hp φ (J _)),
        ← ModuleObj.comp_smul, P (N y) (sqZeroSpecMap φ) rfl])
    (fun y u ↦ by simp [hc, (hL
    y (Y y - sqZeroSpecMap (.comp (ofId ..) (fstHom ..)) ≫ Y y.val) (by
    simp [sqZeroSpecMap_point_lift
    hp, ← specOver.map_comp_assoc, *])).trans (@L _ _ (ofHom (sqZeroMap (fstHom ..))) ⟨(⟨sqZeroMap
    (ofId ..) ·, by ext <;> simp⟩), by simp +contextual [TrivSqZeroExt.ext_iff, DFunLike.ext_iff]⟩ _
    _ (by
      simp only [IsInfinitesimal, sqZeroSpecMap, AddGrpObj.comp_sub, sub_eq_zero,
        OverMorphism.ext_iff, mk_left, comp_left, homMk_left, ← map_comp_assoc, ← ofHom_comp]
      congr
      ext <;> simp) c)])
    fun l hl ↦ ?_
  let m := specMap (map (eval k M l)).toRingHom
  obtain ⟨⟨z, hz⟩, z₀, hz'⟩ := x.exists_isPullbackAlong m,
    x₀.exists_isPullbackAlong (specMap (algebraMap _ k[ε]))
  obtain ⟨o, hq, hq₀⟩ := by simpa [hρ, ← comp_assoc] using hz.baseHom_eq_comp,
    (by simpa [m, ← hz, IsPullbackAlong] using! hp : IsPullbackAlong (sqZeroReduction ..) x₀ z),
    (by simp [← hz', IsPullbackAlong] : IsPullbackAlong (sqZeroReduction ..) x₀ z₀)
  choose G _ u K using drinfeld_lift hq₀ hq fun _ _ ↦ (·.ringChar_smul_and_smul_eq_zero.2 o hb hc)
  choose f _ g using exists_lift_of_kills_ker (hq' := hq₀) (c • 𝟙 _) (by simp) hc0 _ _ _ u fun C ↦
    fun y hy _ ↦ by
    algebraize [(algebraMap _ C).comp (inlHom k k)]
    let χ := (liftEquivOfComm (A := C) ⟨(ε : k[ε]) • .applyₗ' (R := k) C l, by
        simp [smul_smul]⟩).toRingHom
    let d : (map m) (specOver ..) ⟶ .mk (specMap (sqZeroMap (ofId ..))) :=
      homMk (specMap χ) (homEquiv.injective
      (by ext; simp [m, χ, TrivSqZeroExt.map, smul_def, algebraMap_toAlgebra, mul_comm]))
    let v : specOver k C ⟶ _ := homMk (V := (Over.map _).obj (specOver k[ε] C)) (𝟙 (Spec _))
      (by simp) ≫ hz'.isGroupBaseChange.pointEquiv y
    obtain ⟨⟨_, ψ, _, -, _, e, U⟩, hy⟩ := exists_isSqZeroExt_mod_eps (specOver k[ε] C).hom,
      show c • v = 0 by simpa [map_smul] using congr(_ ≫ hz'.isGroupBaseChange.pointEquiv $hy)
    obtain ⟨a, n⟩ := show ofHom χ ≫ ψ = ofHom (fstHom C ..).toRingHom ≫ ψ by
        ext; simp [χ, smul_def, e,
      -map_mul], isInfinitesimal_of_comp_eq_zero (c • Y v) (by simp [*])
    refine (K _ (hz.isGroupBaseChange.pointEquiv.symm (d ≫ Y v)) y fun _ _ s ↦ (U s.w).rec fun s'
      g ↦ by ext; simpa [← g, hp.comp_toFamily, hz'.comp_toFamily, ← hz.comp_toFamily, d, v,
      toSqZeroSpec, a, pointEquiv] using (s' ≫= map ψ ≫= congr($(J v).left ≫ x.toFamily.left))
      ).trans (hz.isGroupBaseChange.pointEquiv.injective ?_)
    have torsionPoint : t • v ∈ placeTorsion x₀ C := by
      simpa using ((Ideal.torsionOf _ _ v).span_singleton_le_iff_mem.2 hy <|
        H ⟨·, ·, mul_comm ..⟩)
    have coefficient := (congr(snd $(hL ⟨t • v, torsionPoint⟩ (t • Y v)) l)).symm.trans
      (@hl _ _ _ _ (.trans k[ε] C) _)
    simp only [smul_comm c, L n, preimage_map, ConcreteCategory.hom_ofHom,
      (sub_mem_ker_iff _).1 ht, map_one, inl_one, one_mul] at coefficient
    simpa using Q (n.precomp d rfl _ a) (by
      simpa only [↓P n d rfl, AlgHom.toRingHom_eq_coe, liftEquivOfComm_apply, ofId_self,
        ConcreteCategory.hom_ofHom, coe_coe, ↓lift_def, AlgHom.coe_id, id_eq,
        LinearMap.smul_apply, LinearMap.applyₗ'_apply_apply, coefficient, smul_zero, add_zero,
        fstHom_apply, χ] using F n)
  have reductionLaw := isLinear_and_pairing_eq_of_reduction f g
  choose μ _ g using exists_lift_of_kills_ker f g (by simpa [·, hb] using congr(x₀.baseHom $co))
    hq₀ ((star D.β - b) • 𝟙 _) 1 (by simp) fun S _ _ _ _ _ y h K ↦ by
      have pairingZero : (D.β - b) • (star D.β - b) • y = 0 := by
        refine hr.eq_zero_of_pairing_eq_zero hz' _ 1 (𝟙 _) ?_ ?_
        · simp only [pow_one, ModuleObj.comp_smul, smul_comm _ (D.β - _), Category.assoc,
            comp_zero, AgreeModEps.ringChar_smul_and_smul_eq_zero hq₀, smul_zero, h, reductionLaw]
        intro _ t w
        have adjoint (u : _ ⟶ _) := by
          simpa only [pow_one] using z₀.pairing_pow_smul_adjoint b 1 u w
        simpa only [ModuleObj.comp_smul, adjoint,
          Category.assoc, Category.comp_id, h, comp_zero, Pic.pairing.eq_1 _ 0, zero_add,
          atPoint_zero, sub_zero, sub_self, add_zero] using
          (reductionLaw.2.2 hz' (t ≫ y) w).symm
      have scaled := congr($co • (star D.β - b) • y).symm
      simpa only [ModuleObj.comp_smul, Category.comp_id, one_smul, add_smul, ← smul_smul,
        pairingZero, smul_zero, K, add_zero] using scaled
  choose μ _ g using exists_lift_of_kills_ker μ g (by simp) hq (𝟙 _) 1 (by simp) (by simp)
  obtain ⟨_, -, N⟩ := isLinear_and_pairing_eq_of_reduction _ g
  refine h l (hz ▸ hz' ▸ (hr.eq_of_hom hz' (o ▸ hz'.baseHom_eq_comp) μ ?_ fun l ↦ ?_).1.symm)
  · simp only [N hz', one_smul, Category.comp_id, implies_true]
  refine eq_of_sub_eq_zero ((Ideal.torsionOf_eq_top_iff ..).1 (eq_top_mono (sup_le ?_ ?_) hN))
  · simp only [Submodule.span_singleton_le_iff_mem, Ideal.mem_torsionOf_iff, smul_sub,
      ← IsLinear.smul_comp, ← map_smul, (Subtype.ext l.property : D.𝔑 • l = 0), map_zero,
      AddMonObj.zero_comp, sub_self]
  have K := AgreeModEps.ringChar_smul_and_smul_eq_zero hq (y := z₀.levelPoints l ≫ μ - z.levelPoints
    l) fun _ _ t ↦ by
    simp only [AddGrpObj.comp_sub, map_sub, comp_zero, map_zero, sub_eq_zero,
      EmbeddingLike.apply_eq_iff_eq, OverMorphism.ext_iff, map_obj_left, mk_left, comp_left,
      tensorUnit_left, by simpa using t.w, Category.assoc,
      ← hq₀.isGroupBaseChange.pullSection_comp_assoc, ← hq₀.levelPoints_eq_pullSection,
      hq.levelPoints_eq_pullSection, ← comp_left _ _ _ hq₀.schemeMap, g, one_smul,
      ← hq.isGroupBaseChange.pullSection_comp]
  simpa only [Ideal.span_insert, mul_comm (ker _), Ideal.sup_mul, sup_le_iff,
    Ideal.span_singleton_mul_le_iff, mem_ker, Ideal.mem_torsionOf_iff, ← smul_smul,
    Nat.cast_smul_eq_nsmul, smul_comm (ringChar k), K, smul_zero, implies_true, true_and]
    using (@K.2 _ o _ · hb)

end

end GRH
