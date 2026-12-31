/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.IntegralModel.UniversalPoints

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: the pointwise step of the Eichler–Shimura congruence relation for GU(1,n−1) at a
split place. Only the geometric step is treated, namely that at each geometric point of the special
fibre the Frobenius-twisted Hecke neighbour of a subspace depends only on its sum with one fixed
non-zero subspace. No ordinary locus is used, and the Möbius sum is taken with the model. Source:
Wedhorn, Congruence relations on some Shimura varieties, J. reine angew. Math. 524 (2000) 43–71; for
the method, Katz–Mazur 1985 ch. 13, Harris–Taylor 2001 III.4; for Weisner's theorem, Stanley, EC1
Cor. 3.9.3.

This file: Frobenius-twisted reduced Hecke neighbours of A depend only on A + W, some W ≠ 0. -/

@[expose] public section

namespace GRH

open Matrix _root_.Module ThetaObject AddSubgroup AlgebraicGeometry CategoryTheory FiniteField
  IsGroupBaseChange QuadField NumberField Pic CartesianMonoidalCategory Category Over

private lemma range_restrict_sup_span {F M N : Type*} [Field F] [AddCommGroup M]
    [Module F M] [AddCommGroup N] (f : M →+ N) (A : Submodule F M) (t : M)
    (vanishes : ∀ c : F, f (c • t) = 0) :
    (f.comp (A ⊔ F ∙ t).subtype.toAddMonoidHom).range =
      (f.comp A.subtype.toAddMonoidHom).range := by
  ext y
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨⟨u, hu⟩, by simp [map_add, vanishes]⟩
  · rintro ⟨⟨v, hv⟩, rfl⟩
    exact ⟨⟨v, Submodule.mem_sup_left hv⟩, rfl⟩

private lemma smul_smul_eq_zero_of_norm {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {a b : A} {m q n : ℕ} {x : M} (norm_eq : a * b = ((m * q : ℕ) : A))
    (zero : m ^ n • x = 0) : a ^ n • b ^ n • x = 0 := by
  rw [← mul_smul, ← mul_pow, norm_eq, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, mul_comm m,
    mul_pow, mul_smul, zero, smul_zero]

private lemma iterateFrobenius_comp_eq_of_power_images {R k : Type*} [CommRing R] [CommRing k]
    {p a b : ℕ} [ExpChar k p] (f : R →+* k)
    (same : ∀ x, f (x ^ p ^ a) = f (x ^ p ^ b)) :
    (iterateFrobenius k p a).comp f = (iterateFrobenius k p b).comp f := by
  ext x
  simpa only [RingHom.comp_apply, iterateFrobenius_def, map_pow] using same x

private lemma eq_of_compatible_isogenies {E k : Type} [Field E] [CMBase E] [Field k] [IsAlgClosed k]
    {D : PEL E} {R : Subalgebra (𝓞 E) E} {U : UniversalFamily D R}
    {x₀ x₁ x₂ : ThetaObject U.family (Spec ↧k)}
    {f₁ : x₀.groupScheme ⟶ x₁.groupScheme} {f₂ : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny f₁] [IsLinear f₁] [IsLinear f₂] {j : x₁.groupScheme ⟶ x₂.groupScheme} [IsAdditive j]
    (rigid : x₁.IsRigid) (base : x₁.baseHom = x₂.baseHom) (comp : f₁ ≫ j = f₂)
    (pairing_agrees : ∀ ⦃T : Over (Spec ↧k)⦄ (a : T ⟶ x₁.groupScheme) (b : T ⟶ x₀.groupScheme),
      x₁.lineBundle.picClass.pairing a (b ≫ f₁) =
        x₂.lineBundle.picClass.pairing (a ≫ j) (b ≫ f₂))
    (level_agrees : ∀ t : D.levelTorsion, x₁.levelPoints t ≫ j = x₂.levelPoints t) :
    x₁ = x₂ ∧ j.left ≫ x₂.toFamily.left = x₁.toFamily.left := by
  have linear : IsLinear j := by
    refine ⟨fun c ↦ (epi_of_epi_left f₁).left_cancellation _ _ ?_⟩
    rw [← assoc, ModuleObj.comp_smul, comp_id]
    calc
      (c • f₁) ≫ j = ((c • 𝟙 _) ≫ f₁) ≫ j :=
        congrArg (· ≫ j) (IsLinear.smul_id_comp (f := f₁) c).symm
      _ = c • f₂ := by rw [assoc, comp, IsLinear.smul_id_comp]
      _ = f₁ ≫ (c • j) := by rw [ModuleObj.comp_smul, comp]
  have pairings : ∀ ⦃T : Over (Spec ↧k)⦄ (a b : T ⟶ x₁.groupScheme),
      x₁.lineBundle.picClass.pairing a b = x₂.lineBundle.picClass.pairing (a ≫ j) (b ≫ j) :=
    pairing_eq_of_fpqc_cover (.id_horiz _) f₁ (𝟙 _) (𝟙 _) j j fun T a b ↦ by
      simpa [pairing_comm, comp] using pairing_agrees b a
  exact rigid.eq_of_hom (id_comp _) base j pairings level_agrees

private lemma pairing_eq_of_common_multiplier {E k : Type} [Field E] [CMBase E] [Field k]
    [IsAlgClosed k] {D : PEL E} {R : Subalgebra (𝓞 E) E} {U : UniversalFamily D R}
    {x₀ x₁ x₂ : ThetaObject U.family (Spec ↧k)}
    {f : x₀.groupScheme ⟶ x₁.groupScheme} {g : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny f] [IsLinear f] [IsLinear g] {M : ℕ}
    (hf : pull f.left x₁.lineBundle.picClass = M • x₀.lineBundle.picClass)
    (hg : pull g.left x₂.lineBundle.picClass = M • x₀.lineBundle.picClass)
    {j : x₁.groupScheme ⟶ x₂.groupScheme} (a : 𝓞 E) (hj : f ≫ j = a • g)
    ⦃T : Over (Spec ↧k)⦄ (u : T ⟶ x₁.groupScheme) (v : T ⟶ x₀.groupScheme) :
    x₁.lineBundle.picClass.pairing (u ≫ (a • 𝟙 _)) (v ≫ f) =
      x₂.lineBundle.picClass.pairing (u ≫ j) (v ≫ g) := by
  refine pairing_eq_of_fpqc_cover (.id_horiz _) f (a • 𝟙 _) f j g ?_ u v
  intro Z x y
  have first : x ≫ f ≫ (a • 𝟙 _) = (a • x) ≫ f := by
    rw [ModuleObj.comp_smul, comp_id, ModuleObj.comp_smul, IsLinear.smul_comp]
  have second : x ≫ f ≫ j = (a • x) ≫ g := by
    rw [hj, ModuleObj.comp_smul, IsLinear.smul_comp]
  rw [first, second, ← pairing_comp, ← pairing_comp, hf, hg]

private lemma factor_of_conjugate_multiples {E k : Type} [Field E] [CMBase E] [Field k]
    [IsAlgClosed k] {D : PEL E} {R : Subalgebra (𝓞 E) E} {U : UniversalFamily D R}
    {x₀ x₁ x₂ : ThetaObject U.family (Spec ↧k)}
    {f : x₀.groupScheme ⟶ x₁.groupScheme} {g : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny f] [IsIsogeny g] [IsLinear f] [IsLinear g]
    (rigid : x₁.IsRigid) {b : ℤ} {l n : ℕ} [Fact l.Prime] [CharP k l] {c₁ c₂ : 𝓞 E}
    (bezout : c₁ * (D.β - b) ^ n + c₂ * (star D.β - b) ^ n = 1)
    (hf : pull f.left x₁.lineBundle.picClass = l ^ n • x₀.lineBundle.picClass)
    (hg : pull g.left x₂.lineBundle.picClass = l ^ n • x₀.lineBundle.picClass)
    (killed : ∀ (T : Type) [CommRing T] [IsLocalRing T] [Algebra k T] [IsNoetherianRing T]
      (y : specOver k T ⟶ x₀.groupScheme), y ≫ g = 0 → y ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    {ν : x₁.groupScheme ⟶ x₂.groupScheme} {ν' : x₂.groupScheme ⟶ x₁.groupScheme}
    [IsAdditive ν'] (forth : f ≫ ν = (star D.β - b) ^ n • g)
    (back : g ≫ ν' = (star D.β - b) ^ n • f) :
    ∃ j : x₂.groupScheme ⟶ x₁.groupScheme, IsAdditive j ∧ g ≫ j = f := by
  have pair := pairing_eq_of_common_multiplier hf hg _ forth
  refine exists_factor_through_isogeny g f fun T _ _ _ _ _ y hy ↦ ?_
  have zero_conj : y ≫ ((star D.β - b) ^ n • f) = 0 := by
    rw [← back, ← Category.assoc, hy]
    simp
  have zero_self : y ≫ ((D.β - b) ^ n • f) = 0 :=
    rigid.eq_zero_of_pairing_eq_zero (id_comp _) (y ≫ ((D.β - b) ^ n • f)) n (𝟙 _)
      (by simpa using _ ≫= killed T y hy =≫ ((D.β - b) ^ n • f))
      (fun _ a ↦ by simpa [pairing_comm _ (a ≫ _), pairing.eq_1 _ _ 0, hy,
        pairing_pow_smul_adjoint] using (pair · (a ≫ y)))
  calc
    y ≫ f = y ≫ ((1 : 𝓞 E) • f) := by rw [one_smul]
    _ = _ := congrArg (fun a : 𝓞 E ↦ y ≫ (a • f)) bezout.symm
    _ = 0 := by
      simp only [add_smul, mul_smul, comp_add, ModuleObj.comp_smul, zero_self, zero_conj,
        smul_zero, add_zero]

/-- Let β = (1 + √−d₀)/2, let z and its Hecke neighbours z·g_A (A ⊆ k_wⁿ a subspace) have
V-points s, α(A), and let V → k be onto an algebraically closed field, with s reducing above
a safe, good split place w of norm q. Then for some subspace W ≠ 0, Frob_q^{n−dim A} of the
reduction of α(A) depends only on A + W.

Known result: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise
step. -/
lemma UniversalFamily.congruence_step {E k d d₀} [Field E] [CMBase E] {D R} [HasQuadSubfield d₀ E]
  (U : UniversalFamily D R) (hβ : D.β = algebraMap _ _ (c₀ d₀)) {V : ValuationSubring ℂ} {z :
  ModuliPoint E D.Index d} {s} (o : U.family.IsPointOf 1 z s) {w : SplitFinPlace E} [Field k]
  [IsAlgClosed k] {π : V →+* k} (hπ : (⇑π).Surjective) {x₀ : ThetaObject U.family _}
  (b₀ : x₀.IsPullbackAlong (specMap π) (s ≫ hom _)) (hk : w.val.asIdeal =
      RingHom.ker x₀.baseHom) (hw :
  D.IsGoodAt w.val.asIdeal) (hG : IsSafe D.𝔑 w) {l} [Fact l.Prime] [CharP k l] {m α : Submodule .. →
  _} (hq : ∀ A, l ^ m A = w.val.q ^ (D.rank - finrank (ResField w.val) A)) (S : ∀ A,
  U.family.IsPointOf 1 (z.act ⟨_, heckeIsogeny_mem_GUPlus w A⟩ 1) (α A)) : ∃ W ≠ ⊥,
  (fun A ↦ specMap ((iterateFrobenius _ l (m A)).comp π) ≫ α A).FactorsThrough (· ⊔ W) := by
  obtain ⟨⟨e, rfl⟩, _, b, _, _, hb, co, _⟩ := o, hw.2
  choose y' _ _ _ S a using (ThetaFamily.isPointOf_iff .. |>.1 <| S ·)
  choose r ψ _ _ p o s using fun A ↦ e.exists_isogeny 1 (by simp [ratConj, ModuliPoint.act]) (S A)
    (by simp [ModuliPoint.act]) (heckeIsogeny_mem_GUPlus w A).2 isScalarFrame_heckeIsogeny
  choose σ hσ σ₂ _ K L using exists_residue_torsion_emb (n := D.Index) w.val
  have J {C v} := σ₂ ▸ heckeIsogeny_torsionClass C v hβ hG co hb
  have q := by simpa [← hβ,
    ← D.star_beta] using congr(algebraMap _ (𝓞 E) $(absNorm_span_eq_mul_star d₀ (c₀ d₀ - b)))
  simp_rw [hk, pointOf_hom] at hw hb σ₂ b₀
  obtain ⟨⟨_, ⟨_, ⟨t, rfl⟩, T, ht⟩, -⟩, ⟨_, c, h2⟩, i, j⟩ :=
    σ₂ ▸ exists_param_pow_card_eq_zero hw e.fullStructure b₀,
    co.pow (n := m ⊥), by simpa [CharP.intCast_eq_zero_iff] using Ideal.mem_of_dvd _ ⟨_, q⟩ hb
  let μ := l ^ m ⊥
  choose x hp using (y' · |>.exists_isPullbackAlong _)
  have hM B : l ^ m B * _ = μ := (by simpa [μ, hq] using pow_sub_mul_pow _ B.finrank_le)
  let F B : map (specMap ((iterateFrobenius _ l _).comp π)) ⟶ map (specMap π) := ⟨fun T ↦
    homMk _ (by simpa [specMap] using! (absFrobenius_comm ..).trans (T.hom ≫=
        comp_absFrobenius (m B)
    (.mk (𝟙 _)) (𝟙 _)) =≫ _), by simp [absFrobenius_comm, OverMorphism.ext_iff]⟩
  choose g Hg lg G using fun B ↦
    b₀.isGroupBaseChange.exists_hom_baseChange (hp B).isGroupBaseChange (F B) (ψ B)
  have cg B : pull (g B).left (ThetaObject.lineBundle _).picClass = μ • _ := (by
    rw [← hM, mul_nsmul, picClass_pull_absFrobenius _ _ x₀.isProjEmbedding.1,
      (hp B).lineBundle_eq_pull, b₀.lineBundle_eq_pull]
    simpa [← pull_picClass, pull_comp,
      p] using! congr(pull $(Hg B (𝟙 _)).left (ThetaObject.lineBundle _).picClass))
  have _ B := finite_flat_of_quasiFinite _ (locallyQuasiFinite_of_pull_picClass (isProjEmbedding _)
    NeZero.out (cg B)) ⟨fun z ↦ ((ψ B).left.surjective _).elim fun a e ↦
    (Scheme.exists_preimage_of_isPullback b₀.isGroupBaseChange.isPullback a _
    (by simpa [specMap, ← (ψ B).w, e, -Over.w] using! congr($((hp B).schemeMap.w) z))
    ).imp fun c k ↦ (IsClosedImmersion.isStableUnderBaseChange.of_isPullback
    (hp B).isGroupBaseChange.isPullback.flip
    (.spec_of_surjective _ ((bijective_iterateFrobenius ..).2.comp hπ))).isClosedEmbedding.injective
    (by simpa [*, F, absFrobenius_apply, pointEquiv_apply] using congr($(Hg B (𝟙 _)).left c))⟩
  have Δ C {v} := o C v ▸ map_eq_zero_iff _ (S C).fullStructure.injective
  have κ C x := K x ▸ (Δ C).trans (by erw [L _ (⟨_, (heckeIsogeny_mem_GUPlus w _).2 · ·⟩),
    heckeIsogeny_inv_at_eq_basicCosetRep hG, (basicCosetRep_spec _).2])
  have Z {C v} h : μ • torsionClass v = 0 :=
    (torsionClass_mulVec_eq_zero · ((@Δ C v).1 h)) |> fun H ↦ by
    rw [mulVec_mulVec, gram_inv_of_gram_eq isScalarFrame_heckeIsogeny.2.choose_spec] at H
    rw [← hM, mul_smul, smul_eq_zero_of_right]
    simpa [map_smul', ← map_nsmul, mul_mem, star_mem_Ô,
      (heckeIsogeny_mem_GUPlus w C).2, -coe_units_inv] using! H
  have K {B T} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {t u} (hu : u ≫ g B = 0) :=
    (e.isRigid_pullback _ b₀).eq_zero_of_pairing_eq_zero (B :=
    T) (id_comp _) (u ≫ (μ • 𝟙 _)) 0 _ (b₀.isGroupBaseChange.pointEquiv.map_eq_zero_iff.1
    (by simpa [eq_zero_iff_factors_zero_section, pointEquiv_apply,
    b₀.isGroupBaseChange.nsmul_id_comp, -comp_nsmul] using! (ker_factors_of_torsionPoint
    e.fullStructure (ψ B) _ (torsionClass_induction (⟨𝟙 _, by simp [← map_nsmul, Hom.zero_def,
    @Z B · ·]⟩)) ((F B).app (.mk t) ≫ b₀.isGroupBaseChange.pointEquiv u) (by simp [← Hg, hu]))))
    (by simp [← x₀.hasClassLaws.1.nsmul_class_pairing, cg B ▸ pairing_comp _, hu, pairing.eq_1])
  let φ := AddMonoidHom.mk' (fun v : D.Index → ResField w.val ↦
    toUnit ((map (specMap π)) (specOver k k)) ≫ (e.fullStructure.torsionPoint ∘ₗ σ) v) (by simp)
  let Φ (A : Submodule (ResField w.val) _) := φ.comp A.subtype.toAddMonoidHom
  have M A o : l ^ m A * .card (Φ A ⁻¹' {o}) = ite (o ∈ (Φ A).range) (μ / .card (Φ A).range) 0 := by
    split_ifs with h
    · rw [← h.choose_spec, Nat.card_congr ((Φ A).fiberEquivKer _), ← hM A, ← card_ResField,
        ← index_ker, ← natCard_eq_pow_finrank, ← (Φ A).ker.card_mul_index]
      simp [← mul_assoc, index_ne_zero_of_finite]
    · simp [Set.preimage_singleton_eq_empty.2 h]
  have norm_eq : (D.β - b) * (star D.β - b) = ((l * i.natAbs : ℕ) : 𝓞 E) := by
    rw [← q, j, ← Int.natCast_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.cast_natCast]
  have Y {N} [AddCommGroup N] [Module (𝓞 E) N] {s : N} (h : μ • s = 0) :
      (D.β - b) ^ m ⊥ • (star D.β - b) ^ m ⊥ • s = 0 :=
    smul_smul_eq_zero_of_norm norm_eq h
  choose ν additive W using fun {A A'} (h : (Φ A').range = _) ↦
    exists_factor_through_isogeny (g A) ((star D.β - b) ^ m ⊥ • g A') fun B ↦ fun u hu ↦ by
    let point := b₀.isGroupBaseChange.pointEquiv u
    have killed : μ • point = 0 := by
      simpa [point] using congr(b₀.isGroupBaseChange.pointEquiv $(K hu))
    have torsion : (D.β - b) ^ m ⊥ • (star D.β - b) ^ m ⊥ • point = 0 := Y killed
    obtain ⟨parameter, _, spec⟩ := exists_ker_parameter e.fullStructure b₀ hb co (m ⊥)
      ((star D.β - b) ^ m ⊥ • point) torsion
      (nullstellensatz_exists_le_ker bot_ne_top).choose
    have H C := spec (ψ C) ⟨_, hσ.injOn.injective.codRestrict
      fun x : C ↦ σ₂.le ⟨x, rfl⟩⟩ _ ((F C).app (specOver k B)) (comp_absFrobenius _ (.mk _) (𝟙 _))
    have vanish := (H A').2 (fun i ↦ (κ A' i.val).2 i.property) (by erw [← pow_mul, M, h,
      ← M, pow_mul, (H A).1 _ _ rfl (torsionClass_induction fun v g ↦ Subtype.exists.2 <| by
    apply (J.2 _ (Y (Z g)) ((Δ A).1 _)).imp <;> simp +contextual [← κ, g])
      (by simp [point, ← Hg, hu])])
    rw [ModuleObj.comp_smul]
    apply (hp A').isGroupBaseChange.pointEquiv.map_eq_zero_iff.1
    rw [map_smul, Hg A' u]
    simpa only [point, ModuleObj.comp_smul, IsLinear.smul_comp, Category.assoc] using vanish
  have P {A B j} (a : 𝓞 E) (h : g A ≫ j = a • g B) :=
    pairing_eq_of_common_multiplier (cg A) (cg B) a h
  use _ ∙ t, T ∘ by simp +contextual, fun A' A h ↦ ?_
  have hN : (Φ A').range = (Φ A).range := by
    have vanishes (a : ResField w.val) : φ (a • t) = 0 := by
      obtain ⟨r, hr⟩ := (algebraMap_ResField_surjective w.val) a
      rw [← hr]
      change toUnit ((map (specMap π)) (specOver k k)) ≫
        (e.fullStructure.torsionPoint ∘ₗ σ) (algebraMap (𝓞 E) (ResField w.val) r • t) = 0
      rw [algebraMap_smul, map_smul, ModuleObj.comp_smul]
      change r • (toUnit ((map (specMap π)) (specOver k k)) ≫
        e.fullStructure.torsionPoint (σ t)) = 0
      rw [ht, smul_zero]
    have restrict (C : Submodule (ResField w.val) _) : (Φ (C ⊔ _ ∙ t)).range = (Φ C).range :=
      range_restrict_sup_span φ C t vanishes
    exact (restrict A').symm.trans ((congrArg (fun C ↦ (Φ C).range) h).trans (restrict A))
  have : IsAdditive (ν hN.symm) := additive hN.symm
  obtain ⟨j, _, hj⟩ := factor_of_conjugate_multiples (l := l) (n := m ⊥)
    ((S A).isRigid_pullback _ (hp A)) h2 (cg A) (cg A') (fun _ _ _ _ _ _ h ↦ K h)
    (W hN) (W hN.symm)
  open Fint in
  have base : (x A').baseHom = (x A).baseHom := by
    have same (a : 𝓞 E) : x₀.baseHom (a ^ l ^ m A') = x₀.baseHom (a ^ l ^ m A) := by
      have residue (B) : algebraMap (𝓞 E) (ResField w.val) (a ^ l ^ m B) =
          algebraMap (𝓞 E) (ResField w.val) a := by
        rw [map_pow, hq B, ← card_ResField, Nat.card_eq_fintype_card, pow_card_pow]
      have belong : a ^ l ^ m A' - a ^ l ^ m A ∈ w.val.asIdeal := by
        rw [← algebraMap_ResField_eq_zero, map_sub, residue, residue, sub_self]
      have belongKer : a ^ l ^ m A' - a ^ l ^ m A ∈ RingHom.ker x₀.baseHom := hk ▸ belong
      exact sub_eq_zero.1 (by simpa only [RingHom.mem_ker, map_sub] using belongKer)
    have transport (B) : (x B).baseHom = (iterateFrobenius k l (m B)).comp x₀.baseHom := by
      rw [(hp B).baseHom_eq_comp, r B, RingHom.comp_assoc, b₀.baseHom_eq_comp]
    exact (transport A').trans
      ((iterateFrobenius_comp_eq_of_power_images x₀.baseHom same).trans (transport A).symm)
  have pair_agreement ⦃T : Over (Spec ↧k)⦄ (a : T ⟶ (x A').groupScheme)
      (b : T ⟶ x₀.groupScheme) :
      (x A').lineBundle.picClass.pairing a (b ≫ g A') =
        (x A).lineBundle.picClass.pairing (a ≫ j) (b ≫ g A) := by
    have composition : g A' ≫ j = (1 : 𝓞 E) • g A := by
      rw [one_smul]
      exact hj
    have agrees := P 1 composition a b
    simpa only [one_smul, comp_id] using agrees
  have level_agreement : ∀ t : D.levelTorsion,
      (x A').levelPoints t ≫ j = (x A).levelPoints t :=
    Subtype.forall.2 (torsionClass_induction fun v h ↦ by
      have same (B) : e.fullStructure.torsionPoint (torsionClass v) ≫ ψ B =
          (S B).fullStructure.torsionPoint (torsionClass v) := by
        have point := o B v
        have sameClass := (J (C := B) (v := v)).1 h
        exact point.trans (congrArg (S B).fullStructure.torsionPoint sameClass)
      have transported (B) : b₀.isGroupBaseChange.pullSection
          (e.fullStructure.torsionPoint (torsionClass v)) ≫ g B =
          (x B).levelPoints ⟨torsionClass v, h⟩ :=
        (G B _).trans (congrArg (hp B).isGroupBaseChange.pullSection
          ((same B).trans ((S B).fullStructure.eta_eq ⟨torsionClass v, h⟩).symm) |>.trans
          ((hp B).levelPoints_eq_pullSection ⟨torsionClass v, h⟩).symm)
      calc
        _ = (b₀.isGroupBaseChange.pullSection (e.fullStructure.torsionPoint (torsionClass v))) ≫
            g A' ≫ j := (congrArg (· ≫ j) (transported A').symm).trans (Category.assoc _ _ _)
        _ = _ := (congrArg (_ ≫ ·) hj).trans (transported A))
  obtain ⟨t, q⟩ := eq_of_compatible_isogenies ((S A').isRigid_pullback _ (hp A'))
    base hj pair_agreement level_agreement
  simp [fibrePower_ext_iff, a, ModuliPoint.act, ↓← by simpa using s, -comp_left, ← comp_left_assoc,
    ← (hp _).isGroupBaseChange.pullSection_comp_assoc, ← G, (hp _).comp_toFamily, ← q, hj, hp, t]

end GRH
