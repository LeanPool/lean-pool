/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.BaseChange.TwistedTraceSum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Matching of spherical Hecke functions at places splitting completely in the extension.
Twisted character of base-changed weight equals character at the norm. -/

@[expose] public section

namespace GRH

open Set Matrix RingHom Polynomial Gf Module
variable {E E' n W} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n] {σ :
  Gal(E'/E)} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E' n) W} {u : FinPlace E'}

attribute [local simp] map_aeval_matrix map_smul' adeleMap_apply star_idem Matrix.map_add
  atPlace_baseChangeGf twistedNorm_map_eq_prod adeleMap_gal_pow indicator_subgroup_mul_left
  idem_apply Polynomial.map_prod cutGL Set.ext_iff below_star atPlace_atSplit_of_ne
  placesAbove mul_mem_cancel_left mul_mem_cancel_right leftTranslation funext_iff

attribute [-simp] evalAt_apply in
omit [CMType E'] in
/-- Let μ be trivial at T, T contain no place with its conjugate, B be the places above T and their
conjugates. If z = 1 off T and P ∣ Nm z − X above T, z is a root on B, and z(γ)/z(γ)* is z(γ) above
T. -/
lemma IsStep.isNormRoot_of_one_side {μ} (hμ : IsStep E' μ) {B T} (e : B = placesAbove E' T) (hD :
  ∀ w ∈ T, ∀ x, μ (locIdele w x) = 1) (s : ∀ w ∈ T, star w ∉ T) {p P z} [NeZero p] (hz : ∀ u,
  .below E u ∉ T → z.map (evalAt u) = 1) (N : ∀ u, .below E u ∈ T →
  P.map (evalAt u) ∣ (twistedNorm (.map (adeleMap σ)) p z).map (evalAt u) - X) :
  IsNormRoot n (adeleMap σ) p (idem B) (normKer _ μ) P z ∧ ∀ γ a : Gf E' n, IsRootQuotient γ
  (idem B • z) a → ∀ u, .below E u ∈ T → a.atPlace u = aeval (γ.atPlace u).val (z.map (evalAt u)) :=
  have I (u : FinPlace E') S := (evalAt_apply ..).trans (idem_apply S u)
  ⟨⟨by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    ext1 u
    change (evalAt u) (((1 - idem B) • z).coeff i) =
      (evalAt u) (((1 - idem B) • (1 : (𝔸f E')[X])).coeff i)
    simp only [← coeff_map, Polynomial.map_smul, map_sub, map_one, I]
    split_ifs with hB
    · simp
    simp [hz u (fun hu ↦ hB (by simp [e, hu]))], by
  rintro g rfl
  have N : (twistedNorm (.map (adeleMap σ)) p z).aeval g.val.val =
  cutGL (idem_mul_self (.below E ⁻¹'
    T)) g.val := matrix_ext_evalAt fun u ↦ if a : _ then (N u a).elim (by
    simp_all [sub_eq_iff_eq_add,
    aeval_self_charpoly, ← charpoly_map]) else by simp [*, (map_map (adeleMap _) (evalAt u) z).trans
    (map_map (evalAt _) (locMap _ rfl) _).symm]
  choose _ _ h using (twistedNorm_map_eq_prod p z ▸ isUnit_aeval_iff_isCoprime.1 ⟨_,
    N.symm⟩).of_prod_right 0 (by grind [NeZero])
  use fun k M _ ↦ (isUnit_det_of_left_inverse (by simpa [*, one_def] using congr(aeval M $h))).imp
    fun d c ↦ ⟨mem_of_locIdele_mem hμ.isClopen_normKer.1 fun u ↦ if a :
    u.below E ∈ T then by simp [adeleNorm_locIdele,
    *] else by simp [show ideleAt u d = 1 by ext; simp_all [ideleAt, map_det]], c⟩,
    matrix_ext_evalAt fun u ↦ by simp_all [← U.inv_val_eq_conjTranspose, Matrix.map_sub]; aesop⟩,
    fun _ _ a u _ ↦ by simpa [*, fun M ↦ (id rfl : Mᴴ.map (evalAt u) =
    (M.map (evalAt _))ᵀ.map (conjLoc (star_star u)))] using! congr(map $a (evalAt u))⟩

lemma heckeSplit_comp_baseChangeGf hu hw (s : (⇑(locMap _ (.refl (u.below E)))).Surjective) {j x}
  (hx : x ∈ sphericalAt π u) (h : ∀ k ∈ supportedOn n (.below E ⁻¹' {u.below E} \ {u}), π k x = x) :
  heckeSplit (π.comp baseChangeGf) (w :=
  u.below E) hw j x = heckeSplit π (w := u) hu j x := heckeFun_comp _ (by simp)
  ((mem_sphericalAt_iff _).1 hx) (by simp) (GL_map_surjective _ s) (by apply locMap_mem_Kw) (fun _ ↦
  by erw [← π.inv_apply_eq_iff, ← mul_apply_eq_comp, ← map_mul,
      h _ (mem_supportedOn.2 fun v _ _ ↦ ?_)]
     by_cases star v = u <;> [rw [← atPlace_star_eq_one_iff]; by_cases v = u] <;> aesop)
  (by simp [basicDoubleCoset, indicator_apply, ← map_inv, -coe_units_inv, ← map_det,
  ← mapMatrix_apply, v_locMap_eq_of_isUnit_log _ rfl ((s (uniformizer u)).imp (by simp_all))])

attribute [local grind =] star_star below_star below_comap atPlace_star_mem_iff InjOn

private lemma isMatchingPairAbove_of_biInvariant {μ} (hσ : σ ≠ 1) [hμ : IsStep E' μ]
    {S : Set (FinPlace E)} (h : ∀ w ∈ S, w.IsSplit ∧ IsMatched E' μ w)
    {V : Set (FinPlace E')} (hV : V ⊆ FinPlace.below E ⁻¹' S)
    (b : InjOn (fun u ↦ s(u.below E, (star u).below E)) V)
    (places : placesAbove E' S = placesAbove E' (FinPlace.below E '' V))
    (l : ∀ {g : Gf E' n}, g ∈ localLevel n (placesAbove E' S) ↔ g ∈ localLevel n V ∧
      g ∈ localLevel n (FinPlace.below E ⁻¹' FinPlace.below E '' V \ V))
    {F : Gf E' n → ℂ}
    (hF : ∀ k ∈ localLevel n V, leftTranslation k F = F ∧ ∀ g, F (g * k) = F g) :
    IsMatchingPairAbove σ μ S (localLevel n (placesAbove E' S)) (F ∘ baseChangeGf)
      (indicator (localLevel n (FinPlace.below E ⁻¹' FinPlace.below E '' V \ V)) 1 * F) := by
  let A := FinPlace.below E ⁻¹' FinPlace.below E '' V \ V
  change IsMatchingPairAbove σ μ S (localLevel n (placesAbove E' S)) (F ∘ baseChangeGf)
    (indicator (localLevel n A) 1 * F)
  have ⟨β, η⟩ := bijective_pow_gal hσ
  have key {u : FinPlace E'} {g d : Gal(E'/E)} (a : u.comap g ∈ V) : u.comap d ∈ V ↔ d = g :=
    (mul_left_surjective g d).rec fun d e ↦ e ▸ ⟨(mul_eq_left.2 <| (((h _ (hV a)).2.2 _ rfl).2
    _).mtr <| b · a (by grind)), by grind⟩
  have t i {u} : ∀ ⦃k⦄, atPlace (.comap ↑(σ ^ i) u) k ∈ Kw n _ → ((galoisGf σ)^[i] k).atPlace u ∈
    Kw .. := i.rec (by tauto) fun _ a _ ↦ @a _ ∘ (locMap_mem_Kw _).2
  use fun k hk ↦ ?_, fun P _ _ ↦ ⟨1 + idem V • (X - 1),
    (hμ.isNormRoot_of_one_side places (forall_mem_image.2 fun _
    a ↦ (h _ (hV a)).2.1) (by grind) (by simp; tauto) fun u ⟨v, a, e⟩ ↦ ?_).imp_right fun H γ a _ d
    ↦ ?_⟩
  · intro δ
    have hk' : galoisGf σ k ∈ localLevel n (placesAbove E' S) :=
      fun u a ↦ t 1 (hk _ (by simpa))
    have left : F (k⁻¹ * δ) = F δ :=
      congrFun ((hF k ((l.1 hk).1)).1) δ
    have kA := (l.1 hk).2
    have kA' := (l.1 hk').2
    let indicatorA : Gf E' n → ℂ := indicator (localLevel n A) 1
    change indicatorA (k⁻¹ * δ * galoisGf σ k) * F (k⁻¹ * δ * galoisGf σ k) =
      indicatorA δ * F δ
    have level : k⁻¹ * δ * galoisGf σ k ∈ localLevel n A ↔ δ ∈ localLevel n A :=
      (mul_mem_cancel_right kA').trans (mul_mem_cancel_left (inv_mem kA))
    simp [indicatorA, indicator, (hF _ (l.1 hk').1).2, left, level]
  · simp_all only [ne_eq, below_star, placesAbove, preimage_union, star_preimage, Set.ext_iff,
    mem_union, mem_preimage, mem_star, mem_image, leftTranslation, MonoidHom.coe_mk,
    OneHom.coe_mk, funext_iff, LinearMap.funLeft_apply, Function.support_mul',
    support_indicator, Function.support_one, subset_univ, inf_of_le_left, Function.mem_support,
    Function.comp_apply, mem_inter_iff, SetLike.mem_coe, Subtype.exists, exists_and_right,
    twistedNorm_map_eq_prod, adeleMap_gal_pow, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_smul, Polynomial.map_sub, map_X, Polynomial.map_prod, evalAt_apply,
    adeleMap_apply, idem_apply, MonoidWithZeroHom.map_ite_one_zero, ite_smul, one_smul,
    zero_smul]
    obtain ⟨i, rfl⟩ := η.exists.1 (FinPlace.exists_gal_comap_eq e.symm)
    simp [Finset.prod_range, add_ite, key a, β.eq_iff]
  · simp_all only [ne_eq, below_star, placesAbove, preimage_union, star_preimage, Set.ext_iff,
    mem_union, mem_preimage, mem_star, mem_image, leftTranslation, MonoidHom.coe_mk,
    OneHom.coe_mk, funext_iff, LinearMap.funLeft_apply, Function.support_mul',
    support_indicator, Function.support_one, subset_univ, inf_of_le_left, Function.mem_support,
    Function.comp_apply, mem_inter_iff, SetLike.mem_coe, Subtype.exists, exists_and_right,
    smul_add, Polynomial.map_add, Polynomial.map_one, Polynomial.map_smul, evalAt_apply,
    idem_apply, Polynomial.map_sub, map_X, ite_smul, one_smul, zero_smul, map_add, map_one,
    forall_exists_index, and_imp, Pi.mul_apply, indicator, Pi.one_apply, ite_mul, one_mul,
    zero_mul, ite_eq_right_iff, not_imp, Subtype.forall]
    have aTrivial : a ∈ trivialOn n A := by
      rw [mem_trivialOn]
      intro u hu
      apply Units.ext
      obtain ⟨v, hv, he⟩ := hu.1
      simpa [hu.2] using H _ _ d u v hv he
    have quotientTrivial : γ⁻¹ * a ∈ trivialOn n V := by
      rw [mem_trivialOn]
      intro u hu
      apply Units.ext
      have value : (Gf.atPlace u a).val = (Gf.atPlace u γ).val := by
        simpa [hu] using H _ _ d u u hu rfl
      simp [map_mul, map_inv, value]
    have aA : a ∈ localLevel n A := trivialOn_le_localLevel aTrivial
    have a₂ : γ⁻¹ * a ∈ localLevel n V := trivialOn_le_localLevel quotientTrivial
    rw [← Nat.succ_pred_prime hμ.out] at *
    simp +contextual only [Nat.pred_eq_sub_one, Nat.succ_eq_add_one, ← (hF _ a₂).2 γ,
      mul_inv_cancel_left, ↓reduceIte, implies_true, true_and, aA]
    rintro δ δA rfl h hne
    refine ⟨?_, mul_mem (inv_mem aA) h⟩
    simpa [twistedNorm, mul_div_assoc] using div_mem (inv_mem a₂) (list_prod_mem
      (List.forall_mem_map.2 fun i m u a ↦ t _ (h _ ⟨⟨u, by simpa⟩, β.ne
      (Fin.succ_ne_zero ⟨i, List.mem_range.1 m⟩) ∘ (@key u 1 _ a).1⟩)))

/-- For a step E'/E, σ ≠ 1 and a set S of split matched places (`IsMatched`), some set of
matching pairs (`IsMatchingPairAbove`) contains the pair of level indicators and, for each w ∈ S, is
stable under all (T_{w,j}, T_{u,j}) for some place u above w. -/
lemma exists_hecke_stable_matching {μ} (hσ : σ ≠ 1) [hμ : IsStep E' μ] {S} (h : ∀ w ∈ S, w.IsSplit ∧
  IsMatched E' μ w) : let B := localLevel n (placesAbove _ S); ∃ St : Set _, (indicator B 1 ∘
    baseChangeGf (E' := E'), indicator B 1) ∈ St ∧ (∀ x ∈ St, IsMatchingPairAbove σ μ S B x.1 x.2) ∧
    ∀ w : S, ∃ u, .below E u = w.val ∧ ∀ x ∈ St, ∀ hw hu j, (heckeSplit
  leftTranslation (w := w) hw j x.1, heckeSplit leftTranslation (w := u) hu j x.2) ∈ St := by
  intro B
  obtain ⟨V, hV, -, b, c⟩ := exists_subset_bijOn (.below E ⁻¹' S) fun u : FinPlace E' ↦
    s(u.below E, (star u).below E)
  let A := FinPlace.below E ⁻¹' .below E '' V \ V
  have s : placesAbove E' S =
    placesAbove _ (.below E '' V) := by simp [SurjOn] at c ⊢; grind [=_ below_star]
  have l {g} : g ∈ B ↔ g ∈ localLevel n V ∧
    g ∈ localLevel n A := by grind [mem_localLevel, placesAbove, =_ atPlace_star_mem_iff]
  use {(F ∘ baseChangeGf, indicator (localLevel n A) 1 * F) | (F) (_ : ∀ k ∈ localLevel n V,
    leftTranslation k F = F ∧ ∀ g, F (g * k)
    = F g)}, ⟨indicator (localLevel n V) 1, by simp +contextual [indicator], by
    ext
    · simp only [Function.comp_apply, indicator, SetLike.mem_coe, mem_localLevel,
      atPlace_baseChangeGf, Pi.one_apply, l, mem_sdiff, mem_preimage, mem_image, and_imp,
      forall_exists_index, ite_and, A]
      congr! with H
      erw [ite_eq_left fun _ _ a e _ ↦
        (locMap_mem_Kw (w := .below E _) _).2 (e ▸ (locMap_mem_Kw _).1 (H _ a))]
    · simp only [Pi.mul_apply, indicator, SetLike.mem_coe, mem_localLevel, mem_sdiff,
      mem_preimage, mem_image, and_imp, forall_exists_index, Pi.one_apply, mul_ite, mul_one,
      mul_zero, l, ite_and, A]⟩, ?_, fun ⟨w, m⟩ ↦ ?_
  · rintro _ ⟨F, hF, rfl⟩
    exact isMatchingPairAbove_of_biInvariant hσ h hV b s l hF
  · obtain ⟨u, rfl, e⟩ : ∃ u, .below E u = w ∧ u ∈ V.conjClosure := by
      simp at s; grind [w.comap_surjective (algebraMap E E')]
    use u, rfl
    rintro _ ⟨F, hF, rfl⟩ hw hu j
    have o a : atSplit hu a ∈ localLevel n A :=
      trivialOn_le_localLevel (supportedOn_le_trivialOn (by grind) (atSplit_mem_supportedOn hu a))
    use heckeSplit leftTranslation hu j F, fun k hk ↦ ⟨(heckeSplit_comm_of_atPlace_mem hu j ?_ (by
      grind [mem_localLevel])).symm.trans (congrArg _ ?_), ?_⟩,
      Prod.ext (heckeSplit_comp_baseChangeGf
      hu hw (fun y ↦ ⟨_, congr(evalAt u $(finAdeleIncl_adeleNorm E _ (1 + singleAdele u
      (y - 1)))).trans (by
        erw [map_prod, Fintype.prod_eq_single 1, adeleMap_id] <;>
          simp +contextual [(h _ m).2.2])⟩) ?_ (fun k a ↦
      (hF _ (trivialOn_le_localLevel (supportedOn_le_trivialOn (by grind) a))).1) ▸
      map_heckeSplit _ _ (LinearMap.funLeft ℂ ℂ baseChangeGf) ?_) ?_
    · simp +contextual only [leftTranslation, mem_levelSpace, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.one_apply, one_smul, funext_iff, LinearMap.funLeft_apply, Subtype.forall,
      Subgroup.mem_inf, mem_Kf_iff, mem_supportedOn, mem_singleton_iff, mem_localLevel,
      implies_true, by simpa using hF]
    · simp +contextual only [leftTranslation, MonoidHom.coe_mk, OneHom.coe_mk, funext_iff,
      LinearMap.funLeft_apply, by simpa using hF, implies_true, hk]
    · simp +contextual only [heckeSplit, heckeGL, leftTranslation,
      isBiInvariant_basicDoubleCoset, heckeFun_sum, MonoidHom.coe_comp, MonoidHom.coe_mk,
      OneHom.coe_mk, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
      LinearMap.funLeft_apply, ← mul_assoc, by simpa using hF, smul_eq_mul, implies_true, hk]
    · simp +contextual only [leftTranslation, mem_levelSpace, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.one_apply, one_smul, funext_iff, LinearMap.funLeft_apply, Subtype.forall,
      Subgroup.mem_inf, mem_Kf_iff, mem_supportedOn, mem_singleton_iff, mem_localLevel,
      implies_true, by simpa using hF]
    · simp +contextual only [mem_supportedOn, mem_singleton_iff, leftTranslation,
      MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, funext_iff,
      LinearMap.funLeft_apply, map_mul, map_inv, implies_true]
    · simp +contextual only [heckeSplit, heckeGL, leftTranslation,
      isBiInvariant_basicDoubleCoset, heckeFun_sum, MonoidHom.coe_comp, MonoidHom.coe_mk,
      OneHom.coe_mk, Function.comp_apply, funext_iff, Pi.mul_apply, Finset.sum_apply,
      Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul, inv_mem_iff,
      indicator_subgroup_mul_left, ← mul_assoc, Subtype.forall, o]
      intro a ha
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

open NumberField ComplexEmbedding ComplexConjugate Finset Fin Equiv Function

attribute [local implicit_reducible] stdSpace

variable {E E' n : _} [Field E] [Field E'] [Algebra E E'] [IsGalois E E'] [Fintype n] {σ :
  Gal(E'/E)}

/-- Base change of a weight κ from E to E': its column numbers and determinant exponent at an
infinite place are those of κ at the place of E below. -/
noncomputable def Weight.baseChange (κ : Weight E) : Weight E' :=
  ((κ.1 <| ·.comap (algebraMap ..)), (κ.2 <| ·.comap (algebraMap ..)))

private lemma trace_mul_twistedNorm {H ι : Type} [Monoid H] [Fintype ι] [DecidableEq ι]
    (ω : H →* H) (G : ℕ → H →* Matrix ι ι ℂ)
    (hShift : ∀ l δ, G l (ω δ) = G (l + 1) δ)
    (m : ℕ) (δ : H) (M : Matrix ι ι ℂ) :
    trace (M * G 0 (twistedNorm ω m (ω δ))) =
      ∑ x : Fin (m + 1) → ι,
        M (x (last m)) (x 0) * ∏ l : Fin m, G (l + 1) δ (x l.castSucc) (x l.succ) := by
  have hNorm (length : ℕ) (x : H) : twistedNorm ω (length + 1) x =
      x * twistedNorm ω length (ω x) := by simp [twistedNorm]
  induction m generalizing δ M with
  | zero =>
    simp [twistedNorm, trace, reindex_equiv (consEquiv _), Fintype.sum_prod_type_right,
      univ_eq_empty]
  | succ m ih =>
    simp [hNorm, ← (consEquiv fun _ : Fin (m + 2) ↦ ι).sum_comp, ← mul_assoc,
      Fintype.sum_prod_type_right, prod_univ_succ, ih, hShift]
    simp only [Matrix.mul_apply, sum_mul]

/-- For E'/E Galois of prime degree p, σ ≠ 1, compatible CM types and ρ the pulled-back weight
representation, some s has sρ(δ) = ρ(σδ)s, and tr(ρ(δ)s) is the character of weight κ at γ
whenever δσ(δ)⋯σ^{p−1}(δ) = γ. -/
lemma exists_twisted_weightRep_trace (hσ : σ ≠ 1) [hp : Fact (finrank E E').Prime] [CMType E] [c :
  CMOver E E'] (κ : Weight E) : let j := U.map (J := 1) (algebraMap E E') (map_star_CM _)
  let ω := U.mapEnd (map_star_CM σ)
  let ρ := (stdSpace _ n).weightRep κ.baseChange.1 κ.baseChange.2
  ∃ s, (∀ δ, s * ρ δ = ρ (ω δ) * s) ∧ ∀ δ γ, twistedNorm ω (finrank E E') δ = j γ →
    (s * ρ δ).trace ℂ _ =
  ((stdSpace ..).weightRep κ.1 κ.2 γ).trace ℂ _ := (Nat.exists_eq_add_one.2 hp.out.pos).elim (by
  intro k hE j ω ρ
  choose i hi using fun u ↦ (AlgEquiv.symm_bijective.comp (hE ▸ bijective_pow_gal hσ)).2.exists.1
    (exists_comp_symm_eq_of_comp_eq (lift _ ((Φ (u.comap (algebraMap E _))).comp conj)) ((Φ u).comp
    conj) (RingHom.ext (by simp [@starRingEnd_apply E, @starRingEnd_apply E', by
    simpa [RingHom.ext_iff] using c.mem_type_iff (Φ u)])))
  let e := ofBijective _ ((Nat.bijective_iff_injective_and_card fun u ↦ (⟨i u, u.comap (algebraMap E
    _)⟩ : Σ _, _)).2 ⟨fun _ ↦ by grind [mk_Φ, cancel_right, surjective], by simp [mul_comm, *, (⟨by
    simp [InfinitePlace.IsUnramified]⟩ : IsUnramifiedAtInfinitePlaces E E').card_infinitePlace]⟩)
  let A : WeylIndex n κ.baseChange.1 ≃ (_ → WeylIndex ..) :=
    .trans (.symm (e.symm.piCongrLeft' _)) (piCurry _)
  let G l := (weylRep κ.1 κ.2).comp (.pi fun v ↦ GeneralLinearGroup.map (n := n)
    ((lift _ ((Φ v).comp conj)).comp (σ ^ l).toRingHom))
  use (submatrix 1 (A.trans ((finRotate _).piCongrLeft' _)) A).toLin'
  simp_rw [fun δ ↦ ((LinearMap.ext (stdSpace_weightRep_apply δ)).trans (congrArg _ (Matrix.ext
    (by simp [reindex_equiv A.symm, ← hi, G, weylRep, @schur_apply_eq_prod (InfinitePlace _),
    prod_smul, ← Fintype.prod_sigma', reindex_equiv e]; tauto))) : ρ δ = (of fun a b ↦ ∏ l,
    G l.val δ
    (A a l) (A b l)).toLin'), toLin'_apply', End.mul_eq_comp, ← mulVecLin_mul, mul_submatrix_one,
    one_submatrix_mul]
  use fun δ ↦ congrArg _ (Matrix.ext fun i _ ↦ .trans (.symm (Equiv.prod_comp (finRotate _) _)) (by
    simp [G, val_add, ← hE, ← IsGalois.card_aut_eq_finrank]; rfl)), fun δ γ h ↦ .symm ?_
  simp only [prod_univ_succ, coe_ofNat_eq_mod, Nat.zero_mod, val_succ, ← cycleRange_last,
    coe_trans, trace_mulVecLin_eq, trace, Matrix.diag_apply,
    submatrix_apply, Function.comp_apply, id_eq,
    of_apply, apply_symm_apply, piCongrLeft'_apply, cycleRange_symm_zero,
    cycleRange_symm_succ, succAbove_last, reindex_equiv A.symm]
  trans (G 0 (j γ)).trace
  · simp [LinearMap.ext (g := toLin' _) (stdSpace_weightRep_apply γ), G, j, U.map, weylRep,
      Units.smul_def, comp_def]
  · have hNorm (m : ℕ) (x : U (1 : Matrix n n E')) :
        twistedNorm ω (m + 1) x = x * twistedNorm ω m (ω x) := by simp [twistedNorm]
    rw [← h, hE, hNorm, Subgroup.coe_mul, map_mul]
    have hShift l (x : U (1 : Matrix n n E')) : G l (ω x) = G (l + 1) x := rfl
    simpa [trace, Function.comp_apply, prod_univ_succ] using!
      trace_mul_twistedNorm ω (fun l ↦ (G l).comp (Subgroup.subtype _)) hShift k δ (G 0 δ))

end GRH
