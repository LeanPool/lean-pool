/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.LinePointPowers

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Tied conditions at new primes shrink Selmer groups (see New.Selmer.TwistTheorem).

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

This file: Selmer groups cut by relations lie in Selmer groups with local conditions. Ties cost only
determinants along twists; a group no new prime shortens is short. `tilting`: generic members of
a pencil of linear maps have short kernels. -/

@[expose] public section

namespace GRH

section

open Matrix.Module Module Nat Ideal Matrix MonoidHom Set Subgroup commutatorElement
variable {E n O B} [Field E] [UnramCMField E] [Fintype n] [CommRing O] [CommRing B] [Algebra O B]
  [TopologicalSpace B] [DiscreteTopology B] {ρ : Gal(Ω/E) →* Matrix n n O} {S L}

/-- The linear map sending z: Gal(Ω/E) → B^n to the pair z(g), z(g^{−c}) (`idOrConjInv`). -/
noncomputable def evalConjPair (g : Gal(Ω/E)) :=
  (LinearEquiv.curry O B _ n).symm.toLinearMap ∘ₗ .funLeft O _ (idOrConjInv · g)

lemma mem_selmerZ1_of_mem_selmerModule {x A P Q K c} (h : x ∈ selmerModule ρ S L B) (l : K ⊆ L) (k :
  S ⊆ P ∪ Q := by simp [unionWithConj])
  : x ∈ selmerZ1 ⟨actionRep O _ ρ, c⟩ P A (fun _ ↦ localCocycles ρ K _ B) Q :=
  ⟨(mem_selmerModule_iff.1 (selmerModule_mono h .rfl (by grind))).imp (⟨h.2.continuous, ·⟩) (·.1),
  fun _ _ ↦ ⟨x, selmerModule_mono h l, rfl⟩, (nomatch ·, ·.false_of_isTotallyComplex)⟩

private lemma relEval_single_one {Γ ι R A : Type*} [Fintype ι] [CommRing R]
    [AddCommGroup A] [Module R A] (c : Γ → ι → A) (γ : Γ) :
    relEval A (Finsupp.single γ (1 : Matrix ι ι R)) c = c γ := by
  rw [relEval, LinearMap.flip_apply, Finsupp.bilinearCombination_apply,
    Finsupp.linearCombination_single, one_smul]

private lemma commutator_mem_ker_of_commute {G A : Type*} [Group G] [Monoid A]
    (f : G →* A) {x y : G} (commutes : Commute (f x) (f y)) : ⁅x, y⁆ ∈ f.ker := by
  apply MonoidHom.mem_ker.2
  calc
    f ⁅x, y⁆ = f (y * x * x⁻¹ * y⁻¹) := by
      simp only [commutatorElement_def, map_mul, commutes.eq]
    _ = 1 := by simp [mul_assoc]

private lemma tame_generator_conj_inv {E : Type} [Field E] [UnramCMField E]
    {P : FinPlace E} {A : ClosurePlace} (a : IsPlaceOver A P) {m : ℕ} [NeZero m]
    {δ : Gal(Ω/E)} (l : IsTameGeneratorFor m A δ) :
    IsTameGeneratorFor m (conjPlace A) (conjGal δ)⁻¹ :=
  l.imp (by simp) fun ⟨π, y, u, e, h⟩ ↦
    ⟨star π, unitsRep cmConj (unitsRep δ y), by
      simpa [a.conjPlace_star.isUniformiser_iff, a.isUniformiser_iff, DiscreteUnits.ext_iff,
        conjGal, ↓← map_inv, ← map_cycCharMod_mul, isComplexConj_cmConj.cycCharMod_eq_neg_one]
        using (⟨u, congr(unitsRep cmConj (unitsRep δ $e)),
          congr(-unitsRep cmConj $h)⟩ : _ ∧ _ ∧ _)⟩

variable {ℓ} {E : _} {ι} {O : _} [pencilPrime : ThePrime ℓ] [Field E] [UnramCMField E] [CommRing O]
  {V W S₀ M N P₀ J} {x : _ → AuxPrimeData E _ × (ι → O)} (hp :
  IsPencil ℓ S₀ V W N P₀ J x) {n : Type} [Fintype n] {ρ : Gal(Ω/E) →* Matrix n n O}
include hp

omit [ThePrime ℓ] in
lemma IsPencil.char_tame_gen {v} (hv : v ∈ J) w (hw : w ∈ J) : (x w).1.h (x v).1.γ =
  ite (w = v) (.ofAdd 1)
  1 := by grind [IsPencil, IsAnticyclotomicAt, (hp.anticyclotomic w hw).eq_one_of_mem_inertiaAbove,
      inertiaAbove]

/-- The character χ = ∏_w y_w^{h_w} takes the value y_v at the tame generator γ_v and at
γ_v^{−c}; for v ≠ P₀ it takes the value y_{P₀} at the Frobenius φ_v and at φ_v^{−c}, P₀ the
helper prime. -/
lemma IsPencil.pointChar_idOrConjInv {R} [CommRing R] {y : J → R} hy (v :
  J) b : let χ := pointChar (x ·.val |>.1.h) y hy
  χ (idOrConjInv b (x v).1.γ) = y v ∧ (v ≠ P₀ → χ (idOrConjInv b (x v).1.φ) =
      y ⟨_, hp.helper_mem⟩) := by
  simp_all [(hp.anticyclotomic ..).apply_idOrConjInv, hp.char_tame_gen, hp.char_frob,
      Subtype.coe_eq_iff, hp.helper_mem,
    apply_ite, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod]

attribute [local simp] Finsupp.mapRange_sub' Units.smul_def funext_iff mapRel sub_smul twistRep in
/-- Twist ρ by the point y_P = 1 + t_P(u − 1), y_{P₀} = u, with u^{ℓ^k} = 1, k + 2M ≤ N. Dropping
the ties at I ⊆ J (u = 1 if P₀ ∈ I) raises the Selmer length mod ℓ^M by at most Σ v det(uρ(w) − 1),
over w = w_P, w_P^{−c}, P ∈ I, acting mod ℓ^M like φ_P, φ_P^{−c}. -/
lemma IsPencil.length_le_of_drop_ties i (hu : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g = 1) k
  (hk : k + M + M ≤ N) (hU : ∀ g, V i g → reduceModPow ℓ M ρ g = 1) O' [CommRing O'] [DVR O'] (e :
  O →+* O') {u} (h : u ^ ℓ ^ k = 1) I (w : _ → _) (hI : I ⊆ J) (h₀ : P₀ ∈ I → u = 1)
  (hF : ∀ p : I × _, reduceModPow ℓ M ρ (idOrConjInv p.2 (x p.1).1.φ) =
  reduceModPow ℓ M ρ (w p)) {S L} : let y (j : J) := 1 + ite (j = P₀) 1 (e ((x j).2 i)) * (u - 1)
  let r := twistAtPoint (x ·.val |>.1.h) y e ρ
  let B := QuotSpan (ℓ ^ M : O')
  length O' (selmerModule r S (mapRel e '' L) B) ≤
    length O' (selmerModule r S (mapRel e '' (L ∪ tieRelations I x i)) B) +
    ∑ p, IsDiscreteValuationRing.addVal _ (u • (ρ (w p)).map e - 1).det := by
  intro y r B
  rw [image_union, selmerModule.eq_1 _ _ (_ ∪ _), ← union_assoc, obeying, iInf_union,
    inf_right_comm, add_comm, iInf_image, tieRelations, iInf_range, ← relLength_add_length_inf]
  apply add_le_add_left ((relLength_iInf_le ..).trans _)
  gcongr with ⟨⟨v, o⟩, b⟩
  grw [relLength_ker, ← length_ker_le_addVal_det, length_mono]
  intro d ⟨c, H, l⟩
  have hy {N} a j : (y j : B) ^ ℓ ^ N = 1 :=
    mk_span_eq_iff_dvd_sub.2 (dvd_one_add_mul_pow_sub_one _ h M a).2
  let R := twistRep (quotientMap _ e (by simp)) (pointChar (x ·.val |>.1.h) _ (hy (by lia)))
    (reduceModPow ℓ M ρ)
  lift v to J using hI o
  obtain ⟨⟨_, q, p⟩⟩ := hp.anticyclotomic _ v.property, hp.auxiliary _ v.property,
      @Algebra.smul_def O' B
  have hc g h : c (g * h) =
    c g + R g • c h := by simp +zetaDelta [mem_selmerModule_iff.1 H, twistAtPoint, reduceModPow, *]
  have C {w A} hA hw (l : w ∉ placesDividing E ℓ) := let := (hu · ⟨w, hw, A, hA, ·⟩)
    (tame_affineAction nsmul_quot_eq_zero hA hc (by simp_all [← Finset.prod_pow, smul_pow, map_pow,
      R, pow_right_comm])
      ((J.eventually_all.2 (hp.anticyclotomic · · |>.isLocallyConstant.eventually_eq 1)).mp
      (by simp_all [R])) ⟨·, ·⟩ (by simp [hA.valuation_natCast_eq_one_iff.2 l]) H.2 |>.2
      (q.of_dvd (pow_add ℓ .. ▸ pow_dvd_pow ℓ hk)))
  have C := congr($(show Commute (affineAction hc (idOrConjInv b (x v).1.φ))
    (affineAction hc (idOrConjInv b (x v).1.γ)) by
    cases b <;> simp [idOrConjInv, C p.conjPlace_star, IsFrob.conjPlace_conjGal, C p, *]) 0)
  obtain rfl | hv := eq_or_ne ↑v P₀
  · have fixed : R (idOrConjInv b (x v).1.φ) • d = d := by
      by_cases hx : (x v).2 i = 0
      · simp only [R, y, affineAction, twistRep, SetLike.coe_eq_coe, sub_self, mul_zero,
          add_zero, map_one, RingHom.toMonoidHom_eq_coe, mk'_apply, Equiv.Perm.coe_mul,
          Equiv.coe_addLeft, Function.comp_apply, MulAction.toPerm_apply, smul_zero,
          Units.smul_def, coe_toHomUnits, coe_comp, MonoidHom.prod_apply, pointChar_apply,
          Finset.univ_eq_attach, one_pow, Finset.prod_const_one, MonoidHom.coe_ofClass,
          RingHom.mapMatrix_apply, smulMonoidHom_apply, MulHom.toFun_eq_coe, smulMulHom_apply,
          one_smul, hp.pointChar_idOrConjInv, mem_compl_iff, SetLike.mem_coe, not_false_eq_true,
          and_self, idOrConjInv_mem_inertiaAbove p, funext_iff, Pi.add_apply, Module.smul_apply,
          map_apply, smul_eq_mul, ← l, relEval, mapRel, zero_smul, Finsupp.single_zero,
          sub_zero, Finsupp.mapRange_single, LinearMap.flip_apply,
          Finsupp.bilinearCombination_apply, Finsupp.linearCombination_single, *] at C ⊢
        exact (by linear_combination C ·)
      · simp only [R, y, affineAction, twistRep, SetLike.coe_eq_coe, sub_self, mul_zero,
          add_zero, map_one, RingHom.toMonoidHom_eq_coe, mk'_apply, Equiv.Perm.coe_mul,
          Equiv.coe_addLeft, Function.comp_apply, MulAction.toPerm_apply, smul_zero,
          Units.smul_def, coe_toHomUnits, coe_comp, MonoidHom.prod_apply, pointChar_apply,
          Finset.univ_eq_attach, one_pow, Finset.prod_const_one, MonoidHom.coe_ofClass,
          SetLike.coe_mem, ne_eq, not_false_eq_true, hp.frob_trivial, RingHom.mapMatrix_apply,
          map_zero,
          Matrix.map_one, smulMonoidHom_apply, MulHom.toFun_eq_coe, smulMulHom_apply, one_smul,
          hp.pointChar_idOrConjInv, mem_compl_iff, SetLike.mem_coe, and_self,
          idOrConjInv_mem_inertiaAbove p, funext_iff, Pi.add_apply, ← l, relEval, mapRel,
          Finsupp.mapRange_sub', Finsupp.mapRange_single, map_mul, implies_true, map_smul',
          map_sub, LinearMap.sub_apply, LinearMap.flip_apply, Finsupp.bilinearCombination_apply,
          Finsupp.linearCombination_single, smul_assoc, *] at C ⊢
    simpa [R, y, hp.pointChar_idOrConjInv, hF ⟨⟨v, o⟩, b⟩, *] using! fixed
  · have fixed : R (idOrConjInv b (x v).1.φ) • d = d := by
      by_cases hx : (x v).2 i = 0
      · simp only [R, y, affineAction, twistRep, ite_mul, one_mul, map_add, map_one,
          RingHom.toMonoidHom_eq_coe, mk'_apply, Equiv.Perm.coe_mul, Equiv.coe_addLeft,
          Function.comp_apply, MulAction.toPerm_apply, smul_zero, add_zero, Units.smul_def,
          coe_toHomUnits, coe_comp, MonoidHom.prod_apply, not_false_eq_true,
          hp.pointChar_idOrConjInv, ↓reduceIte, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply,
          smulMonoidHom_apply, MulHom.toFun_eq_coe, smulMulHom_apply, smul_assoc, map_zero,
          zero_mul, mem_compl_iff, SetLike.mem_coe, and_self, idOrConjInv_mem_inertiaAbove p,
          one_smul, funext_iff, Pi.add_apply, Pi.smul_apply, Module.smul_apply, map_apply,
          smul_eq_mul, ← l, relEval, mapRel, zero_smul, Finsupp.single_zero, sub_zero,
          Finsupp.mapRange_single, LinearMap.flip_apply, Finsupp.bilinearCombination_apply,
          Finsupp.linearCombination_single, *] at C ⊢
        exact (by linear_combination C ·)
      · simp only [R, y, affineAction, twistRep, ite_mul, one_mul, map_add, map_one,
          RingHom.toMonoidHom_eq_coe, mk'_apply, Equiv.Perm.coe_mul, Equiv.coe_addLeft,
          Function.comp_apply, MulAction.toPerm_apply, smul_zero, add_zero, Units.smul_def,
          coe_toHomUnits, coe_comp, MonoidHom.prod_apply, ne_eq, not_false_eq_true,
          hp.pointChar_idOrConjInv, ↓reduceIte, map_sub, add_sub_cancel, MonoidHom.coe_ofClass,
          SetLike.coe_mem, hp.frob_trivial, RingHom.mapMatrix_apply, smulMonoidHom_apply,
          MulHom.toFun_eq_coe, smulMulHom_apply, smul_assoc, one_smul, map_mul, mem_compl_iff,
          SetLike.mem_coe, and_self, idOrConjInv_mem_inertiaAbove p, funext_iff, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, ← l, relEval, mapRel, Finsupp.mapRange_sub',
          Finsupp.mapRange_single, implies_true, map_smul', LinearMap.sub_apply,
          LinearMap.flip_apply, Finsupp.bilinearCombination_apply,
          Finsupp.linearCombination_single, Pi.sub_apply, *] at C ⊢
        simp only [Matrix.map_one e (map_zero e) (map_one e), one_smul]
        exact (by linear_combination C ·)
    simpa [R, y, hp.pointChar_idOrConjInv, hF ⟨⟨v, o⟩, b⟩, *] using! fixed

omit hp pencilPrime in
private lemma IsPencil.coboundary_mem_ties
    (pencil : IsPencil ℓ S₀ V W N P₀ J x) {i : ι} {a : O} {S : Finset (FinPlace E)}
    (hS : S ⊆ S₀) (hV : V i = (reduceModPow ℓ M ρ · = 1))
    (unramified : ∀ g ∈ inertiaAbove (S : Set (FinPlace E))ᶜ, ρ g = 1)
    (b : n → QuotSpan a) {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    (base : (ρ · • b - b) ∈ obeying L (QuotSpan a))
    (locallyConstant : IsLocallyConstant (ρ · • b))
    (fixed : ∀ g, reduceModPow ℓ M ρ g = 1 → ρ g • b = b) :
    (ρ · • b - b) ∈ selmerModule ρ S (L ∪ tieRelations J x i) (QuotSpan a) := by
  refine mem_selmerModule_iff.2 ⟨?_, ?_, ?_, locallyConstant.sub (.const b)⟩
  · intro g h
    simp [mul_smul, smul_sub]
  · intro g hg
    simp [unramified g hg]
  · refine (iInf_union.ge : _ ≤ obeying ..) ⟨base, mem_obeying.2 ?_⟩
    rintro _ ⟨⟨⟨w, hw⟩, sign⟩, rfl⟩
    have place := pencil.anticyclotomic w hw
    have aux := pencil.auxiliary w hw
    have outside : w ∈ (S : Set (FinPlace E))ᶜ ∧ star w ∈ (S : Set (FinPlace E))ᶜ :=
      ⟨fun hw ↦ aux.1 (hS hw), fun hw ↦ aux.2.2.2 (hS hw)⟩
    have inert := unramified _ (idOrConjInv_mem_inertiaAbove place.isPlaceOver place.tame_gen.1
        outside sign)
    by_cases slope : (x w).2 i = 0
    · simp [slope, inert]
    · have frob := fixed _ (hV ▸ pencil.frob_trivial w hw i slope sign)
      simp [inert, frob]

omit hp pencilPrime in
private lemma IsPencil.length_localCocycles_le
    (pencil : IsPencil ℓ S₀ V W N P₀ J x) {a : O} {S : Finset (FinPlace E)}
    (ha : a ∣ ℓ ^ M) {i : ι} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    (r₂ : ∀ g ∈ inertiaAbove (S : Set (FinPlace E))ᶜ, ρ g = 1) {v : FinPlace E}
    (hv : v ∈ (S ∪ (J ∪ J.image star)) \ S) :
    (⨅ A : {A // IsPlaceOver A v},
      length O (localCocycles ρ (L ∪ tieRelations J x i) A.val (QuotSpan a))) ≤
      length O (n → QuotSpan a) := by
  obtain ⟨w, hw, e⟩ : ∃ w ∈ J, v = w ∨ v = star w := by clear * - hv; grind
  have place := pencil.anticyclotomic w hw
  choose b A o H using exists_conj_side_detects (nsmul_quot_eq_zero ha) _ place.tame_gen.2.2
    place.notMem (r₂ · ∘ .imp (by clear * - hv; grind)) e
  grw [iInf_le _ ⟨A, o⟩, localCocycles, ← relLength_ker, ← length_top, ← relLength_bot]
  exact relLength_le_of_inj (.proj _) (by simp) fun c d (h : c _ = 0) ↦ funext ((H c d (by
    simpa [h] using mem_obeying.1 d.1 _ (.inr (.inr ⟨(⟨w, hw⟩, b), rfl⟩)))).2 _ place.isFrob h)

/-- Mirrors. Let ρ be balanced up to β, a ∣ ℓ^M, X the Selmer module mod a (relations L, ties at J,
zero at γ), some member having a unit entry. If at each admissible new prime P the values of X at
φ_P, φ_P^{−c} are values at γ_P, γ_P^{−c} of cocycles relaxed at P, PBar, then length X ≤ β.

Tied conditions at new primes shrink Selmer groups. -/
lemma IsPencil.length_le_of_unseen_class [PadicIntegerRing O ℓ] {i S L γ β} (r : IsBalanced ℓ S ρ L
  γ β M) (hV : V i = (reduceModPow ℓ M ρ · = 1)) (hS : S ⊆ S₀) {a : O} [NeZero a] (ha : a ∣ ℓ ^ M) :
  let X T := (selmerModule ρ (unionWithConj S T) (L ∪ tieRelations J x i ∪ {.single γ 1}) (QuotSpan
    a)); (∃ y ∈ X J, ∃ g e, IsUnit (y g e)) → (∀ P ∉ J, ∀ l, (∀ t, IsPencil ℓ S₀ V W N P₀ (insert P
    J) (Function.update x P (l, Pi.single i t))) → X J ≤ ((X (insert P J)).map (evalConjPair
    l.γ)).comap (evalConjPair l.φ)) → length O (X J) ≤ β := fun ⟨y, hy, g, k, hu⟩ Z ↦ by
  obtain ⟨⟨r₁, r₂, r₄, ⟨⟨v, ⟨hv, hw⟩, B, hB, e⟩, s, hs, hs', s₁⟩, _, r₇, _, α, _, hα, h⟩, Y, m, _,
    p₁, p₂, p₃, _, _, p₆⟩ := r, (mem_selmerModule_iff.1 hy).1, (mt <| @hS ·),
    (hV.le _ <| hp.frob_trivial · · i · ·), id hp
  obtain ⟨hm, ⟨⟩, c, _, -, -, p, -, b₀, q, _⟩ := fun b : n → _ ↦ funext (nsmul_quot_eq_zero
    (ha.trans (pow_dvd_pow _ M.le_succ)) <| b ·), PSigma.mk _ (discreteTopology_bot (QuotSpan a)),
    cycChar_eq_one_of_mem_inertiaAbove ⟨v, by tauto⟩, p₁ _ p₂, p₃ _ p₂
  let := IsTorsionBy.module (smul_quot_eq_zero_of_dvd ha)
  have G (b : n → QuotSpan a) : IsLocallyConstant (ρ · • b) := r₁.comp (· • b)
  let X :=
    DiscreteModule.of (actionRep O _ ρ) (continuous_prod_of_discrete_right.2 (G · |>.continuous))
  let U := (reduceModPow ℓ M ρ).ker ⊓ (cycCharMod Ω (ℓ ^ M.succ)).ker
  let H := ⁅normalClosure (range (idOrConjInv · γ)), ⊤⁆ ⊓ U
  have commute b g : Commute (ρ (idOrConjInv b γ)) (ρ g) := by
    cases b <;> simp [Commute, SemiconjBy, idOrConjInv, hs]
  have k b g : ⁅idOrConjInv b γ, g⁆ ∈ H := by
    refine ⟨commutator_mem_commutator (subset_normalClosure ⟨b, rfl⟩) ⟨⟩, ?_, ?_⟩
    · have same := MonoidHom.mem_ker.1 (commutator_mem_ker_of_commute ρ (commute b g))
      apply MonoidHom.mem_ker.2
      simp only [reduceModPow, MonoidHom.comp_apply, same, map_one]
    · exact commutator_mem_ker_of_commute _ (Commute.all _ _)
  have u : (x P₀).1.γ ∈ U ⊓ U.comap conjGal := by simp [U, reduceModPow, cycCharMod_prime_pow_eq,
    cycChar_eq_one_of_mem_inertiaAbove ⟨_, b₀,
    _, p, q⟩, (r₂ _ ⟨_, ·, _, p, q⟩), (r₂ _ ⟨_, ·, _, p.conjPlace_star, q.conjPlace_conjGal⟩), *]
  have v' g (h : reduceModPow ℓ M ρ g = 1) (m : X) : ρ g • m = m := congr($h • m).trans (by simp)
  have D (b : X) : (ρ · • b - b) ∈ selmerModule ρ S (L ∪ tieRelations J x i) _ :=
    hp.coboundary_mem_ties hS hV r₂ b (r₇ a b) (G b) (v' · · b)
  choose A hA using fun v : FinPlace E ↦ @ENat.exists_eq_iInf {A // IsPlaceOver A v} ⟨_,
    v.isPlaceOver_placeOver⟩ (length O <| localCocycles ρ (L ∪ tieRelations J x i) · (QuotSpan a))
  let := ZMod.algebra' X _ (ringChar.dvd ((nsmul_one _).symm.trans (hm 1)))
  have o : U.IsOpen := .inter (r₁ {1}) isOpen_ker_cycCharMod.out
  choose _ _ _ _ _ σ _ π T' _ _ lc h₁ d R using selmerZ1.exists_split_primes_relations (M :=
    X) (S := unionWithConj S J) (fun g h ↦ by ext; simp [X,
    r₂ g (h.imp (by grind))]) (A · |>.property) (fun _ ↦ localCocycles ..) (fun v k _ ⟨b, e⟩ ↦ ⟨_,
    selmerModule_mono (D b) .rfl, e⟩) (·.false_of_isTotallyComplex.elim) QZ (.mk ⟨U,
    o⟩) (v' · ·.1) (fun _ ↦ (·.2)) (·.false_of_isTotallyComplex.elim)
  specialize h₁ (σ.hasFewCocycles_of_central nofun ⟨Pi.finite, hm, (v' · ·.1), fun _ _ ↦
    s₁.smul_left_cancel.1 ∘ by simp [X, *, sub_smul]⟩ c (k true · |>.2) d)
  grw [card_le_torsion_of_isotropic r₄ (.comp (Units.coeHom _) (cycCharIn O Ω ℓ)) conjGal_conjGal
    (H ⊓ H.comap conjGal) U γ (·.val <|
    π ·) (fun w v h ↦ by ext i : 2; simpa [R _ w.property, R _ v.property] using h _ (σ.isFrob
    i).2) (v' · ·.1) (by simp +contextual [H]) (fun g ↦ by simpa [idOrConjInv, mul_assoc,
    commutatorElement_def] using (And.intro (inv_mem (k true g)) (k false (conjGal (γ * g))))) s₁
    hs' (by simpa [*] using mem_obeying.1 hy.1 _ (.inr (.inr rfl))) u Y hu (fun w g ↦ by
    simpa [by simpa using map_cycChar_smul (σ := g) (Ω := Ω) (.id _) _ hm]
      using! (R _ w.property).2.1 g) (fun w h ⟨⟨z, h₂⟩, _, h₃⟩ t ↦ ?_) hα, ← card_fin (_ + _),
    ← card_fun, ← Finset.prod_coe_sort, ← card_pi] at h₁
  · simp only [← Nat.card_prod] at h₁
    have := length_le_of_card_dvd_or_le ℓ (R :=
      O) (.inr ⟨h₁, ((selmerZ1.finite_unramified_cocycles X).sep _).instProd⟩)
    grw [length_prod, ← relLength_add_length_inf _ (LinearMap.proj γ).ker, relLength_ker,
      (Submodule.map ..).eq_top_iff'.2 (s₁.smul_bijective.2.forall.2 fun c ↦
      ⟨_, mem_selmerZ1_of_mem_selmerModule (D c) .rfl, by simp
      [hs, sub_smul]⟩), length_top, add_right_comm, ← length_prod] at this
    refine ((ENat.add_le_add_iff_left length_ne_top).1 (this.trans ?_)).trans'
      (length_mono fun x h ↦ ⟨?_, ?_⟩)
    case refine_2 =>
      exact mem_selmerZ1_of_mem_selmerModule h le_sup_left Set.subset_union_left
    case refine_3 =>
      have vanish := mem_obeying.1 h.1 (.single γ 1) (.inr (.inr rfl))
      change x γ = 0
      exact (relEval_single_one (R := O) x γ).symm.trans vanish
    simp_rw [length_prod, length_pi_of_fintype, Fin.sum_const, add_assoc]
    grw [length_mono inf_le_left, (Finset.sum_coe_sort ..).trans (congrArg _ (funext hA)),
      unionWithConj, ← S.card_sdiff_add_card_eq_card S.subset_union_left, add_rotate',
      (length_ker_le_addVal_det _ a).trans'
        (length_mono (smul_one_smul (Matrix n n O) _ · |>.trans)),
      ← S.sum_sdiff S.subset_union_left, Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ ?_, add_assoc,
      add_assoc, add_nsmul, add_assoc, ← h a ha]
    · gcongr; exacts [length_mono (Submodule.map_mono fun _ ↦
        (selmerModule_mono · le_sup_left)), by simp]
    · exact hp.length_localCocycles_le ha r₂ hv
  · have D := lc.comp₂ hy.2 (w.val · <| t • ·)
    obtain ⟨P, hP, n, c, ⟨f, h₁, hj⟩, _, hl⟩ :=
      exists_isAnticyclotomicAt N (J.erase P₀) (J ∪ (S₀ ∪
      (T' ∪ S₀.image star))).finite_toSet (mul_mem (subset_normalClosure ⟨_, by simp [*], _, p, q⟩)
      (normalClosure_mono (forall_mem_range.2
        (idOrConjInv_mem_inertiaAbove hB e (by simp [hS hv, hw, (p₁ _).mt])))
        (commutator_le_left _ _ z))) (((D.comp₂ (D.comp_continuous continuous_conjGal)
      Eq).eventually_eq _).and (.and ((o.inter o.preimage_of_continuous).eventually_mem
      (mul_mem u ⟨h₂, h₃⟩)) (J.eventually_all.2 (p₃ · · |>.isLocallyConstant.eventually_eq _))))
    simp only [Finset.coe_union, Finset.coe_image, image_star, mem_union, SetLike.mem_coe, mem_star,
      preimage_union, star_preimage, star_star, not_or, map_mul,
      (x · |>.1.h.mem_ker.1
        (Group.Abelianization.commutator_le_ker _ (commutator_mono le_top le_rfl z))), mul_one,
      coe_inf, preimage_inter, mem_inter_iff, mem_ker, one_classical, mem_preimage,
      ne_eq, idOrConjInv, cond_eq_ite, Bool.forall_bool, Bool.false_eq_true,
      ↓reduceIte, U] at hP hj h₁ p₆
    obtain ⟨⟨⟨n₂, _⟩, _⟩, I, _, _, a, F, m, j, _⟩ := hP, mem_ker.1 (U.inv_mem h₁.2).1, hl _ .rfl
    choose δ l using exists_isTameGeneratorFor Gal(Ω/E) (ℓ ^ M.succ) a
    refine (Z P n₂ c (fun t ↦ by
      constructor <;> simp +contextual [*, IsAuxiliary, p₁ _, idOrConjInv,
      @eq_comm _ P, (ne_of_mem_of_not_mem · n₂), isSplit_of_q_prime, hp.char_tame_gen,
      star_eq_iff_star_eq, fun v h ↦ ((hl _ le_sup_left).eq_one_of_mem_decompGroup ·
          (p₃ v h).isPlaceOver
      (p₃ v h).isFrob.1)]) hy).elim fun x' ⟨hx, e'⟩ ↦ f.mp ?_
    choose k e using l.exists_apply_eq_nsmul a (by simpa [P.isPrime.pow_mem_iff_mem] using!
      m ∘ .inr) j (fun g ↦ (x' (conjGal g)⁻¹, _)) ((hx.2.comp_continuous (by fun_prop)).prodMk hx.2)
      (by simp +contextual [mem_selmerModule_iff.1 hx, add_comm, by simpa [idOrConjInv] using
      (r₂ _ <| idOrConjInv_mem_inertiaAbove (τ := ·) a · (by simp [*]) ·)])
    have conj_tame := tame_generator_conj_inv a l
    simp only [Prod.smul_mk, nsmul_eq_mul, Prod.mk.injEq, evalConjPair, idOrConjInv, cond_eq_ite,
      LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
          EmbeddingLike.apply_eq_iff_eq,
      @funext_iff Bool, LinearMap.funLeft_apply, Bool.forall_bool, Bool.false_eq_true,
      ↓reduceIte, cocycle_apply_inv Y, one_classical, I, v'] at e e'
    simpa [← e, e', add_neg_eq_zero] using (R _ w.property).2.2 ![P, star P] ![c.place,
      conjPlace c.place] ![c.φ, _] ![δ, (conjGal δ)⁻¹] (by simp [(isSplit_of_q_prime n).symm])
      (by simpa [*, -h₁, a.conjPlace_star, F.conjPlace_conjGal]) _
      (mem_selmerZ1_of_mem_selmerModule (Submodule.smul_mem _ t (nsmul_mem hx k)) le_sup_left)

end

open Module Fintype IsLocalRing Polynomial LinearMap Submodule

/-- Tilting. Let O/I be Artinian, Φ₀, Φ₁: B → (O/I)^m linear, Y ⊆ B a submodule. For all s off
at most |m| residues, length(Y ∩ ker(sΦ₀ − Φ₁)) ≤ length(Y ∩ ker Φ₀ ∩ Φ₁⁻¹(Φ₀Y)). -/
lemma tilting {O m B} [CommRing O] [DVR O] [Fintype m] [AddCommGroup B] [Module O B]
    {I : Ideal O} [IsArtinian O (O ⧸ I)] (Φ₀ Φ₁ : B →ₗ[O] m → O ⧸ I) Y : ∃ T, List.length T ≤ card m
    ∧ ∀ s, residue O s ∉ T → length O ↥(Y ⊓ (s • Φ₀ - Φ₁).ker) ≤ length O ↥(Y ⊓ Φ₀.ker ⊓
    (Y.map Φ₀).comap Φ₁) := let Z := ⨆ s : O, Y ⊓ (s • Φ₀ - Φ₁).ker
  have z : Z ≤ (Z.map Φ₀).comap Φ₁ := iSup_le fun s y h ↦
    ⟨_, Z.smul_mem s (mem_iSup_of_mem s h), by aesop⟩
  have ⟨σ, e⟩ := projective_lifting_property _ ((I.mkQ.compLeft m).submoduleComap _)
    (Φ₀.submoduleMap_surjective Z)
  have q := e ▸ submoduleComap_surjective_of_surjective _ _ I.mkQ_surjective.comp_left
  (projective_lifting_property _ (Φ₁.restrict z ∘ₗ σ) q).elim fun ψ e ↦ ⟨(ψ.charpoly.aroots
    _).toList, by simp [(card_roots_map_le_natDegree _).trans, (finrank_le _).trans,
    charpoly_natDegree], fun s hs ↦ by
  simp only [Multiset.mem_toList, mem_roots', ResidueField.algebraMap_eq, ne_eq,
    charpoly_monic, map_monic_ne_zero, not_false_eq_true, IsRoot.def, eval_map_apply,
    eval_charpoly, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    ← isUnit_iff_isUnit_det, End.isUnit_iff, true_and, Decidable.not_not] at hs
  grw [length_mono (le_inf (le_iSup _ s : _ ≤ Z) inf_le_right), ← ENat.add_le_add_iff_left,
    relLength_add_length_inf, ← relLength_add_length_inf _ Φ₀.ker]
  · simp only [relLength_ker]
    exact add_le_add (length_mono (Subtype.forall'.2 ((q.comp hs.2).forall.2 (⟨σ ·, by simp_all [
      DFunLike.ext_iff, -Subtype.forall]⟩))))
      (length_mono (by grw [← (by simp [Z] : Z ≤ Y)]; order))
  · simp only [relLength_ker, ne_eq, length_ne_top, not_false_eq_true]⟩

end GRH
