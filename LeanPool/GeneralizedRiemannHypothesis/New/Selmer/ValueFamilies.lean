/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.Corepresentable
public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.Carrier
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.AptTuples

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: general results applied to the objects of this proof.

Also holds known results stated on this proof's data: Integral group-ring elements interpolating
twisted Hecke L-values, with norm relations. Source: N. Katz, p-adic L-functions for CM fields,
Invent. Math. 49 (1978); construction as theta elements: Bertolini, Darmon, Invent. Math. 126
(1996), adelic form Chida, Hsieh, J. reine angew. Math. 741 (2018); Euler factor: Tamagawa, Ann. of
Math. 77 (1963). Form here: Tame anticyclotomic twists of a fixed modulus, integral at all primes
away from it at once. At integers from 2 on the element is the squared norm of a theta lift from
U(1); at 1 it is a theta period on U(2) times its conjugate and gives the squared value. Adding a
place multiplies by Euler factors.

This file: Group-ring interpolation of twisted Hecke values, carried to the Galois side as
families. -/

@[expose] public section

namespace GRH

open AutChar AlgHeckeChar Complex Data Finset HeckeChar Matrix

variable {P} {D : Data P} {ℓ} [ThePrime ℓ]

namespace Data.Pair

private abbrev HasIntegralMeasureFamily (p : D.Pair) : Prop := ∃ F K m, F .one ≠ 0 ∧
    (∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure F) ∧ (∀ ϑ ϑ', ∀ v ∉ ϑ.Q, ϑ'.Q = insert v ϑ.Q →
  ϑ'.toAutChar = ϑ.toAutChar → ϑ'.ψ = ϑ.ψ → F ϑ' = F ϑ * ∏ k ∈ K, ∏ ε : ℤˣ,
  (1 - (p.ν * ϑ.toAutChar).baseChange.atUnif v ^ ε.val / v.q ^ (p.z - @Fin.val 2 k))) ∧
  ∀ ϑ : D.Twist, F ϑ = F .one * (ϑ.levelNorm ^ m * p.ratio ϑ ^ (m + 1))

private lemma integralMeasureFamily_above_one (p : D.Pair) (hz : 1 < p.z) :
    HasIntegralMeasureFamily p := by
  have s ϑ : ∀ w ∉ (D.𝔪 ϑ 2).places, (p.ψ * ϑ.ψ) w = 1 :=
    by simp_all [places_modulus_eq_union, p.ψ_eq_one, ϑ.ψ_eq_one]
  use p.intAlgPart ⟨card_fin _, hz⟩, {0}, 0, by simp,
    isIntegralMeasure_intAlgPart _, ?_, by grind [ratio_eq_intAlgPart_div, intAlgPart_ne_zero]
  introv _ _ _ _
  obtain ⟨⟨_, ⟨⟩⟩⟩ := p.intAlgPart_eq_mul_L ⟨card_fin _, hz⟩, ϑ'.star_notMem v,
    @levelNorm_mem_and_notMem_of_mem_Q _ D ϑ' v, @levelNorm_mem_and_notMem_of_mem_Q _ D ϑ'
    (star v), (p.hasWeight.mul ϑ.hasWeight).atUnif_star (w := v)
  simp only [L, _root_.mul_inv_rev, map_mul, map_inv, coe_insert, Set.union_insert, Fin.isValue,
    UnitsInt.univ, mem_singleton, units_ne_neg_self, not_false_eq_true, prod_insert, Units.val_one,
    zpow_ofNat, pow_one, prod_singleton, Units.val_neg, Int.reduceNeg, _root_.zpow_neg,
    prod_mul_distrib, Fin.coe_ofNat_eq_mod, Nat.zero_mod, tsub_zero, mul_assoc, mul_eq_mul_left_iff,
    or_false, *]
  convert (eulerProd_erase (p.hasWeight.mul ϑ.hasWeight).inv.isHeckeOfType.norm_heckeCoeff_le {v,
    star v}).2.2 p.z (mod_cast hz)
  · simp [funext_iff, heckeCoeff, Set.indicator]; grind [star_star]
  repeat simp_all [atUnif, heckeCoeff, cpow_neg, Ne.symm, places_modulus_eq_union, IsChosen]
  grind

private lemma integralMeasureFamily_at_one (p : D.Pair) (r : p.IsRamified) (hz : p.z = 1) :
    HasIntegralMeasureFamily p := by
  have s ϑ : ∀ w ∉ (D.𝔪 ϑ 2).places,
    (p.ψ * ϑ.ψ) w = 1 := by simp_all [places_modulus_eq_union, p.ψ_eq_one, ϑ.ψ_eq_one]
  let c := (p.c · - 1)
  have h ϑ := ((p.hasWeight.mul (TameChar.hasWeight ϑ)).mul_upsilonU1_pow 1).of_weight_eq (e' :=
    (-c ·)) (by grind [le_c, add_zero])
  obtain ⟨⟨N, _, J⟩, C, K⟩ := exists_modKernel_integral_bound (Fin 2) (Fin 2) D (univ.sum c * 2),
    stdClassSum_det_modKernel_eq _ even_two c
  let Λ ϑ := detPeriod (Fin 2) (p.ν * ϑ.toAutChar * WeilData.upsilonU1 ^ 1) c (D.𝔪 ϑ 2) (p.ψ * ϑ.ψ)
  choose γ b e using (K <| isTameFor_of_hasWeight (c := 2) · (h _) r)
  have a ϑ : ‖_ * Λ _‖ = _ := congr(‖$(e ϑ 1)‖)
  simp only [Complex.norm_mul, pow_one, norm_one, places_modulus_eq_union, _root_.mul_inv_rev,
    Order.lt_two_iff, zero_le, Nat.div_self, inv_mul_cancel_comm] at a b
  refine ⟨(‖D.chosenGroupOrder * N * Λ ·‖ ^ 2), univ, 1, by simp [NeZero.ne]; grind [norm_zero],
    fun ϑ ↦ let g (x : StdClasses (Kf ..) × GL _ (D.𝔪 ϑ 2).ResRing) := x.1.out * (liftMod x.2).val
    .norm_sq _ ⟨_, inferInstance, (detFin 1 <| g ·), _, fun x ↦ mul_mem (div_mem_integralAway
    ((D.card_classAut_dvd_chosenGroupOrder (by simpa using
      D.nat_le_of_hasLogBound) le_rfl x.1.out).mul_right (_ ^ 0))) fun l _ k j ↦
    congr(‖j (N * $(detKernel_embFin_mul (Pi.single 1 1) ..))‖).ge.trans
      (@(J _ _ _ (h .one) (h _) D.norm_mul_gProd_pow_mem_modulus (by simp [ite_mem]) _ _ _
      (by simp [letterMinor, det_apply', prod_pow_eq_pow_sum, prod_smul, ← smul_sum,
      smul_pow, pow_mul, sq, mul_smul])).1 l _ ⟨j⟩ k (by simp) (exists_mul_mem_integralAbove l (g x)
    1).choose_spec.1 ⟨∏ τ, det (of (.X ⟨τ, ·, ·⟩)) ^ c τ, by simp [letterMinor, det_apply]⟩), by
    rintro ⟨⟩ rfl
    simp [Λ, ↓detPeriod_eq_stdClassSum_sum (s _), classSum, detKernel, mul_sum, modKernel_twist,
      Fintype.sum_prod_type, Rat.smul_def, division_def]
    ac_rfl⟩, ?_, fun ϑ ↦ ?_⟩
  · introv _ _ _ c
    conv =>
      congr <;> simp [Λ, ↓← mul_conj', ↓detPeriod_insert (c ▸ s ϑ) v, AutChar.frobValue,
        AutChar.spaceChar, IsChosen, *, ← ofReal_pow, prod_range, inv_eq_conj,
        places_modulus_eq_union, D.levelNorm_mem_and_notMem_of_mem_Q ϑ']
    have qNe : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v.one_lt_q.pos.ne'
    have cancel (x : ℂ) : (v.q : ℂ) * ((v.q : ℂ)⁻¹ * x) = x := by
      rw [← mul_assoc, mul_inv_cancel₀ qNe, one_mul]
    simp only [cancel, div_eq_mul_inv]
    ring
  have := And.intro (p.lValueProd_eq 1 ϑ) (b 1)
  simp [ratio, lowerPoint, hz, twist_one_spec] at this ⊢
  norm_cast at *; grind

/-- For a ramified pair (ν, z) there are F on tame characters, K ⊆ {0, 1} and m with: F(1) ≠ 0;
F is an integral measure at each modulus; adding v to the modulus of ϑ multiplies F by
∏_{k∈K} ∏_± (1 − y^{±1}q_v^{k−z}), y the base change of νϑ at v; on twists F(ϑ) =
F(1)·N(Q)^m·ρ(ϑ)^{m+1}, ρ = `Data.Pair.ratio`.

Known result: Integral group-ring elements interpolating twisted Hecke L-values, with norm
relations. -/
lemma exists_isIntegralMeasure (p : D.Pair) (r : p.IsRamified) : ∃ F K m, F .one ≠ 0 ∧
    (∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure F) ∧ (∀ ϑ ϑ', ∀ v ∉ ϑ.Q, ϑ'.Q = insert v ϑ.Q →
  ϑ'.toAutChar = ϑ.toAutChar → ϑ'.ψ = ϑ.ψ → F ϑ' = F ϑ * ∏ k ∈ K, ∏ ε : ℤˣ,
  (1 - (p.ν * ϑ.toAutChar).baseChange.atUnif v ^ ε.val / v.q ^ (p.z - @Fin.val 2 k))) ∧
  ∀ ϑ : D.Twist, F ϑ = F .one * (ϑ.levelNorm ^ m * p.ratio ϑ ^ (m + 1)) :=
  p.z_mem.1.lt_or_eq'.elim (integralMeasureFamily_above_one p)
    (integralMeasureFamily_at_one p r)

end Data.Pair

lemma coprime_q_of_isAuxiliary {I} (c : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.gProd * D.N).Coprime (∏ w ∈ I, w.q) := Nat.coprime_mul_iff_left.1
    (.symm (.prod_left fun w h ↦ (c w h).2.1.coprime_iff_not_dvd.2 ((c w h).1 <| by
    simpa [badPlaces] using w.asIdeal.mem_of_dvd ·.natCast w.asIdeal.absNorm_mem)))

/-- A weight-zero character χ whose tame part is trivial off an auxiliary set I, regarded as a
tame character (`Data.TameChar`) for D with set of places Q = I. -/
@[simp] noncomputable def tameCharOfAuxiliary I (c : IsAuxiliary (badPlaces D ℓ) I) (χ :
  tameChars I) : D.TameChar := ⟨_, I, _, χ.property.1, χ.property.2, by
  grind, (coprime_q_of_isAuxiliary c).2⟩

lemma invAvatar_eq_of_artinMap_eq [PadicIso ℓ] {τ : D.TameChar} {x} {g : AbsGal D} (H :
  artinMap (AbsGal D) x = g) : τ.invAvatar g = ιℓ
  (τ.toAutChar.baseChange.finPart x)⁻¹ := ((exists_avatar.choose_spec _).2 x g H).trans
  (by simp [HasWeight.toAlgebraic, IsHeckeOfType.toAlgebraic])

lemma exists_tameChar_invAvatar_eq [PadicIso ℓ] {I} (hI : IsAuxiliary (badPlaces D ℓ) I) {ψ} (h :
  IsFromU1 (placesDividing _ ℓ) I ψ) : ∃ τ :
  D.TameChar, τ.Q = I ∧ ψ = τ.invAvatar := have ⟨_, φ, a, b, c⟩ := h
  (AutChar.exists_mem_tameChars (.comp ιℓ.symm (QuotientGroup.lift _ (φ.comp (.comp (Units.map
    (.snd ..)) Unitary.toUnits)) (sup_le (fun u h ↦ (exists_unitary_of_mem_rationalU1 h).elim fun y
    h ↦ congr(φ $(Units.ext (by simp [← h]))).trans (a (Unitary.toUnits y))) fun u ⟨h, k⟩ ↦
    b _ (idelesUnitOff_mono bot_le (coe_idelesUnitOff_empty.ge ⟨h, star_mem_Ô h⟩))
    (residue_eq_iff_valuation_sub_lt_one.1 <| k · ·.1))))).elim fun μ e ↦ ⟨tameCharOfAuxiliary _ hI
    μ⁻¹, rfl, MonoidHom.ext ((artinMap_surjective ..).elim fun x k ↦ invAvatar_eq_of_artinMap_eq k ▸
    c x · k ▸ congr(φ $(by bound)).trans (ιℓ.symm_apply_eq.1 ((inv_inv _).trans (e _)).symm))⟩

/-- For chosen w ∤ ℓ with tame generator σ, ramified p and a sign s, some family (ν, L)
(`IsFamily`) has all v(ν_i(σ) − 1) ≤ v(Nw − 1), and vL(Q, avatar of τ⁻¹) ≤ c + vL(∅,1)
implies v(ιρ) ≤ c, for c ≥ 0, twists τ with Q auxiliary, ρ = `Data.Pair.ratio` p τ s. -/
lemma exists_isFamily [PadicIso ℓ] {w} (hw : D.IsChosen w) (hℓ : w ∉ placesDividing _ ℓ) (p :
  D.Pair) s (hp : p.IsRamified) : ∃ ν val, IsFamily (T := Fin 2 × ℤˣ) (badPlaces D ℓ) ν val ∧
  (∀ i, ellVal ((ν i w.isPlaceOver_placeOver.tameGenerator).val - 1) ≤ @ellVal ℓ _ (w.q - 1)) ∧
      ∀ τ :
  D.Twist, IsAuxiliary (badPlaces D ℓ) τ.Q → ∀ c : NNReal, ellVal (val τ.Q τ.invAvatar) ≤
  c + ellVal (val ∅ 1) → ellVal (ιℓ (p.ratio τ s)) ≤ c := by
  obtain ⟨⟨_, U, h₀, o, hu⟩, F, K, m, n, H, law, hF⟩ :=
    w.isPlaceOver_placeOver.exists_localArtin_eq_tameGenerator, p.exists_isIntegralMeasure hp
  set γ : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits _
  choose α _ u c hc b using (H <| tameCharOfAuxiliary · · 1⁻¹)
  choose y k using fun u ↦ (exists_divStar u).imp fun y k (τ : D.TameChar) ↦
      show τ.toAutChar.val u =
    (τ.toAutChar.baseChange.finPart
    y).val by
      simpa [field] using! eq_of_mem_integralU1 τ.ψ_eq_one τ.hasWeight.apply_eq _
        (mem_integralU1_of_snd_eq_one _ k)
  let val I (χ : AbsGal D →* _) := ∑ᶠ h, ∑ a,
    ιℓ (c I h a) * χ ((artinMap _ (y (u I h a))).out ^ (-s.val))
  have key {I} h {τ} e : val I (TameChar.invAvatar τ) =
    ιℓ (F (tameCharOfAuxiliary I h (⟨(_, _), τ.hasWeight, e⟩ ^
    s.val))) := by simp [val, h, b I, ↓k, invAvatar_eq_of_artinMap_eq (Quotient.out_eq _).symm]
  have k : val ∅ 1 = ιℓ (F .one) := by simp [val, IsAuxiliary, b ∅ nofun, twist_one_spec]
  refine ⟨fun i ↦ ((p.hasWeight.zpow i.2).toAlgebraic 0 (-↑(p.z - i.1))).avatar, val, ⟨by fun_prop,
    fun I h ↦ ⟨_, _, _, _, by simpa using (hc I h · ℓ (coprime_q_of_isAuxiliary h).1 (complexToCp
    ιℓ)), fun _ ↦ finsum_eq_single _ h nofun⟩, ?_, by simpa [k]⟩, fun (i, e) ↦ ?_, fun τ c _ ↦ ?_⟩
  · introv _ hI hχ hA _ hc
    obtain ⟨J, _⟩ : IsAuxiliary (badPlaces D ℓ) I ∧ ↑ℓ ∉ P.asIdeal ∧ ¬D.IsChosen P ∧ ¬D.IsChosen
      (star P) ∧ star P ∉ I := by clear * - hI; grind [isChosen_iff, placesAboveG, placesDividing]
    obtain ⟨⟨τ, rfl, rfl⟩, φ, rfl⟩ := exists_tameChar_invAvatar_eq J hχ, inv_surjective φ
    grw [key hI, law (tameCharOfAuxiliary _ J (⟨(_, _), τ.hasWeight, τ.ψ_eq_one⟩ ^ s.val)),
        ← prod_product', map_mul,
      map_prod, ellVal_mul_le, apply_prod_le_sum_apply _ _ (by simp [ellVal]) (@ellVal_mul_le _ _),
      sum_le_card_nsmul _ _ _ fun (k, ε) _ ↦ (hc (k, -ε) (s * ε)).trans_eq' (by
     simp (maxDischargeDepth := 5) [TameChar.invAvatar, avatar_frob _ hA,
       HasWeight.charUnramifiedAt_toAlgebraic, τ.ψ_eq_one, p.ψ_eq_one, *]
     simp [atUnif, heckeCoeff, HasWeight.toAlgebraic, mul_zpow, _root_.zpow_mul, ↓← ofReal_zpow]
     ring_nf), card_le_univ] <;> norm_num +contextual [τ.ψ_eq_one, add_le_add, mul_le_mul', *]
  · apply ellVal_le_ellVal
    conv =>
      congr <;> simp [hu, HasWeight.toAlgebraic,
        avatar_localArtin _ w.isPlaceOver_placeOver (.inl hℓ) h₀, p.ψ_eq_one, hw.not_star,
        p.hasWeight.baseChange_finPart_locIdele (hw.not_star <| ·.substr hw)]
    refine .trans (by simp [card_ResField, Nat.card_units, Nat.cast_sub w.one_lt_q.le])
      (norm_natCast_le_norm_sub_of_pow_eq_one (x := ιℓ (p.ψ w γ) ^ _) ?_
      (one_pow (.card (ResField w)ˣ)) ?_) <;> fin_cases e <;> simp [← map_pow,
      ← γ.val_pow_eq_pow_val, ιℓ.map_eq_one_iff, by simpa [MulChar.eq_iff o] using (hp w).2 hw]
  rw [ellVal_le_add_iff (k ▸ (H _).norm_apply_one_le _), key c τ.toTameChar.ψ_eq_one,
    hF ⟨_, by fin_cases s <;> simpa using τ.psi_ne_one⟩]
  simp [k, (coprime_q_of_isAuxiliary c).1.norm_natCast_eq_one, -Nat.cast_prod]; field_simp [n]
  simpa [← norm_pow, ← ellVal_le_iff, add_mul, Pair.ratio, -map_div₀] using le_of_add_le_right

end GRH
