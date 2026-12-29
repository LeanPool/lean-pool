/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.GlobalToLocal

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: A group Z between K(g) and K for which `Level.floorZeroForm` Z, divided by the measure of
Z, is smaller than for K by b^(6|κ|) for each given place above q₀ where a frame vector is fixed. -/

@[expose] public section

namespace GRH

open Pi Subgroup  ENNReal Finset Fintype Matrix MeasureTheory IntegralPlace

namespace Filling

variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} [S.IsAdmissible] {T T₀ :
  Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)] {F} [h :
  S.IsFillingLevel T F] (Sg : Finset (S.chosenPlaces 0))

omit [S.IsAdmissible] in
/-- If every place of T is a chosen place above g or the conjugate of one, then b⁹ ≥ 2 and the
non-units of the integers R at T have volume at most b⁻⁹. -/
lemma volume_nonunits_le (k : T ⊆ univ.biUnion fun p : Σ i, S.chosenPlaces i ↦
  {p.2.val, star p.2.val}) : 2 ≤ ENNReal.ofReal (S.b ^ 9) ∧
  volume (P.R \ P.intUnits) ≤ (.ofReal (S.b ^ 9))⁻¹ := by
  have b := S.thousand_le_b
  refine ⟨by grw [← b]; bound, .trans' ?_ (measure_mono_ae (t := ⋃ w, {x | (MulEquiv.piUnits.symm
    (mulSingle w (uniformizer _)) : (LocProd T)ˣ)⁻¹.val * x ∈ R}) (P.ae_isUnit.mono fun x ⟨y, u⟩ ⟨a,
    n⟩ ↦ by_contra (n ⟨a, y, mem_O_locProd.2 fun j ↦ by_contra fun _ ↦ · ⟨_, ⟨j, rfl⟩,
    mem_O_locProd.2 fun i ↦ by obtain rfl | _ := (eq_or_ne i j) <;> simp_all [mem_O_locProd,
    v_uniformizer_inv_mul_le_one_iff, -map_mul, one_lt_inv_iff₀]⟩, u⟩)))⟩
  grw [measure_iUnion_fintype_le, sum_le_card_nsmul _ _ (.ofReal (S.b ^ 10)⁻¹) fun w _ ↦ ?_,
    card_univ, card_coe, k, card_biUnion_le_card_mul _ _ 2 (by grind),
    ← ofReal_nsmul, ← ofReal_inv_of_pos (by bound)]
  · gcongr
    simp only [card_univ, Fintype.card_sigma, Fin.sum_univ_two,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, S.card_chosenPlaces, fieldLe]
    bound [S.f_le_b]
  · rw [volume_setOf_mul_mem, md_eq_inv_genIndex, genIndex_eq_inv_prod_norm,
      Fintype.prod_eq_single w]
    · simp +contextual only [MulEquiv.val_inv_piUnits_symm_apply, mulSingle_eq_same,
        Units.inv_eq_val_inv, Units.val_inv_eq_inv_val, norm_inv, ne_eq, Units.ne_zero,
        not_false_eq_true, norm_locField_eq_q_zpow, v_uniformizer, Int.reduceNeg, WithZero.log_exp,
        _root_.zpow_neg, zpow_ofNat, pow_one, inv_inv]
      obtain ⟨p, _⟩ := mem_biUnion.1 (k w.property)
      grw [S.le_levelPrime p.1]
      grind [chosenPlaces_q, q_star]
    · intro x hx
      rw [MulEquiv.val_inv_piUnits_symm_apply, mulSingle_eq_of_ne hx]
      simp

private lemma six_mul_le_reduced_rank {rank reduction middle cap : ℕ} (hr : reduction ≤ middle)
    (hm : 3 * middle + 12 ≤ cap) (hk : cap ≤ rank) :
    6 * rank ≤ 9 * (rank - reduction) := by omega

private lemma reduced_rank_power_le {base small large : ℕ} (hb : 1 < base) (h : small < large) :
    ENNReal.ofReal (base : ℝ) ^ small ≤ (↑(base ^ large - 1) : ℝ≥0∞) := by
  have hn : base ^ small ≤ base ^ large - 1 :=
    Nat.le_pred_of_lt (pow_lt_pow_right₀ hb h)
  rw [ENNReal.ofReal_natCast, ← Nat.cast_pow]
  exact_mod_cast hn

/-- Let 1/g be integral off T₀, and T = T₀ ∩ {w, wBar} if o is a place w ∈ Sg. Some K(g) ≤ Z ≤ K
over T contains k_T for all k reducing into `Filling.fixingSet` Sg d, and kk(Z)·M(K)·c ≤
kk(K)·M(Z), where c = b^(6|κ|), or 1 if o is empty; kk = `Level.floorZeroForm`,
M = `Level.groupMeasure`. -/
lemma IsFillingLevel.exists_intermediateGroup_one_prime (o : Option Sg) d (hT :
  ↑S.gIdele⁻¹ ∈ integralOff T₀) (f : ∀ w ∈ o, ∀ j, j ∈ T ↔ j ∈ T₀ ∧ (j = w
  ∨ star j = w)) : ∃ Z : F.IntermediateGroup,
  (∀ k, S.reduction k ∈ S.fixingSet Sg d → S.toPlaces T k ∈ Z.val) ∧ let K := unitaryLevel R 1 _
  F.floorZeroForm Z * F.groupMeasure K * o.elim 1 (fun _ ↦ .ofReal (S.b ^ (6 * 𝔰.k))) ≤
    F.floorZeroForm K * F.groupMeasure Z := by
  let p := (S.toPlaces T).comp S.latStabilizer.subtype
  have r : p.range = unitaryLevel R 1 _ :=
    ext (exists_toPlaces_eq · |>.elim (by simp [p, mem_latStabilizer_iff (T := T)]; aesop))
  obtain _ | ⟨w, m⟩ := o
  · use ⟨_, unitaryLevel_le_unitaryLevel_one, le_rfl⟩
    simp [← r, p]
  obtain ⟨c, o, B⟩ := S.pow_chain, S.one_le_b, S.volume_nonunits_le (by aesop_cat : T ⊆ _)
  let H := (vectorFixer w (d w)).comap S.reduction
  have z r := by simpa [-reduceAt_eq_zero, ← mul_smul_comm, idem_mul_mem_Ô, reduceAboveG] using
    ((S.inv_gIdele_smul_mem_iff (⟨_, idem_mem_Ô {w.val}⟩ * r)).1 · (⟨0, w⟩, false))
  have q : F.congGroup.comap p ≤ H :=
    fun k e ↦ by simp [H, vectorFixer, show S.reduction k .. = 1 from intGL.map_eq_one.2 fun i j ↦
    z _ (by simpa [h.g_eq, apply_ite, ite_apply] using! e.2 i j ⟨w, by_contra
    fun _ ↦ by simpa [Units.smul_def, (mem_integralOff _).1 hT w (by aesop)] using z 1⟩ ⟨⟩)]
  let Z : F.IntermediateGroup := ⟨H.map p, by grw [← q,
    map_comap_eq_self (r ▸ unitaryLevel_le_unitaryLevel_one)], r ▸ H.map_le_range _⟩
  use Z, (⟨·, ·.1 w m, rfl⟩)
  intro K
  -- Z and the non-units are rare, so the form is small against that of K
  nth_grw 1 [Option.elim, pow_le_pow_right₀ o (six_mul_le_reduced_rank c.1 c.2.1 c.2.2),
    pow_mul, ofReal_pow (by bound),
  h.floorZeroForm_le_main_term Z (𝔰.k - 10 ^ 10 * 𝔰.n ^ 4) (by omega), B.2,
    h.inv_two_pow_le_groupMeasure B, mul_right_comm, mul_assoc _ (_ + _),
    (?_ : (_ + _) * _ ≤ F.groupMeasure K), Level.floorZeroForm, ← setLIntegral_le_lintegral,
    h.floorZeroForm_on_congGroup ⟨K, unitaryLevel_le_unitaryLevel_one, le_rfl⟩]
  · ring_nf
    rfl
  grw [← ENNReal.mul_le_mul_iff_left two_ne_zero (by simp), mul_two (F.groupMeasure K), B.1,
    mul_assoc, ← pow_succ, add_mul, mul_comm, (?_ : _ * _ ≤ F.groupMeasure K), mul_right_comm,
    ← mul_pow, ENNReal.inv_mul_le_one, one_pow, one_mul]
  grw [← relIndex_mul_measure_inf unitaryLevel_open_compact.2 Z.isOpen, inf_of_le_left Z.property.2,
      ← (r ▸
    index_comap _ p :), comap_map_eq_self (q.trans' (p.ker_le_comap _)), index_comap_of_surjective _
    IsAdmissible.reduction_surjective, vectorFixer, index_comap_of_surjective _ fun g ↦ ⟨mulSingle 0
    (mulSingle w ((S.idOrInvAdjoint (d w).1).symm g)), by simp⟩, index_stabilizer_GL_vector
    (by
      simpa using (inclMatrix_mulVecLin_injective ⟨_, besselFrame_injective⟩ _).ne
        (d w).2.property),
    card_resField_eq_levelPrime, Nat.le_succ 9, S.le_levelPrime 0]
  gcongr
  apply reduced_rank_power_le (S.levelPrime_prime 0).1.one_lt
  have positive := S.ϱ_le
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
  change 𝔰.k - 10 ^ 10 * 𝔰.n ^ 4 + 1 < 𝔰.ϱ + (𝔰.k + 1 + 𝔰.ϱ)
  clear * - c positive
  omega

section Fibres

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable]
    {ι : Type} [DecidableEq ι] (blockOf : FinPlace E → ι)

private abbrev placeFibre (i : ι) := T.filter (fun w ↦ blockOf w = i)

private noncomputable def evalFibre (i : ι) :
    LocProd T →+* LocProd (placeFibre (T := T) blockOf i) :=
  .pi fun w ↦ evalRingHom _ (⟨w, (mem_filter.1 w.property).1⟩ : T)

omit [CMType E] [T.StarStable] in
private lemma forall_fibre {p : T → Prop} : (∀ w, p w) ↔
    ∀ i (w : placeFibre (T := T) blockOf i), p ⟨w, (mem_filter.1 w.property).1⟩ :=
  ⟨fun h _ _ ↦ h _, fun h w ↦ h (blockOf w) ⟨w, mem_filter.2 ⟨w.property, rfl⟩⟩⟩

omit [T.StarStable] in
private lemma character_fibres [Fintype ι] (x : LocProd T) :
    S.charOnPlaces T x =
      ∏ i : ι, S.charOnPlaces (placeFibre (T := T) blockOf i) (evalFibre blockOf i x) := by
  have sum : adeleOfLocal T x =
      ∑ i : ι, adeleOfLocal (placeFibre (T := T) blockOf i) (evalFibre blockOf i x) := by
    ext1 w
    erw [map_sum (evalAt w)]
    change dite .. = ∑ i, dite ..
    by_cases hw : w ∈ T
    · let terms (i : ι) : LocField w := if blockOf w = i then x ⟨w, hw⟩ else 0
      have pointwise (i : ι) : (if h : w ∈ placeFibre (T := T) blockOf i then
          evalFibre blockOf i x ⟨w, h⟩ else 0) = terms i := by
        by_cases hi : blockOf w = i <;> simp [terms, hi, hw, evalFibre, RingHom.pi_apply]
      simp only [dite_eq_left hw, pointwise]
      simp [terms, eq_comm]
    · simp [hw]
  change S.selfDualChar (adeleOfLocal T x) = _
  exact (congrArg S.selfDualChar sum).trans (map_sum S.selfDualChar.toAddMonoidHom ..)

private noncomputable def toFibreGroups (S : Filling E 𝔰) (T : Finset (FinPlace E))
    [T.StarStable] (blockOf : FinPlace E → ι)
    [fibreStable : ∀ i : ι, Fact (∀ w ∈ placeFibre (T := T) blockOf i,
      star w ∈ placeFibre (T := T) blockOf i)] :
    U (S.latMiddle (LocProd T)).splitGram →*
      ∀ i : ι, U (S.latMiddle (LocProd (placeFibre (T := T) blockOf i))).splitGram :=
  MonoidHom.pi fun i ↦ by
    letI := fibreStable i
    exact U.map (evalFibre blockOf i) (fun _ ↦ rfl)
      (S.map_splitGram_latMiddle (evalFibre blockOf i))

private theorem toFibreGroups_surjective (S : Filling E 𝔰) (T : Finset (FinPlace E))
    [T.StarStable] (blockOf : FinPlace E → ι)
    [fibreStable : ∀ i : ι, Fact (∀ w ∈ placeFibre (T := T) blockOf i,
      star w ∈ placeFibre (T := T) blockOf i)] :
    Function.Surjective (toFibreGroups S T blockOf (fibreStable := fibreStable)) :=
  fun y ↦ by
    let M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T) := of fun a b (w : T) ↦
      (y (blockOf w)).val.val a b ⟨w, mem_filter.2 ⟨w.property, rfl⟩⟩
    have component i : M.map (evalFibre blockOf i) = (y i).val.val := by
      ext a b ⟨w, hw⟩
      cases (mem_filter.1 hw).2
      rfl
    have unitary (i : ι) :
        (Mᴴ * (S.latMiddle (LocProd T)).splitGram * M).map (evalFibre blockOf i) =
          (S.latMiddle (LocProd T)).splitGram.map (evalFibre blockOf i) := by
      let := fibreStable i
      rw [map_conjTranspose_mul_mul _ (fun _ ↦ rfl), component, S.map_splitGram_latMiddle]
      exact mem_U.1 (y i).property
    have equation : Mᴴ * (S.latMiddle (LocProd T)).splitGram * M =
        (S.latMiddle (LocProd T)).splitGram := by
      apply Matrix.ext
      intro a b
      funext w
      let property (w : T) :=
        (Mᴴ * (S.latMiddle (LocProd T)).splitGram * M) a b w =
          (S.latMiddle (LocProd T)).splitGram a b w
      have all : ∀ w, property w := (forall_fibre (T := T) blockOf).2 fun i w ↦
        congrFun (congrFun₂ (unitary i) a b) w
      exact all w
    refine ⟨U.of IsHermUnit.isUnit M equation, ?_⟩
    ext i : 3
    exact component i

private theorem toFibreGroups_measurableEmbedding [Finite ι]
    (S : Filling E 𝔰) (T : Finset (FinPlace E))
    [T.StarStable] (blockOf : FinPlace E → ι)
    [fibreStable : ∀ i : ι, Fact (∀ w ∈ placeFibre (T := T) blockOf i,
      star w ∈ placeFibre (T := T) blockOf i)]
    [fibrePlaces : ∀ i : ι, IntegralPlace (LocProd (placeFibre (T := T) blockOf i))] :
    MeasurableEmbedding (toFibreGroups S T blockOf (fibreStable := fibreStable)) :=
  let map := toFibreGroups S T blockOf (fibreStable := fibreStable)
  let continuous : Continuous map := continuous_pi (f := map) fun i ↦
    letI := fibreStable i
    U.continuous_map (continuous_precomp' _)
      (h := fun _ ↦ rfl) (h' := S.map_splitGram_latMiddle (evalFibre blockOf i))
  continuous.measurableEmbedding fun x y equality ↦ by
    ext : 3
    exact funext ((forall_fibre (T := T) blockOf).2 fun i w ↦ congr(($equality i).val.val _ _ w))

end Fibres

omit [S.IsAdmissible] in
private lemma exists_place_partition :
    ∃ f : FinPlace E → Option Sg,
      ∀ w s, f w = some s ↔ w = s.val.val ∨ star w = s := by
  choose f hf using show ∀ w, ∃ o, ∀ s : Sg, o = some s ↔ w = s.val.val ∨ star w = s by
    simp [Option.exists]
    grind [star_notMem_chosenPlaces]
  exact ⟨f, hf⟩

omit [S.IsAdmissible] P in
private lemma placePartition_stable {f : FinPlace E → Option Sg}
    (hf : ∀ w s, f w = some s ↔ w = s.val.val ∨ star w = s) (i : Option Sg) :
    (placeFibre (T := T) f i).StarStable := by
  refine ⟨?_⟩
  simp +contextual [placeFibre, fT.out, hf, or_comm, @Option.ext_iff _ _ i]

private lemma exists_mem_comap_of_fibres {G : Type} [Group G] {ι : Type}
    {H : ι → Type} [∀ i, Group (H i)] (map : G →* ∀ i, H i)
    (onto : Function.Surjective map) {B K : Subgroup G} {B' K' : ∀ i, Subgroup (H i)}
    (hb : ∀ v, v ∈ B ↔ ∀ i, map v i ∈ B' i)
    (hk : K = (Subgroup.pi Set.univ K').comap map) {x : G}
    (parts : ∀ i, ∃ u ∈ B' i, u⁻¹ * map x i ∈ K' i) :
    ∃ v ∈ B, v⁻¹ * x ∈ K := by
  choose u hu hux using parts
  obtain ⟨v, hv⟩ := onto u
  have vm (i : ι) := congrFun hv i
  refine ⟨v, (hb v).2 fun i ↦ (vm i).symm ▸ hu i, hk.ge ?_⟩
  intro i _
  let component := (Pi.evalMonoidHom H i).comp map
  change component (v⁻¹ * x) ∈ K' i
  rw [map_mul, map_inv]
  exact (congrArg (·⁻¹ * component x) (vm i)).symm ▸ hux i

omit [S.IsAdmissible] in
private lemma phase_product {ι : Type} [Fintype ι] (T' : ι → Finset (FinPlace E))
    [stable : ∀ i : ι, Fact (∀ w ∈ T' i, star w ∈ T' i)]
    [places : ∀ i : ι, IntegralPlace (LocProd (T' i))]
    (e : ∀ i, LocProd T →+* LocProd (T' i))
    (φ : (S.latMiddle (LocProd T)).G →* ∀ i, (S.latMiddle (LocProd (T' i))).G)
    (onto : Function.Surjective φ)
    (entries : ∀ u i a b, (φ u i).val.val a b = e i (u.val.val a b))
    (K : ∀ a : (LocProd T)ˣ, unitaryLevel R a (S.latMiddle (LocProd T)).splitGram =
      (Subgroup.pi Set.univ fun i ↦ unitaryLevel R (a.map (e i))
        (S.latMiddle (LocProd (T' i))).splitGram).comap φ)
    (B : ∀ u, u ∈ besselU ↔ ∀ i, φ u i ∈ besselU)
    (charProd : ∀ x, P.ψ x = ∏ i, (places i).ψ (e i x))
    (a : (LocProd T)ˣ) (x : (S.latMiddle (LocProd T)).G) :
    phase a x = ∏ i, phase (a.map (e i)) (φ x i) := by
  have mapInvMul (u v : (S.latMiddle (LocProd T)).G) (i : ι) :
      φ (u⁻¹ * v) i = (φ u i)⁻¹ * φ v i :=
    map_mul ((Pi.evalMonoidHom _ i).comp φ) _ _ |>.trans
      (congrArg (· * φ v i) (map_inv ((Pi.evalMonoidHom _ i).comp φ) u))
  by_cases hx : ∃ u ∈ besselU, u⁻¹ * x ∈ unitaryLevel R a _
  · obtain ⟨u, hu, hux⟩ := hx
    have part (i : ι) : phase (a.map (e i)) (φ x i) =
        (places i).ψ (e i (a⁻¹.val * simpleRootSum u)) := by
      have localLevel : (φ u i)⁻¹ * φ x i ∈ unitaryLevel R (a.map (e i)) _ :=
        mapInvMul u x i ▸ (K a).le hux i ⟨⟩
      rw [phase_eq ((B u).1 hu i) localLevel]
      simp only [simpleRootSum, map_mul, map_sum, Units.coe_map_inv,
        MonoidHom.coe_ofClass, entries]
    rw [phase_eq hu hux, charProd]
    simp only [part]
  · have zero : phase a x = 0 := dite_eq_right hx
    have factorZero : ∃ i : ι, phase (a.map (e i)) (φ x i) = 0 := by
      by_contra! nonzero
      exact hx (exists_mem_comap_of_fibres φ onto B (K a) fun i ↦
        exists_besselU_of_phase_ne_zero (nonzero i))
    obtain ⟨i, hi⟩ := factorZero
    exact zero.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm

omit [S.IsAdmissible] h in
private lemma floorZeroForm_fibres {ι : Type} [Fintype ι] (T' : ι → Finset (FinPlace E))
    [stable : ∀ i : ι, Fact (∀ w ∈ T' i, star w ∈ T' i)]
    [places : ∀ i : ι, IntegralPlace (LocProd (T' i))]
    (F' : ∀ i, Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latMiddle (LocProd (T' i)))
      (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5))
    (h' : ∀ i, S.IsFillingLevel (T' i) (F' i))
    (e : ∀ i, LocProd T →+* LocProd (T' i))
    (φ : (S.latMiddle (LocProd T)).G →* ∀ i, (S.latMiddle (LocProd (T' i))).G)
    (surj : Function.Surjective φ) (em : MeasurableEmbedding φ)
    (w : ∀ (a : (LocProd T)ˣ) (x : (S.latMiddle (LocProd T)).G),
      phase a x = ∏ i, phase (a.map (e i)) (φ x i))
    (gMap : ∀ i, F.g.map (e i) = (F' i).g) :
    ∃ t : ℝ≥0∞, ∀ Z : ∀ i, Subgroup (S.latMiddle (LocProd (T' i))).G,
      let Q := (Subgroup.pi Set.univ Z).comap φ
      F.floorZeroForm Q = ‖t.toReal‖ₑ ^ 2 * t * ∏ i, (F' i).floorZeroForm (Z i) ∧
        F.groupMeasure Q = t * ∏ i, (F' i).groupMeasure (Z i) := by
  have _ i := (h' i).isHaarMeasure_groupMeasure.sigmaFinite
  obtain ⟨t, ht⟩ := exists_eq_smul_haar (.pi (F' · |>.groupMeasure)) ⟨surj.forall.2 fun g ↦
    ((em.measurable.measurePreserving
    F.groupMeasure).of_semiconj (measurePreserving_mul_right _ g) (map_mul _ · g) (by
    fun_prop)).map_eq⟩
  refine ⟨t, fun Z ↦ ⟨?_, ?_⟩⟩
  · have phaseAt (y : (S.latMiddle (LocProd T)).G) :
        phase F.g y = ∏ i, phase (F' i).g (φ y i) := by
      rw [w]
      simp only [gMap]
    have innerAt (x : (S.latMiddle (LocProd T)).G) :
        ∫ y in (Subgroup.pi Set.univ Z).comap φ,
            phase F.g (y * x * y⁻¹) ∂F.groupMeasure =
          t.toReal • ∏ i, ∫ y in Z i, phase (F' i).g (y * φ x i * y⁻¹)
              ∂(F' i).groupMeasure := by
      rw [← integral_fintype_prod_eq_prod, ← integral_smul_measure, ← Measure.restrict_pi_pi,
        ← Measure.restrict_smul, ← ht, em.setIntegral_map]
      simp [coe_pi, phaseAt]
    let f (i : ι) (x : (S.latMiddle (LocProd (T' i))).G) : ℝ≥0∞ :=
      ‖∫ y in Z i, phase (F' i).g (y * x * y⁻¹) ∂(F' i).groupMeasure‖ₑ ^ 2
    calc F.floorZeroForm ((Subgroup.pi Set.univ Z).comap φ)
      _ = ∫⁻ x : (S.latMiddle (LocProd T)).G,
          ‖t.toReal‖ₑ ^ 2 * ∏ i, f i (φ x i) ∂F.groupMeasure := by
        simp only [Level.floorZeroForm, innerAt, f, ENorm.eNorm, nnNorm_smul, nnNorm_prod,
          ENNReal.coe_mul, ENNReal.ofNNReal_finsetProd, mul_pow, prod_pow]
      _ = ‖t.toReal‖ₑ ^ 2 * ∫⁻ z, ∏ i, f i (z i) ∂F.groupMeasure.map φ := by
        rw [lintegral_const_mul' _ _ (by simp), em.lintegral_map]
      _ = ‖t.toReal‖ₑ ^ 2 * t * ∏ i, (F' i).floorZeroForm (Z i) := by
        rw [ht, lintegral_smul_measure, lintegral_pi_prod _ (by fun_prop), smul_eq_mul, mul_assoc]
        simp only [Level.floorZeroForm, f]
  · rw [coe_comap, coe_pi, ← em.map_apply, ht, smul_apply, Measure.pi_pi, smul_eq_mul]

private lemma prod_scaled_ratio {ι : Type} [Fintype ι]
    (t : ℝ≥0∞) {a b c d u : ι → ℝ≥0∞}
    (h : ∀ i, a i * b i * u i ≤ c i * d i) :
    (‖t.toReal‖ₑ ^ 2 * t * ∏ i, a i) * (t * ∏ i, b i) * (∏ i, u i) ≤
      (‖t.toReal‖ₑ ^ 2 * t * ∏ i, c i) * (t * ∏ i, d i) := by
  simp only [mul_mul_mul_comm _ _ t, ← prod_mul_distrib]
  grw [mul_assoc, ← prod_mul_distrib, Finset.prod_le_prod (fun i _ ↦ h i)]

omit [S.IsAdmissible] in
private lemma unitaryLevel_eq_fibre_comap {ι : Type} [DecidableEq ι]
    (f : FinPlace E → ι)
    [stable : ∀ i, (placeFibre (T := T) f i).StarStable]
    [places : ∀ i, IntegralPlace (LocProd (placeFibre (T := T) f i))]
    (u : (LocProd T)ˣ) :
    unitaryLevel R u (S.latMiddle (LocProd T)).splitGram =
      (Subgroup.pi Set.univ fun i ↦ unitaryLevel R (u.map (evalFibre (T := T) f i))
        (S.latMiddle (LocProd (placeFibre (T := T) f i))).splitGram).comap
          (toFibreGroups S T f) := by
  have A {p : T → Prop} := forall_fibre (T := T) f (p := p)
  ext x
  simp [unitaryLevel, Subgroup.mem_pi, mem_intGL, IsIntMatrix, mem_O_locProd, ↓A,
    Units.smul_def, forall_and, ite_apply, -coe_units_inv, -Sum.forall, ↓@forall_comm ι]
  rfl

omit [S.IsAdmissible] P in
private lemma mem_besselU_iff_fibre {ι : Type} [DecidableEq ι] (f : FinPlace E → ι)
    [stable : ∀ i, (placeFibre (T := T) f i).StarStable]
    (x : (S.latMiddle (LocProd T)).G) :
    x ∈ besselU ↔ ∀ i, toFibreGroups S T f x i ∈ besselU := by
  have A {p : T → Prop} := forall_fibre (T := T) f (p := p)
  simp [mem_besselU, toFibreGroups, U.map, funext_iff, ↓A, evalFibre, RingHom.pi_apply,
    ite_apply, @forall_comm ι, -Sum.forall]
  grind

include h in
omit [S.IsAdmissible] in
private lemma filling_phase_fibres (f : FinPlace E → Option Sg)
    [fibreStable : ∀ i, (placeFibre (T := T) f i).StarStable]
    [P' : ∀ i, IntegralPlace (LocProd (placeFibre (T := T) f i))]
    (F' : ∀ i, Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
      (S.latMiddle (LocProd (placeFibre (T := T) f i))) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5))
    (h' : ∀ i, S.IsFillingLevel (placeFibre (T := T) f i) (F' i))
    (a : (LocProd T)ˣ) (x : (S.latMiddle (LocProd T)).G) :
    phase a x = ∏ i, phase (a.map (evalFibre (T := T) f i)) (toFibreGroups S T f x i) := by
  let T' i := placeFibre (T := T) f i
  let e := evalFibre (T := T) f
  let φ := toFibreGroups S T f (fibreStable := fibreStable)
  have ψ x : S.charOnPlaces T x = ∏ i, S.charOnPlaces _ (e i x) := character_fibres f x
  have su : Function.Surjective φ :=
    toFibreGroups_surjective S T f (fibreStable := fibreStable)
  let Q Z := (Subgroup.pi .univ Z).comap φ
  have K u : unitaryLevel R u _ = Q fun i ↦ unitaryLevel R (u.map (e i)) _ :=
    unitaryLevel_eq_fibre_comap (S := S) (T := T) f (stable := fibreStable) (places := P') u
  have B x : x ∈ besselU ↔ ∀ i, φ x i ∈ besselU :=
    mem_besselU_iff_fibre (S := S) (T := T) f (stable := fibreStable) x
  have charProd (x : LocProd T) : P.ψ x = ∏ i, (P' i).ψ (e i x) := by
    rw [h.psi_eq, ψ]
    apply Finset.prod_congr rfl
    intro i _
    rw [(h' i).psi_eq]
  exact phase_product T' (stable := fibreStable) (places := P') e φ su
    (fun _ _ _ _ ↦ rfl) K B charProd a x

omit [S.IsAdmissible] in
private lemma filling_group_measures (f : FinPlace E → Option Sg)
    [fibreStable : ∀ i, (placeFibre (T := T) f i).StarStable]
    [P' : ∀ i, IntegralPlace (LocProd (placeFibre (T := T) f i))]
    (F' : ∀ i, Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
      (S.latMiddle (LocProd (placeFibre (T := T) f i))) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5))
    (h' : ∀ i, S.IsFillingLevel (placeFibre (T := T) f i) (F' i)) :
    ∃ t : ℝ≥0∞, ∀ Z : ∀ i, Subgroup (S.latMiddle (LocProd (placeFibre (T := T) f i))).G,
      let Q := (Subgroup.pi Set.univ Z).comap (toFibreGroups S T f)
      F.floorZeroForm Q = ‖t.toReal‖ₑ ^ 2 * t * ∏ i, (F' i).floorZeroForm (Z i) ∧
        F.groupMeasure Q = t * ∏ i, (F' i).groupMeasure (Z i) := by
  let T' i := placeFibre (T := T) f i
  let e := evalFibre (T := T) f
  let φ := toFibreGroups S T f (fibreStable := fibreStable)
  have su : Function.Surjective φ :=
    toFibreGroups_surjective S T f (fibreStable := fibreStable)
  have em : MeasurableEmbedding φ :=
    toFibreGroups_measurableEmbedding S T f (fibreStable := fibreStable) (fibrePlaces := P')
  have w (a : (LocProd T)ˣ) (x : (S.latMiddle (LocProd T)).G) :
      phase a x = ∏ i, phase (a.map (e i)) (φ x i) :=
    filling_phase_fibres (S := S) (T := T) (F := F) Sg f (fibreStable := fibreStable)
      (P' := P') F' h' a x
  have gMap (i : Option Sg) : F.g.map (e i) = (F' i).g := by
    rw [h.g_eq, (h' i).g_eq]
    rfl
  exact floorZeroForm_fibres T' (stable := fibreStable) (places := P') F' h' e φ
    su em w gMap

omit [S.IsAdmissible] in
private lemma filling_group_level_maps (f : FinPlace E → Option Sg)
    [fibreStable : ∀ i, (placeFibre (T := T) f i).StarStable]
    [P' : ∀ i, IntegralPlace (LocProd (placeFibre (T := T) f i))]
    (F' : ∀ i, Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
      (S.latMiddle (LocProd (placeFibre (T := T) f i))) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5))
    (h' : ∀ i, S.IsFillingLevel (placeFibre (T := T) f i) (F' i)) :
    let Q Z := (Subgroup.pi Set.univ Z).comap (toFibreGroups S T f)
    (unitaryLevel R 1 (S.latMiddle (LocProd T)).splitGram = Q (fun i ↦ unitaryLevel R 1
      (S.latMiddle (LocProd (placeFibre (T := T) f i))).splitGram)) ∧
    F.congGroup = Q (fun i ↦ (F' i).congGroup) := by
  dsimp only
  let T' i := placeFibre (T := T) f i
  let e := evalFibre (T := T) f
  let φ := toFibreGroups S T f (fibreStable := fibreStable)
  let Q Z := (Subgroup.pi .univ Z).comap φ
  have K u : unitaryLevel R u _ = Q fun i ↦ unitaryLevel R (u.map (e i)) _ :=
    unitaryLevel_eq_fibre_comap (S := S) (T := T) f (stable := fibreStable) (places := P') u
  have gMap (i : Option Sg) : F.g.map (e i) = (F' i).g := by
    rw [h.g_eq, (h' i).g_eq]
    rfl
  let W (i : Option Sg) := unitaryLevel R 1 (S.latMiddle (LocProd (T' i))).splitGram
  have Kone : unitaryLevel R 1 (S.latMiddle (LocProd T)).splitGram = Q W :=
    (K 1).trans (congrArg Q (funext fun i ↦
      congrArg (unitaryLevel R · (S.latMiddle (LocProd (T' i))).splitGram)
        (map_one (Units.map (e i).toMonoidHom))))
  have Kcong : F.congGroup = Q fun i ↦ (F' i).congGroup :=
    (K F.g).trans (congrArg Q (funext fun i ↦
      congrArg (unitaryLevel R · (S.latMiddle (LocProd (T' i))).splitGram) (gMap i)))
  exact ⟨Kone, Kcong⟩

omit [S.IsAdmissible] in
private lemma assemble_fibre_groups d (f : FinPlace E → Option Sg)
    [fibreStable : ∀ i, (placeFibre (T := T) f i).StarStable]
    [P' : ∀ i, IntegralPlace (LocProd (placeFibre (T := T) f i))]
    (F' : ∀ i, Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
      (S.latMiddle (LocProd (placeFibre (T := T) f i))) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5))
    (h' : ∀ i, S.IsFillingLevel (placeFibre (T := T) f i) (F' i))
    (Z : ∀ i, (F' i).IntermediateGroup)
    (b : ∀ i (k : S.latStabilizer), S.reduction k ∈ S.fixingSet Sg d →
      S.toPlaces (placeFibre (T := T) f i) k ∈ (Z i).val)
    (c : ∀ i, let K := unitaryLevel R 1 (S.latMiddle (LocProd (placeFibre (T := T) f i))).splitGram
      (F' i).floorZeroForm (Z i) * (F' i).groupMeasure K *
        i.elim 1 (fun _ ↦ ENNReal.ofReal (S.b ^ (6 * 𝔰.k))) ≤
        (F' i).floorZeroForm K * (F' i).groupMeasure (Z i)) :
    ∃ Z : F.IntermediateGroup,
      (∀ k, S.reduction k ∈ S.fixingSet Sg d → S.toPlaces T k ∈ Z.val) ∧ let K := unitaryLevel R 1 _
      F.floorZeroForm Z * F.groupMeasure K * .ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg ≤
        F.floorZeroForm K * F.groupMeasure Z := by
  let T' i := placeFibre (T := T) f i
  let φ := toFibreGroups S T f (fibreStable := fibreStable)
  let Q Z := (Subgroup.pi .univ Z).comap φ
  obtain ⟨t, H⟩ := filling_group_measures (S := S) (T := T) (F := F) Sg f
    (fibreStable := fibreStable) (P' := P') F' h'
  let W (i : Option Sg) := unitaryLevel R 1 (S.latMiddle (LocProd (T' i))).splitGram
  obtain ⟨Kone, Kcong⟩ := filling_group_level_maps (S := S) (T := T) (F := F) Sg f
    (fibreStable := fibreStable) (P' := P') F' h'
  have bounds : F.congGroup ≤ Q (Z ·) ∧ Q (Z ·) ≤ unitaryLevel R 1 _ := by
    rw [Kcong, Kone]
    exact ⟨fun _ hx i hi ↦ (Z i).property.1 (hx i hi), fun _ hx i hi ↦ (Z i).property.2 (hx i hi)⟩
  refine ⟨⟨Q (Z ·), bounds⟩, fun k property i _ ↦ b i k property, ?_⟩
  let scale (i : Option Sg) := i.elim (1 : ℝ≥0∞) fun _ ↦ ENNReal.ofReal (S.b ^ (6 * 𝔰.k))
  have scaleProd : (∏ i, scale i) = ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg := by
    simp [scale]
  let baseGroup := unitaryLevel R 1 (S.latMiddle (LocProd T)).splitGram
  change F.floorZeroForm (Q (Z ·)) * F.groupMeasure baseGroup *
    ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg ≤ F.floorZeroForm baseGroup * F.groupMeasure (Q (Z ·))
  have floorBase := (congrArg (F.floorZeroForm ·) Kone).trans (H W).1
  have measureBase := (congrArg (fun K : Subgroup _ ↦ F.groupMeasure K) Kone).trans (H W).2
  have left := congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (H (Z ·)).1 measureBase) scaleProd.symm
  have right := congrArg₂ (· * ·) floorBase (H (Z ·)).2
  exact left.le.trans ((prod_scaled_ratio t c).trans_eq right.symm)

seal IsDedekindDomain.HeightOneSpectrum.adicCompletion.equivCompletion in
/-- Let Sg be a set of chosen places above q₀, and 1/g integral off T. Some group K(g) ≤ Z ≤ K
contains k_T whenever k reduces into `Filling.fixingSet` Sg d, and kk(Z)·M(K)·b^(6|κ||Sg|) ≤
kk(K)·M(Z), kk = `Level.floorZeroForm`, M = `Level.groupMeasure`. -/
lemma IsFillingLevel.exists_intermediateGroup_lines [WeilData E]
    d [hT : Fact (↑S.gIdele⁻¹ ∈ integralOff T)] :
  ∃ Z : F.IntermediateGroup,
  (∀ k, S.reduction k ∈ S.fixingSet Sg d → S.toPlaces T k ∈ Z.val) ∧ let K := unitaryLevel R 1 _
  F.floorZeroForm Z * F.groupMeasure K * .ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg ≤
    F.floorZeroForm K * F.groupMeasure Z := by
  obtain ⟨f, hf⟩ := exists_place_partition Sg
  let T' i := placeFibre (T := T) f i
  let fibreStable : ∀ i, (placeFibre (T := T) f i).StarStable :=
    placePartition_stable Sg hf
  choose P' F' h' using (S.exists_isFillingLevel <| T' ·)
  have fibreEq (i : Option Sg) : ∀ w ∈ i, ∀ j, j ∈ T' i ↔
      j ∈ T ∧ (j = w ∨ star j = w) := by
    intro w hw j
    have e : i = some w := by simpa [eq_comm] using hw
    rw [e]
    simp only [T', placeFibre, mem_filter, hf]
  choose Z b c using fun i ↦ (h' i).exists_intermediateGroup_one_prime Sg i d hT.out (fibreEq i)
  exact assemble_fibre_groups Sg d f (fibreStable := fibreStable) (P' := P') F' h' Z b c

end Filling

end GRH
