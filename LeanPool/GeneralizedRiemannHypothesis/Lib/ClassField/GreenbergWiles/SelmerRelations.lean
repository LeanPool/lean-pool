/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Data.Set.Finite.Monad
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.GreenbergWiles.GreenbergWilesBound

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Selmer conditions against trivialisations; many relations at split primes:
Greenberg–Wiles lower bound. -/

@[expose] public section

namespace GRH

namespace selmerZ1

open NumberField Function Finset  QuotientGroup InfinitePlace DiscreteModule Fintype
  Submodule Filter Set Pi NeZero
variable {K R} [Field K] [EmbeddedNumberField K] [CommRing R] {M : DiscreteModule R Gal(Ω/K)} {S :
  Finset (FinPlace K)} {A : FinPlace K → ClosurePlace} (hu : ∀ g ∈ inertiaAbove Sᶜ, M.ρ g = 1) (hA :
  ∀ v, IsPlaceOver (A v) v) (L : ∀ _, Submodule R (_ → M)) (hL : ∀ v ∈ S,
  (d0 (M.restrictTo _).ρ).range ≤ L v) (hcM : ∀ {c}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m]
include hu hA hL hcM

/-- Let M be finite, unramified outside S (primes dividing N), fixed by complex conjugations, with
at most (#M)^k trivialised cocycles, and B¹ ⊂ L_v on S. Then `selmerZ1`, ramification allowed at the
primes of s, has #selmerZ1·(#M)^(#S+#∞) ≤ (#M)^k·∏_{v∈S} #(L_v ∩ Z¹), ∞ the infinite places of K. -/
theorem card_mul_pow_le [Finite M] {k U N I ι} [NeZero N] (s : SplitPlaces m N I U ι) (hk :
  M.HasFewCocycles (PlaceAboveS N) I k)
  (hT : ∀ v ∈ S, ↑N ∈ v.asIdeal) : .card (selmerZ1 M S A L (range s.v)) * .card M ^ (#S + card
  (InfinitePlace K)) ≤ Nat.card M ^ k * ∏ v ∈ S, .card ↥(L v ⊓ Z1 (M.restrictTo _).ρ) := by
  let J := (L · ⊓ Z1 (M.restrictTo _).ρ)
  let T := {v : FinPlace K | ↑N ∈ v.asIdeal}
  obtain ⟨_ : Finite T, ⟨⟩⟩ := finite_natCast_mem N, Nat.card_pos_iff.1 hk.1
  let F : selmerZ1 M S A L (range s.v) × (T ⊕ InfinitePlace K → M) →+ (∀ v : S, J v) × (↥(T \ S) →
    M) := .mk' (fun (y, m) ↦ (fun ⟨v, h⟩ ↦ ⟨_, sub_mem ⟨y.property.2.1 v h, .imp (·.comp (by
    fun_prop)) (by
    tauto) y.property.1.1⟩ ⟨hL v h ⟨m (.inl ⟨v, hT v h⟩), rfl⟩, (coboundary _ _).property⟩⟩,
        fun v ↦ (y - d0 M.ρ
    (m (.inl ⟨v, v.property.1⟩))) ((hA v).exists_isFrob _).choose)) (by
    intros; ext <;> simp <;> abel)
  choose f hf e using fun a : F.ker ↦ a.val.1.property.elim fun ⟨b, u⟩ C ↦
    trivialisedCocycles.exists_mem_of_orbit_reps (PlaceAboveS.bijective_orbits _ N hA) b (u · ∘
    .imp (by grind) ∘ (s.mem_inertia_iff _).1) a.val.2 (by
    rintro ⟨v, n⟩ g e <;> injections
    · exact sub_eq_zero.1 (Classical.byCases (p := v ∈ S)
        (congr($(a.property).1 ⟨v, ·⟩ |>.val ⟨g, ‹_›⟩)) fun h ↦
        Z1.eq_zero_on_decompGroup (⟨_, b⟩ - M.coboundary _) (hA v)
          ((hA v).exists_isFrob _).choose_spec
        (fun g i ↦ by simpa [hu g ⟨v, by tauto⟩] using u g ⟨v,
        (·.elim h fun ⟨j, e⟩ ↦ s.level_notMem j (e ▸ n)), _, hA v, i⟩)
          (congr($(a.property).2 ⟨v, n, h⟩) :) g ‹_›)
    cases eq_one_or_isComplexConj ‹_› with
    | inl identity => simpa [*] using b.2 1 1
    | inr realConjugation => simp [*, by simpa using C.2])
  have {v} : Finite (J v) :=
    .inter_of_right (((hA v).decompGroup_spec _).1.finite_Z1_local (M.restrictTo _)) _
  have injective : Injective fun a : F.ker ↦
      (⟨_, hf a⟩ : trivialisedCocycles (PlaceAboveS N) I M) := fun a b same ↦ by
    have values : f a = f b := congrArg (fun p ↦ p.val.1) same
    have functions : a.val.1.val = b.val.1.val := congrArg (fun p ↦ p.val.2) same
    refine Subtype.ext (Prod.ext (Subtype.ext functions) (funext fun i ↦ ?_))
    rw [← e a i, ← e b i, values]
  simpa [Nat.card_fun, Nat.card_pi, ← ncard_sdiff_add_ncard_of_subset (t := T) hT, pow_add,
    ← S.prod_attach, add_rotate (ncard _), ← mul_assoc] using! F.ker.card_mul_index.ge.trans
    (mul_le_mul' (hk.2.trans' (Nat.card_le_card_of_injective (⟨_, hf ·⟩) injective))
    ((AddSubgroup.index_ker F).trans_le F.range.card_le_card_addGroup))

private def append_split_places {N : ℕ} {I : Set Gal(Ω/K)} {U : OpenNormalSubgroup Gal(Ω/K)}
    {ι J : Type} (s : SplitPlaces m N I U ι) (v : J → FinPlace K) (C : J → ClosurePlace)
    (φ : J → Gal(Ω/K)) (injective : Injective v)
    (disjoint : ∀ i j, s.v i ≠ v j) (offLevel : ∀ j, (N : 𝓞 K) ∉ (v j).asIdeal)
    (placeOver : ∀ j, IsPlaceOver (C j) (v j))
    (frob : ∀ j, IsFrob (C j) (v j).q (φ j) ∧ φ j ∈ U) :
    SplitPlaces m N
      (inertiaAbove ({v | (N : 𝓞 K) ∉ v.asIdeal} \ range (Sum.elim s.v v))) U (ι ⊕ J) where
  cyc_eq_one := s.cyc_eq_one
  dvd_level := s.dvd_level
  v := Sum.elim s.v v
  v_injective := s.v_injective.sumElim injective disjoint
  level_notMem := Sum.rec s.level_notMem offLevel
  valRing := Sum.elim s.valRing C
  isPlaceOver := Sum.rec s.isPlaceOver placeOver
  φ := Sum.elim s.φ φ
  isFrob := Sum.rec s.isFrob frob
  mem_inertia_iff g := by simp [inertiaAbove, and_assoc]
  inertiaGroup_le := s.inertiaGroup_le
  principal_sup_idelesUnitOff := s.principal_sup_idelesUnitOff

private lemma card_relations_bound {N U I ι} [NeZero N] [Fintype ι] [Finite M]
    (s : SplitPlaces m N I U ι) (γ : ι → Gal(Ω/K))
    (zeroAtUnramified : ∀ {P : Set (FinPlace K)} {x : Gal(Ω/K) → M},
      x ∈ selmerZ1 M S A L P → ∀ i, s.v i ∉ P → x (γ i) = 0)
    (k : M.HasFewCocycles (PlaceAboveS N) I (card ι + 1)) (hT : ∀ v ∈ S, ↑N ∈ v.asIdeal) :
    let Z := selmerZ1 M S A L
    Nat.card (Z ∅) * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card {n : ι → M →+ QZ | ∀ x ∈ Z (range s.v), ∑ i, n i (x (γ i)) = 0} *
        Nat.card M * ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo _).ρ) := by
  intro Z
  have o : Monotone Z := fun _ _ _ _ ↦ by simp [Z, selmerZ1, inertiaAbove]; grind
  let pairing : (Gal(Ω/K) → M) →+ (ι → M →+ QZ) →+ QZ :=
    ∑ i, (evalAddMonoidHom _ i).flip.comp (evalAddMonoidHom _ (γ i))
  have evaluation (x : Gal(Ω/K) → M) (n : ι → M →+ QZ) :
      pairing x n = ∑ i, n i (x (γ i)) := by
    simp [pairing]
  let subgroup := (Z (range s.v)).toAddSubgroup
  have finiteIntersection : (↑(pairing.ker ⊓ subgroup) : Set (Gal(Ω/K) → M)).Finite :=
    (finite_unramified_cocycles M (S := ↑S ∪ range s.v)
      (S.finite_toSet.union (finite_range s.v))).subset fun _ hx ↦ hx.2.1
  have inclusion : (Z ∅ : Set (Gal(Ω/K) → M)) ⊆ ↑(pairing.ker ⊓ subgroup) := by
    intro x hx
    refine ⟨?_, o bot_le hx⟩
    apply AddMonoidHom.mem_ker.2
    ext n
    simp [evaluation, zeroAtUnramified hx]
  have counting := (card_pairingAnnihilator_mul_card pairing (.refl _) subgroup).ge.trans'
    (mul_le_mul_right (Nat.card_mono finiteIntersection inclusion) _)
  have annihilator_card :
      Nat.card {n : ι → M →+ QZ | ∀ x ∈ Z (range s.v), ∑ i, n i (x (γ i)) = 0} =
        Nat.card (pairingAnnihilator pairing subgroup) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun n ↦ ?_
    change (∀ x ∈ Z (range s.v), ∑ i, n i (x (γ i)) = 0) ↔
      ∀ x ∈ subgroup, pairing x n = 0
    simp only [evaluation, subgroup]
    rfl
  have count :
      Nat.card (Z ∅) * Nat.card M ^ card ι ≤
        Nat.card {n : ι → M →+ QZ | ∀ x ∈ Z (range s.v), ∑ i, n i (x (γ i)) = 0} *
          Nat.card (Z (range s.v)) := by
    have dualCard : Nat.card (ι → M →+ QZ) = Nat.card M ^ card ι := by
      simp [Nat.card_fun, Nat.card_eq_fintype_card]
    rw [dualCard] at counting
    change Nat.card M ^ card ι * Nat.card (Z ∅) ≤
      Nat.card (pairingAnnihilator pairing subgroup) * Nat.card (Z (range s.v)) at counting
    rwa [annihilator_card, mul_comm (Nat.card (Z ∅))]
  let exponent := #S + card (InfinitePlace K)
  let D := Nat.card {n : ι → M →+ QZ | ∀ x ∈ Z (range s.v), ∑ i, n i (x (γ i)) = 0}
  let Lprod := ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo _).ρ)
  have positive : 0 < Nat.card M ^ card ι := pow_pos Nat.card_pos _
  apply le_of_mul_le_mul_left _ positive
  calc
    Nat.card M ^ card ι * (Nat.card (Z ∅) * Nat.card M ^ exponent) =
        (Nat.card (Z ∅) * Nat.card M ^ card ι) * Nat.card M ^ exponent := by ac_rfl
    _ ≤ (D * Nat.card (Z (range s.v))) * Nat.card M ^ exponent := Nat.mul_le_mul_right _ count
    _ = D * (Nat.card (Z (range s.v)) * Nat.card M ^ exponent) := by ac_rfl
    _ ≤ D * (Nat.card M ^ (card ι + 1) * Lprod) :=
      Nat.mul_le_mul_left _ (card_mul_pow_le hu hA L hL @hcM s k hT)
    _ = Nat.card M ^ card ι * (D * Nat.card M * Lprod) := by rw [pow_succ]; ac_rfl

/-- Relations at split primes. For U fixing M and μ_m, without complex conjugations, there are
split primes, Frobenii φ_i and elements γ_i such that each family (n_i) with ∑ n_i(x(γ_i)) =
0 on Selmer cocycles x extends to an equivariant homomorphism on U giving such relations at
other split primes. A bound on trivialised cocycles bounds their number below.

Known result: Greenberg–Wiles formula, as a lower bound for the dual side. -/
lemma exists_split_primes_relations N [AddCommGroup N] [Module (ZMod m) M] U (hU :
  M.TrivialOn U.toOpenSubgroup.toSubgroup) (hUm : ∀ g ∈ U, cycCharMod Ω m g = 1) (hc : ∀ {c},
  IsComplexConj c →
  c ∉ U) : let Y := selmerZ1 M S A L; ∃ q ι I, ∃ (_ : NeZero q) (_ : Fintype ι) (s :
    SplitPlaces m q I U ι) (γ : ι → _), ∃ π T, (∀ v ∈ S, ↑q ∈ v.asIdeal) ∧ S ⊆ T ∧
    IsLocallyConstant π ∧
    (∀ [Finite M], M.HasFewCocycles (PlaceAboveS q) I (card ι + 1) → .card (Y ∅) * .card M ^ (#S
    + card (InfinitePlace K)) ≤ .card {n : ι → M →+ QZ | ∀ x ∈ Y (.range s.v), ∑ i, n i (x (γ i)) =
    0} * .card M * ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo _).ρ)) ∧ s.FrobeniiDetectRoots ∧ ∀ n :
    ι → M →+ N, (∀ x ∈ Y (.range s.v), ∑ i, n i (x (γ i)) = 0) → (∀ i, n (π (s.φ i)) = n i) ∧
    (∀ g, ∀ a ∈ U, ∀ b ∈ U, ∀ x, n (π (a * (g * b * g⁻¹))) x = n (π a) x + n (π b)
    ((cycCharMod Ω m g).val • M.ρ g⁻¹ x)) ∧ ∀ {J : Type} [Fintype J] (v C φ δ : J → _),
    Injective v →
    (∀ j, v j ∉ T ∧ IsPlaceOver (C j) (v j) ∧ IsTameGeneratorFor m (C j) (δ j) ∧
    IsFrob (C j) (v j).q (φ j) ∧ φ j ∈ U) → ∀ x ∈ Y (.range v), ∑ j, n (π (φ j)) (x (δ j)) = 0 := by
  intro Z
  have o : Monotone Z := fun _ _ _ _ ↦ by simp [Z, selmerZ1, inertiaAbove]; grind
  have h {F} [Field F] [NumberField F] {T} (t : Set.Finite T) := t.eventually_all.2 fun
    (v : FinPlace F) _ ↦ .mono (mem_atTop _) fun _ h ↦ v.asIdeal.mem_of_dvd
    (Nat.dvd_factorial v.one_lt_q.le h).natCast v.asIdeal.absNorm_mem
  obtain ⟨r, hT, hr, i, d⟩ := ((h S.finite_toSet).and (.and (mem_atTop m) (.and (h (finite_ramified
    U.toOpenSubgroup.isOpen')) ((@finite_range _ _ (fixedFieldOf U.toOpenSubgroup.toSubgroup).lift
    (.of_equiv _
    IsGalois.intermediateFieldEquivSubgroup.toEquiv.symm)).eventually_all.2 fun F _ ↦ .all fun
    _ : NumberField F ↦ (exists_sup_idelesUnitOff_eq_top finite_empty).elim fun E ⟨e, _, _, f⟩ ↦ (h
    e).mono fun r k ↦ eq_top_mono (sup_le_sup_left (idelesUnitOff_mono (K := F)
      (S := E) (T := {v | (r.factorial : 𝓞 F) ∈ v.asIdeal}) k) _) f)))).exists
  have n := mk r.factorial_ne_zero
  -- the m-th roots of the U-fixed r!-units form a finitely generated group
  obtain ⟨T, j⟩ := fg_of_fg_map_of_fg_inf_ker (m • .id) (.of_le (Module.Finite.iff_fg.1
    (dirichlet_fixedSUnits _ r.factorial U).1) (map_comap_le ..)) (.of_le
    (fg_range (rootPowHom Ω m).val.toIntLinearMap) fun _ h ↦ by
    exact ((rootPowHom ..).property.2 _).2 h.2)
  obtain ⟨⟨O, h⟩, F⟩ := exists_openNormalSubgroup_apply_eq (Y := T) ((unitsModule
    Gal(Ω/K)).continuous.comp (f := Prod.map id (↑)) (by fun_prop)), @finite_natCast_mem K _ _ _ n
  let ι := _ ⧸ O.toOpenSubgroup.toSubgroup
  have hN {g k} (e : (⟦g⟧ : ι) = ⟦k⟧) y (m : m • y ∈ fixedSUnits _ U) : unitsRep k y =
    unitsRep g y := LinearMap.eqOn_span (by simpa using!
    (congr(unitsRep g $(h _ (QuotientGroup.eq.1 e) ·)))) (j.ge m)
  obtain ⟨_, ⟨e, _⟩, u, H⟩ := ofFinite ι, exists_injective_nat ι, seq_of_forall_finite_exists
    fun t f ↦ Classical.skolem.1 fun c ↦
      chebotarev (U.toOpenSubgroup.isOpen'.inter (isOpen_discrete {(@invFun U ι _ (↑) c : ι)}))
        ⟨_, by simp, rfl⟩ (F.union (f.seq finite_univ))
  choose a _ P hP φ b hφ _ using fun c ↦ by simpa using H (e c) c
  let I := inertiaAbove ({v | (r.factorial : 𝓞 K) ∉ v.asIdeal} \ range (fun c ↦ u (e c) c))
  let s : SplitPlaces m r.factorial I U ι :=
    ⟨hUm, Nat.dvd_factorial one_le hr, _, by grind [Injective], by grind, P, hP, φ,
      (fun i ↦ ⟨hφ i, (b i).1⟩), by intro g; simp [I, inertiaAbove, and_assoc], by grind,
      fun F i ↦ (d F ⟨_, F.lift_restrict ·⟩ i)⟩
  have hκ g h : (s.φ ⟦g⟧ : ι) = g := (b _).2.trans (@apply_invFun_apply U ι (↑) ⟨g, h⟩)
  obtain ⟨oneInSubgroup, γ, hγ⟩ := by simpa using hκ 1,
    Classical.skolem.1 (exists_isTameGeneratorFor Gal(Ω/K) m <| hP ·)
  have z {P x} (h : x ∈ Z P) i n : _ = _ := h.1.2 _ ⟨_, (·.elim (s.level_notMem i ∘ hT _) n), _,
    hP i, (hγ i).1⟩
  refine ⟨_, ι, _, n, ‹_›, s, γ, (↑), S ∪ F.toFinset ∪ univ.image s.v, hT, by simp,
    isOpen_discrete, fun k ↦ ?_, by grind, fun ν hν ↦ ?_⟩
  · exact card_relations_bound hu hA L hL @hcM s γ (fun hx i hvi ↦ z hx i hvi) k hT
  · have fam {J I} [Fintype J] (s : SplitPlaces m r.factorial I U J) (γ : J → _) hγ i j k g (E :
      (s.φ i : ι) = ↑(s.φ j * (g * s.φ k * g⁻¹))) a : ∃ z ∈ Z (range s.v), ∀ n, z (γ n) = ite (n =
      i) a 0 - ite (n = j) a 0 - ite (n = k) ((cycCharMod Ω m g).val • M.ρ g⁻¹ a) 0 :=
      (s.power_residue_reciprocity γ hγ hU).rec fun b ⟨h, t⟩ ↦ by
      as_aux_lemma =>
        obtain ⟨⟨P, hP, _⟩, _, _⟩ := t.2 ⟨fun _ ↦ not_isReal_iff_isComplex.1 (exists_isComplexConj
          U.toOpenSubgroup.toSubgroup · |>.rec (flip hc ·.property))⟩ (Pi.single
              (i, 1) 1 - Pi.single (j,
          1) 1 - Pi.single (k,
          mk g⁻¹) ↑(cycCharMod Ω m (s.φ j * g))) (fun y ↦ (y.val.exists_nsmul (ne m)).rec fun x q ↦
          (rootPowHom Ω m).property.1 (by
              simp [q, sub_mul, mul_comm (b _ _), map_cycCharMod_mul, h _ x,
          ← hN E, -map_mul, unitsRep.map_mul, h (fixedSUnitsRep _ U g⁻¹ y) _
          (q ▸ map_nsmul (unitsRep _) ..).symm])) a,
          Classical.skolem.1 (mk_out_eq_mul U.toOpenSubgroup.toSubgroup)
        have c x g (e : g • x = x) := sub_eq_of_eq_add' (e ▸ hP.2.1 ..)
        have f B h g e := c (.inl ⟨B, h⟩) g congr(.inl ⟨$e, _⟩)
        use P.2, ⟨⟨trivialisedCocycles.snd_mem_Z1 hP, fun g ⟨v, n, B, k⟩ ↦
          Classical.byCases (hP.2.2 g) fun _ ↦
            f B (by grind [s.mem_inertia_iff, k.1.valuation_natCast_lt_one_iff]) g k.2.1 ▸
              by simp [hu g ⟨v, n ∘ .inl, _, k⟩]⟩,
          fun v h ↦ hL v h ⟨_, funext (f _ ((hA v).valuation_natCast_lt_one_iff.2
            (hT v h)) _ ·.property)⟩, fun g h ↦ c (.inr _) g (congrArg _
            ((mem_stabilizer_mk_iff ..).2 (.inr (RingHom.ext h.choose_spec).symm))) ▸
              by simp [hcM h]⟩
        simp [*, apply_ite (M.ρ _), ite_and, -mk_inv, ← mk_one, ZMod.map_smul, s.isFrob, sub_smul]
    as_aux_lemma =>
      have T (i j k : ι) (g : Gal(Ω/K)) (E : (s.φ i : ι) = ↑(s.φ j * (g * s.φ k * g⁻¹)))
          (a : M) : ν i a = ν j a + ν k ((cycCharMod Ω m g).val • M.ρ g⁻¹ a) :=
        (fam s _ hγ i j k g E a).elim fun _ h ↦ by
          simpa [h, apply_ite (ν _), ι, sub_eq_iff_eq_add'] using (hν _ h.1)
      have atOne (a : M) : ν 1 a = 0 := by
        have doubling : ν 1 a = ν 1 a + ν 1 a := by
          simpa using T 1 1 1 1 (by simp [oneInSubgroup]) a
        exact add_eq_left.mp doubling.symm
      refine ⟨fun i ↦ ?_, fun g a ha b hb ↦ ?_, fun {J} _ v C φ δ hv H x hx ↦ ?_⟩
      · ext a
        have identify := T i (s.φ i) 1 1 (by simp [oneInSubgroup, ↓hκ, (s.isFrob i).2]) a
        simpa only [atOne, add_zero] using identify.symm
      · exact T _ _ _ g (by simp [↓hκ, mul_mem ha (U.isNormal'.conj_mem _ hb _), ha, hb])
      have levelNotMem j (hj : (r.factorial : 𝓞 K) ∈ (v j).asIdeal) : False :=
        (H j).1 (by simp [F.mem_toFinset, hj])
      have placeNotMem i j : s.v i ≠ v j :=
        fun equal ↦ (H j).1 (mem_union_right _ (mem_image.2 ⟨i, mem_univ _, equal⟩))
      have placeOver j := (H j).2.1
      have tame j := (H j).2.2.1
      have frobenius j := (H j).2.2.2
      let s' := append_split_places s v C φ hv placeNotMem levelNotMem placeOver frobenius
      let generators : ι ⊕ J → Gal(Ω/K) := Sum.elim γ δ
      have tameGenerators (j : ι ⊕ J) : IsTameGeneratorFor m (s'.valRing j) (generators j) :=
        Sum.rec hγ tame j
      let quotient : Gal(Ω/K) →* ι := QuotientGroup.mk' O.toOpenSubgroup.toSubgroup
      have quotientOne : quotient (s.φ 1) = 1 := (QuotientGroup.eq_one_iff _).2 oneInSubgroup
      have bridge (j : J) : quotient (φ j) = quotient (s.φ (quotient (φ j)) * s.φ 1) := by
        have positive := hκ (φ j) (frobenius j).2
        change quotient (s.φ (quotient (φ j))) = quotient (φ j) at positive
        rw [map_mul, positive, quotientOne, mul_one]
      choose u hw hu using fun j ↦
        fam s' generators tameGenerators (.inr j) (.inl (φ j)) (.inl 1) 1
          (by change quotient (φ j) = quotient (s.φ (quotient (φ j)) * (1 * s.φ 1 * 1⁻¹))
              simpa only [one_mul, inv_one, mul_one] using bridge j) (x (δ j))
      let residual : Gal(Ω/K) → M := x - ∑ j, u j
      have subset : range v ⊆ range s'.v := by
        rintro _ ⟨j, rfl⟩
        exact ⟨Sum.inr j, rfl⟩
      have residualCombined : residual ∈ Z (range s'.v) :=
        sub_mem (o subset hx) (sum_mem fun j _ ↦ hw j)
      have evaluationNew (j k : J) : u j (δ k) = if k = j then x (δ j) else 0 := by
        simpa only [generators, Sum.elim_inr, Sum.inr.injEq, Sum.inr_ne_inl, ↓reduceIte, sub_zero]
          using hu j (.inr k)
      have residualNew (j : J) : residual (δ j) = 0 := by
        simp [residual, Finset.sum_apply, evaluationNew]
      have residualOld : residual ∈ Z (range s.v) := by
        obtain ⟨⟨cocycle, unramified⟩, localConditions⟩ := residualCombined
        refine ⟨⟨cocycle, ?_⟩, localConditions⟩
        intro τ hτ
        obtain ⟨w, hw, B, hB, hInertia⟩ := hτ
        by_cases hwNew : w ∈ range v
        · obtain ⟨j, rfl⟩ := hwNew
          exact s'.apply_inertia_eq_zero hB (i := .inr j) rfl (tame j) ⟨_, cocycle⟩
            hU (residualNew j) hInertia
        · apply unramified τ
          refine ⟨w, ?_, B, hB, hInertia⟩
          intro hUnion
          apply hw
          rcases hUnion with hS | ⟨i | i, hi⟩
          · exact Or.inl hS
          · exact Or.inr ⟨i, hi⟩
          · exact (hwNew ⟨i, hi⟩).elim
      have evaluationOld (j : J) (i : ι) :
          u j (γ i) = -(if i = (φ j : ι) then x (δ j) else 0) -
            (if i = 1 then x (δ j) else 0) := by
        simpa [generators, map_one, one_smul] using hu j (.inl i)
      have evaluation (i : ι) :
          ν i (residual (γ i)) = ∑ j, if i = (φ j : ι) then ν i (x (δ j)) else 0 := by
        have vanished : x (γ i) = 0 := z hx i (by
          rintro ⟨j, equality⟩
          exact placeNotMem i j equality.symm)
        simp only [residual, Pi.sub_apply, Finset.sum_apply, vanished, zero_sub, map_neg, map_sum,
          evaluationOld, map_sub, apply_ite (ν i), map_zero]
        simp +contextual [atOne]
      have sumZero := hν residual residualOld
      simp only [evaluation] at sumZero
      rw [Finset.sum_comm] at sumZero
      simpa using sumZero

end selmerZ1

end GRH
