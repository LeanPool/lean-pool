/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Count of trivialised cocycles for a projective module (Euler characteristic type
formula). -/

@[expose] public section

namespace GRH

open NumberField  Nat NeZero Fintype AddSubgroup Finset Submodule AddMonoidHom Fint
attribute [local simp] funext_iff

private lemma coordinate_sum_eq_zero {ι J V : Type} [Fintype ι] [AddCommGroup V]
    {l : ℕ} [Module (ZMod l) V] (c : Module.Basis J (ZMod l) V) (τ : V →+ V)
    (weights : ι → ZMod l) (vectors : ι → V) (h : ∑ i, weights i • vectors i = 0) (k : J) :
    ∑ i, weights i * c.repr (τ (vectors i)) k = 0 := by
  let coordinate : V →+ ZMod l :=
    (FunLike.evalLinearMap (ZMod l) (J →₀ ZMod l) k).toAddMonoidHom.comp
      (c.repr.toLinearMap.toAddMonoidHom.comp τ)
  have mapCoordinate (w : V) (a : ZMod l) :
      coordinate (a • w) = a * c.repr (τ w) k := by
    change c.repr (τ (a • w)) k = _
    rw [ZMod.map_smul, map_smul, _root_.smul_apply, smul_eq_mul]
  simp only [← mapCoordinate, ← map_sum, h, map_zero]

private lemma card_along_cocycles {T J D : Type} [AddCommGroup T] [AddCommGroup J]
    [AddCommGroup D] (r : T →+ J) (p : r.ker →+ D) (onto : p.range = ⊤) :
    Nat.card T = Nat.card p.ker * Nat.card D * Nat.card r.range := by
  rw [← r.ker.card_mul_index, ← p.ker.card_mul_index, index_ker, index_ker, onto, card_top]

private lemma card_along_symbols {ι A B H : Type} [Fintype ι] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup H] (d : A →+ B) (j : (ι → A) × d.ker →+ H) (onto : j.range = ⊤) :
    Nat.card A ^ (Fintype.card ι + 1) = Nat.card H * Nat.card d.range * Nat.card j.ker := by
  rw [pow_succ, ← card_eq_fintype_card, ← Nat.card_fun, ← d.ker.card_mul_index, ← mul_assoc,
    ← Nat.card_prod, ← j.ker.card_mul_index, index_ker, index_ker, onto, card_top, mul_rotate]

private lemma recover_symbol_factor {l : ℕ} [Fact l.Prime] {A B V : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup V] [Module (ZMod l) B] [Module (ZMod l) V]
    (β : A →+ B) (f : A →+ V) (vanishes : ∀ y : A, β y = 0 → f y = 0) :
    ∃ v : B →ₗ[ZMod l] V, ∀ y : A, v (β y) = f y := by
  have descent : β.rangeRestrict.ker ≤ f.ker := by
    simpa [ker_rangeRestrict, le_iff_mem_imp_mem] using vanishes
  let v₀ : β.range →+ V := liftOfSurjective _ β.rangeRestrict_surjective ⟨f, descent⟩
  obtain ⟨v, hv⟩ := LinearMap.exists_extend (p := β.range.toZModSubmodule l) (v₀.toZModLinearMap l)
  refine ⟨v, fun y ↦ ?_⟩
  have value : v (β y) = v₀ (β.rangeRestrict y) := LinearMap.congr_fun hv (β.rangeRestrict y)
  rw [value]
  exact liftOfRightInverse_comp_apply ..

private lemma sum_symbol_trace {ι D V A : Type} [Fintype ι] [Group D] [Fintype D]
    [AddCommGroup A] [AddCommGroup V]
    {l : ℕ} [Module (ZMod l) V] (W : Representation ℤ D V) (τ : V →+ V)
    (hτ : ∀ a : V, ∑ g, W g (τ (W g⁻¹ a)) = a)
    (ρ : Representation ℤ D A) (b : A → ι → ZMod l)
    (v : (ι × D → ZMod l) →ₗ[ZMod l] V) (f : A → V)
    (hv : ∀ y, v (fun θ : ι × D ↦ b (ρ θ.2 y) θ.1) = f y)
    (equivariance : ∀ g y, f (ρ g y) = W g (f y)) (y : A) :
    ∑ θ : ι × D, b (ρ θ.2 y) θ.1 • W θ.2⁻¹
      (∑ g, W g (τ (v (by classical exact Pi.single (θ.1, g) 1)))) = f y := by
  classical
  rw [← hτ (f y)]
  simp only [← equivariance]
  simp only [← hv, map_sum, smul_sum]
  conv_rhs => enter [2, g]; rw [congrArg v (pi_eq_sum_univ' (fun θ : ι × D ↦
    b (ρ θ.2 (ρ g⁻¹ y)) θ.1))]
  simp only [map_sum, ZMod.map_smul, ← sum_product']
  apply sum_nbij' (fun ((i, d), g) ↦ (d⁻¹ * g, i, g))
    (fun (h, i, g) ↦ ((i, g / h), g)) <;> simp

/-- Let V be finite, l-torsion, U-fixed, with Higman's property, z − n injective on V, and let U
fix zr/rⁿ whenever r^l is an N-unit and all φ_i fix r. Trivialised cocycles number at most
(#V)^{#ι+1}, exactly so if K is totally complex and z = n on μ_l. -/
lemma SplitPlaces.card_trivialised_of_isHigmanProjective {G K R ι} [Group G] [TopologicalSpace G]
  [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {l N :
  ℕ} [Fact l.Prime] [NeZero N] {V : DiscreteModule R G} {I U} (s : SplitPlaces l N I U ι) [Fintype
  ι] {z n} (x : V.FiniteKilledFixedInj l U z n) (h : V.IsHigmanProjective
  U.toOpenSubgroup.toSubgroup) (m : ∀ r, l • r ∈
  fixedSUnits N U → (∀ i, unitsRep (s.φ i) r = r) →
  unitsRep z r - n • r ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) :
  V.HasFewCocycles (PlaceAboveS N) I (card ι + 1) ∧ ((cycCharMod Ω l z).val = n →
      IsTotallyComplex K →
  Nat.card (V.trivialisedCocycles (PlaceAboveS N) I) = .card V ^ (card ι + 1)) := by
  obtain ⟨⟨_, Λ, u, v, w⟩, ⟨_, hV, t, i⟩, ⟨τ, hτ⟩, ⟨γ, hγ⟩⟩ := dirichlet_fixedSUnits G N U, x, h,
    Classical.skolem.1 (exists_isTameGeneratorFor G l <| s.isPlaceOver ·),
      AddCommGroup.zmodModule x.2.1
  let W := QuotientGroup.lift _ (actionRep ℤ _ V.ρ) (LinearMap.ext ∘ t ·)
  obtain ⟨⟨β₀, B, R, T⟩, o⟩ := s.power_residue_reciprocity γ hγ t, show ∀ g, ⇑(V.ρ g) = W g by tauto
  simp only [o, QuotientGroup.mk_inv, Quotient.out_eq, Prod.forall, Prod.exists,
    injective_iff_map_eq_zero, LinearMap.sub_apply, natCast_apply_eq_smul, sub_eq_zero] at hτ R T i
  let d := (d0 V.ρ).toAddMonoidHom
  let β := mk' (fun y (i, g) ↦ β₀ (fixedSUnitsRep N U g y) i) (by simp)
  let j : (ι → V) × d.ker →+ ((fixedSUnitsRep N U).prod (.trivial _ _ ℤ)).IntertwiningMap W :=
    mk' (fun (a, v)
    ↦ ⟨.coprod (∑ θ, .smulRight (.proj θ ∘ₗ β.toIntLinearMap) (W θ.2⁻¹ (a θ.1))) (.smulRight .id v),
    fun g ↦ by
      ext <;> simp only [LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_inr,
        Function.comp_apply, Representation.prod_apply_apply, Representation.trivial_apply,
        LinearMap.coprod_apply, LinearMap.coe_sum, LinearMap.coe_smulRight, LinearMap.coe_proj,
        coe_toIntLinearMap, mk'_apply, Function.eval, Finset.sum_apply, LinearMap.id_coe, id_eq,
        add_zero, map_sum, ZMod.map_smul, β, map_zero,
        one_smul, zero_add]
      · exact sum_equiv (.prodCongr 1 (.mulRight g)) _ _ (by simp)
      · exact g.inductionOn (sub_eq_zero.1 congr($(v.property) ·) |>.symm)⟩) fun _ _ ↦ by ext <;>
                                                                                            simp
  let r : V.trivialisedCocycles (PlaceAboveS N) I →+ j.ker := mk' (fun P ↦
    ⟨(P.val.2 ∘ γ, 0), by ext <;> simp [j, β, (R _ _ P.property).2]⟩) (by simp [Subtype.ext_iff])
  let f (P : r.ker) := @Quotient.lift _ _ (MulAction.orbitRel U.toOpenSubgroup.toSubgroup _)
      P.val.val.1 fun _ x ⟨g, e⟩ ↦ by
    simpa [← e, t, (R _ _ P.val.property).1 (congr($(P.property).val.1 ·))] using!
        (P.val.property.2.1 g
        x).symm
  have H P (g : G) y : W g (f P y) = f P ((g : _ ⧸ U.toOpenSubgroup.toSubgroup) • y) +
      P.val.val.2 g := y.inductionOn (P.val.property.2.1 g)
  let p : r.ker →+ d.range := mk' (fun P ↦
    ⟨P.val.val.2, ∑ x, W x (τ (W x⁻¹ (f P (x • ⟦Classical.ofNonempty⟧)))),
    funext fun g ↦ sub_eq_of_eq_add' ((map_sum ..).trans (hτ (P.val.val.2 g) ▸
    (sum_equiv (.mulLeft ↑g)
    _ _ (by simp [o, ← map_add, ← H, mul_smul])).trans sum_add_distrib))⟩) (by tauto)
  have hj x : x ∈ j.range := by
    have vanishes y (k : β y = 0) : x (y, 0) = 0 := by
      apply i
      obtain ⟨y, a⟩ := y
      obtain ⟨w, rfl⟩ := y.exists_nsmul (ne l)
      erw [← x.isIntertwining, ← map_nsmul, ← sub_eq_zero, ← map_sub,
        ← show l • inl (fixedSUnits N U) _ ⟨_, mem_sUnits_of_nsmul_mem ?e,
        m _ a fun i ↦ by simpa [β, B _ w] using congr((rootPowHom Ω l).val ($k
        (i, 1)))⟩ = _ - _ from Prod.ext (Subtype.ext ?e) rfl, map_nsmul, hV]
      rw [smul_sub, ← map_nsmul, smul_comm]
      rfl
    obtain ⟨v, hv⟩ := recover_symbol_factor (l := l) β
      (x.toAddMonoidHom.comp (inl (fixedSUnits N U) ℤ)) vanishes
    use ⟨fun i ↦ ∑ g, W g (τ (v (Pi.single (i, g) 1))), x (0, 1), by
      simp [d, o, ← x.isIntertwining]⟩
    ext <;> simp [j]
    have commute (g : G ⧸ U.toOpenSubgroup.toSubgroup) (y : fixedSUnits N U) :
        x (fixedSUnitsRep N U g y, 0) = W g (x (y, 0)) := by
      have h := Representation.IntertwiningMap.isIntertwining
        ((fixedSUnitsRep N U).prod (.trivial _ _ ℤ)) W x g (y, (0 : ℤ))
      simpa using h
    simpa only [β, AddMonoidHom.mk'_apply, map_sum] using
      sum_symbol_trace W τ hτ (fixedSUnitsRep N U) β₀ v (fun y ↦ x (y, 0)) hv commute _
  have := ofSurjective j hj
  have cardinality := (card_hom_lattice_eq_card_equivariant l hτ u v w).trans
    (@card_congr _ p.ker ⟨fun F ↦ ⟨⟨⟨⟨(F.val ⟦·⟧), 0⟩, by fun_prop, by simp [o,
                                                                         ← F.property]; tauto⟩,
      rfl⟩, rfl⟩, fun P ↦ ⟨f P, (·.inductionOn (by simp [H, Subtype.mk.inj P.property]))⟩,
      fun _ ↦ by ext ⟨⟩; rfl, by rintro ⟨⟨⟨⟨⟩⟩⟩, ⟨⟩⟩; rfl⟩)
  have onto : p.range = ⊤ := p.range_eq_top.2 fun ⟨_, m, rfl⟩ ↦
    ⟨⟨⟨⟨fun _ ↦ m, _⟩, (V.coboundary m).property.1,
      by simp +contextual [t _ (s.mem_and_conj_mem ..).1]⟩,
      by ext <;> simp [r, t, s.decompGroup_le (s.isPlaceOver _) (hγ _).1.1]⟩, rfl⟩
  rw [DiscreteModule.HasFewCocycles, card_along_cocycles r p onto, ← cardinality,
    card_along_symbols d j (j.range_eq_top.2 hj)]
  use ⟨mul_pos (mul_pos (@card_pos _ ⟨0, by simp⟩ _) card_pos) card_pos,
    by grw [r.range.card_le_card_addGroup, Finite.card_subtype_le]⟩, fun c _ ↦ ?_
  erw [r.range_eq_top.2, card_top, Nat.card_congr (.subtypeUnivEquiv fun x y h ↦ i _ ?_)]
  · obtain ⟨k, _, e⟩ := (torsion_int.le h).exists_nsmul_eq_zero
    have := of_pos ‹_›
    erw [← x.isIntertwining, ← cast_smul_eq_nsmul (ZMod l), ← c, cycCharMod_eq_of_dvd ⟨k, rfl⟩
      zmod_eq_natCast_val, cast_smul_eq_nsmul, ← map_nsmul]
    apply congrArg
    ext
    · exact cycCharMod_spec z (by simpa [pow_mul'] using congr($(e).1.val.toMul.val ^ l))
    · simp [by simpa [ne] using congr($(e).2)]
  · intro ⟨⟨a, v⟩, e⟩
    obtain ⟨⟨⟩, c⟩ := by simpa [j] using congr($e (0, 1)), Module.finBasis (ZMod l) V
    have symbols (y : fixedSUnits N U) :
        ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup, β y θ • W θ.2⁻¹ (a θ.1) = 0 := by
      have point := DFunLike.congr_fun e (y, (0 : ℤ))
      change LinearMap.coprod
        (∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup, LinearMap.smulRight
          (LinearMap.proj θ ∘ₗ β.toIntLinearMap) (W θ.2⁻¹ (a θ.1)))
        (LinearMap.smulRight LinearMap.id (0 : V)) (y, (0 : ℤ)) = 0 at point
      simpa only [LinearMap.coprod_apply, Prod.fst, Prod.snd, LinearMap.sum_apply,
        LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        AddMonoidHom.coe_toIntLinearMap, LinearMap.id_apply, zero_smul, add_zero] using point
    have coordinates k (y : fixedSUnits N U) :
        ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup, β y θ * c.repr (τ (W θ.2⁻¹ (a θ.1))) k = 0 := by
      exact coordinate_sum_eq_zero c τ (β y) (fun θ ↦ W θ.2⁻¹ (a θ.1)) (symbols y) k
    choose P Q hP m using fun k ↦ T (isTotallyComplex_of_algebra K _) _
      (coordinates k) (c k)
    exact ⟨∑ j, ⟨_, hP j⟩, by simp [r, Prod.snd_sum, m, sum_comm, ← map_sum, hτ]⟩

end GRH
