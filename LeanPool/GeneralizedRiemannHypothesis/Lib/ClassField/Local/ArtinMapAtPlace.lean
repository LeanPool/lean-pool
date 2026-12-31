/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.Places.AdeleNorm
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.LocalDuality.RealPlaceSymbols

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Local class field theory, covering the invariant of the Brauer group, the Artin
map, norms and the tame symbol. It is proved here for henselian fields such as fixed fields of
decomposition groups, and the norm index in prime degree comes from Tate's lemma on the Herbrand
quotient. The Artin map sends uniformisers to geometric Frobenii. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

This file: Local Artin map: norm functoriality, density, units to inertia, tame symbol, tame
generator. -/

@[expose] public section

namespace GRH

attribute [-simp] map_smul one_apply


open Filter WithZero Units Module LinearMap  Subgroup DFunLike QZChar IsProGalois Valued
variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-- For a finite place w of a number field K and n ≠ 0, every subgroup T of K_w^× that contains all
n-th powers is open. -/
lemma isOpen_of_forall_pow_mem {n} (hn : n ≠ 0) {T : Subgroup (LocField w)ˣ} (h : ∀ y, y ^ n ∈ T) :
    T.IsOpen := let := toNontriviallyNormedField (LocField w) _
  T.isOpen_of_mem_nhds ((nhds _).sets_of_superset (continuous_val.tendsto (1 ^ n)
      (((hasStrictDerivAt_pow
  ..).map_nhds_eq (by simpa)).ge range_mem_map)) fun x ⟨y, e⟩ ↦ (ext e).subst (h (x.ofPow y hn e)))

/-- Every homomorphism from K_w^× to the topological abelianisation of a profinite group is
continuous. -/
lemma continuous_hom_locField_units [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TotallyDisconnectedSpace Γ] (f : (LocField w)ˣ →* TopologicalAbelianization Γ) : Continuous f :=
  continuous_iff_isOpen_ker.2 fun χ ↦
  isOpen_of_forall_pow_mem (quotient_finite_of_isOpen _ ((continuous_abelianLift χ).isOpen_preimage
      {1} ⟨⟩)
  ).card_pos.ne' (f.map_pow · _ ▸ (abelianLift χ).ker.pow_index_mem _)

variable [Algebra K Ω]

/-- The union of the inertia groups in Gal(Ω/K) of all valuation subrings of Ω lying over a
prime of the set S of primes of K. -/
def inertiaAbove (S : Set (FinPlace K)) :=
  {g | ∃ v ∈ S, ∃ A : ClosurePlace, IsPlaceOver A v ∧ g ∈ inertiaGroup Gal(Ω/K) A}

namespace IsPlaceOver

variable [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] {A : ClosurePlace} (h : IsPlaceOver A w)

include h

/-- For A over w and an embedding of Ω in ℚBar_p inducing A, f = `localArtin` satisfies χ(f
x) = −inv(χ, x): on K_w^× for the invariant of K_w, and on K^× for the invariant of the
decomposition field of A. -/
lemma isLocalArtin_localArtin {p} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)] {j}
    (F : IsCompletionEmb w p Γ A j) : let f := localArtin Γ A w
  IsLocalArtin _ (LocField w) (intQpBar p) f ∧
    IsLocalArtin _ (fixedFieldOf (decompGroup Γ A)) A
        (f.comp (map (algebraMap K _).toMonoidHom)) := by
  obtain ⟨⟨L⟩, ⟨f, e⟩, π, hπ, u⟩ := h.decompGroup_spec Γ, exists_hom_abelianLift_eq (((-cyclicClass
    _).compr₂ (AddEquiv.ofBijective _ F.classOfInv_bijective).symm.toAddMonoidHom).flip.comp
    (DiscreteUnits.ofBase (K := LocField w) ..)), h.exists_uniformiser Γ
  suffices _ from have G := @Classical.epsilon_spec _ (IsLocalArtin _ _ A <| .comp · _) ⟨f, this⟩
    ⟨by simp [IsLocalArtin, e, (continuous_hom_locField_units (localArtin ..)).ext_on
      ((w.denseRange_algebraMap K).preimage isOpenMap_val) (continuous_hom_locField_units f) fun y
      ⟨x, e⟩ ↦ abelianization_ext (L.isClassOfInv_classOfInv.1 <| by
      erw [← ext (u := .map _ (mk0 x (by grind [ne_zero]))) e, G ·, this])], G⟩
  refine fun χ x ↦ (L.classOfInv_bijective.2 _).rec fun s t ↦
    .trans (congrArg _ (F.isClassOfInv_classOfInv.1 ?_)) t
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_comp, Function.comp_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp, AddMonoidHom.flip_apply,
    AddMonoidHom.compr₂_apply, AddMonoidHom.neg_apply, AddMonoidHom.coe_ofClass, map_neg,
    ofAdd_neg, toAdd_inv, toAdd_ofAdd, AddEquiv.ofBijective_apply_symm_apply,
    ← one_nsmul s ▸ L.pairMapH2_classOfInv (L' := F.toIsLocalGalois) (f := 1) (.id _) j F.comap_eq
    F.equivariant ⟨u.ordRat_eq_one L, (congrArg _ (ext (F.map_algebraMap π))).trans
    ((F.isUniformiser_iff.2 (hπ ▸ v_algebraMap_eq_valuation _)).ordRat_eq_one F.toIsLocalGalois
    (π := π.map _))⟩ (by bound [F.residueCard_eq]) s, neg_inj, e, t]
  exact congr(⟦$(by ext; simp [F.map_algebraMap])⟧)

/-- Let A lie over w in K, j: Ω → Ω extend k → K. If jg = g'j and Art_w y = g', the local norm of y
has symbol g. If ker χ consists of the g admitting such g', χ(Art x) = 0 makes x a local norm from
K_w.

Known result: Local class field theory: invariant of the Brauer group, Artin map, norms, tame
symbol. -/
lemma localArtin_adeleNorm {Γ' k : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k]
  [EmbeddedNumberField k] [MulSemiringAction Γ' Ω] [IsProGalois Γ' k Ω] [Algebra k K] (ψ : Γ →* Γ')
  (j : Ω →+* Ω := 1) (hψ : ∀ g x, j (ψ g • x) = g • j x := by tauto) (hj : ∀ x, j (algebraMap k Ω
  x) = algebraMap K Ω (algebraMap k K x) := by simp) : (∀ {y} {g : decompGroup Γ A}, localArtin Γ A
  w y = g → localArtin Γ' (A.comap j) _ (localNorm k w y) = (⟨_, decompGroup.map hψ g.property⟩ :
  decompGroup ..)) ∧ ∀ {χ x}, (∀ g' : decompGroup Γ' (A.comap j), χ.val g' = 0 ↔ ∃ g : decompGroup Γ
  A, ψ g = g') → abelianLift χ (localArtin Γ' _ _ x) = 1 → ∃ y, localNorm k w y = x := by
  set u := w.below k
  algebraize [locMap _ (refl u), evalAt u, (locMap _ rfl).comp (evalAt u)]
  let evaluation : _ →ₐ[𝔸f k] _ := { toRingHom := evalAt w, commutes' := by aesop }
  let π := evaluation.toLinearMap.liftBaseChange (LocField u)
  let ε := π.quotKerEquivOfSurjective (⟨1 ⊗ₜ singleAdele w ·, by aesop⟩)
  have N {y} : localNorm k w y = y.map (Algebra.norm (LocField u)) :=
    let M := (mulLeft (𝔸f k) (locIdele w y).val).baseChange (LocField u)
    have : ∀ x ∈ π.ker, M x = x := (TensorProduct.mk_surjective _ _ _
      (⟨singleAdele u ·, dite_eq_left
      rfl⟩)).forall.2 fun z h ↦ congr(1 ⊗ₜ $(ext_iff.2 ((and_forall_ne w).1 (by aesop))))
    ext ((det_baseChange _).symm.trans ((det_conj _ ε.symm).subst (by
    erw [M.det_eq_det_mul_det π.ker (by aesop_cat), (by bound : M.restrict _ = 1)]
    simp only [map_one, one_mul, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
      AlgHom.toRingHom_toMonoidHom, MonoidHom.coe_ofClass, Algebra.coe_lmul_eq_mul,
      LinearEquiv.symm_symm]
    congr with
    exact ε.eq_symm_apply.2 (by aesop : π (1 ⊗ₜ _) = _ * π (1 ⊗ₜ _)))))
  obtain ⟨_, _, _, a, i, ⟨F⟩⟩ := Finite.equiv ε, h.exists_isCompletionEmb Γ
  algebraize [a.algebraMap.comp (locMap _ (refl u))]
  obtain ⟨_, ⟨f⟩⟩ := F.toIsLocalGalois.toIsProGalois, nonempty_isCompletionEmb_of_isPadicAt Γ' (v :=
    u) (i.comp j) ⟨F.continuous.comp (by fun_prop), congr(($(F.valRingBelow_eq)).comap _).trans
    (by ext; apply v_locMap_le_one), congr(($F.comap_eq).comap j),
    by simp_all [F.map_algebraMap, ← locMap_algebraMap]; tauto⟩
  obtain ⟨_, ⟨φ, hφ⟩, E, -⟩ := f.toIsLocalGalois.toIsProGalois, exists_galois_restrict _ (G :=
    f.toIsLocalGalois.toIsProGalois) (decompGroup Γ A) (.id _) fun g _ ↦
        smul_algebraMap g (_ : LocField w),
    isLocalArtin_localArtin (by simp [hj ·, ← h _, u, val_comap_lt_one]) f
  have o := Fact.mk (φ.coe_range ▸ (isOpenEmbedding_galois_restrict _ hφ).isOpen_range)
  have := of_fixingSubgroup_eq (isClosedEmbedding_galois_restrict _ hφ).2.1.symm
  simp_rw [fun g : decompGroup Γ A ↦ show ψ g =
      φ g from (IsGaloisGroup.faithful k).eq_of_smul_eq_smul fun _ ↦
    j.injective (i.injective (by erw [hψ, F.equivariant, f.equivariant, ← hφ]; rfl))]
  use fun hy ↦ abelianization_ext fun χ ↦ f.isClassOfInv_classOfInv.1 ?_, fun h hx ↦
    ((cyclicClass_eq_zero_iff_norm (J := (ext (by simpa using! h) : QZChar.ker _ =
    φ.range) ▸ this) _).1 (neg_eq_zero.1 (E .. ▸ hx ▸ map_zero _))).imp fun _ ↦ N.trans
  obtain ⟨⟨_, ⟨⟨_, _, ⟨⟨b, q, _⟩⟩⟩⟩⟩, P⟩ := f.of_finite ⟨_, o.out⟩ _,
    (f.isUniformiser_iff.2 (v_uniformizer _)).ordRat_eq_one f.toIsLocalGalois
  choose r s using f.exists_resH2_classOfInv_eq ⟨_, o.out⟩
  erw [N, E, DiscreteModule.cyclicClass_corestrictH0 _ χ _ (corestrictH0_ofBase_eq_norm ..) _ (s _),
    ← map_nsmul, ← map_neg, f.isClassOfInv_classOfInv.1.eq_iff,
    ← F.isClassOfInv_classOfInv.1.eq_iff, map_neg, ← (b ▸ f.pairMapH2_classOfInv φ (.id _) rfl hφ
    ⟨P, by simp [*]⟩ q :), (Quot.ind (by bound) : ∀ x y, (unitsModule _).resH2 _ x = y →
    pairMapH2 φ _ _ x = pairMapH2 ⟨φ.rangeRestrict, φ.continuous_toFun.subtype_mk _⟩ .id _ y) _ _
    (s _),
    ← (h.isLocalArtin_localArtin F).1 (comap φ _), hy]; bound

/-- For A lying over w, the local Artin map from K_w^× to the abelianised decomposition group of A
has dense image. -/
lemma denseRange_localArtin :
  DenseRange (localArtin Γ A w) := have ⟨p, _, _, _, ⟨F⟩⟩ := h.exists_isCompletionEmb Γ
  Quot.ind (mem_of_forall_abelianLift (MonoidHom.range _).isClosed_topologicalClosure _ fun χ H ↦
    char_eq_zero_of_cyclicClass_eq_zero
    (by simpa [H _ (subset_closure ⟨_, rfl⟩)] using (h.isLocalArtin_localArtin F).1 χ) ·)

/-- For A lying over w and a uniformiser x of K_w, the local Artin symbol of x is the class of s⁻¹
for some arithmetic Frobenius s in the decomposition group of A. -/
lemma exists_frob_inv_eq_localArtin {x} (hx : v x.val = exp (-1)) : ∃ s : decompGroup Γ A, IsFrob A
  w.q s.val ∧ localArtin Γ A w x = s⁻¹ := (h.exists_isCompletionEmb Γ).elim fun _ ⟨_, _, _, ⟨F⟩⟩ ↦
  ((h.isLocalArtin_localArtin F).1.exists_frob_of_isUniformiser (F.isUniformiser_iff.2 hx)).imp
  fun _ ↦ .imp_left (F.residueCard_eq ▸ F.comap_eq ▸ ·.map F.equivariant)

/-- The local Artin map sends units into inertia: for A over w and a unit x of K_w, the Artin image
of x is the class of an element of the inertia group of A. -/
lemma exists_inertia_eq_localArtin {x} (hx : v x.val = 1) : ∃ s : decompGroup Γ A,
    ↑s ∈ inertiaGroup Γ
  A ∧ localArtin Γ A w x = s := (h.exists_frob_inv_eq_localArtin (v_uniformizer w)).rec fun φ H ↦
  (h.exists_frob_inv_eq_localArtin (x := x * uniformizer w) (by simpa)).imp'
  (·⁻¹ * φ) (by simp_all [← eq_div_iff_mul_eq', IsFrob.inv_mul _ H.1])

/-- For A lying over w, if s in the decomposition group acts on residues as the (N w)^n-th
power, n ≥ 0, then its class is the local Artin symbol of some x ∈ K_w^× of order −n. -/
lemma exists_localArtin_eq {q g} (hs : IsFrob A q g⁻¹) (n : ℕ) (e : q = w.q ^ n := by simp) : ∃ x,
    v x.val = exp (-↑n) ∧ localArtin Γ A w x = ⟦⟨g, inv_mem_iff.1 hs.1⟩⟧ := by
  obtain ⟨⟨_, ⟨q⟩⟩, φ, hφ, H⟩ := h.decompGroup_spec Γ,
    h.exists_frob_inv_eq_localArtin (Γ := Γ) (v_uniformizer w)
  exact (mem_of_forall_abelianLift (H := .map _ (.map _ _)) ((isCompact_idelesUnitOff_empty.image
    (by fun_prop)).image (continuous_hom_locField_units _)).isClosed ⟦⟨_, inv_mem hs.1⟩ * φ ^ n⟧
    fun χ hχ ↦ have ⟨ψ, ⟨hψ, k⟩, _⟩ := existsUnique_unramified_char (q ▸ hφ) _
    (h.denseRange_localArtin.eq fun x ↦ (mul_mem_cancel_right (zpow_mem (by simpa [H] :
      uniformizer w ∈ ((abelianLift ψ).eqLocus _).comap _) (v x.val).log)).1
      (.trans ((h.exists_inertia_eq_localArtin (by simp [exp_neg, -inv_exp])).rec fun t a ↦ a.2 ▸ hψ
        t a.1) (hχ _ ⟨_,
      ⟨_, locIdele_mem_idelesUnitOff (by simp [exp_neg, -inv_exp]), ideleAt_locIdele ..⟩,
      rfl⟩).symm)) _ ▸
    hψ _ (hs.inv_mul (e ▸ hφ.pow n))).imp' (· * uniformizer w ^ n) (by aesop)

/-- For A lying over w, if the local Artin symbol of x is the class of g in the abelianised
decomposition group of A, then `artinAt` sends x to the class of g in the abelianisation of Γ. -/
lemma artinAt_eq_of_localArtin_eq {x} {g : decompGroup Γ A} (hg : localArtin Γ A w x = g) :
  artinAt Γ w x = g := by
  choose t e using h.exists_smul Γ w.isPlaceOver_placeOver
  rw! [artinAt, ← e, smul_eq_comap]
  exact .trans (by exact congrArg _ (.trans (congrArg _ (Units.ext (by
    simpa [finAdeleIncl] using! congr($(adeleNorm_finAdeleIncl K K (locIdele w x)) w).symm)))
    ((h.localArtin_adeleNorm
    (MulAut.conj t).toMonoidHom _ (by simp [mul_smul])).1 hg))) (mul_inv_cancel_comm ↑t _)

lemma abelianLift_artinAt χ x : abelianLift χ (artinAt Γ w x) =
  abelianLift (comap (subgroupIncl _) χ) (localArtin Γ A w x) :=
  (Quot.exists_rep _).rec fun _ e ↦ (h.artinAt_eq_of_localArtin_eq e.symm).substr (e ▸ rfl)

lemma abelianLift_artinAt_principal χ x : classOfInv _ (fixedFieldOf (decompGroup Γ A)) A
  (abelianLift χ (artinAt Γ w (ideleAt w (principalIdele x)))).toAdd = -(unitsModule Γ).resH2
  (decompGroup Γ A) (cyclicClass _ χ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) :=
  (h.exists_isCompletionEmb Γ).rec fun _ ⟨_, _, _, ⟨F⟩⟩ ↦
  h.abelianLift_artinAt χ _ ▸ (h.isLocalArtin_localArtin F).2 ..

lemma abelianLift_artinAt_eq_one_iff {χ x} : abelianLift χ (artinAt Γ w
  (ideleAt w (principalIdele x))) = 1 ↔ (unitsModule Γ).resH2 (decompGroup Γ A) (cyclicClass _ χ
  (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0 := (map_eq_zero_iff _ (h.decompGroup_spec
  Γ).1.isClassOfInv_classOfInv.1).symm.trans (h.abelianLift_artinAt_principal χ x ▸ neg_eq_zero)

open Valuation

attribute [-simp] GRH.valuation_intQpBar_lt_one_iff in
/-- Tame symbol: let π ∈ K be a uniformiser at A over w, y^(N w − 1) = π, and u a unit of K_w with
local Artin symbol s. Then for x ∈ K, u ≡ x at w iff sy/y ≡ x at A. -/
lemma localArtin_tame_symbol {π} (hπ : IsUniformiser A π) {s : decompGroup Γ A} {u} (hu :
  v u.val = 1) (e : localArtin Γ A w u = s) {y} (hy : y ^ (w.q - 1) = algebraMap K Ω π) {x} :
  v (u.val - algebraMap K _ x) < 1 ↔ A.valuation (s.val • y / y - algebraMap K Ω x) < 1 := by
  obtain ⟨a, p, _, b, j, ⟨F⟩⟩ := v_algebraMap_eq_valuation π ▸ h.isUniformiser_iff.1 hπ,
    h.exists_isCompletionEmb Γ
  obtain ⟨_, hF, q, hv, rfl, d⟩ := F.toIsLocalGalois.toIsProGalois, (h.isLocalArtin_localArtin F).1,
      F.residueCard_eq,
    map_one_sub_of_lt _ (F.residueCard_eq ▸ valuation_residueCard_lt_one), F.comap_eq,
    (isEquiv_iff_valuationSubring ..).2 F.valRingBelow_eq
  refine ((((intQpBar p).valuation.ltAddSubgroup 1).add_mem_cancel_left (x :=
      j (s.val • y / y) - b.algebraMap
    u.val) ?_).trans d.lt_one_iff_lt_one).symm.trans (by simp [F.map_algebraMap, val_comap_lt_one])
  let ϖ := mk0 _ (ne_zero_of_map (a ▸ exp_ne_zero))
  apply_fun j at hy
  have positive : 0 < w.q := (card_ResField (w := w)) ▸ Nat.card_pos (α := ResField w)
  obtain ⟨n, hq⟩ := Nat.exists_eq_add_one.mpr positive
  have hv' : (intQpBar p).valuation (n : PadicAlgCl p) = 1 := by
    simpa [hq] using hv
  simp only [hq, Nat.add_sub_cancel, map_pow, F.map_algebraMap] at hy
  obtain ⟨⟨_, n0⟩, φ, ⟨hφ⟩⟩ := ne_zero_of_tame_root (π := ϖ) hv' hy,
    hF.exists_frob_of_isUniformiser (π := ϖ) (F.isUniformiser_iff.2 a)
  have e : ∀ g, cycCharMod _ n g = 1 := (F.frobenius_spec.2.1 hφ).eq
    (by simp_all [cycCharMod_of_mem_inertiaGroup _ hv', hφ.cycCharMod_eq,
    ← val_inj]) (.of_isOpen_ker _ isOpen_ker_cycCharMod.out)
  choose a f ha hf using
    (exists_kummer_cocycle e <| DiscreteUnits.ofBase (K := LocField w) _ _ <| .ofMul ·)
  have := (kummer_cup_eq_neg_cyclicClass (ha u) (f ϖ) _ ?_).symm.trans ((cupProduct_flip (W :=
    unitsModule _) (M := .of (.trivial ..)) (.compr₂ .mul (rootPowHom _ n).val) ?_ (f ϖ)
        (f u)).trans
    (neg_inj.2 (kummer_cup_eq_neg_cyclicClass (ha ϖ) (f u) _ ?_)))
  · simp_all only [Nat.cast_add, Nat.cast_one, sub_add_cancel_right, Valuation.map_neg,
      lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, ne_eq, map_eq_zero,
      QuotientGroup.mk_inv, DiscreteUnits.ext_iff, toMul_nsmul, val_pow_eq_pow_val,
      DiscreteUnits.val_ofBase, toMul_ofMul, toMul_sub, val_div_eq_div_val,
      DiscreteUnits.val_unitsRep, Additive.forall, AddMonoidHom.coe_mk,
      AddMonoidHom.coe_toIntLinearMap, ContinuousMonoidHom.coe_id, CompTriple.comp_eq,
      ZeroHom.coe_mk, ← hF _, abelianLift_mk, Function.comp_apply, toAdd_ofAdd,
      _root_.map_inv, toAdd_inv, _root_.map_neg, neg_neg, F.isClassOfInv_classOfInv.1.eq_iff,
      QZ.ofZMod_injective.eq_iff, map_div₀, mem_ltAddSubgroup_iff, val_one, gt_iff_lt]
    simp [← d.eq_one_iff_eq_one, ← ha, n0.out] at hu
    erw [F.equivariant, ← hf ϖ (.mk0 _ (by simpa)) hy, this, hf _ _ (ha _)]
    simpa [div_sub', pow_succ', *] using hφ.2 _ hu.le
  · simp_all only [Nat.cast_add, Nat.cast_one, sub_add_cancel_right, Valuation.map_neg,
      lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, ne_eq, map_eq_zero,
      QuotientGroup.mk_inv, DiscreteUnits.ext_iff, toMul_nsmul, val_pow_eq_pow_val,
      DiscreteUnits.val_ofBase, toMul_ofMul, toMul_sub, val_div_eq_div_val,
      DiscreteUnits.val_unitsRep, Additive.forall, Representation.trivial_apply,
      AddMonoidHom.flip_apply, AddMonoidHom.compr₂_apply, AddMonoidHom.coe_mul,
      AddMonoidHom.coe_mulLeft, mul_comm, AddMonoidHom.mk'_apply, ← hf _ _ (ha _), ←
      map_nsmul, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id_eq, implies_true]
  · simp_all only [Nat.cast_add, Nat.cast_one, sub_add_cancel_right, Valuation.map_neg,
      lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, ne_eq, map_eq_zero,
      QuotientGroup.mk_inv, DiscreteUnits.ext_iff, toMul_nsmul, val_pow_eq_pow_val,
      DiscreteUnits.val_ofBase, toMul_ofMul, toMul_sub, val_div_eq_div_val,
      DiscreteUnits.val_unitsRep, Additive.forall, Representation.trivial_apply,
      AddMonoidHom.compr₂_apply, AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft, ←
      map_cycCharMod_mul, val_one, mul_comm, mul_one, implies_true]
  · simp_all only [Nat.cast_add, Nat.cast_one, sub_add_cancel_right, Valuation.map_neg,
      lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, ne_eq, map_eq_zero,
      QuotientGroup.mk_inv, DiscreteUnits.ext_iff, toMul_nsmul, val_pow_eq_pow_val,
      DiscreteUnits.val_ofBase, toMul_ofMul, toMul_sub, val_div_eq_div_val,
      DiscreteUnits.val_unitsRep, Additive.forall, Representation.trivial_apply,
      AddMonoidHom.compr₂_apply, AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft,
      AddMonoidHom.mk'_apply, mul_comm, ← hf _ _ (ha _), ← map_nsmul, nsmul_eq_mul,
      ZMod.natCast_val, ZMod.cast_id', id_eq, implies_true]

end IsPlaceOver

namespace IsPlaceOver

open Valuation

variable {A : ClosurePlace} (h : IsPlaceOver A w) [IsGalois K Ω]

include h

/-- A tame generator exists: for A over w, some γ in the inertia group has, for every n prime to w,
a uniformiser π ∈ K and y with yⁿ = π and γy/y a primitive n-th root of unity. -/
lemma exists_tameGenerator : ∃ γ : inertiaGroup Gal(Ω/K) A, ∀ n : ℕ, A.valuation n = 1 → ∃ π : Kˣ,
  ∃ y, IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n := by
  obtain ⟨⟨G⟩, π, a, u⟩ := h.decompGroup_spec Gal(Ω/K), h.exists_uniformiser Gal(Ω/K)
  choose y O using fun n : {n : ℕ // A n = 1} ↦ (@IsAIC.exists_pow_eq _ _ _ _ ⟨by aesop⟩
    (algebraMap K Ω π)).imp fun _ h ↦ And.intro h (ne_zero_of_tame_root n.property h)
  exact (isClosed_inertiaGroup.isCompact.inter_iInter_nonempty _ (fun n ↦ isClosed_setOf_smul (y n)
    ((IsPrimitiveRoot · n) ∘ (· / y n))) fun T ↦ (O ⟨T.prod (↑), by simp_all [T.prod_eq_one]⟩).rec
    fun Y ⟨_, n⟩ ↦ HasEnoughRootsOfUnity.prim.rec fun ζ hζ ↦ (G.exists_inertia_smul_eq_of_pow_eq u
    n.pos Y ((mul_pow ζ ..).trans (hζ.pow_eq_one ▸ one_mul _))).rec fun s ⟨e, _⟩ ↦ ⟨s,
    e, by simp_all [fun p h ↦ show s.val _ = _ from smul_root_eq_ratio_mul e p.property (by
    rwa [← pow_mul,
    T.prod_erase_mul _ h]) (O p).1, mul_pow, hζ.pow n.pos, T.prod_erase_mul]⟩).elim fun g ⟨H, _⟩ ↦
    ⟨⟨g, H⟩, (⟨π, y ⟨·, ·⟩, by simp_all [h.isUniformiser_iff]⟩)⟩

/-- A chosen generator of tame inertia at the place A above w, as an element of the inertia
group. -/
noncomputable def tameGenerator := h.exists_tameGenerator.choose

/-- Let n be prime to w and f a homomorphism on Gal(Ω/K), trivial near 1 in inertia, with fⁿ = 1 on
inertia. For s in inertia, f(s) is a power of f at the chosen tame generator, and f(φsφ⁻¹) = f(s)^q
for a q-Frobenius φ. -/
lemma tame_inertia {P} [Monoid P] (f : Gal(Ω/K) →* P) (hf : ∀ᶠ g in nhds 1, g ∈ inertiaGroup _ A →
  f g = 1) {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup _ A, f g ^ n = 1) (s :
  inertiaGroup Gal(Ω/K) A) : (∃ i, f s = f h.tameGenerator ^ i) ∧ ∀ q φ, IsFrob A q φ →
  f (φ * s * φ⁻¹) = f s ^ q := (h.exists_tameGenerator.choose_spec n hn).rec fun π ⟨y, u, e,
  p⟩ ↦ have H (g : inertiaGroup ..) := ((h.decompGroup_spec _).1.tame_inertia ((h.decompGroup_spec
    _).2.2 u) hn e ((f.domRestrict _).domRestrict _) (isOpen_of_mem_nhds _
    ((nhds _).sets_of_superset
  (continuous_subtypeVal.subtypeVal.tendsto 1 hf) (by aesop_cat))) (by bound)).2 ⟨⟨_, g.property.1⟩,
  g.property⟩
  ⟨(H _).1 p ⟨⟨_, s.property.1⟩, s.property⟩, fun q φ a ↦ ((H s).2 q ⟨φ, a.1⟩ a).2⟩

/-- For A above w, there is a unit u of K_w whose local Artin image is the class of the chosen tame
generator of inertia and whose residue generates the multiplicative group of the residue field. -/
lemma exists_localArtin_eq_tameGenerator : ∃ u a, localArtin _ A w u =
    ⟦⟨_, h.tameGenerator.property.1⟩⟧ ∧
  (∀ z, z ∈ zpowers ((LocInt w).unitGroupToResidueFieldUnits ⟨u, a⟩)) ∧ v u.val = 1 := by
  have ⟨g, hg, e⟩ := h.exists_localArtin_eq (inv_mem h.tameGenerator.property) 0
  have positive : 0 < w.q := (card_ResField (w := w)) ▸ Nat.card_pos (α := ResField w)
  have unit : A.valuation ((w.q - 1 : ℕ) : Ω) = 1 := by
    rw [Nat.cast_sub positive, ← neg_sub, Valuation.map_neg]
    exact map_one_sub_of_lt _ h.valuation_q_lt_one
  have ⟨π, y, u, Y, p⟩ := h.exists_tameGenerator.choose_spec (w.q - 1) unit
  use g, (mem_unitGroup_iff ..).2 hg, e, (eq_top_iff' _).1 (eq_top_of_le_card _ (by
    erw [Nat.card_zpowers, Nat.card_units, card_ResField]
    exact let r := _;
    Nat.le_of_dvd (orderOf_pos r) (p.dvd_of_pow_eq_one _ ((eq_of_val_sub_lt_one unit (by rw
        [pow_right_comm, p.pow_eq_one, one_pow]) (by simp)
        (inertia_pow_smul_div h.tameGenerator.property unit Y _ ▸ (h.localArtin_tame_symbol u
      (by aesop) (e ▸ map_pow ..) Y).1 (residue_eq_iff_valuation_sub_lt_one.1 (val_inj.2
      (pow_orderOf_eq_one r))))).trans (map_one _))))), hg

end IsPlaceOver

end GRH
