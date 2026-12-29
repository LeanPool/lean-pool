/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Cartan.ProjectiveModules
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.GaloisCohomology.CyclicNorm
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.Places.TameInertia
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.Places.DecompositionLocal

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles
(known result; see Lib.ClassField.LocalDuality.CrystallineDuality).

Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
(known result; see Lib.ClassField.Local.ArtinMapAtPlace).

This file: Invariant map Br(k) ≅ Q/Z of a henselian local field and its functoriality. Number of
Kummer cocycles; finiteness of local 1-cocycles of finite modules. The local Artin map sends
uniformisers to geometric Frobenius elements. Order bound for orthogonal cocycle groups, the
inequality for local Tate duality. Complex conjugations; symbol of a totally positive element dies
keeping real places real. -/

@[expose] public section

namespace GRH

namespace IsLocalGalois

open Function DiscreteModule Subgroup QZChar QuotientGroup QZ  DiscreteUnits AddMonoidHom
variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] (V : OpenSubgroup Γ) {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

attribute [-simp] map_smul

/-- Over a local field k, let V be open normal in Γ and β in H²(Γ, Ω^×) die on V, with nβ = 0 only
for n divisible by [Γ : V]. Then every class that dies on V is a multiple of β. -/
lemma mem_zmultiples_of_resH2_eq_zero [V.Normal] {β x} (b : (unitsModule Γ).resH2 V β = 0) (H : ∀ n,
    n • β = 0 → V.index ∣ n) (a : resH2 _ V x = 0) : x ∈ AddSubgroup.zmultiples β := by
  wlog h : Fact V.index.Prime
  · exact mem_of_prime_step _ a fun U W _ hU v hl s m e ↦
     let V' := (V.comap _ (subgroupIncl U).continuous_toFun).comap _
         (subgroupIncl W).continuous_toFun
     (this W (L := (of_finite _).1) ((map_nsmul ..).trans (index_smul_eq_zero_of_resH2 V'
       (resH2_swap congr(resH2 _ _ $(resH2_swap (congrArg _ b)))))) (fun n h ↦ by
     erw [← mul_dvd_mul_iff_left (a := V'.index * U.index) (by simp), mul_right_comm,
       relIndex_mul_index v, relIndex_mul_index hU, mul_right_comm]
     apply H; simpa [mul_nsmul] using index_smul_eq_zero_of_resH2 U (by simpa)) e ⟨hl⟩).elim fun j
       e ↦ ⟨s + j • V'.index • β, by bound, by simpa [← sub_sub] using! e.symm⟩
  obtain ⟨⟨F⟩, ⟨⟩, ψ, rfl⟩ := of_finite V, V,
    exists_ker_eq_of_isCyclic V (isCyclic_of_prime_card (hp := h) rfl)
  rw [(cyclicClass_spec ψ).1] at *
  obtain ⟨⟨y, rfl⟩, ⟨x, rfl⟩, e⟩ := b, a,
    cokerKerIndex_local_units F (ker ψ).index topEquiv.toAdditive
  let f := lift (map _ ⊤) ((cyclicClass _ ψ).comp (ofBase Γ Ω)).toMultiplicativeRight fun _ ⟨_, _,
    e⟩ ↦ (cyclicClass_eq_zero_iff_norm _).2 ⟨_, e⟩
  exact (f.map_zpowers y).le ⟨x, mem_zpowers_of_prime_card (hp := h) (pow_left_injective
    h.out.pred_pos.ne' (by qify; erw [← mul_left_inj' e.1, ← index, ← relIndex_top_right,
    tate_index_formula_norm (index _)] <;> simp [*, finrank_fixedFieldOf,
    Ne, ↓cokerKerIndex_local_units L _ topEquiv.toAdditive, mul_pow, ← mul_assoc,
    pow_sub_one_mul NeZero.out])) (h.out.not_dvd_one <| H 1 <| by simpa using! congrArg f ·), rfl⟩

private lemma index_dvd_ordRat_of_cyclicClass_eq_zero {χ : QZChar Γ}
    (unramified : inertiaGroup Γ A ≤ QZChar.ker χ) (w : (unitsModule Γ).H0) (n : ℤ)
    (order : ordRat k A w.val = n) (zero : cyclicClass _ χ w = 0) : ↑(ker χ).index ∣ n := by
  obtain ⟨y, norm⟩ := ((cyclicClass_spec χ).2 w).1 zero
  obtain ⟨j, hj⟩ := exists_ordRat_eq_intCast (y.property ⟨·, unramified ·⟩)
  refine ⟨j, ?_⟩
  qify
  erw [← order, ← norm, corestrictH0, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_card_nsmul (b := ↑j)] <;>
    simp [index, Fintype.card_eq_nat_card, ← hj, eq_iff, ↓L.ordRat_eq_zero,
      decompGroup.val_smul, L.mem_decompGroup]

private lemma cyclicClass_eq_zsmul_of_ordRat {χ : QZChar Γ}
    (u : inertiaGroup Γ A ≤ QZChar.ker χ) (p w : (unitsModule Γ).H0) (n : ℤ)
    (hp : ordRat k A p.val = 1) (hn : ordRat k A w.val = n) :
    cyclicClass _ χ w = n • cyclicClass _ χ p := by
  have splits (w : (unitsModule Γ).H0) :
      (unitsModule Γ).resH2 (ker χ) (cyclicClass _ χ w) = 0 := by
    obtain ⟨x, rfl⟩ := (ofBase_bijective Γ).2 w
    exact ((cyclicClass_spec χ).1 _).2 ⟨_, rfl⟩
  have indexDivides (m : ℕ) (hm : m • cyclicClass _ χ p = 0) : (ker χ).index ∣ m :=
    Int.ofNat_dvd.mp (index_dvd_ordRat_of_cyclicClass_eq_zero u (m • p) m
      (by simp [hp]) (by simpa using hm))
  let K : OpenSubgroup Γ := ⟨ker χ, isOpen_ker χ⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j • cyclicClass _ χ p = cyclicClass _ χ w :=
    mem_zmultiples_of_resH2_eq_zero K (splits p) indexDivides (splits w)
  have degree : ordRat k A (j • p - w).val = (j - n : ℤ) := by simp [hp, hn]
  have zero : cyclicClass _ χ (j • p - w) = 0 := by simp [← hj]
  have divides := index_dvd_ordRat_of_cyclicClass_eq_zero u (j • p - w) _ degree zero
  have order := index_smul_eq_zero_of_resH2 K (splits p)
  have multiple : (↑(addOrderOf (cyclicClass _ χ p)) : ℤ) ∣ j - n :=
    (by exact_mod_cast addOrderOf_dvd_of_nsmul_eq_zero order :
      (↑(addOrderOf (cyclicClass _ χ p)) : ℤ) ∣ (↑(ker χ).index : ℤ)).trans divides
  exact hj.symm.trans ((addOrderOf_dvd_sub_iff_zsmul_eq_zsmul ..).1 multiple)

private lemma exists_classOfInv :
    ∃ C : QZ →+ H2 (@unitsRep Γ Ω _ _ _), IsClassOfInv Γ k A C := by
  let p : (unitsModule Γ).H0 := ofBase (K := k) Γ Ω L.exists_isUniformiser.choose
  have hp : ordRat k A p.val = 1 := L.exists_isUniformiser.choose_spec.ordRat_eq_one L
  obtain ⟨φ₀, frobenius⟩ := L.frobenius_spec.1
  choose c hc hu using existsUnique_unramified_char frobenius
  have additive (r t : QZ) : c (r + t) = c r + c t :=
    (hu _ _ (by simp_all)).symm
  let C : QZ →+ H2 (@unitsRep Γ Ω _ _ _) :=
    ((cyclicClass _).flip p).comp (.mk' c additive)
  refine ⟨C, .of_ker _ (fun r h ↦ ?_), fun χ u φ f w n hn ↦ ?_⟩
  · have divides : (ker (c r)).index ∣ 1 :=
      mod_cast index_dvd_ordRat_of_cyclicClass_eq_zero (hc r).1 p 1 hp h
    have member : φ₀ ∈ ker (c r) :=
      (index_eq_one.1 (Nat.dvd_one.1 divides)).ge (mem_top φ₀)
    exact (hc r).2.symm.trans member
  · have character : χ = c (χ.val φ) :=
      hu _ _ ⟨u, (toHom χ).eq_iff.2 (u _ (f.inv_mul frobenius))⟩
    simpa [C, ← character] using cyclicClass_eq_zsmul_of_ordRat u p w n hp hn

/-- For a local field k, the map c = `classOfInv` from ℚ/ℤ to H²(Γ, Ω^×) is injective, and
the symbol (χ, w) equals n·c(χ(φ)) for unramified χ, any Frobenius φ and any Γ-invariant w
of order n. -/
lemma isClassOfInv_classOfInv : IsClassOfInv Γ k A (classOfInv Γ k A) :=
  Classical.epsilon_spec exists_classOfInv

lemma unitsMapEquivariant {Γ' Ω' : Type} [Group Γ'] [TopologicalSpace Γ'] [Field Ω']
    [MulSemiringAction Γ' Ω'] (φ : Γ' →ₜ* Γ) (j : Ω →+* Ω')
    (H : ∀ g x, j (φ g • x) = g • j x) (g : Γ') (x : DiscreteUnits Ω) :
    (Units.map (j : Ω →* Ω')).toAdditive.toIntLinearMap (unitsRep (φ g) x) =
      unitsRep g ((Units.map (j : Ω →* Ω')).toAdditive.toIntLinearMap x) := by
  ext
  exact H g x.toMul.val

/-- Let k, k' be local, j : Ω → Ω' equivariant along φ : Γ' → Γ, j⁻¹A' = A, q' = q^f, and ord w
= 1, ord' j(w) = e for a Γ-fixed w. Then (φ, j) sends the class in H²(Γ, Ω^×) of invariant r
to that of invariant ef·r. -/
lemma pairMapH2_classOfInv {Γ' k' Ω' : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k'] [Field Ω']
    [Algebra k' Ω'] [MulSemiringAction Γ' Ω'] {A'} [L' : IsLocalGalois Γ' k' A']
    (φ : Γ' →ₜ* Γ) (j : Ω →+* Ω') (hA : A'.comap j = A)
    (H : ∀ g x, j (φ g • x) = g • j x) {e f : ℕ} {w : (unitsModule Γ).H0}
    (he : ordRat k A w = 1 ∧ ordRat k' A' ((Units.map (j : Ω →* Ω')).toAdditive w.val) = e)
    (hf : residueCard k' A' = residueCard k A ^ f) r :
    pairMapH2 φ (Units.map (j : Ω →* Ω')).toAdditive.toIntLinearMap (unitsMapEquivariant φ j H)
      (classOfInv Γ k A r) = classOfInv Γ' k' A' ((e * f) • r) := by
  obtain ⟨rfl, ⟨σ, frobenius⟩, τ, frobenius'⟩ := hA, L.frobenius_spec.1, L'.frobenius_spec.1
  obtain ⟨χ, unramified, rfl⟩ := (existsUnique_unramified_char frobenius r).exists
  let χ' : QZChar Γ' := comap φ χ
  let w' : (unitsModule Γ').H0 := ⟨(Units.map (j : Ω →* Ω')).toAdditive w.val, fun g ↦
    (unitsMapEquivariant φ j H g w.val).symm.trans (congrArg _ (w.property (φ g)))⟩
  have unramified' : ∀ g ∈ inertiaGroup Γ' A', χ'.val g = 0 :=
    fun g hg ↦ unramified _ (IsFrob.map H hg)
  have inertia : (σ ^ f)⁻¹ * φ τ ∈ inertiaGroup Γ (A'.comap j) :=
    (frobenius.pow f).inv_mul (by simpa only [hf] using IsFrob.map H frobenius')
  have value : χ'.val τ = f • χ.val σ :=
    ((toHom χ).eq_iff.2 (unramified _ inertia)).trans (map_pow (toHom χ) σ f)
  have source := isClassOfInv_classOfInv.2 χ unramified σ frobenius w 1 he.1
  have target := isClassOfInv_classOfInv.2 χ' unramified' τ frobenius' w' e he.2
  have mapped :
      pairMapH2 φ (Units.map (j : Ω →* Ω')).toAdditive.toIntLinearMap (unitsMapEquivariant φ j H)
        (cyclicClass unitsRep χ w) = cyclicClass unitsRep χ' w' :=
    congrArg (Quotient.mk _) (Subtype.ext (funext fun _ ↦ map_zsmul _ _ _))
  simpa only [source, target, one_zsmul, value, natCast_zsmul, mul_smul, map_nsmul] using mapped

/-- Restriction multiplies the invariant by the degree: for k local and V open in Γ with fixed
field k'', the Brauer class `classOfInv` of r ∈ ℚ/ℤ for k restricts to the class of
[Γ:V]·r for k''. -/
lemma _root_.GRH.resH2_classOfInv {r} : (unitsModule Γ).resH2 V (classOfInv Γ k A r) = classOfInv _
  (fixedFieldOf V.toSubgroup) A (V.index • r) := have p :=
    L.exists_isUniformiser.choose_spec.ordRat_eq_one L; (of_finite V).rec fun _ ⟨⟨_, _,
  ⟨h, q, _⟩, _⟩, _⟩ ↦ h ▸ pairMapH2_classOfInv _ (.id _) rfl (by tauto) ⟨p, by simp [*]⟩ q _

lemma resH2_classOfInv_eq_zero {r} (h : V.index • r = 0) : (unitsModule Γ).resH2 V
    (classOfInv Γ k A r) = 0 := resH2_classOfInv V ▸ h ▸ map_zero _

/-- Brauer group of a local field, ℚ/ℤ ≅ Br(k): for a henselian local field k of characteristic
0 with absolute Galois group Γ, the map `classOfInv` from ℚ/ℤ to H²(Γ, Ω^×) is bijective.

Known result: Local class field theory: invariant of the Brauer group, Artin map, norms, tame
symbol. -/
lemma classOfInv_bijective : Bijective (classOfInv Γ k A) := ⟨isClassOfInv_classOfInv.1, Quot.ind
  fun ⟨_, c, q⟩ ↦ (exists_openNormalSubgroup_apply_eq (c.comp continuous_swap)).elim fun W w ↦ by
  let : NeZero W.index := ⟨by simp⟩
  exact (range _).zmultiples_le_of_mem ⟨ofZMod W.index 1, rfl⟩ (mem_zmultiples_of_resH2_eq_zero
  _ (resH2_classOfInv_eq_zero _ (by simp [← map_nsmul])) (by simp [← map_nsmul, map_eq_zero_iff,
  isClassOfInv_classOfInv.1, ZMod.natCast_eq_zero_iff]) ((Submodule.ker_mkQ
  _).ge ⟨_, continuous_const, fun g k ↦ (w k k.property g).trans (by simpa using! q g 1 1)⟩))⟩

/-- For a local field k and an open subgroup V of its Galois group Γ, every class in H²(V, Ω^×)
is the restriction of the class in H²(Γ, Ω^×) with invariant r, for some r in ℚ/ℤ. -/
lemma exists_resH2_classOfInv_eq y : ∃ r, (unitsModule Γ).resH2 V (classOfInv Γ k A r) = y :=
  ((of_finite V).1.classOfInv_bijective.2.comp
  (IsDivisibleBy.surjective_smul _ ℤ (by simp)) y).imp fun _ ↦ (resH2_classOfInv V).trans

open Nat HasEnoughRootsOfUnity NeZero LinearMap CommGroup Ideal
variable {A : ValuationSubring Ω} [h : IsLocalGalois Γ k A]
include h

/-- Kummer theory: for a local field k with integers O and n ≥ 1, the continuous 1-cocycles Γ →
Ω^× killed by n, that is Z¹(Γ, μ_n), form a finite group of order n²·#(O/n). -/
lemma card_kummer_cocycles (n : ℕ) [NeZero n] : let c := .card (n :
    Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker
  0 < c ∧ c = n ^ 2 * .card (_ ⧸ span {(n : valRingBelow k A)}) := by
  have s : Surjective (unitsModule Γ).coboundary := (hilbert90_unitsRep · |>.imp (by aesop))
  have ⟨a, b⟩ :=
    cokerKerIndex_local_units h n (.symm (.ofBijective _ (DiscreteUnits.ofBase_bijective Γ)))
  have H := cokerKerIndex_mul_of_exact _ _ (Submodule.subtype_injective _) (by
    simp [Exact, Subtype.ext_iff, funext_iff]) s a
  erw [b, cokerKerIndex, cokerKerIndex, LinearMap.range_eq_top.2 (·.exists_nsmul out),
    LinearMap.range_eq_top.2 (.of_comp
    ((funext (map_nsmul _ n)).subst (s.comp (·.exists_nsmul out)))), natCard_rootsOfUnity] at H
  qify [card_unique] at *; grind

/-- If k is a local field with absolute Galois group Γ (`IsLocalGalois`), then for every finite
discrete Γ-module M over a commutative ring R, the module Z¹(Γ, M) of continuous 1-cocycles
is finite. -/
lemma finite_Z1_local ⦃R⦄ [CommRing R] (M : DiscreteModule R Γ) [Finite M] : Finite (Z1 M.ρ) := by
  have ⟨⟨U, _⟩, w⟩ := exists_openNormalSubgroup_apply_eq M.cartierDual.continuous
  have e := equivFinOfCardPos ((of_finite U).1.card_kummer_cocycles (.card M)).1.ne'
  refine .of_injective (fun ⟨z, _, d⟩ ↦ ((z ·.out : _ ⧸ U.toSubgroup → _), fun f : _ →+ _ ↦
      e ⟨⟨(f <| z ·),
    by fun_prop, fun g h ↦ by simpa [d] using! congr($(w _ g.property f) (M.ρ g _)).symm⟩,
    by ext; simp [← map_nsmul]⟩)) ?_
  rintro ⟨_, _, a⟩ ⟨_, _, b⟩ h; ext g; have ⟨u, v⟩ := QuotientGroup.mk_out_eq_mul U g
  simpa [a, b, v, Equiv.injective _ ((forall_apply_eq_apply_iff (Multiplicative M)).1
    (congr($(e.injective congr($h.2 ·.toAdditiveRight)).val.val u)))] using congr($h.1 g)

end IsLocalGalois

open QuotientGroup Units QZChar Complex NeZero NumberField DiscreteUnits

lemma IsLocalArtin.exists_frob_of_isUniformiser {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ]
  [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L :
  IsLocalGalois Γ k A] {π : kˣ} {F} (hF : IsLocalArtin Γ k A F) (h : IsUniformiser A π.val) : ∃ φ :
  Γ,
  IsFrob A (residueCard k A) φ ∧ F π = φ⁻¹ := L.frobenius_spec.1.elim fun φ f ↦
  (QZChar.mem_of_forall_abelianLift (continuous_mk.isClosedMap _ isClosed_inertiaGroup) (H := .map
  (mk' _) (inertiaGroup Γ A)) (φ⁻¹ / F π) fun _ _ ↦ Multiplicative.ext (L.isClassOfInv_classOfInv.1
  (by simp_all [IsLocalArtin, h.ordRat_eq_one, L.isClassOfInv_classOfInv.2
  _ _ _ f _ 1]))).rec fun _ e ↦ ⟨_, by simpa using f.mul_iff.2 e.1, by aesop⟩

section


open DiscreteUnits DFunLike DiscreteModule QZChar NeZero QZ Ideal AddSubgroup IsLocalGalois Nat
  Function
variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [J : IsLocalGalois Γ k A] {l r : ℕ}
  [Fact l.Prime] {R S} [CommRing R] [CommRing S] {M : DiscreteModule R Γ} {N : DiscreteModule S Γ}

lemma char_eq_zero_of_cyclicClass_eq_zero {χ} (h : ∀ w : Additive kˣ,
  cyclicClass _ χ (ofBase Γ Ω w) = 0) g : χ.val g = 0 :=
  isClassOfInv_classOfInv.1 ((((cyclicClass_spec χ).1 _).1 (resH2_classOfInv_eq_zero _ (by
    simpa using! (ker χ).pow_index_mem g))).choose_spec.trans (by simp [h]))

/-- Let k be local, b : M × N → Ω^× equivariant, i·[Γ:U] act as the identity on M, and X, Y
contain the coboundaries and a corestriction of each cocycle of X', Y'. If X' contains the
cup product annihilator of Y' over U, then X contains that of Y. -/
lemma DiscreteModule.HoldsCorestrictions.pairingAnnihilator_le {U X X' Y Y'} {i : ℤ} (g :
  HoldsCorestrictions U X' X) (h : HoldsCorestrictions U Y' Y) (c : ∀ m : M, i • U.index • m =
  m) {b} e (a : pairingAnnihilator (cupProduct (unitsModule _) _ _ b (e ·)).flip Y' ≤ X') :
  pairingAnnihilator (cupProduct (unitsModule Γ) M N b e).flip Y ≤ X := by
  intro z hz
  let z' : Z1 (M.restrictTo (U : Subgroup Γ)).ρ := pairMapZ1 (subgroupIncl _) .id (fun _ _ ↦ rfl) z
  have orthogonal : z' ∈ X' := by
    refine a fun y hy ↦ ?_
    obtain ⟨F, rfl, hF⟩ := h.2 y hy
    let β : ((unitsModule Γ).funModule (U : Subgroup Γ)).H2 :=
      cupProduct ((unitsModule Γ).funModule (U : Subgroup Γ)) M (N.funModule _)
        (.mk' (fun m ↦ (b m).compLeft _) (by bound)) (by simp [funext_iff, e]) z F
    have shapiro :
        shapiroH2 U β =
          cupProduct (unitsModule (U : Subgroup Γ)) _ _ b (fun g ↦ e g) z'
            (N.shapiroZ1 U F) := by
      exact congrArg (Quotient.mk _)
        (Subtype.ext (funext fun _ ↦ congrArg (b _) (N.funModule_apply_one U ..)))
    have summed :
        ((unitsModule Γ).sum _).mapH2 β =
          cupProduct (unitsModule Γ) M N b e z ((N.sum _).mapZ1 F) := by
      exact congrArg (Quotient.mk _) (by simp [← (sum ..).isIntertwining]; simp [sum])
    obtain ⟨s, hs⟩ := exists_resH2_classOfInv_eq U (shapiroH2 U β)
    have indexZero : classOfInv Γ k A (U.index • s) = 0 := by
      rw [map_nsmul, ← mapH2_sum_eq_index_smul U _ _ hs, summed]
      exact hz _ hF
    exact (hs.trans shapiro).symm.trans
      (resH2_classOfInv_eq_zero U (isClassOfInv_classOfInv.1 (by simpa using indexZero)))
  obtain ⟨F, shapiroF, hF⟩ := g.2 z' orthogonal
  have evaluation (u : (U : Subgroup Γ)) : F.val u ⟦1⟧ = z.val u :=
    congrFun (congrArg Subtype.val shapiroF) u
  have difference (u : (U : Subgroup Γ)) :
      (F - (M.const _).mapZ1 z).val u ⟦1⟧ = M.ρ u 0 - 0 := by
    simpa [sub_eq_zero, DiscreteModule.const] using evaluation u
  obtain ⟨n, hn⟩ := shapiro_H1 U (F - (M.const ..).mapZ1 z) 0 difference
  have index_eq : U.index • z = (M.sum _).mapZ1 F - M.coboundary (M.sum _ n) := by
    ext t
    change U.index • z.val t = _
    rw [index_smul_eq_sum_const]
    have const_eq : (M.const (U : Subgroup Γ)) (z.val t) = fun _ ↦ z.val t := rfl
    simpa [← (sum ..).isIntertwining, const_eq] using!
      congrArg (fun f ↦ M.sum _ (F.val t - f)) (hn t)
  have inverse : z = i • U.index • z := Subtype.ext (funext fun t ↦ (c (z.val t)).symm)
  rw [inverse, index_eq]
  exact zsmul_mem (sub_mem hF (g.1 _)) i

/-- Let k be local, #(O/l) = l^d, and M finite, killed by l^r and fixed by Q, every g having
some g^(l^i) in Q. Then groups X ⊂ Z¹(Hom(M, Ω^×)) and W ⊂ Z¹(M), orthogonal under the cup
product, have #X·#W ≤ (#M)^(2+d).

Known result: Local Tate duality in degree 1, as an upper bound for orthogonal groups of
cocycles. -/
lemma card_mul_card_le_of_orthogonal {d} Q (hd : .card (_ ⧸ span {(l : valRingBelow k A)}) = l ^ d)
  (c : FiniteKilledFixedInj (l ^ r) Q 1 0 M) (p : ∀ g, ∃ i, g ^ l ^ i ∈ Q) : have := c.1; ∀ X W, X ≤
    pairingAnnihilator M.evalCup.flip W → Nat.card X * .card W ≤ .card M ^ (2 + d) := by
  obtain ⟨⟨⟨⟩, b⟩⟩ := (J.card_kummer_cocycles l).imp_left card_pos_iff.1, J.finite_Z1_local,
    (unitsModule Γ).continuous
  refine M.devissage_induction rfl ⊤ Q (by simpa) (fun M _ ⟨_, c, t,
    _⟩ X W h ↦ have := AddCommGroup.zmodModule c
    have e := Module.finBasis (ZMod l) M; ?_) (fun {_ _ _ ι π} s c H G X W h ↦ ?_) c
  · grw [card_le_of_le h, card_pairingAnnihilator_mul_card _ (.ofBijective _ classOfInv_bijective),
      card_eq_one.2 (bot_unique fun y hy ↦ Subtype.ext (funext ?_)), mul_one, card_congr
      e.equivFun.toEquiv, card_fun, card_zmod, pow_right_comm, pow_add, ← hd, ← b, ← card_fun]
    · exact card_le_card_of_injective
        (fun z j ↦ ⟨pairMapZ1 (.id _) ⟨⟨(· (e j)), by simp⟩, by simp⟩ (by simp [t]) z,
          by ext; simp [← map_nsmul, c]⟩) fun x y h ↦ by
        ext g : 3
        exact (((((x.val g).eqLocus _).toZModSubmodule l).eq_top_iff_forall_basis_mem e).2
          fun j ↦ congr(($h j).val.val g)).ge ⟨⟩
    · exact (eq_zero_of_forall_hom_eq_zero <| (bijective_ofZMod_comp c).2.forall.2 fun j ↦
        char_eq_zero_of_cyclicClass_eq_zero (χ := ofZModCocycle l ⟨j ∘ y.val,
        y.property.imp (by fun_prop) (by simp_all)⟩)
        (fun x ↦ (exists_nsmul _ out).rec fun a u ↦ neg_eq_zero.1
          ((kummer_cup_eq_neg_cyclicClass u _ _ (by simp [t])).symm.trans
            (ext_iff.1 hy.1 ⟨fun g ↦ .mk' (fun m ↦ (j m).val • (unitsRep g a - a))
              (by simp [ZMod.val_add, add_smul, ← nsmul_eq_mod_nsmul,
        smul_sub l, ← map_nsmul, u, DiscreteUnits.ext_iff]), .congr (by
        simp only [AddMonoidHom.mk'_apply]
        fun_prop)
        (leftInverse_invFun coe_injective ∘' _), by simp [ext_iff, t, smul_sub]⟩))) ·)
  · obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := c, c.of_isShortExact s
    grw [(π.cartierDualMap.card_eq_card_comap_mul_card_map (π := ι.cartierDualMap) ?_
      (.of_comp_of_mem_range ?_ (.imp (fun _ ↦ DFunLike.ext _ _) ∘ exists_extend _ · ∘ ?_)) X).trans
      (mul_comm ..), ι.card_eq_card_comap_mul_card_map s.1 s.2.1 W, mul_mul_mul_comm, G, H,
      s.card_eq_mul, mul_pow]
    · simp only [LE.le, mem_map, AddMonoidHom.coe_mk, AddMonoidHom.coe_toIntLinearMap,
        ContinuousMonoidHom.coe_id, CompTriple.comp_eq, ZeroHom.coe_mk, pairingAnnihilator,
        AddSubgroup.mem_comap, Representation.IntertwiningMap.coe_toLinearMap,
        AddMonoidHom.flip_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun _ o _ m ↦ .trans congr(⟦$(by simp [ι.isIntertwining])⟧) (h o _ m)
    · simp only [LE.le, AddSubgroup.mem_comap, AddMonoidHom.coe_mk,
        AddMonoidHom.coe_toIntLinearMap, ContinuousMonoidHom.coe_id, CompTriple.comp_eq,
        ZeroHom.coe_mk, pairingAnnihilator, mem_map, Representation.IntertwiningMap.coe_toLinearMap,
        AddMonoidHom.flip_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun _ o _ m ↦ .trans congr(⟦$(by simp [π.isIntertwining])⟧) (h o _ m)
    · simp only [Injective, Representation.IntertwiningMap.coe_mk, AddMonoidHom.coe_toIntLinearMap,
        ext_iff, AddMonoidHom.compHom'_apply_apply, AddMonoidHom.coe_ofClass, s.2.2.forall,
        imp_self, implies_true]
    · simp only [Representation.IntertwiningMap.coe_mk, AddMonoidHom.coe_toIntLinearMap,
        funext_iff, comp_apply, Pi.zero_apply, ext_iff, AddMonoidHom.compHom'_apply_apply,
        AddMonoidHom.coe_ofClass, Set.mem_range, exists_apply_eq_apply, (s.2.1 _).2, map_zero,
        AddMonoidHom.zero_apply, implies_true]
    · simp only [Representation.IntertwiningMap.coe_mk, AddMonoidHom.coe_toIntLinearMap, ext_iff,
        AddMonoidHom.compHom'_apply_apply, AddMonoidHom.coe_ofClass, AddMonoidHom.zero_apply, LE.le,
        AddMonoidHom.mem_ker, s.2.1 _, Set.mem_range, forall_exists_index,
        forall_apply_eq_imp_iff, imp_self]

/-- Local field, M finite, [Γ:U] prime to #M. Let X' ⊂ Z¹(U, M^*), W' ⊂ Z¹(U, M) be orthogonal
with #X'·#W' maximal among orthogonal pairs; let X, W contain the coboundaries and a
corestriction of each member. Then #L^⊥·#L divides #W·#X for all L ⊂ Z¹(Γ, M^*).

Known result: Local Tate duality in degree 1, as an upper bound for orthogonal groups of
cocycles. -/
lemma DiscreteModule.local_duality_card_dvd [Finite M] {U X W X' W'} (hX :
  M.cartierDual.HoldsCorestrictions U X' X) (hW : M.HoldsCorestrictions U W' W) (c :
  (Nat.card M).Coprime U.index) (o : W' ≤ pairingAnnihilator (M.restrictTo U).evalCup X') (H :
  ∀ Y Z, Y ≤ pairingAnnihilator (M.restrictTo U).evalCup.flip Z → Nat.card Y * .card Z ≤ .card X' *
  .card W') L : Nat.card (pairingAnnihilator M.evalCup L) * .card L ∣ .card W * .card X := by
  obtain ⟨e, k⟩ := AddEquiv.ofBijective _ J.classOfInv_bijective, (nsmulCoprime c).left_inv,
    (of_finite U).1.finite_Z1_local
  grw [card_pairingAnnihilator_mul_card _ e, card_dvd_of_le (inf_le_of_left_le (le_inf le_rfl fun x
    e ↦ hX.pairingAnnihilator_le hW (fun m ↦ DFunLike.ext _ _ (by simpa using congr(m $(k ·))))
    (by simp) (eq_of_le_of_card_ge (by tauto) (le_of_mul_le_mul_right (H _ _ le_rfl) card_pos)).ge
    fun _ _ ↦ ext_iff.1 e _)), ← card_pairingAnnihilator_mul_card _ e, card_dvd_of_le fun w e ↦
    hW.pairingAnnihilator_le hX k (by simp) (fun w e ↦ (eq_of_le_of_card_ge o
    (le_of_mul_le_mul_left (H _ _ (by tauto)) (@card_pos X' _ _))).ge (neg_eq_zero.1 <|
    (cupProduct_flip ..).symm.trans <| e · ·)) ((cupProduct_flip ..).trans <| by simpa using e · ·)]

end

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] {K' : Type} [Field K'] [t :
  IsTotallyComplex K'] (x : K') {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G :
  IsProGalois Γ K Ω]

lemma isTotallyPositive_of_isTotallyComplex : IsTotallyPositive x :=
  (absurd (by ext; simp) <| t.complexEmbedding_not_isReal <| ofRealHom.comp ·)

lemma isReal_comp_algebraMap {j} (h : ∀ x, j (c • x) = star (j x)) :
    ComplexEmbedding.IsReal (.comp j (algebraMap K Ω)) := by ext; simp [← h, ← star_def]

variable (Γ) in
lemma exists_isComplexConj [NumberField K] {w : InfinitePlace K} (h : w.IsReal) : ∃ c : Γ,
  IsComplexConj c :=
  (exists_smul_emb_eq Γ (ComplexEmbedding.lift Ω w.embedding) (star _) (by aesop)).rec (⟨·, _, ·⟩)

include K in
lemma IsComplexConj.mul_self (h : IsComplexConj c) :
    c * c = 1 := h.rec (G.faithful.eq_of_smul_eq_smul <| by
        simp [mul_smul, ← ·.injective.eq_iff, ·])

/-- For x ∈ K^× totally positive and a character χ, the symbol (χ, x) ∈ H²(Γ, Ω^×) restricts to
zero on some open subgroup containing all complex conjugations. -/
lemma IsTotallyPositive.exists_resH2_cyclicClass_eq_zero {χ} {x : Kˣ} (p : IsTotallyPositive
    x.val) :
  ∃ U : OpenSubgroup Γ, (∀ c, IsComplexConj c → c ∈ U) ∧ (unitsModule Γ).resH2 U
  (cyclicClass _ χ (ofBase Γ Ω (.ofMul x))) = 0 :=
      (exists_nsmul _ out).elim (⟨⟨_, G.isOpen_stabilizer ·.toMul.val⟩ ⊓
  ⟨_, isOpen_ker (χ + χ)⟩, fun c h@⟨j, hj⟩ ↦ ⟨j.injective (by simpa [*, conj_eq_iff_im, ←
  sq_nonneg_iff, ← zero_le_real, ← map_pow, ← val_pow_eq_pow_val, ← toMul_nsmul] using
  (p (isReal_comp_algebraMap hj).embedding).le), map_mul_eq_one (toHom χ) h.mul_self⟩,
  DiscreteModule.resH2_cyclicClass_eq_zero · (·.property.imp DiscreteUnits.ext
  (two_nsmul _).trans)⟩)

lemma IsComplexConj.false_of_isTotallyComplex (h : IsComplexConj c) [t : IsTotallyComplex K] :
    False := t.complexEmbedding_not_isReal _ (isReal_comp_algebraMap h.choose_spec)

omit [TopologicalSpace Γ] in
lemma IsComplexConj.cycCharMod_eq_neg_one (h : IsComplexConj c) {N} [NeZero N] :
  _root_.GRH.cycCharMod Ω N c = -1 := h.rec fun j _ ↦ Units.ext
  (.trans (cycCharMod_eq_iff.2 fun ζ e ↦ left_inv_eq_right_inv (j.injective (by simp_all [conj_mul',
  ← map_pow, norm_eq_one_of_pow_eq_one _ (ne N)])) (e ▸ mul_pow_sub_one out _)) (by simp [pos]))

omit [TopologicalSpace Γ] in
/-- If σ ∈ Γ acts as a complex conjugation on the algebraically closed field Ω of characteristic
zero, then the ℓ-adic cyclotomic character takes the value −1 at σ. -/
lemma IsComplexConj.cycChar_eq_neg_one (h : IsComplexConj c) l [Fact (Nat.Prime l)] :
  _root_.GRH.cycChar Ω l c = -1 := Units.ext (PadicInt.ext_of_toZModPow.1
  (by simpa [cycCharMod_prime_pow_eq, ← val_inj] using h.cycCharMod_eq_neg_one (N := l ^ ·)))

end GRH
