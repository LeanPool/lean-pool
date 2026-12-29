/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.GoodReduction.ThetaOrthogonality
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.AbelianScheme.ThetaFamily

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `card_torsionBySet_adelicTorsion` adapts `NumberField.absNorm_differentIdeal` from
-- `Mathlib/NumberTheory/NumberField/Discriminant/Different.lean`.

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Rigid objects: theta coordinates span sections; theta law over local rings.
Multiplication by nonzero a is an isogeny; counting torsion points over C. Line bundles with theta
coordinates: pull-back, product, translation, uniqueness in Appell-Humbert. -/

@[expose] public section

namespace GRH

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R]

/-- On every pull-back of x to a noetherian local ring B, global functions on the abelian scheme
are constant and the coordinates span H⁰(N) over B. -/
def ThetaObject.IsRigid (x : ThetaObject X (AlgebraicGeometry.Spec ⟨R⟩)) := ∀ ⦃B⦄ [CommRing B]
  [IsLocalRing B] [IsNoetherianRing B] ⦃y : ThetaObject X (AlgebraicGeometry.Spec ⟨B⟩)⦄ ⦃b⦄,
  y.IsPullbackAlong b x → HasConstFunctions y.groupScheme.hom ∧
  Submodule.span B (.range (coordSection y.isProjEmbedding.1)) = ⊤

lemma ThetaObject.obj_isThetaStructure (x : ThetaObject X (AlgebraicGeometry.Spec ⟨R⟩))
  [IsLocalRing R] : IsThetaStructure (D.lagrangian.addSubgroupOf _)
  (.comp x.levelPoints (AddSubgroup.inclusion D.T_le_levelTorsion)) x.isProjEmbedding.1
  (X.theta_law _ x.isGroupBaseChange).choose := Exists.choose_spec _

open Nat AddSubgroup AlgebraicGeometry CategoryTheory FractionalIdeal LinearMap NumberField
  Submodule MonoidalCategory Complex Finset LineBundle
section

variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n]

/-- For a non-zero ideal I of O_E, the submodule of (𝔸_f / Ô)ⁿ killed by I has N(I)^|n|
elements, where N(I) is the absolute norm and |n| the size of the index set. -/
lemma card_torsionBySet_adelicTorsion {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    Nat.card (torsionBySet (𝓞 E) (_root_.GRH.AdelicTorsion E n) I) =
      I.absNorm ^ Fintype.card n := by
  classical
  -- Under `frameTorsionClass 1 : Eⁿ → AdelicTorsion E n`, onto with kernel `𝓞ⁿ`, the `I`-torsion is
  -- the image of `(I⁻¹)ⁿ`. So it is `(I⁻¹ ⧸ 𝓞)ⁿ`, and `I⁻¹ ⧸ 𝓞 ≃ 𝓞 ⧸ I`.
  let 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := I
  have h𝔞 : 𝔞 ≠ 0 := coeIdeal_ne_zero.2 hI
  let J : 𝔞⁻¹.coeToSubmodule →ₗ[𝓞 E] E := 𝔞⁻¹.coeToSubmodule.subtype
  have h_comap : (torsionBySet (𝓞 E) (_root_.GRH.AdelicTorsion E n) I).comap (frameTorsionClass 1) =
      (J.compLeft n).range := by
    -- the class of `y` is killed by `I` iff `c * y i ∈ 𝓞` for all `c ∈ I` and `i`
    ext
    simp_rw [Submodule.mem_comap, mem_torsionBySet_iff, ← map_smul, ← mem_ker]
    simp [ker_frameTorsionClass_one, J, 𝔞, range_compLeft, mem_inv_iff h𝔞, Algebra.smul_def,
      mul_comm, forall_comm (α := n)]
  have h_index : (comap J 1).toAddSubgroup.index = I.absNorm := by
    -- `e : 𝔞⁻¹ ⧸ 1 ≃ 1 ⧸ 𝔞`, since `𝔞⁻¹ * 𝔞 = 1 * 1`
    let A : Submodule (𝓞 E) E := (𝔞⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    let B : Submodule (𝓞 E) E := (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    let C : Submodule (𝓞 E) E := 𝔞
    have e : (↥A ⧸ B.comap A.subtype) ≃ₗ[𝓞 E] (↥B ⧸ C.comap B.subtype) :=
      quotientEquiv 𝔞⁻¹ 1 1 𝔞 (by simp [h𝔞]) (by simp [𝔞, mem_inv_iff h𝔞]) coeIdeal_le_one
        h𝔞 (inv_ne_zero h𝔞)
    let ι : 𝓞 E →+ E := AddSubgroupClass.subtype (integralClosure ℤ E)
    calc
      _ = (I.toAddSubgroup.map ι).relIndex (.map ι ⊤) := by
        -- `using!`: the index is the cardinality of the quotient only after unfolding
        -- `AddSubgroup.index` and the coercions of the fractional ideals
        simpa [ι, 𝔞, A, B, C] using! card_congr e.toEquiv
      _ = I.toAddSubgroup.relIndex ⊤ := relIndex_map_map_of_injective _ ⊤ Subtype.val_injective
      _ = I.absNorm := by rw [relIndex_top_right, Ideal.absNorm_apply, Submodule.cardQuot]
  -- the torsion is `(I⁻¹)ⁿ` modulo the vectors in `𝓞ⁿ`, a subgroup whose index is a product
  calc Nat.card (torsionBySet (𝓞 E) (_root_.GRH.AdelicTorsion E n) I)
    _ = Nat.card (frameTorsionClass (E := E) (n := n) 1 ∘ₗ J.compLeft n).range := by
      rw [range_comp, ← h_comap, map_comap_eq_of_surjective frameTorsionClass_surjective]
    _ = (AddSubgroup.pi Set.univ fun _ : n ↦ (comap J 1).toAddSubgroup).index := by
      rw [← card_congr (quotKerEquivRange _).toEquiv, ker_comp, ker_frameTorsionClass_one]
      rfl
    _ = I.absNorm ^ Fintype.card n := by simp [index_pi, h_index]

end

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat}
  {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} (y : ThetaObject X (Spec R)) [IsLocalRing R]

/-- On the abelian scheme of an object y over a local ring, multiplication by a non-zero element
a of O_E is finite, flat and surjective. -/
lemma ThetaObject.finite_flat_surjective_smul {a : 𝓞 E} (ha : a ≠ 0) :
  IsIsogeny (a • 𝟙 y.groupScheme) := by
  choose c e using Ideal.mem_span_singleton'.1 (Ideal.span {a}).absNorm_mem
  refine finite_flat_of_quasiFinite _ (@.of_comp _ _ _ _ (c • 𝟙 y.groupScheme).left ?_)
      (@.of_comp _ _
    _ (c • 𝟙 y.groupScheme).left _ ?_) <;> simp_all [← Over.comp_left, smul_smul, mul_comm,
    cast_smul_eq_nsmul,
    -cast_natAbs, IsAbelianScheme.nsmul_surjective, locallyQuasiFinite_of_pull_picClass
    y.isProjEmbedding _ (pull_nsmul_eq_sq_smul y.hasClassLaws.1 _)]

/-- Let A be the abelian variety of an object of the family over ℂ. Every injective O_E-linear
map (𝔸_f / Ô)ⁿ → A(ℂ) has all torsion points of A(ℂ) in its image. -/
lemma ThetaObject.exists_apply_eq_of_torsion (x : ThetaObject X (Spec ⟨ℂ⟩)) {f :
  _root_.GRH.AdelicTorsion E D.Index →ₗ[𝓞 E] 𝟙_ _ ⟶ x.groupScheme} (i : (⇑f).Injective) y :
  (∃ m ≠ 0, m • y = 0) → ∃ l, f l = y | ⟨m, hm, h⟩ => have c :=
    (x.isProjEmbedding.nonempty_uniformisation x.smoothOfRelativeDimension).some.card_torsion hm
  have := finite_of_card_ne_zero (c.trans_ne (by aesop))
  (((Subtype.map_injective (by simp_all [← map_nsmul, cast_smul_eq_nsmul])
    i).bijective_of_nat_card_le
    ((card_torsionBySet_adelicTorsion (I := Ideal.span {↑m}) (by simpa)).trans_ge (c.trans (by
    simp [↓Ideal.absNorm_span_natCast, finrank_eq_two_mul_card_infinitePlace, RingOfIntegers.rank,
      abelianDim, ↓Module.finrank_fin_fun]; ring)).le)).2 ⟨y, h⟩).rec (⟨·, congr($(·))⟩)

variable {O : Type} [CommRing O] [ValuativeArc O]
  {X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of O))} {ι κ V V' : Type}
  [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V} {B : LatticeForm L}
  {B' : LatticeForm L} {χ : V → ℂ} {χ' : V → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}
  {S : AlgebraicGeometry.Scheme} {e : V → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S)}
  {N : LineBundle S ι} {M : LineBundle S κ} [AddObj X] (u : Uniformisation (O := O) X V)
  (h : @HasThetaCoords S ι V _ L e N B χ θ) (h' : HasThetaCoords (ι := κ) L e M B' χ' θ')

attribute [local simp, local grind] ofLinearComb IsHomogCoords atGeneric IsSection IsFrame

lemma Uniformisation.atGeneric_add a z : atGeneric u.expMap (z + a) =
  atGeneric u.expMap z ≫ (translation (u.expMap a)).left := by simp [← Over.comp_left]

namespace HasThetaCoords

include h

lemma pull {S' L' e' f} F (he : ∀ z, e (F z) = e' z ≫ f) (hF : ∀ l ∈ L', F l ∈ L := by aesop) :
    @HasThetaCoords S' _ V' _ L' e' (N.pull f) (B.pullForm F) (χ ∘ F) (θ ∘ F) :=
  ⟨h.isLinearSystem.pull f, h.rec (by simp_all [isAppellHumbert_iff, riemannForm]),
  (h.mem_thetaSpace · |>.imp (by fun_prop) (by aesop)), (he · ▸ h.hasFieldCoords _ :)⟩

/-- If θ gives theta coordinates of type (B, χ) for N along e, then the monomials of degree m in
θ give theta coordinates of type (mB, χ^m) for the m-th power of N. -/
lemma pow m : HasThetaCoords L e (N.pow m) (m • B) (χ ^ m) fun z i ↦ ∏ a, θ z (i a) := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := forall_and.1 h.mem_thetaSpace, h
  constructor <;>
    simp_all only [thetaSpace, ofLinearComb, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, implies_true, and_self, IsHomogCoords,
      isUnit_iff_ne_zero, ne_eq, Ring.inverse_eq_inv', LineBundle.pow, IsLinearSystem.pi,
      IsAppellHumbert.nsmul, Pi.pow_apply, smul_apply, nsmul_eq_mul, prod_mul_distrib, prod_const,
      Finset.card_univ, Fintype.card_fin, ← exp_nsmul, smul_add, mul_div, and_true,
      pi_opens, landsIn_iInf, prod_eq_zero_iff, mem_univ, true_and, not_exists, pi_transition,
      Finset.prod_apply, not_false_eq_true, prod_inv_distrib]
  fun_prop

lemma pull_translate {f a} (he : ∀ z, e (z + a) = e z ≫ f) : HasThetaCoords L e (N.pull f) B
  (fun l ↦ χ l * B.riemannPhase l a) fun z i ↦ B.thetaShift a (θ · i) z := ⟨h.isLinearSystem.pull f,
  h.isAppellHumbert.shift a, by simp [↓h.isAppellHumbert.thetaShift_mem, h.mem_thetaSpace],
  (he · ▸ h.hasFieldCoords _ |>.smul (by simp))⟩

include h'

lemma mul : HasThetaCoords L e (N.mul M) (B + B') (χ * χ') fun z p ↦ θ z p.1 * θ' z p.2 :=
    ⟨h.isLinearSystem.mul
  h'.isLinearSystem, h.isAppellHumbert.add h'.isAppellHumbert,
  fun _ ↦ thetaSpace.mul (h.mem_thetaSpace _) (h'.mem_thetaSpace _),
  fun _ ↦ (h.hasFieldCoords _).mul (h'.hasFieldCoords _)⟩

/-- Let e be holomorphic, and let θ, θ' be theta coordinates along e of N, M, of types (B, χ),
(B', χ') for L. A section w of N ⊗ M⁻¹, L-periodic along e, pulls back to Gθ'_a/θ_i where
θ_iθ'_a ≠ 0, for a theta function G of type (B − B', χ/χ'). -/
lemma exists_theta_of_isSection {w} (hw : (N.mul M.inv).IsSection w) (he : ∀ z,
  HolomorphicAt e z) (hL : ∀ l ∈ L, ∀ z, ∀ i, w i
  _ (e (z + l)) = w i _ (e z) := by grind [atGeneric]) : ∃ G ∈ (B + -B').thetaSpace (χ * χ'⁻¹), ∀ i
  a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = G z * θ' z a / θ z i := by
  choose p hp using (exists_landsIn _ <| e ·)
  use! fun z ↦ w (p z) _ (e z) * θ z (p z).1 / θ' z (p z).2, fun z ↦ (he z (hw.1 _)
    (hp z)).elim fun a b ↦
    ((b.differentiableAt.mul ((h.mem_thetaSpace (p z).1).1 z)).mul (((h'.mem_thetaSpace (p z).2).1
    z).inv ?_)).congr_of_eventuallyEq (a.mono ?_) <;> cases_type* HasThetaCoords <;>
    simp [thetaSpace, add_div, exp_add, exp_neg, neg_div, field] at * <;> grind

/-- Let N, M have theta coordinates θ, θ' of types (B, χ), (B', χ') for a full lattice L along a
holomorphic L-periodic e, and w trivialise N ⊗ M⁻¹. Then Riemann forms agree, χ = χ' on L,
and w_{ia}(e z) = c·exp((B(z,z) − B'(z,z))/2)·θ'_a(z)/θ_i(z) where both are non-zero, c
constant. -/
lemma riemannForm_eq_of_isFrame [IsFullRankLattice L] {w} (r : (N.mul M.inv).IsFrame w) (o : ∀ z,
  HolomorphicAt e z := by intro; apply (Uniformisation.immersive ..).1) (k : ∀ l ∈ L, ∀ z,
  e (z + l) = e z := by grind [atGeneric]) : B.riemannForm = B'.riemannForm ∧ (∀ l ∈ L, χ l =
  χ' l) ∧ ∃ c, ∀ i a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = c * exp ((B z z - B' z z) / 2) *
  θ' z a / θ z i := (h.exists_theta_of_isSection h' r.1 o).elim fun G H ↦ .imp_right
  (.imp_right (⟨G 0, ·⟩)) (by grind [by
      simpa using ((h.isAppellHumbert.add h'.isAppellHumbert.neg).eq_exp_of_ne_zero H.1 fun z
  ↦ by grind [(N.mul M.inv).exists_landsIn (e z), HasThetaCoords, landsIn_inf, mul_opens, inv_opens,
  isUnit_iff_ne_zero])])

end HasThetaCoords

end GRH
