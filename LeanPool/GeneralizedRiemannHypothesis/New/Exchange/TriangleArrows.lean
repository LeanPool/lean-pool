/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.OneSquare
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.CostOfSquares

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Injectivity and norm of a chain of theta lifts. The chain of m theta lifts from U(Y_0) to the
definite U(Y_m), mostly outside the range of Rallis's formula, is injective at level g, and on rows
its Gram determinant is the product of the determinants of m Hecke-type operators times a power of
one scalar that costs little height at the chosen twists. Norm and injectivity of one cuspidal theta
lift, also below Weil's range, are known. Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil
formula and Rallis inner product formula (Thm 1.3), 2014; Bruinier–Funke, Injectivity of the
Kudla–Millson lift, 2010; He, Compositions of theta correspondences, 2005.

Set-up for this proof: general results applied to the objects of this proof.

This file: The lifts and descents of the data form a triangle with two laws. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

noncomputable section

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap


open WeilData Space Modulus ComplexInnerProductSpace
variable {E N N'} [Field E] [CMType E] [WeilData E] [Fintype N] [Fintype N'] {s s'}
  (S : Space E N s) (T : Space E N' s') {I} {a : I → _} {P} (D : Data P) (z ϑ i n)

/-- The linear isometry from forms of parameter l on S to forms of parameter l on the opposite
space, by the identification of the two unitary groups. -/
def formNegEquiv l : S.Form (typeKernel l s) ≃ₗᵢ[ℂ] S.neg.Form (typeKernel l _) := .symm
  (LinearEquiv.isometryOfInner
  (.ofEq _ _ (.symm (SetLike.ext ((isForm_neg_iff_and_integral_neg S _).1 _))) ≪≫ₗ .ofSubmodule'
  (.funCongrLeft ℂ ℂ G.neg.toEquiv) _) fun _ _ ↦ .symm ((isForm_neg_iff_and_integral_neg S _).2 _))

/-- Given an edge from S to T and an edge from the opposite space of S with characters a⁻¹υ^{rk S},
a⁻¹υ^{rk T} (that is, b = a⁻¹υ^{card n} at S and at T), the lift along the first with datum Ψ is the
adjoint of the descent along the second with some datum Ψ′, via `formNegEquiv`. -/
lemma IsEdgeFamily.exists_adjoint_first_arrow {l k' Φ Φ'} (h : IsEdgeFamily a (kernelPair l s) k'
  false Φ) i {𝔪} Ψ : let b i n [Fintype n] := (a i n)⁻¹ * upsilonU1 ^ card n
  IsEdgeFamily b (kernelPair l (-s)) k' true Φ' → ∃ Ψ', ∀ y x, ⟪x, modLift S T (a i) (𝔪 := 𝔪) Φ Ψ _
    _ y⟫ = ⟪modDescent _ T (b i) (𝔪 := 𝔪) Φ' Ψ' (k' false) _ x, formNegEquiv S l y⟫ := fun h' ↦ by
  obtain ⟨⟨c, _⟩, κ, K⟩ := exists_modKernel_neg_left S T, h'.petersson_descent_eq _
  exact ⟨c • conj κ • _, (reindex_equiv (formNegEquiv ..).symm).1.2 fun y x ↦ by
  simp only [modDescent, modDatum, Pi.smul_comp, map_smul, _root_.smul_apply,
    LinearMap.smul_apply, LinearIsometryEquiv.apply_symm_apply, CStarModule.inner_smul_left,
    RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  erw [← star_inj, mul_comm, mul_comm _ κ, ← K, inner_eq_petersson,
    h.isArrow_modDatum.1.coe_formLift]; simp_all [modKernel, pairTheta, Space.lift, Space.petersson,
    ← integral_conj, mul_assoc, isForm_neg_iff_and_integral_neg S S.neg, mul_left_comm _ c]; tauto⟩

namespace Data

seal U w Int.add Finset.univ Finset.sum Finset.prod

/-- The space of forms on the hermitian space at position (i, n) of the triangle whose type has
the doubled parameter `Data.gridParam` z i 0 n. -/
abbrev TriForm := (D.gridSpace i ..).Form (typeKernel (D.gridParam z i 0 n) _)

/-- The theta lift from forms at node (0, n) to node (0, n+1) of grid z, offset i, with
characters `Data.gridChar` of index n+i, harmonic `Data.gridHarmonic`, and indicator of the standard
inclusion modulo `Data.triangleModulus`. -/
def triLift : D.TriForm z i n →ₗ[ℂ] D.TriForm z i (n + 1) := modLift _ _ (gridChar ϑ (!z) (n + i))
  (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))
  (inclusionDatum (triangleModulus z ϑ).ResRing) ..

/-- For each i, the linear isometric isomorphism from forms at (0,0) to forms at (i,0), composed
of i passages to the opposite hermitian space. -/
def triNegEquiv : ∀ i, D.TriForm z 0 0 ≃ₗᵢ[ℂ] D.TriForm z i 0 := Nat.rec (.refl ..) fun _ ↦
  (·.trans (formNegEquiv ..))

/-- The space of forms at the base corner of the triangle: forms of level g on Y₀ if z is false,
forms fixed by principal level `Data.gridLevelGen` if true. -/
def triBase : Submodule ℂ (D.TriForm z 0 0) :=
  levelSpace (formRep ..) (z.rec D.chosenLevel (principalLevel _ D.gridLevelGen))

lemma triNegEquiv_formRep k y : ∀ i, D.triNegEquiv z i (formRep _ _ k y) =
  formRep _ _ k (D.triNegEquiv z i y) := Nat.rec rfl fun _ ↦ congrArg (formNegEquiv ..)

/-- Inner product formula for the first lift a in row i < m: a is injective on `Data.triBase`, and
for y there N₀⟨ax, ay⟩ (N₀ = `triangleOrder` z ϑ 0) is the sum over γ of C·`cosetTerm` x y γ divided
by the number of matrices over the residue ring, with one constant C. -/
lemma hasSum_inner_triLift (h : i < D.m) : ∃ C,
  ∀ ϑ (y : D.triBase z), let a y := D.triLift z ϑ i 0 (D.triNegEquiv z i y)
  (∀ v, (∀ x, ⟪v, x⟫ = ⟪a y, a x⟫) → v ∈ D.triBase z ∧ (v = 0 → y = 0)) ∧ ∀ x, HasSum (fun γ ↦ C *
    (cosetTerm (card (D.GridIndex z 0 1)) (gridChar ϑ (!z) i (D.GridIndex z 0 1))
    (triangleModulus z ϑ).places.conjClosureᶜ x y γ / card (D.GridIndex z 0 1 × D.GridIndex z 0 0 →
    (triangleModulus z ϑ).ResRing))) (triangleOrder z ϑ 0 * ⟪a x, a y⟫) := by
  have e := D.paramsCorrespond_grid false z i 0 0 rfl
  obtain ⟨C, -, H⟩ := rallis_inner_product_euler (T :=
    gridSpace ..) e.isEdge_jointHarmonic (by simp [card_gridIndex]; grind [Bool])
  use C, fun ϑ y ↦ ?_
  have r u := by simpa [triNegEquiv_formRep] using congr(D.triNegEquiv z i $(y.property u))
  specialize H (gridChar ϑ ..) (gridChar ϑ ..) (isSharp_modDatum (F := Pi.single
    (inclMatrix (triangleModulus z ϑ).ResRing .inl) 1) _ _ (.inr nonempty_modulus_places) _ (by
    simp only [Nat.reduceAdd, Pi.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, Decidable.not_not, forall_eq]
    exact inclMatrix_transpose_mul_self .inl) (by cases z <;> exact ((auxPair ..).tame_eq_one
    · <| places_levelModulus.ge.mt ·)) (by simp)) _ fun k ⟨u, a, e⟩ g ↦ congr($(r ⟨k, e ▸ by
    cases z; exacts [D.levelY_le_chosenLevel ϑ 0 ⟨u, (LevelPlaces.ker_reductionK₀_eq _).le a, rfl⟩,
      (mem_principalLevel_iff gridModulus_one_ideal _).2 a]⟩).val g)
  refine ⟨fun v p ↦ ⟨fun u ↦ ext_inner_right ℂ (((formRep ..).apply_bijective u).2.forall.2
    fun x ↦ ?_), fun o ↦ by simpa using H.1 (inner_self_eq_zero.1 (by erw [← p]; simp [o]))⟩,
    fun x ↦ ((H.2 _).mul_left _).congr_fun (by simp [cosetTerm, ← triNegEquiv_formRep, field,
      Bool.cond_false, -Bool.cond_eq_ite])⟩
  let o : Kf .. := ⟨u.val, by cases z; exacts [levelOf_le_Kf u.property, u.property.1]⟩
  choose k f using reductionK₀_surjective (blockGL ((triangleModulus z ϑ).reductionK₀ o,
    (1 : GL (Fin (D.t - z.toNat)) _)))
  erw [inner_formRep, one_smul, p, p, ← (gridSpace ..).inner_formRep k.val]
  repeat erw [(isEdgeFamily_of_paramsCorrespond (D.gridChar · _ _) _
    e).isArrow_modDatum.1.formRep_formLift_of_eq_smul (pairWeil_modDatum_single (y :=
    inclMatrix _ .inl) o k (by erw [f, ← map_inv]; simp [inclMatrix_inl]; rfl))]
  erw [inner_smul_left, inner_smul_right, ← mul_assoc, conj_mul', r, ← triNegEquiv_formRep,
    Circle.norm_coe, one_pow, one_mul]; rfl

private lemma triLift_adjoint_mem_base (h : i < D.m) (ϑ : D.MFoldTwist)
    (y : D.triBase z) (v : D.TriForm z 0 0)
    (hv : ∀ x : D.TriForm z 0 0, ⟪v, x⟫ =
      ⟪D.triLift z ϑ i 0 (D.triNegEquiv z i y),
        D.triLift z ϑ i 0 (D.triNegEquiv z i x)⟫) :
    v ∈ D.triBase z ∧ (v = 0 → y = 0) :=
  ((D.hasSum_inner_triLift z i h).choose_spec ϑ y).1 v hv

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

private abbrev triReverseChar (i : ℕ) (ϑ : D.MFoldTwist) (n : Type) [Fintype n] :=
  (D.gridChar ϑ (!z) (0 + i) n)⁻¹ * upsilonU1 ^ card n

private abbrev TriPolynomial (n : ℕ) :=
  MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n) ℂ

private abbrev TriResidueDatum (ϑ : D.MFoldTwist) (n : ℕ) :=
  Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n) (triangleModulus z ϑ).ResRing → ℂ

private noncomputable def triDescent (Φ : ∀ (_ n : ℕ), TriPolynomial (D := D) (z := z) n)
    (e : ∀ (ϑ : D.MFoldTwist) (_ n : ℕ), TriResidueDatum (D := D) (z := z) ϑ n)
    (ϑ : D.MFoldTwist) (i n : ℕ) : D.TriForm z i (n + 1) →ₗ[ℂ] D.TriForm z (i + 1) n :=
  modDescent _ _ (triReverseChar (D := D) (z := z) i ϑ) (Φ i n) (e ϑ i n) ..

private lemma exists_flipPoly_map_conj {E : Type} [Field E]
    {a b : Type} (s : a → ℤˣ) (t : b → ℤˣ)
    (p : MvPolynomial (NumberField.InfinitePlace E × a × b) ℂ) :
    ∃ q : MvPolynomial (NumberField.InfinitePlace E × b × a) ℂ,
      flipPoly s t (q.map conj) = p :=
  ⟨flipPoly t s (p.map conj), by
    apply p.induction_on <;> simp +contextual [flipPoly, Int.cast_smul_eq_zsmul, pairSign,
      -zsmul_eq_mul, smul_smul, ← Units.val_mul, mul_comm (t _)]⟩

private lemma triReverseChar_product {a b i n : ℕ}
    (hs : a + b = 2 * (n + 1)) (ϑ : D.MFoldTwist)
    {X Y : Type} [Fintype X] [Fintype Y]
    (h : card X + card Y = card (D.GridIndex z 0 a) + card (D.GridIndex z 0 b)) :
    D.gridChar ϑ (!z) (n + i).succ X * triReverseChar (D := D) (z := z) i ϑ Y =
      rankTwist (((upsilonU1 ^ ((n + 1) * D.h))⁻¹ * D.χ ^ (↑n + 1 : ℤ)) *
          (cond z 1 ϑ).toAutChar ^ (n + 1)) (D.GridIndex z 0 a ⊕ D.GridIndex z 0 b) := by
  have evenCard : (card (D.GridIndex z 0 a) + card (D.GridIndex z 0 b)) % 2 = 0 := by
    cases z
    · simp only [card_gridIndex, Bool.toNat_false, Nat.add_zero, Nat.sub_zero, zero_mul]
      rw [show D.r + a * D.t + (D.r + b * D.t) =
          2 * (D.r + (n + 1) * D.t) by
        calc
          _ = 2 * D.r + (a + b) * D.t := by ring
          _ = _ := by rw [hs]; ring]
      omega
    · simp only [card_gridIndex, Bool.toNat_true, zero_mul, Nat.add_zero]
      rw [show D.r + 1 + a * (D.t - 1) + (D.r + 1 + b * (D.t - 1)) =
          2 * (D.r + 1 + (n + 1) * (D.t - 1)) by
        calc
          _ = 2 * (D.r + 1) + (a + b) * (D.t - 1) := by ring
          _ = _ := by rw [hs]; ring]
      omega
  have evenSum : (card X + card Y) % 2 = 0 := h ▸ evenCard
  apply_fun Additive.ofMul
  cases z
  · simp only [card_gridIndex, Bool.toNat_false, add_zero, zero_mul, tsub_zero, gridChar, liftChar,
      μ₀, _root_.zpow_neg, zpow_natCast, Nat.succ_eq_add_one, Bool.not_false, TameChar.pow,
      cond_eq_ite, ↓reduceIte, Bool.not_true, triReverseChar, zero_add, _root_.mul_inv_rev,
      ofMul_mul, ofMul_pow, ofMul_inv, smul_add, smul_neg, neg_add_rev, neg_neg, rankTwist,
      Bool.false_eq_true, card_sum, ofMul_zpow] at *
    match_scalars <;> grind
  · simp only [card_gridIndex, Bool.toNat_true, zero_mul, add_zero, gridChar, liftChar, μ₀,
      _root_.zpow_neg, zpow_natCast, Nat.succ_eq_add_one, Bool.not_true, TameChar.pow, cond_eq_ite,
      Bool.false_eq_true, ↓reduceIte, twist_one_spec, mul_one, Bool.not_false, triReverseChar,
      zero_add, _root_.mul_inv_rev, ofMul_mul, ofMul_pow, ofMul_inv, smul_add, smul_neg,
      neg_add_rev, neg_neg, rankTwist, one_pow, card_sum, ofMul_zpow] at *
    match_scalars <;> grind

private lemma triangle_square
    (Φ : ∀ (_ n : ℕ), TriPolynomial (D := D) (z := z) n)
    (F : ∀ i n, i + n < D.m →
      IsEdgeFamily (triReverseChar (D := D) (z := z) i)
        (kernelPair (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n))
        (kernelPair (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1))) true (Φ i n))
    (e : ∀ (ϑ : D.MFoldTwist) (_ n : ℕ), TriResidueDatum (D := D) (z := z) ϑ n)
    (next : ∀ ϑ i n, e ϑ i (n + 1) = nextDatum (e ϑ i n))
    (i n : ℕ) (h : i + (n + 1) < D.m) :
    let descent := triDescent (D := D) (z := z) Φ e
    ∃ β : D.MFoldTwist → ℂ,
      (∀ (t : D.MFoldTwist) (y : D.TriForm z i (n + 1)) (v : D.TriForm z (i + 1) (n + 1)),
        triangleOrder z t n * ⟪v, D.triLift z t (i + 1) n (descent t i n y)⟫ =
          conj (β t)⁻¹ * triangleOrder z t (n + 2) *
            ⟪v, descent t i (n + 1) (D.triLift z t i (n + 1) y)⟫) ∧
      (z = false → D.CostsSquares 1 β ∧ ∃ κ, D.CostsSquares 0 κ ∧
        ∀ (t : D.MFoldTwist) (v : D.TriForm z i (n + 1 + 1)), ∃ x,
          (∀ (y : D.TriForm z i (n + 1)), ⟪D.triLift z t i (n + 1) y, v⟫ = ⟪y, x⟫) ∧
          ∀ (y : D.TriForm z (i + 1) n),
            ⟪descent t i n x, y⟫ = κ t * ⟪descent t i (n + 1) v, D.triLift z t (i + 1) n y⟫) := by
  dsimp only
  let b := triReverseChar (D := D) (z := z)
  have L {i n} (h : i + n < D.m) := isEdgeFamily_of_paramsCorrespond (D.gridChar · _ _) false
    (D.paramsCorrespond_grid _ z i 0 n rfl)
  have R {n i} h := Exists.intro _
    (isEdgeFamily_of_paramsCorrespond (b i) true (@paramsCorrespond_first_arrow n _ D i z h).2)
  obtain ⟨⟨H, g⟩, h₀, h₁, h₀', h₁', ⟨P, h₂⟩, _, h₂'⟩ := exists_isTameFor_costsSquares_one ⟨_,
    fun _ ↦ (n + 1) * D.h, _, _, by simpa using!
    (hasWeight_upsilonU1_pow (n.succ * D.h)).inv.mul (D.chi_hasWeight.zpow n.succ), by simp_all,
    ⟨D.nat_le_of_hasLogBound, le_rfl⟩, by clear * -; grind, fun _ ↦ by
    grw [le_of_add_le_right h.le]; use D.le_of_hasLogBound⟩ (D.omega_zpow_ne_one _) (cond z D.b₁ 1)
    ⟨_, n.succ_pos, by omega⟩, @L (i + 1) n (by lia), L h, F _ _ h.le, F _ _ h, R h, R h.le
  simp only [triLift, n.succ_add] at h₁ ⊢
  obtain ⟨Q, rfl⟩ := exists_flipPoly_map_conj
    (D.gridSigns z (i + 1) 0 _) (D.gridSigns z i 0 _) P
  have ht ϑ := H (cond z 1 ϑ)
  have S := one_square (gridSpace ..) (gridSpace ..) (gridSpace ..) (gridSpace ..) h₁' h₁ h₀ h₀'
    swapFirstTwo ?s (D.t - z.toNat) ?e ?t ?u ht ?v
  on_goal 1 =>
    have T := one_square (gridSpace ..) (gridSpace ..) (gridSpace ..) (gridSpace ..) h₂ h₀ h₁ h₂'
      swapFirstTwo ?s' 0 rfl ?t' ?u' ht ?v'
  case s | s' =>
    clear * -
    as_aux_lemma =>
      simp_rw [negCount_sumElim, card_neg_gridSigns_eq_sum, ← Finset.sum_add_distrib, entrySign_eq]
      grind
  case t | t' | e =>
    clear * -
    as_aux_lemma =>
      simp [card_neg_gridSigns_eq_sum, card_gridIndex]
      grind [Bool]
  case u | u' =>
    as_aux_lemma =>
      cases z <;> simp [card_gridIndex, Data.h, D.t_odd.pos] <;>
        nlinarith [D.k_add_t_add_one_le_h₂, D.r_add_six_le_t]
  case v | v' =>
    intro ϑ X Y _ _ h
    rw [inv_inv]
    exact triReverseChar_product (D := D) (z := z) (i := i) (n := n) (by omega) ϑ h
  choose C κ c _ _ S using S; choose _ _ _ _ _ T using T
  use (conj <| c · / κ), fun ϑ y z ↦ by
    simpa [triDescent, modDescent, next ϑ i n, modDatum_eq_sum _ _ (e ϑ i n),
      modDatum_eq_sum _ _ (nextDatum (e ϑ i n))] using!
      (S ϑ y (innerₛₗ ℂ z)).sum_eq_nextDatum (e ϑ i n)
  rintro rfl
  dsimp only [triDescent]
  choose c₁ n₁ e₁ using @exists_conj_modKernel_eq_swap
  choose _ _ hG using (SquareLaw.sum_fourier_eq_nextDatum (D.Y n) (Fin D.t)
    (isPrimitive_primAddChar _) <| isPrimitiveMulChar_of_isTameFor <| ht ·)
  obtain ⟨⟨_, M⟩, _, M₀⟩ := h₁'.petersson_descent_eq Q, h₂'.petersson_descent_eq _
  refine ⟨g (C := C / ‖κ‖ ^ 2) (by simp [*, field]), _, ?_, fun ϑ z ↦
    have A :=
      h₁.isArrow_modDatum.1.inner_formLift_adjoint h₁.isArrow_modDatum.2 (h₂.1 _).2 (h₁.1 true).2 z
    ⟨_, A, fun y ↦ by
    let u j := (triangleModulus false ϑ).flipScalar (D.GridIndex false 0 j)
    have K := by simpa using hG ϑ (e ϑ i n) (T ϑ (formRep _ _ (u n)⁻¹ y) (innerₛₗ ℂ z))
    simp_rw [← inner_smul_right, ← inner_sum, ← (modLift ..).map_smul, ← map_sum, ← map_smul₂] at K
    repeat erw [← map_sum₂, ← modDatum_eq_sum] at K
    erw [next ϑ i n]
    have K := congr(conj $(M₀ ..)).trans (by erw [map_mul, ← A, inner_conj_symm, K, ((formRep
      ..).inv_self_apply (u _) _).symm.trans
      (congrArg _ (h₀.isArrow_modDatum.1.formRep_formLift_of_eq_smul (k := u _) (by
      erw [pairWeil_apply, G.onHom_scalarFin]) _)), (formRep ..).self_inv_apply, inner_eq_petersson,
      h₂.isArrow_modDatum.2.coe_formLift, funext (formRep_apply _ _),
      ← ThetaKernel.lift_omega_left _ (h₁'.1.form_mem_rapidFunctions _).1 (1, u _)])
    erw [← inner_formRep (u n)⁻¹, inner_eq_petersson, funext (formRep_apply _ _),
      h₀'.isArrow_modDatum.2.coe_formLift]
    simp only [↓conj_petersson, petersson, Bool.not_false, Nat.succ_eq_add_one, Bool.toNat_false,
      Nat.add_zero, Nat.sub_zero, cond_eq_ite, Bool.false_eq_true, ↓reduceIte, coe_conjForm,
      Pi.star_apply, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, formRep_apply,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass, MulEquiv.coe_prodComm,
      Function.comp_apply, Prod.swap_prod_mk, pairChar_apply, star_mul', map_mul, div_self',
      map_one, Prod.mk_one_one, one_apply_eq_self] at K
    simp only [Space.lift, ← pairTheta.eq_1, ← modKernel.eq_1, Pi.star_apply, RCLike.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_comp, MonoidHom.coe_ofClass, MulEquiv.coe_prodComm, Function.comp_apply,
      Prod.swap_prod_mk, rep_apply_apply, Prod.mk_mul_mk, mul_one, mul_assoc, petersson,
      ← integral_conj, map_mul, e₁, integral_const_mul, mul_left_comm _ (c₁ ..), Bool.not_false,
      Nat.succ_eq_add_one, Bool.toNat_false, Nat.add_zero, Nat.sub_zero, cond_eq_ite,
      Bool.false_eq_true, ↓reduceIte, coe_conjForm, inv_mul_cancel, Prod.mk_one_one, formRep_apply,
      u] at K M ⊢
    erw [K, (eq_inv_mul_iff_mul_eq₀ (by simpa using left_ne_zero_of_mul_eq_one (n₁ ..))).2 (M ..)]
    simp [← mul_assoc, inner_smul_right]; rfl⟩⟩
  apply_rules (transparency := .instances) [CostsSquares.mul _ _ (zero_add 0).le] <;> first
    | exact .of_norm_sq_eq_mul_card_zpow 1 _ 0 (by simp [*, lValueProd, div_pow]; rfl)
    | exact .of_norm_sq_eq_mul_card_zpow 1 1 (-.ofNat _) (by simp [field]; tauto)
    | exact .of_norm_sq_eq_mul_card_zpow 1 1 (.ofNat _) (by simp [inv_eq_iff_eq_inv, field]; tauto)

/-- For some descents d, the lifts `Data.triLift`, the orders `Data.triangleOrder`, the cost
`Data.CostsSquares` and the embeddings of `Data.triBase` in the forms at (i, 0) form a triangle
`IsTriangle` of size m; the cost bound and second law are asserted for z false only. -/
theorem exists_isTriangle : ∃ d, IsTriangle D.m (D.triangleOrder z) D.CostsSquares (D.triLift z) d
    (fun i ↦ (D.triNegEquiv z i).toLinearIsometry.comp (D.triBase z).subtypeₗᵢ) (z = false) := by
  let b i ϑ n [Fintype n] := (D.gridChar ϑ (!z) (0 + i) n)⁻¹ * upsilonU1 ^ card n
  have L {i n} (h : i + n < D.m) := isEdgeFamily_of_paramsCorrespond (D.gridChar · _ _) false
    (D.paramsCorrespond_grid _ z i 0 n rfl)
  choose! Φ F using fun i n h ↦ Exists.intro _
    (isEdgeFamily_of_paramsCorrespond (b i) true (@paramsCorrespond_first_arrow n _ D i z h).1)
  choose! p H using fun i h ϑ ↦ (L h).exists_adjoint_first_arrow (gridSpace ..) (gridSpace ..) ϑ
    (inclusionDatum (triangleModulus z ϑ).ResRing) (F i 0 h)
  let e ϑ i : ∀ n, Matrix (D.GridIndex z 0 (n + 1)) _ _ → ℂ := Nat.rec (p i ϑ) fun _ ↦ nextDatum
  let descent := triDescent (D := D) (z := z) Φ e
  refine ⟨descent, ?_⟩
  refine { cost_one := .one
           cost_mul := .mul
           square_law := triangle_square (D := D) (z := z) Φ F e (fun _ _ _ ↦ rfl)
           length_one := ?_ }
  intro i h ϑ y
  refine ⟨H i h ϑ _, ?_⟩
  obtain ⟨member, zero⟩ := triLift_adjoint_mem_base (D := D) (z := z) i h ϑ y _ fun _ ↦
    ((D.triNegEquiv z i.succ).symm.inner_map_eq_flip ..).trans (H i h ..).symm
  exact ⟨⟨_, member⟩, (D.triNegEquiv z i.succ).right_inv _,
    fun eq ↦ zero (Subtype.ext_iff.1 eq)⟩

end Data

end

end GRH
