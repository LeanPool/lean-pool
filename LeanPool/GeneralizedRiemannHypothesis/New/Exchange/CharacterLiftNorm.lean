/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.CompactLift.RallisFormula
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.GradingsOfY
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.FitTwists

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: general results applied to the objects of this proof.

How the norm of a theta lift depends on twists. For every tame twist, the theta lift from U(W_j) to
a definite unitary group of much larger rank is injective, and its Gram form is a non-zero
twist-free constant times an explicit count at the level and the twist's conductor times a sum of
Hecke operators, which also enters the chain's norm and so cancels. The Rallis inner product in the
convergent range, with small-support data giving injectivity at a level, is known. Related work:
J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992;
Cossutta–Marshall, Theta lifting and cohomology growth in p-adic towers, arXiv 1106.2765, 2011;
Rallis, Injectivity properties of liftings associated to Weil representations, 1984; Rallis,
L-functions and the oscillator representation, 1987.

Also holds known results stated on this proof's data: Critical Hecke L-values of CM fields as
squared norms of theta lifts from U(1) (known result; see Lib.SiegelWeil.RallisInner.SharpData).

This file: Norm of the adjoint lift from W_j: twist-free constant, explicit count, Hecke sum.
Squared norm of the theta lift from U(1) is a Hecke L-value. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Fin AutChar Finset Fint Fintype Function Matrix AuxPair LevelPlaces Space Sum

seal algFormCoeff

seal petersson

variable {E r n} [Field E] [CMType E] [Fintype n] [Fintype r] [WeilData E] (O : AuxPair E r n) {P}
  (D : Data P) (ϑ : D.TameChar) {s} {j : D.LiftIndex}

/-- Let l fit O, W be nonzero and y a form on W. If ⟨z, Ξ⟩ = ⟨y, θΞ⟩ for all Ξ (θ = `AuxPair.θ`),
then z is the algebraic form of the lift of y to I_n with datum `AuxPair.fockDatum` at
`highestVector`. -/
lemma AuxPair.adjoint_theta_eq_formLift [Nonempty r] {l} (h : O.FitsParams l) {y :
  O.W.Form _} {z} (a : ∀ Ξ, inner ℂ z Ξ = O.W.petersson y (O.θ Ξ)) : z.val =
  (stdSpace ..).toAlgForm O.isHCParam_paramV (formLift O.pairThetaKernel (typeKernel l _) _
  (O.fockDatum (highestVector _ O.paramV)) y) := (h.isEdge.isArrow O.a O.b O.auxDatum.property).elim
  fun A
  B ↦ congrArg _ (ext_inner_right ℂ fun Ξ ↦ by erw [a, LevelForm.inner_eq_petersson (stdSpace ..)
  O.isHCParam_paramV, ofAlgForm_toAlgForm, ← inner_eq_petersson _ ⟨_, isForm_ofAlgForm
  O.isHCParam_paramV Ξ.val⟩, A.inner_formLift_adjoint B rfl (by simp), ← inner_smul_right,
  O.theta_eq_smul_star_lift_swap, mul_comm, ← B.coe_formLift ⟨_, _⟩]; rfl : z = ⟨_, fun k ↦ by
  erw [← toAlgForm_formRep, A.formRep_formLift, ← star_highestVector, O.pairWeil_fockDatum]; simp⟩)

/-- Let y be automorphic and rapidly decreasing on U(W), fixed by the principal level at the
places M. Its theta lift by v ⊗ Υ is ∏_{w∈Q} #GL_r(k_w) times its lift by the datum
`modDatum` with real part v and function `AuxPair.levelIndicator`; Υ = `AuxPair.auxDatum`. -/
lemma AuxPair.lift_auxDatum_eq_lift_modDatum v {y} (hy : y ∈ O.W.rapidFunctions) (h : HasLevel y
  (levelOf O.chosenPlace ⊥)) : lift O.pairThetaKernel (integrated _ v O.auxDatum) y = lift
  O.pairThetaKernel (modDatum _ _ _ ((Nat.card (O.TwistGL r) : ℂ) • O.levelIndicator) v) y := by
  have e A f g :=
    (O.pairThetaKernel.lift_equivariant hy.1 (integrated _ v f) (1, (O.twistLift A).val) 1 g).symm
  simp_all [upsilon_eq_sum, ← Prod.mk_one_one, fun A ↦ h _ (mem_levelOf.2 ⟨(O.twistLift A).property,
      funext
    (congrFun (reduceFamily_liftResidue (w := O.placeAt) _) <| inl ·)⟩),
    (O.pairThetaKernel.exists_clm_lift hy).choose_spec, funext_iff, modDatum, Pi.smul_comp]

omit [WeilData E] in
/-- Let F be γ times `AuxPair.levelIndicator`, γ = ∏_{w∈Q} #GL_r(𝔽_w), on n × r matrices modulo the
product of the places of M and Q. Where F(y) ≠ 0, the rows of y indexed by ι form the identity, and
∑|F(y)|² = γ²(∏_{w∈Q} Nw)^{tr}. -/
lemma AuxPair.levelIndicator_support_and_normSq : let F :=
    (Nat.card (O.TwistGL r) : ℂ) • O.levelIndicator
  (∀ y, F y ≠ 0 → (inclMatrix (O.levelModulus 1).ResRing O.incl)ᵀ * y = 1) ∧ star F ⬝ᵥ F =
    Nat.card (O.TwistGL r) ^ 2 * (∏ i, (O.twistPlace i).q) ^ (O.rankDiff * card r) := by
  let e := Equiv.ofBijective (fun (y : Matrix n r _) i ↦ (y.map (levelResidueAt i) ·))
    (Injective.bijective_of_nat_card_le (fun _ _ ↦
      ((O.levelModulus 1).matrix_ext_modulusResidue O.apart.injective).2 ∘ congrFun)
      (by simp [Matrix, ↓Nat.card_pi, O.card_levelModulus_resRing, ↓card_ResField, prod_pow]))
  have selection : O.levelIndicator = (if e · ∈ piFinset fun i ↦ piFinset fun a ↦
      ite (i.isRight ∧ a ∈ (univ.map O.incl)ᶜ) univ {inclMatrix _ O.incl a} then 1 else 0) := by
    funext y
    simp only [AuxPair.levelIndicator, e, Equiv.ofBijective_apply]
    congr 1
    apply propext
    have selectedRow (i : O.TwistIndex) (b : r) :
        inclMatrix (ResField (O.twistPlace i)) O.incl (O.incl b) =
          (1 : Matrix r r _) b := by
      funext j
      simp [inclMatrix, Matrix.one_apply]
    have inside (b : r) : O.incl b ∈ univ.map O.incl :=
      Finset.mem_map.2 ⟨b, Finset.mem_univ _, rfl⟩
    constructor
    · rintro ⟨left, right⟩
      rw [mem_piFinset]
      intro i
      rw [mem_piFinset]
      cases i with
      | inl i =>
        intro a
        simp only [Sum.isRight_inl, Bool.false_eq_true, false_and, ↓reduceIte]
        exact Finset.mem_singleton.2 (congrFun (left i) a)
      | inr i =>
        intro a
        by_cases edge : a ∈ univ.map O.incl
        · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 edge
          rw [ite_eq_right (fun h ↦ (Finset.mem_compl.1 h.2) (inside b))]
          exact Finset.mem_singleton.2 ((congrFun (right i) b).trans (selectedRow i b).symm)
        · rw [ite_eq_left ⟨rfl, Finset.mem_compl.2 edge⟩]
          exact Finset.mem_univ _
    · intro h
      rw [mem_piFinset] at h
      constructor
      · intro i
        funext a
        have entry := mem_piFinset.1 (h (.inl i)) a
        simp only [Sum.isRight_inl, Bool.false_eq_true, false_and, ↓reduceIte] at entry
        exact Finset.mem_singleton.1 entry
      · intro i
        ext a b
        have entry := mem_piFinset.1 (h (.inr i)) (O.incl a)
        rw [ite_eq_right (fun h ↦ (Finset.mem_compl.1 h.2) (inside a))] at entry
        exact congrFun ((Finset.mem_singleton.1 entry).trans (selectedRow i a)) b
  constructor
  · intro y hy
    have support : (∀ i : O.ChosenIndex, y.map (levelResidueAt (.inl i)) = inclMatrix _ O.incl) ∧
        ∀ i : O.TwistIndex, (y.map (levelResidueAt (.inr i))).submatrix O.incl id = 1 := by
      by_contra bad
      have zero : O.levelIndicator y = 0 := ite_eq_right bad
      exact hy (by simp [zero])
    change (inclMatrix (O.levelModulus 1).ResRing O.incl)ᵀ * y = 1
    rw [inclMatrix_transpose_mul]
    apply ((O.levelModulus 1).matrix_ext_modulusResidue O.apart.injective).2
    intro i
    change (y.map (levelResidueAt i)).submatrix O.incl id =
      (1 : Matrix r r _).map (levelResidueAt i)
    rw [show (1 : Matrix r r _).map (levelResidueAt i) = 1 from
      map_one ((levelResidueAt i).mapMatrix)]
    cases i with
    | inl i => rw [support.1 i, ← inclMatrix_transpose_mul, inclMatrix_transpose_mul_self]
    | inr i => exact support.2 i
  · rw [selection]
    simp [dotProduct, ← e.symm.sum_comp, apply_ite, ← card_ResField, card_compl,
      -mem_compl, -mem_piFinset]
    simp [AuxPair.rankDiff, pow_two, Finset.prod_pow, ← pow_mul, mul_comm]
    congr 1

/-- The number [K₀ : K′ ∩ K₀] γ² (∏_{w∈Q} Nw)^{tr} / #GL_r(R), with K′ = `AuxPair.levelGroup`, γ =
∏_{w∈Q} #GL_r(𝔽_w), R = O_E/MQ. -/
noncomputable def AuxPair.gramFactor : ℂ := stdLevelIndex O.levelGroup * Nat.card (O.TwistGL r) ^ 2
  * (∏ w, (O.twistPlace w).q) ^ (O.rankDiff * card r) / card (GL r (O.levelModulus 1).ResRing)

/-- The term ρ(γ)⟨y', R(γ)y⟩ (`cosetTerm`, rank n' = r + t, character μ_j⁰ϑυ^{⌊n'/2⌋}, γ modulo
elements integral off 𝔪𝔪Bar) divided by #(O_E/𝔪)^{n'r}, for 𝔪 = MQ. -/
noncomputable abbrev Data.rallisTerm j (V : Space _ _ s) (y' y : D.principalForms V) γ :=
  cosetTerm (card (D.Y 1)) (D.auxPair ϑ j).b (D.𝔪 ϑ 1).places.conjClosureᶜ y'.val y γ / card
  (D.Y 1 × D.RowIndex → (D.𝔪 ϑ 1).ResRing)

/-- For each eigensystem p there is a family F such that, for every form y on Y₀ of eigensystem
p and every split w with w, wBar not among the chosen places over g, the lift ιy for the
trivial twist has eigensystem F_w at w. -/
lemma Data.exists_isSphericalWith_iota p : ∃ F : _ → _, ∀ y ∈ D.eigenPart _ p,
  ∀ w (h : D.IsSplitOffLevel w), IsSphericalWith (rightRegular ..) h.1 (F w) (D.ι .one y).val := by
  simp only [ι, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    isSphericalWith_toAlgForm_iff]
  rw [← val_last D.m]
  induction last _ using Fin.induction with
  | zero => exact ⟨_, fun _ h _ ↦ D.isSphericalWith_of_mem_eigenPart _ h⟩
  | succ i ih =>
    refine ⟨_, fun y a w h ↦
      (isSphericalWith_formLift card_sum ?_ ?_ h.1 ((projOn_integrated ..).trans (congrArg _
      (projOn_name_vacElem _ ?_))) (D.isArrow_datumY _ i.isLt).1 (ih.choose_spec y a w h)).smul⟩
    any_goals apply HasWeight.charUnramifiedAt <;> apply (auxPair ..).tame_eq_one
    all_goals
      simp_all [places_levelModulus, IsSplitOffLevel, auxPair, levelPlaces]
    all_goals tauto

/-- Adjointness for 1 ≤ j ≤ m: the class sum inner product of θ_j^* y with a form Ξ on V_j
equals the Petersson product on W_j of y with the theta lift θΞ for the pair (W_j, V_j). -/
lemma Data.inner_auxLift y Ξ : inner ℂ (D.auxLift ϑ j y) Ξ = (D.spaceW j).petersson y ((D.auxPair ϑ
  j).θ Ξ) := (exists_theta_to_principalForms ..).choose_spec j.property Ξ ▸
  LinearMap.adjoint_inner_left ..

/-- For 1 ≤ j ≤ m there is A ≠ 0 such that, for every tame ϑ, θ_j^* is injective on forms of
principal level g on W_j, and ⟨θ_j^* y', θ_j^* y⟩ = A·δ·∑_γ R_j(y', y, γ) for such forms,
δ = `AuxPair.gramFactor`, R_j = `Data.rallisTerm`.

How the norm of a theta lift depends on twists. -/
lemma Data.auxLift_injective_and_hasSum_inner : ∃ A ≠ 0, ∀ ϑ, Injective (D.auxLift ϑ j) ∧ ∀ x y,
  HasSum (A * (D.auxPair ϑ j).gramFactor * D.rallisTerm ϑ j _ x y ·)
  (inner ℂ (D.auxLift ϑ j x) (D.auxLift ϑ j y)) := by
  obtain ⟨C, hC, H⟩ := rallis_inner_product_euler (S :=
    D.spaceW j) (D.fitsParams_auxPair .one j).isEdge (by grind [card_rowIndex, card_V])
  use C * card (WeylIndex (D.Y 1) (D.auxPair .one j).κ), mul_ne_zero hC NeZero.out, fun ϑ ↦ ?_
  let O := D.auxPair ϑ j
  obtain ⟨A, f, c⟩ := ((D.fitsParams_auxPair ..).isEdge.isArrow O.a O.b O.auxDatum.property).1,
    O.levelIndicator_support_and_normSq
  have U (y : D.principalForms (D.spaceW j)) :=
    have adjoint := O.adjoint_theta_eq_formLift (D.fitsParams_auxPair ϑ j) (D.inner_auxLift ϑ y)
    have equalLift := O.lift_auxDatum_eq_lift_modDatum _ (A y.val).1
      (mem_levelSpace_formRep_iff.1 y.property)
    have liftForm := A.eq_formLift_of_coe_eq _ ((A.coe_formLift y.val).trans equalLift)
    (congrArg (ofAlgForm O.paramV 1) adjoint).trans
      ((ofAlgForm_toAlgForm ..).trans (congrArg Subtype.val liftForm))
  have sharp := isSharp_modDatum (S := D.spaceW j)
    (stdSpace D.E (D.Y 1)) O.b
    (.inr (by apply nonempty_modulus_places)) _ f (O.tame_eq_one · <|
      places_levelModulus.ge.mt ·) (by
        simp [↓c, prod_eq_zero_iff, fun i ↦ (O.twistPlace i).ne_bot])
  replace H (y : D.principalForms (D.spaceW j)) := H O.a O.b sharp _
    (mem_levelSpace_formRep_iff.1 y.property · ∘ by
      simp [O.ker_reductionK₀_eq, levelOf, funext_iff]
      tauto)
  refine ⟨.of_ker _ (fun y z ↦ ?_), fun x y ↦ ?_⟩
  · exact Subtype.ext ((H y).1 (Subtype.ext (U y ▸ z ▸ map_zero _)))
  · erw [LevelForm.inner_eq_petersson (stdSpace ..) O.isHCParam_paramV, U, U]
    exact (((H y).2 x.val).mul_left _).congr_fun fun _ ↦ by
      push_cast [gramFactor, c]
      ring!


/-- Let 1 ≤ j ≤ m, w split, w, wBar off the chosen places above g and Q, y on W_j of eigensystem
p, with Hecke polynomial P at w. Then θ_j^*y is spherical at w, eigenvalue ∏_{l<n−r}(1 −
q^{l+r/2}χ_W(w)X)·P(q^{(n−r)/2}χ_Wχ_V⁻¹(w)X); r, n ranks of W_j, V_j. -/
lemma Data.lifts_auxLift {p y} (hy : y ∈ D.eigenPart _ p) : (D.auxPair ϑ j).Lifts (D.auxLift ϑ j y)
  (p ⟨·, ·⟩) := fun w hw hS ↦ adjoint_theta_eq_formLift _ (D.fitsParams_auxPair ϑ j)
  (D.inner_auxLift ϑ y) ▸ (isSphericalWith_toAlgForm_iff ..).2 (isSphericalWith_formLift (by
    simp [AuxPair.rankDiff]) (HasWeight.charUnramifiedAt rfl rfl) (by grind
  [HasWeight.charUnramifiedAt, tame_eq_one]) hw (by simp_all [auxDatum, projOn_name_vacElem,
  places_levelModulus]) ((D.fitsParams_auxPair ϑ j).isEdge.isArrow _ _ (auxDatum _).property).1
  (D.isSphericalWith_of_mem_eigenPart _ hy ⟨hw, by simp_all [auxPair, levelPlaces]⟩))

/-- For 1 ≤ j ≤ m, the lift θ_j^* from W_j to V_j is injective on forms of parameter ς and
principal level g. -/
lemma Data.auxLift_injective : Injective (D.auxLift ϑ j) :=
  (D.auxLift_injective_and_hasSum_inner.choose_spec.2 ϑ).1

/-- For 1 ≤ j ≤ m, θ_j^* is equivariant for the product of the GL_r(𝔽_w) over the chosen w above
g: it intertwines `Data.principalRep` on forms on W_j with `AuxPair.formAction` on forms on V_j. -/
lemma Data.auxLift_principalRep s y : D.auxLift ϑ j (D.principalRep _ s y) =
  (D.auxPair ϑ j).formAction s (D.auxLift ϑ j y) := ext_inner_right ℂ
  (((formAction _).apply_bijective s).2.forall.2 fun Ξ ↦ by
  rw [inner_auxLift, ← funext (theta_mul_eq_theta_formAction _ _ (reduceFamily_liftResidue s) Ξ),
    ← (exists_theta_to_principalForms ..).choose_spec j.property]; exact
    (inner_formRep ..).trans ((innerAt_formAction ..).trans
    ((exists_theta_to_principalForms ..).choose.adjoint_inner_left ..)).symm)

open ComplexConjugate MeasureTheory Complex MulAction Subgroup

attribute [-simp] Nat.card_eq_fintype_card mem_classAut

variable {E n : _} [Field E] [CMType E] [WeilData E] [Fintype n] (X : LValueData E n)

attribute [local simp] prod_eq_zero_iff card_ResField places_levelModulus classSum apply_eq_evalForm
  AuxPair.rankDiff

unseal univ in
/-- Ξ lifts the constant system 1 (`AuxPair.Lifts`): at w ≠ wBar, both off M and Q, it is spherical
with
Hecke polynomial ∏_{l<|n|−1}(1 − q^lαT)·(1 − q^{|n|−1}αβ⁻¹T), where α, β are `AutChar.frobValue` of
a, b against ranks 1, |n|. -/
lemma LValueData.auxPair_lifts_trivialLift : X.auxPair.Lifts X.trivialLift 1 := fun _ hw h ↦ by
  have := hecke_transfer_of_equivariant (k :=
    X.auxPair.rankDiff) (by simp [X.one_lt_card.le]) (X.a_hasWeight.charUnramifiedAt rfl rfl) (by
    apply X.b_hasWeight.charUnramifiedAt <;> grind [unramified]) hw (f :=
    X.auxPair.auxDatum.val) (projOn_name_vacElem _ (by aesop)) (stdClassSum X.chosenLevel
    fun g ↦ by use ⟨(X.kernelValue 1 · g), ?_⟩ <;> simp [kernelValue, funext_iff]) 1 (rightRegular
    ..) fun g _ ↦ by ext1; simpa [trivialLift, kernelValue,
    rep_apply_apply] using! congr($(X.trivialLift_eq_stdClassSum_translate g) _).symm
  rw [show (_ : _ →ₗ[ℂ] _) _ = ↑X.trivialLift by ext1; simp [trivialLift]; rfl] at this
  simpa [IsSphericalWith, (isSphericalWith_trivialHecke _ _).2, heckePolyEval, smul_smul,
    sum_range_succ]

private lemma euler_normalize {L M C H Z B X Y I P Q G K : ℂ}
    (euler : L * M * C * H = Z * B * X * Y * I * (P * Q))
    (twist : G * M = Y * Q) (nonzero : M ≠ 0) :
    Z * B * I * (X * P) * G * K = L * C * H * K := by
  apply mul_right_cancel₀ nonzero
  calc
    _ = Z * B * I * (X * P) * (G * M) * K := by ring
    _ = Z * B * X * Y * I * (P * Q) * K := by rw [twist]; ring
    _ = _ := by rw [← euler]; ring

private lemma LValueData.scaled_lift_eq_ofAlgForm :
    let O := X.auxPair
    (stdLevelIndex X.chosenLevel : ℂ) • Space.lift O.pairThetaKernel
      (modDatum O.W (stdSpace E n) (O.levelModulus 1)
        ((Nat.card (O.TwistGL Unit) : ℂ) • O.levelIndicator)
        (O.harmonicPoly (highestVector _ O.paramV))) (fun _ ↦ 1) =
      (ofAlgForm O.paramV 1) X.trivialLift.val := by
  let O := X.auxPair
  have o := ((stdSpace E Unit).isAutomorphic_const 1).mem_rapidFunctions
  refine (eq_inv_smul_iff₀ (by simp)).1 ((O.lift_auxDatum_eq_lift_modDatum
    (O.harmonicPoly (highestVector _ O.paramV)) o (by simp)).symm.trans (funext fun _ ↦
    (integral_quotMeasure_eq_classSum (by simpa using! (pairThetaKer ..).theta_rat_mul) (by
    simp_intro _ [X.theta_pairWeil_fockDatum, O]; rfl) _ (X.kernelForm_invariant.2.trans fun _ ↦ by
    simp_intro ..)).trans (congrArg _ ?_) : _ = (_ : ℂ)⁻¹ • ofAlgForm O.paramV 1 X.trivialLift.val))
  simp [O, algFormCoeff_apply, trivialLift, star_highestVector]

omit [WeilData E] in
private lemma assemble_euler_factors {L Z B V H I K : ℂ}
    (Q : ((L * ∏ i, (↑((X.twistPlace i).q - 1) : ℂ)) * V) * H /
        ((∏ i, (↑(X.chosenPlace i).q : ℂ)) ^ card n *
          (∏ i, (↑(X.twistPlace i).q : ℂ)) ^ card n) =
      (Z * B) * (∏ i, (1 - 1 / (↑(X.chosenPlace i).q : ℂ) ^ card n)) *
        (∏ i, (1 - 1 / (↑(X.twistPlace i).q : ℂ) ^ card n)) * I) :
    Z * B * I * (∏ i, (↑((X.chosenPlace i).q ^ card n - 1) : ℂ)) *
      (∏ i, ∑ a ∈ range (card n), (↑(X.twistPlace i).q : ℂ) ^ a) * K = L * V * H * K := by
  have chosen (i : X.ChosenIndex) : (↑((X.chosenPlace i).q ^ card n - 1) : ℂ) =
      (1 - 1 / (↑(X.chosenPlace i).q : ℂ) ^ card n) * (↑(X.chosenPlace i).q : ℂ) ^ card n := by
    have positive : 1 ≤ (X.chosenPlace i).q ^ card n :=
      Nat.one_le_pow _ _ (X.chosenPlace i).one_lt_q.le
    rw [Nat.cast_sub positive, Nat.cast_pow, Nat.cast_one]
    have nonzero : (↑(X.chosenPlace i).q : ℂ) ≠ 0 := by
      exact_mod_cast (lt_trans Nat.zero_lt_one (X.chosenPlace i).one_lt_q).ne'
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ nonzero)]
  have twist (i : X.TwistIndex) :
      (∑ a ∈ range (card n), (↑(X.twistPlace i).q : ℂ) ^ a) * ↑((X.twistPlace i).q - 1) =
        (1 - 1 / (↑(X.twistPlace i).q : ℂ) ^ card n) * (↑(X.twistPlace i).q : ℂ) ^ card n := by
    rw [Nat.cast_sub (X.twistPlace i).one_lt_q.le, Nat.cast_one, geom_sum_mul]
    have nonzero : (↑(X.twistPlace i).q : ℂ) ≠ 0 := by
      exact_mod_cast (lt_trans Nat.zero_lt_one (X.twistPlace i).one_lt_q).ne'
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ nonzero)]
  have denom :
      (∏ i, (↑(X.chosenPlace i).q : ℂ)) ^ card n *
        (∏ i, (↑(X.twistPlace i).q : ℂ)) ^ card n ≠ 0 := by
    have chosenNe (i : X.ChosenIndex) : (↑(X.chosenPlace i).q : ℂ) ≠ 0 := by
      exact_mod_cast (lt_trans Nat.zero_lt_one (X.chosenPlace i).one_lt_q).ne'
    have twistNe (i : X.TwistIndex) : (↑(X.twistPlace i).q : ℂ) ≠ 0 := by
      exact_mod_cast (lt_trans Nat.zero_lt_one (X.twistPlace i).one_lt_q).ne'
    simp [chosenNe, twistNe]
  have euler := (div_eq_iff denom).1 Q
  have chosenProduct := (Finset.prod_congr rfl (fun i _ ↦ chosen i) :
    (∏ i, (↑((X.chosenPlace i).q ^ card n - 1) : ℂ)) = _)
  have twistProduct := (Finset.prod_congr rfl (fun i _ ↦ twist i) :
    (∏ i, (∑ a ∈ range (card n), (↑(X.twistPlace i).q : ℂ) ^ a) *
      ↑((X.twistPlace i).q - 1)) = _)
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at chosenProduct
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow] at twistProduct
  have twistFactors : (∏ i, (↑((X.twistPlace i).q - 1) : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro i _
    exact_mod_cast (Nat.sub_pos_of_lt (X.twistPlace i).one_lt_q).ne'
  rw [chosenProduct]
  exact euler_normalize euler twistProduct twistFactors


omit [WeilData E] in
private lemma localLevel_add_star_pair {w : FinPlace E} {R D : Set (FinPlace E)}
    (hw : w ∉ D) :
    localLevel Unit ((R ∪ {w, star w}) \ D) =
      localLevel Unit {w} ⊓ localLevel Unit (R \ D) := by
  ext x
  simp only [Subgroup.mem_inf, mem_localLevel, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    exact ⟨h w ⟨Or.inr (Set.mem_insert _ _), hw⟩, fun v hv ↦ h v ⟨Or.inl hv.1, hv.2⟩⟩
  · rintro ⟨hwx, hR⟩ v ⟨hv | hv, hd⟩
    · exact hR v ⟨hv, hd⟩
    · rcases (Set.mem_insert_iff.1 hv) with rfl | hv
      · exact hwx
      · rw [Set.mem_singleton_iff.1 hv]
        exact Gf.atPlace_star_mem_iff.2 hwx

private lemma cofinal_product_limit {ι : Type*} [DecidableEq ι]
    (T : Finset ι → Finset ι) (hT : ∀ R, R ≤ T R)
    {f : ι → ℂ} {g : Finset ι → ℂ} {a b : ℂ}
    (p : HasProd f a) (q : Filter.Tendsto g Filter.atTop (nhds b))
    (step : ∀ w R, (∏ i ∈ T (insert w R), f i) * g (T (insert w R)) =
      (∏ i ∈ T R, f i) * g (T R)) :
    a * b = (∏ i ∈ T ∅, f i) * g (T ∅) := by
  have product : Filter.Tendsto (fun R : Finset ι ↦ ∏ i ∈ R, f i) Filter.atTop (nhds a) := p
  apply tendsto_nhds_unique_of_frequently_eq (product.mul q) tendsto_const_nhds
  refine Filter.frequently_atTop.2 fun R ↦ ⟨T R, hT R, ?_⟩
  exact R.induction rfl fun w R _ h ↦ (step w R).trans h

/-- For even rank n ≥ 4, ⟨Ξ, Ξ⟩ = C·`hookNumber`·d·L^S(n/2, μ⁻¹)·(∏_{w ∈ Q} Nw)^{n−1}, where d is
the dimension of the weight, S the set of the places of M and Q, and C ≠ 0 depends on X only
through the places of M.

Known result: Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1). -/
lemma LValueData.inner_trivialLift_self_eq_L {k} (hM : 2 * k = card n) (hk : 1 < k) :
    let C := (stdSpace E n).quotMeasure.real ⊤ * (stdSpace E Unit).quotMeasure.real ⊤ / eulerProd
      (K := E) realZetaCoeff (card n / 2 :); C ≠ 0 ∧ inner ℂ X.trivialLift X.trivialLift =
      C * (∏ i, ((X.chosenPlace i).q - 1) :) * hookNumber X.auxPair.κ (rankAt n) * card (WeylIndex n
      X.auxPair.κ) * X.μ⁻¹.L X.places k * (∏ i, (X.twistPlace i).q :) ^ (card n - 1) := by
  let O := X.auxPair
  have G (w : FinPlace E) := And.intro
    ((index_rangeParabolic (R := ResField w) O.incl).trans (index_stabilizer_line (O.incl ())
    fun _ ↦ forall_congr' (by grind [lt_iff_le_not_ge, le_Prop_eq]))) ((congrArg _ (ext fun _ ↦
    funext_iff.trans Unique.forall_iff : stabilizer (GL n (ResField w)) (inclMatrix (ResField w)
    O.incl).col = _)).trans (index_stabilizer_GL_vector (by simp [inclMatrix, funext_iff])))
  obtain ⟨⟨f, c⟩, ⟨A, B⟩, ⟨⟩⟩ := O.levelIndicator_support_and_normSq, (by simpa [realZetaCoeff,
    apply_ite] : (∀ w : FinPlace E, ‖realZetaCoeff w‖ ≤ 1) ∧ 1 < (k : ℝ)), (by lia : k = card n / 2)
  let S := univ.map ⟨_ ∘ X.placeAt ⊕ᵥ X.placeAt,
    (star_injective.comp X.apart.injective).sumElim X.apart.injective X.apart.star_ne⟩
  let D := X.places.conjClosure
  have a w : w ∈ S ↔ w ∈ D := by simp [S, D]; grind [star_star]
  obtain ⟨o, U⟩ := ((stdSpace E Unit).isAutomorphic_const 1).mem_rapidFunctions,
    places_levelModulus (S := X.toLevelPlaces) (c := 1) ▸ isSharp_modDatum (stdSpace
    ..) O.b (by simp) _ f (by simp_all [unramified, O])
      (by simp [↓c, NeZero.ne, fun i ↦ (O.twistPlace i).ne_bot])
  have p := by simpa [heckeCoeff, Set.indicator, cpow_neg, ← HeckeChar.atUnif.eq_1] using
    (hasProd_eulerProd (X.hasWeight.inv.isHeckeOfType.norm_heckeCoeff_le (S := D)) B).div₀
                 (hasProd_eulerProd A B) (by simp [eulerProd_eq_exp, *])
  obtain ⟨⟨i, P⟩, F⟩ := inner_product_formula (hM ▸ by simpa) O.a O.b (U.clean (O.harmonicPoly
    (highestVector _ O.paramV))) o o, (fockPairing_toPoly_toPoly (conj ∘ highestVector O.κ _)
    _).trans (congrArg _ (gramForm_highestVector_self (O.isHCParam_paramV ·|>.1)))
  let T R := S ∪ R.image star ∪ R
  have closed (w : FinPlace E) (R : Finset (FinPlace E)) :
      w ∈ T R ↔ star w ∈ T R := by
    have old : w ∈ S ↔ star w ∈ S := by
      rw [a, a]
      change w ∈ X.places ∨ star w ∈ X.places ↔ star w ∈ X.places ∨ star (star w) ∈ X.places
      rw [star_star, or_comm]
    have image (v : FinPlace E) : v ∈ R.image star ↔ star v ∈ R := by
      rw [mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rwa [star_star]
      · intro hu
        exact ⟨star v, hu, star_star v⟩
    simp only [T, mem_union, image, star_star]
    tauto
  have insertion (w : FinPlace E) (R : Finset (FinPlace E)) :
      T (insert w R) = T R ∪ {w, star w} := by
    simp only [T, image_insert]
    ext v
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have Q := cofinal_product_limit T (fun R ↦ le_sup_right) p (tendsto_partialIntegral D i) (by
    intro w R
    by_cases e : w ∈ T R
    · have starMem := (closed w R).1 e
      have subset : ({w, star w} : Finset (FinPlace E)) ⊆ T R := by
        intro u hu
        rcases mem_insert.1 hu with rfl | h
        · exact e
        · simpa only [mem_singleton.1 h] using starMem
      rw [insertion, union_eq_left.2 subset]
    · have notStar : star w ∉ T R := fun h ↦ e ((closed w R).2 h)
      have notD (v : FinPlace E) (h : v ∉ T R) : v ∉ D :=
        fun hv ↦ h (mem_union_left _ (mem_union_left _ ((a _).2 hv)))
      have wD := notD w e
      have starD := notD (star w) notStar
      have disjointPair : Disjoint (T R) {w, star w} := by
        refine Finset.disjoint_left.2 fun v hv h ↦ ?_
        rcases mem_insert.1 h with rfl | h
        · exact e hv
        · exact notStar (mem_singleton.1 h ▸ hv)
      have vacuum : Disjoint D {w} :=
        Set.disjoint_left.2 fun v hv h ↦ wD (Set.mem_singleton_iff.1 h ▸ hv)
      have supported : Gf.supportedOn Unit {w} ≤ localLevel Unit (↑(T R) \ D) := by
        intro x hx
        apply mem_localLevel.2
        intro v hv
        have first : v ≠ w := fun he ↦ e (he ▸ hv.1)
        have second : star v ≠ w := fun he ↦ notStar ((star_eq_iff_star_eq.1 he).symm ▸ hv.1)
        rw [Gf.mem_supportedOn.1 hx v (by simpa using first) (by simpa using second)]
        exact one_mem _
      obtain ⟨_, t, ht, r⟩ := exists_hasSum_vacuumCoeff_at_place X.hasWeight
        (X.unramified w (fun h ↦ wD (Or.inl h)))
        (X.unramified _ (fun h ↦ starD (Or.inl h))) hk
      have localLevelEq : localLevel Unit (↑(T R ∪ {w, star w}) \ D) =
          localLevel Unit {w} ⊓ localLevel Unit (↑(T R) \ D) := by
        simpa only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton] using
          (localLevel_add_star_pair (R := (↑(T R) : Set (FinPlace E))) wD)
      have factors (v : FinPlace E) (hv : v ∈ ({w, star w} : Finset _)) :
          (1 - (if v ∈ D then 0 else (X.μ.baseChange.atUnif v)⁻¹ *
              ((v.q : ℂ) ^ (card n / 2))⁻¹))⁻¹ *
            (1 - realZetaCoeff v * ((v.q : ℂ) ^ (card n / 2))⁻¹) =
          (1 - realZetaCoeff v / (v.q : ℂ) ^ (card n / 2)) /
            (1 - (X.μ.baseChange.atUnif v)⁻¹ / (v.q : ℂ) ^ (card n / 2)) := by
        have outside : v ∉ D := by
          rcases mem_insert.1 hv with rfl | h
          · exact wD
          · exact (mem_singleton.1 h).symm ▸ starD
        simp only [ite_eq_right outside, div_eq_mul_inv]
        exact mul_comm _ _
      rw [insertion, Finset.prod_union disjointPair, mul_assoc]
      exact congrArg _ ((congrArg (· * _) (Finset.prod_congr rfl factors)).trans
        (((hM ▸ r).mul_right _).unique
          (hasSum_partialIntegral_coset _ t (U.vacuum_off _ _ vacuum) i supported
            localLevelEq ht :))))
  have empty : T ∅ = S := by simp [T]
  have emptyRegion : (↑S : Set (FinPlace E)) \ D = ∅ := by ext; simp [a]
  rw [empty, prod_map, prod_sum_type, emptyRegion] at Q
  erw [(U.partialIntegral_eq _ (y := 1) (by simp) O.detExp 1 1).2] at Q
  have integralEmpty (F : GRH.G E (1 : Unit → ℤˣ) → ℂ) :
      partialIntegral ∅ F = ∫ g, F g := by simp [partialIntegral, localLevel]
  rw [integralEmpty] at Q
  have Y := X.scaled_lift_eq_ofAlgForm
  let renameIndex :
      (NumberField.InfinitePlace E × n × Unit) ↪ ((Σ _ : NumberField.InfinitePlace E, n) × ℕ) :=
    ⟨fun c ↦ (⟨c.1, c.2.1⟩, 0), fun ⟨w, i, u⟩ ⟨w', i', u'⟩ h ↦ by
      cases u
      cases u'
      cases congrArg Prod.fst h
      rfl⟩
  erw [← map_toPoly, toPoly_eq_rename_harmonicPoly, MvPolynomial.map_rename, show _ = fockPairing ℂ
    _ _ from (congrArg _ (MvPowerSeries.rename_coe ..).symm).trans
      (jet_rename renameIndex rfl _)] at F
  simp +instances only [harmonicPoly_eq_schurCoeffPoly, Nat.card_pi, elim_inr,
    Nat.card_congr (Units.mapEquiv (@uniqueRingEquiv Unit (ResField _) ..).toMulEquiv).toEquiv,
    Nat.card_units, card_ResField, Nat.cast_prod, petersson, map_one, rightRegular_apply_apply,
    mul_one, integral_const, real_smul, integral_mul_const, compl_sup, Set.star_preimage,
    HeckeChar.atUnif, ↓c, rankDiff, card_unique, Fintype.card_pi, X.card_levelModulus_resRing,
    pow_one, Finset.prod_const, card_univ, card_prod, mul_pow, Nat.cast_mul, Nat.cast_pow,
    X.card_GL_levelModulus Unit, ↓relIndex_levelOf, index_bot, prod_sum_type, elim_inl,
    realPairWeil_schurCoeffPoly X.isLiftWeight, inv_one, Function.comp_apply,
    vecMul_one, conjWeylRep_eq_one, one_apply_eq_self, realInner_polyVector, Pi.one_apply,
    probReal_univ, one_smul, ↓← prod_mul_distrib, Embedding.coeFn_mk, Set.mem_union,
    Set.mem_range, Sum.exists, Set.mem_star, star_star, exists_apply_eq_apply, or_true,
    ↓reduceIte, sub_zero, q_star, one_mul, true_or, ne_eq, X.apart.star_ne, not_false_eq_true,
    realZetaCoeff_factor_mul, inv_pow, ← pow_mul', hM, mul_assoc,
    Set.top_eq_univ, div_eq_zero_iff, mul_eq_zero, ofReal_eq_zero, not_or,
    ↓X.trivialLift.inner_eq_petersson (stdSpace ..) O.isHCParam_paramV, auxLevel, index_pi_univ,
    G, Nat.cast_sum, ← Y, modDatum, places_levelModulus, Pi.smul_apply, smul_eq_mul, map_mul,
    map_prod, map_natCast, mul_left_comm (conj _), integral_const_mul, L, heckeCoeff, map_inv,
    MonoidHom.inv_apply, Units.val_inv_eq_inv_val, O, D] at P Q F ⊢
  simp (disch := simp) only [F, P, ← one_div, eulerProd_eq_exp A B] at Q ⊢
  use by simp [measureReal_univ_ne_zero]
  field_simp (disch := norm_cast; simp [ne_of_gt]) at Q ⊢
  exact assemble_euler_factors X Q

end GRH
