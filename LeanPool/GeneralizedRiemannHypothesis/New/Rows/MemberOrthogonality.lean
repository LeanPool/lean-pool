/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.ComplexTheta.PeriodVanishing
public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.MonomialCoefficientVector

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Non-lifts sharing one Hecke root have zero theta periods. A form on a definite U(V) killed by
theta descent, by reflection sums at the level (as good forms are), and by a Hecke polynomial at one
split place at the smallest root of lifts has zero theta periods over U(V₂), where V=V₁⊕V₂ and V₁
has small rank, so the test forms are orthogonal to it. It is known that vanishing of lifts in a
theta tower kills theta periods on a subgroup. Related work: C. Wu, Poles of Eisenstein series and
theta lifts for unitary groups, arXiv 2104.11954, 2021; Ginzburg–Jiang–Soudry, Poles of L-functions
and theta liftings for orthogonal groups, 2009; Jiang–Wu, On (χ,b)-factors of cuspidal automorphic
representations of unitary groups I, 2016; Rallis, On the Howe duality conjecture, 1984.

This file: Forms killed by θ, the reflection sums and one Hecke polynomial have zero
theta periods; comparison forms are orthogonal to them. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open AutChar ComplexConjugate Fintype G Gf MatMul Matrix MeasureTheory AuxPair Prod Space Sum
  ThetaKernel

private lemma conjugate_mul_columns {R n r : Type} [Field R] [Fintype n] (A B : GL n R)
    (U : Matrix n r R)
    (fixed : B.val * (A.val * U) = A.val * U) : (A⁻¹ * B * A).val * U = U := by
  change ((A⁻¹).val * B.val * A.val) * U = U
  simp only [Matrix.mul_assoc, fixed]
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

private lemma conjugate_transpose_mul_columns {R n r : Type} [Field R] [Fintype n] (A B : GL n R)
    (U V : Matrix n r R) (columns : A.valᵀ * V = U) (fixed : B.valᵀ * V = V) :
    (A⁻¹ * B * A).valᵀ * U = U := by
  rw [← columns]
  change ((A⁻¹).val * B.val * A.val)ᵀ * (A.valᵀ * V) = A.valᵀ * V
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A⁻¹).valᵀ, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.transpose_one, Matrix.one_mul, fixed]

variable {E r n N a l} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype l]
    [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N l a O z) {l₀} [Nonempty r] (hO :
  O.FitsParams l₀) (hQ : ∀ i, O.ψ (O.twistPlace i) ≠ 1) {Ξ} (hM :
  ∀ (i) (v : (x : O.ChosenIndex) → _), v i ≠ 0 → (O.formAction.asAlgebraHom
  (piTensorElem fun i ↦ reflectionSum (O.ψ _) (v i))) Ξ = 0) (h0 : O.θ Ξ = 0) {w} {hw : _ ≠ w} {hS}
  (hH : O.heckePolyOnForms hw hS (O.testValue w) Ξ = 0) (hn : 2 * card r + 2 * card N + 3 < card n)

omit [WeilData E] [Nonempty r] in
seal CStarMatrix in
private lemma reduce_conjugate_fixes_columns (A B : Kf E n)
    {Y : (i : O.ChosenIndex) → Matrix n r (ResField (O.placeAt (.inl i)))} {e' : r ↪ n}
    (chosenA : ∀ i, (Kf.reduceAt (O.placeAt (.inl i)) A).val * inclMatrix _ O.incl = Y i)
    (chosenB : ∀ i, (Kf.reduceAt (O.placeAt (.inl i)) B).val * Y i = Y i)
    (twistA : ∀ i, (Kf.reduceAt (O.placeAt (.inr i)) A).valᵀ * inclMatrix _ e' =
        inclMatrix _ O.incl)
    (twistB : ∀ i, (Kf.reduceAt (O.placeAt (.inr i)) B).valᵀ * inclMatrix _ e' = inclMatrix _ e') :
    ∀ j, cond j.isLeft (Kf.reduceFamily O.placeAt (A⁻¹ * B * A) j).val
        (Kf.reduceFamily O.placeAt (A⁻¹ * B * A) j).valᵀ * inclMatrix _ O.incl =
      inclMatrix _ O.incl * cond j.isLeft ((1 : ∀ j, GL r (ResField (O.placeAt j))) j).val
        ((1 : ∀ j, GL r (ResField (O.placeAt j))) j).valᵀ := by
  intro j
  cases j with
  | inl i =>
    let R : Kf E n →* GL n _ := Kf.reduceAt (O.placeAt (.inl i))
    change (R (A⁻¹ * B * A)).val * inclMatrix _ O.incl =
      inclMatrix _ O.incl * (1 : GL r _).val
    rw [Units.val_one, Matrix.mul_one, map_mul, map_mul, map_inv]
    let inc : Matrix n r (ResField (O.placeAt (.inl i))) := inclMatrix _ O.incl
    have hA : (R A).val * inc = Y i := chosenA i
    have hB : (R B).val * Y i = Y i := chosenB i
    have fixed : (R B).val * ((R A).val * inc) = (R A).val * inc := by rw [hA, hB]
    exact conjugate_mul_columns (R A) (R B) inc fixed
  | inr i =>
    let R : Kf E n →* GL n _ := Kf.reduceAt (O.placeAt (.inr i))
    change (R (A⁻¹ * B * A)).valᵀ * inclMatrix _ O.incl =
      inclMatrix _ O.incl * (1 : GL r _).valᵀ
    rw [Units.val_one, Matrix.transpose_one, Matrix.mul_one, map_mul, map_mul, map_inv]
    exact conjugate_transpose_mul_columns (R A) (R B) _ _ (twistA i) (twistB i)

omit [WeilData E] [Nonempty r] in
seal CStarMatrix in
private lemma twist_reduction_fixes_first_block (ε : N ⊕ l ≃ n) {x : Gf E n}
    (hx : x ∈ supportedOn n (.range O.chosenPlace)) (k : Kf E l)
    (mem : x⁻¹ * U.block ε (1, k.val) * x ∈ Kf E n) {e' : r ↪ n} {u : r → N}
    (he : ⇑e' = ε ∘ inl ∘ u) (i : O.TwistIndex) :
    (Kf.reduceAt (O.placeAt (.inr i)) ⟨x⁻¹ * U.block ε (1, k.val) * x, mem⟩).valᵀ *
      inclMatrix _ e' = inclMatrix _ e' := by
  let w := O.placeAt (.inr i)
  let R : Kf E n →* GL n (ResField w) := Kf.reduceAt w
  let B : Kf E n := ⟨x⁻¹ * U.block ε (1, k.val) * x, mem⟩
  have x_at : x.atPlace w = 1 := atPlace_twistPlace_eq_one hx i
  obtain ⟨membership, blockEq⟩ := map_block_eq_blockGL (GRH.reduceAt w) ε (1 : Kf E N) k
  let Ublock : Kf E n := ⟨U.block ε (↑(1 : Kf E N), k.val), membership⟩
  have reduction : R B = R Ublock := (MonoidHom.eq_iff R).2
    (Kf.reduceAt_eq_one_of_atPlace (w := w) (by
      simp [B, Ublock, x_at]))
  change (R B).valᵀ * inclMatrix _ e' = inclMatrix _ e'
  rw [reduction]
  change (Kf.map n (GRH.reduceAt w) Ublock).valᵀ * inclMatrix _ e' = inclMatrix _ e'
  erw [blockEq, mul_inclMatrix]
  conv_lhs => simp [inclMatrix, he]
  conv_rhs => simp [inclMatrix, he]
  ext row col
  simp only [submatrix_apply, transpose_apply]
  change _ = (1 : Matrix n n (ResField w)) row (ε (.inl (u col)))
  have test : row = ε (.inl (u col)) ↔ ε.symm row = .inl (u col) := by
    rw [← ε.symm.injective.eq_iff, ε.symm_apply_apply]
  cases shape : ε.symm row with
  | inl j =>
    simp [Matrix.one_apply, test, shape, @eq_comm N (u col) j]
  | inr j =>
    have unequal : ε.symm row ≠ .inl (u col) := by
      rw [shape]
      exact Sum.inr_ne_inl
    simp [test, unequal]

include hO hQ hM h0 hH hn

/-- Let O satisfy `FitsParams`, with ψ ≠ 1 on Q, 2r + 2N + 3 < n, and Ξ killed by θ, the
reflection sums and the
Hecke polynomial at `AuxPair.testValue` w. Then each conjugate matrix coefficient of Ξ has theta
lift zero to W ⊕ H^N (character aυ^N) for data that are the vacuum off the level.

Non-lifts sharing one Hecke root have zero theta periods. -/
lemma descentsVanish_hypSum u : DescentsVanish (hypSum N O.W) (stdSpace E n) (O.a *
  WeilData.upsilonU1 ^ card N) O.places.conjClosureᶜ
  (star (algFormCoeff 1 (gramForm u) Ξ.val)) := by
  have p := pairWeil_integrated O.W (stdSpace E n) O.a O.b
  simp [theta_eq_smul_star_lift_swap, -card_pi] at h0
  refine descentsVanish_add_planes (descentsVanish_of_reflectionSum _ hQ hM fun P ↦ funext fun g ↦
    highestVector_cyclic (O.isHCParam_paramV · |>.1) O.detExp (.proj g ∘ₗ liftBilin _ _ ∘ₗ ⟨⟨fun u ↦
    ⟨_, (isAutomorphic_star_algFormCoeff (gramForm u) Ξ).mem_rapidFunctions⟩, ?_⟩, ?_⟩) u
    (.inr fun x ↦ ?_)) (removePlanes ..) ?_ hw ?_ (by grind [star_star]) (by simp [funext_iff,
    ← algFormCoeff_algFormRep, ↓mem_levelSpace.1 (Ξ.mem_sphericalAt hS)]) ?_
    ((map_heckePolyOp ((starLinearEquiv ℂ).toLinearMap ∘ₛₗ _) _ (by simp [funext_iff,
    algFormCoeff_algFormRep])).symm.trans ((congrArg _ congr(($hH).val)).trans (map_zero _))) hn
  all_goals simp [↓isAutomorphic_star_algFormCoeff, algFormCoeff,
    funext_iff, ↓HasWeight.charUnramifiedAt, testValue, frobValue]
  simpa [algFormCoeff_apply, ← gramForm_conjWeylRep (e := O.detExp) x (highestVector _ _),
    liftBilin, pairWeil_apply, realConv, lift, mul_left_comm _ _⁻¹, mul_assoc] using
    congrFun (((pairThetaKer ..).swap.lift_omega_left (isAutomorphic_star_algFormCoeff _ Ξ)
    (x⁻¹, 1)).symm.trans (congr(lift _ $(p ..) _).trans
    (((hO.isEdge.swapped.lift_isForm_and_eq_realConv _
    (by simp [realPairWeil_polyVector, negCount])).choose_spec _ (by simp [p])
    (isForm_ofAlgForm O.isHCParam_paramV Ξ.val).conj).2.trans (congrArg _ h0)))) g


/-- Under the hypotheses of `descentsVanish_hypSum`, let C be U(l)(ℝ)-equivariant, x supported at M,
the rows e′ in N, and each k in the open K ≤ K₀ fix Ψ with x⁻¹kx ∈ K₀ fixing Y. Then h ↦ ⟨point form
at (h₁,h)x of C(kernel at h), Ξ⟩ has K-class sum zero.

Non-lifts sharing one Hecke root have zero theta periods. -/
lemma stdClassSum_period_eq_zero (ε : N ⊕ l ≃ n) {κ Y e'} hY (C : _ →ₗ⋆[ℂ] _) (hC : ∀ (g y :
  GInf E 1) ζ, (∀ τ, (g τ).val = reindexGL ε (blockGL (1, y τ))) → conjWeylRep _ O.detExp g (C ζ) =
  C (conjWeylRep κ 0 y ζ)) {b 𝔪} (h𝔪 : 𝔪.places ⊆ O.places) {Ψ g h₁ x} (hx :
  x ∈ supportedOn n (.range O.chosenPlace)) {K} [ho : IsLevel K] {f} (hf : ∀ h, f h =
  inner ℂ (pointForm (Y := Y) (U.block ε (h₁, h) * x) hY e' (C (kernelVector O b 𝔪 Ψ κ g h))) Ξ) {u}
  (he : ⇑e' = ε ∘ inl ∘ u) (hk : ∀ k, k.val ∈ K → (∀ T, Ψ ((𝔪.reductionK₀ k⁻¹).val * T) = Ψ T) ∧
      ∃ m,
  ∀ i, (Kf.reduceAt _ ⟨x⁻¹ * U.block ε (1, k) * x, m⟩).val * Y i = Y i) : stdClassSum K f = 0 := by
  obtain ⟨o, s, t⟩ := (exists_reduceAt_mul_incl_eq hY e').choose_spec
  simp_rw [inner_pointForm] at hf; set A := Exists.choose _
  let D : _ →* G E 1 := blockEmb (e := ε) elim_one_one.symm
  have ⟨y, z⟩ := not_forall.1 (eq_zero_of_realVec (f := pairWeil O.W (stdSpace ..) O.a b⁻¹ (g, 1,
    h₁) (vacElem _)).mt fun e ↦ by simpa using congr(dataInner _ $e $e))
  rw [← θ_ϱ, varrho_pairWeil, ← pairTheta] at z
  set v := (O.W.hom (stdSpace E N)).ϱ _ _
  let φ j := (O.W.hom (stdSpace ..)).boxProd (homSigns_sum_target (e := ε) (by simp)) v (modDatum
    O.W (stdSpace ..) 𝔪 Ψ (polyVector _ (fockLetters O.signs O.ord (-1) (nablaBasis ℂ _ κ j))))
  have hφ j : projOn _ O.places.conjClosureᶜ (φ j) = φ j := by erw [← boxProd_projOn,
    projOn_ϱ _ (by simp [matToVec, vecToMat, realVec, Matrix.mul_apply, Matrix.of_apply,
      snd_sum, Prod.snd_mul]), projOn_vacElem,
    projOn_integrated, projOn_name_vacElem _ (by clear * - h𝔪; grind)]; rfl
  let L j := gramForm (C (Pi.single j 1))
  have automorphic j := (isAutomorphic_star_algFormCoeff (L j) Ξ).comp_mul_right (1, x * A)
  let F h := ∑ j, pairTheta _ _ O.a 1 (φ j) (g, h) * star (algFormCoeff 1 (L j) Ξ.val) (h * (1,
    x * A))
  obtain ⟨this, o⟩ := (automorphic · |>.continuous), mul_mem (supportedOn_mono (by simp) hx) o
  have hΓ γ m h : F (γ * h) =
    F h := congr(∑ j, $((pairThetaKer ..).swap.theta_rat_mul _ m h) *
        $((automorphic j).rat_mul _ m h))
  have e y h : F (D (h₁, y, h)) = pairTheta _ _ O.a b⁻¹ v (g, h₁) * conj (f h) := by
    simp (disch := simp [blockEmb]) only [F, φ, pairTheta, D, ← inv_mul_cancel b,
      theta_boxProd_target, mul_assoc, modDatum, pairWeil_boxProd_target (g₁ := (1, h₁)) (g₂ := (y,
      h)) .., ← Finset.mul_sum, ← rep_apply_apply, pairWeil_integrated_right,
      (by simp : (g, y, h) = (g, ↑h) * (1, y, 1)), realPairWeil_fockLetters]
    erw [hf, ← gramForm_conjWeylRep (D (1, y, h)).1⁻¹, hC _ y⁻¹ _ (by tauto),
      pi_eq_sum_univ' (conjWeylRep κ _ _ _), toLin'_apply', mulVecLin_apply, ← star_inj]
    simp [algFormCoeff_apply, mul_assoc, weylRep, schur_map, -map_inv]; tauto
  have := (period_eq_zero (by fun_prop) hΓ (fun c m h ↦ sum_congr _ _ fun j ↦ by erw [← mul_one g, ←
    mk_mul_mk, pairTheta_mul, pairWeil_eq_smul_of_projOn_eq _ (hφ j)] <;> simp [↓m,
    upsilonU1_det_of_mem_Kf m.1, mul_assoc h, ← (commute_supportedOn_trivialOn
    o (supportedOn_compl.le m.2)).eq, ← algFormCoeff_algFormRep, Ξ.algFormRep_eq_self_of_mem
    (inf_trivialOn_le_levelOf ⟨m.1, supportedOn_compl.le m.2⟩)]) ε (by simp) (fun ψ hψ ↦ funext
    fun a ↦ .trans (by
      conv_lhs =>
        simp [hypSum, lift, F, pairTheta, Finset.mul_sum, mul_comm O.a, -θ_apply]
      conv_rhs =>
        simp [hypSum, lift, F, pairTheta, Finset.mul_sum, mul_comm O.a, -θ_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = (((hypSpace E N).sum O.W).hom (stdSpace E n)).θ
        (pairWeil ((hypSpace E N).sum O.W) (stdSpace E n)
          (WeilData.upsilonU1 ^ card N * O.a) 1 (G.sum (a, g), h)
          (boxProd homSigns_sum_source ψ (φ j))) * _
      rw [pairWeil_boxProd_source, theta_boxProd_source, mul_assoc])
    ((integral_finsetSum _ fun j _ ↦
      integrable_theta_mul _ (automorphic j).mem_rapidFunctions ..).trans (sum_eq_zero _ fun j ↦
    congrFun ((lift_omega_left _ (isAutomorphic_star_algFormCoeff _ Ξ) (1, x *
    A)⁻¹).symm.trans (descentsVanish_hypSum hO hQ hM h0 hH hn _ _ (projOn_pairWeil
    ((boxProd_projOn ..).symm.trans congr(boxProd homSigns_sum_source $hψ $(hφ j))) _ fun w m ↦
    onHom_atPlace_mem (by simp) ((not_or.1 m).elim (mem_supportedOn.1 (inv_mem o) w) ▸ one_mem _))))
    (.sum (a, g))))) h₁).symm.trans (integral_quotMeasure_eq_classSum (fun γ _ h ↦ .trans (by
    simp [D, ← map_mul]) (hΓ (D (1, γ)) (by simpa [D]) _)) (by simp [e, D]; tauto) K fun k q h ↦ ?_)
  on_goal 1 => simpa [z, ← mul_classSum, ← map_classSum]
  lift k to Kf E l using ho.le q; obtain ⟨p, m, a⟩ := hk k q
  have := congr($(O.smul_chosenGLRep_eq Ξ 1 (k := A⁻¹ * ⟨_, m⟩ * A) rfl ?_).val (U.block ε (h₁,
    h) * x * A))
  · have value := this
    conv at value =>
      simp [← mul_assoc, ← Pi.one_def, ← (U.block ε).map_mul]
    have invariant (T : Matrix l r 𝔪.ResRing) : Ψ ((𝔪.reductionK₀ k)⁻¹.val * T) = Ψ T := by
      simpa only [map_inv] using p T
    have chosenOne : O.chosenGLRep (algFormRep O.κ O.detExp) 1 Ξ = Ξ := by
      rw [(O.chosenGLRep (algFormRep O.κ O.detExp)).map_one]
      rfl
    have formValue : (Ξ.val.val : Gf E n → _) (U.block ε (h₁, h) * x * A) =
        Ξ.val.val (U.block ε (h₁, h * k.val) * x * A) := by
      have evaluate := congrArg (fun φ : O.FormV ↦
        φ.val.val (U.block ε (h₁, h) * x * A)) chosenOne
      exact evaluate.symm.trans value
    have kernelValue : kernelVector O b 𝔪 Ψ κ g (h * k.val) = kernelVector O b 𝔪 Ψ κ g h := by
      funext j
      simp only [kernelVector, modKernel_mul_Kf_right]
      have datum : (O.a.val (detFin 1 k.val) : ℂ) • (Ψ <| (𝔪.reductionK₀ k)⁻¹.val * ·) = Ψ := by
        funext T
        have charOne : (O.a.val (detFin 1 k.val) : ℂ) = 1 := by simp
        simp only [Pi.smul_apply, charOne, one_smul]
        simpa only [Units.val_inv] using invariant T
      rw [datum]
    have fixed : f (h * k.val) = f h := by
      rw [hf (h * k.val), hf h, kernelValue, formValue]
    rw [fixed]
  · let B : Kf E n := ⟨x⁻¹ * U.block ε (1, k.val) * x, m⟩
    refine reduce_conjugate_fixes_columns (O := O) (Y := Y) (e' := e') A B s a t fun i ↦ ?_
    exact twist_reduction_fixes_first_block ε hx k m he i

/-- Let O satisfy `FitsParams`, ψ ≠ 1 on Q, 2|r| + 2|N| + 3 < |n|, M² = (ϖ), and Ξ killed by θ,
the reflection
sums and one Hecke polynomial at `AuxPair.testValue`. Then the level-ϖ class sum over h of
⟨`DividedSplitting.productForm`(x, h)(y, conj `kernelVector`(g, h)), Ξ⟩ vanishes. -/
lemma DividedSplitting.stdClassSum_inner_productForm_eq_zero {ϖ} [Fact (ϖ ≠ 0)] (t :
  O.chosenModulusSq.ideal = .span {ϖ}) L x y b Ψ g : stdClassSum (principalLevel l ϖ) (fun h ↦
  inner ℂ (V.productForm L (x, h) y (star (kernelVector O b O.chosenModulusSq Ψ _ g h))) Ξ) = 0 :=
  stdClassSum_period_eq_zero hO hQ hM h0 hH hn V.ε (fun _ ↦ inclMatrix_mulVecLin_injective ..) (𝔪 :=
  O.chosenModulusSq) (cartanProduct V.ε 1 y ∘ₛₗ (starLinearEquiv ℂ).toLinearMap) (fun g u ζ h ↦ by
    conv_lhs =>
      simp [conjWeylRep, weylRep_cartanProduct, V.low, HasColumnsBelow]
    conv_rhs =>
      simp [conjWeylRep, weylRep_cartanProduct, V.low, HasColumnsBelow]
    conv_lhs =>
      simp [cartanProduct, weylRep, star_mulVec, ← mulVec_transpose, conjTranspose_transpose,
        V.low.2.schur_mul_schur, ← map_inv, by simpa using (U.form_mul_inv_eq <| g ·)]
    conv_rhs =>
      simp [cartanProduct, weylRep, star_mulVec, ← mulVec_transpose, conjTranspose_transpose,
        V.low.2.schur_mul_schur, ← map_inv, by simpa using (U.form_mul_inv_eq <| g ·)]
    congr! 6 <;> simp [h, entrywise, reindex_equiv V.ε]) (by simp [places_levelModulus_false])
  L.mem_supportedOn (by tauto) rfl fun k
  q ↦ have ⟨m, s⟩ := map_block_eq_blockGL O.chosenModulusSq.reduction V.ε 1 k; by
    have ker : (Kf.map l O.chosenModulusSq.reduction) k = 1 :=
      (Modulus.mem_principalLevel_iff t k).1 q
    have blockKer :
        (Kf.map n O.chosenModulusSq.reduction) ⟨U.block V.ε (↑(1 : Kf E N), k.val), m⟩ = 1 := by
      rw [s, ker]
      simp
    obtain ⟨membership, mapped⟩ := L.reduceAt_conj_eq_one _ blockKer
    refine ⟨fun T ↦ ?_, membership, fun i ↦ ?_⟩
    · change Ψ (((Kf.map l O.chosenModulusSq.reduction) k⁻¹).val * T) = Ψ T
      rw [map_inv, ker]
      simp
    · erw [mapped i]
      exact Matrix.one_mul _

end GRH
