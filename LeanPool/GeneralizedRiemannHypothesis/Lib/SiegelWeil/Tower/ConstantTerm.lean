/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.CharP
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.ThetaIntegralLaws

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Tower property: constant term of a theta lift along an isotropic line (known result;
see Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Constant term of a theta integral along an isotropic line, unfolded over orbits. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

noncomputable section


open Matrix MeasureTheory Measure Units MulAction Space Splitting Submodule Pointwise Function Equiv
  WeilData
variable {E} [Field E] [CMType E] [WeilData E] {n n' r r'} [Fintype n] [Fintype n'] [Fintype r]
  [Fintype r'] {s s' t t'} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit) (a b : AutChar E)

/-- The product of the invariant probability measures on 𝔸ⁿ/Eⁿ and 𝔸/E; integrating along
`lineRadical` against it gives the constant term along an isotropic line. -/
abbrev radicalMeasure := (ratMatrices E n Unit).qms.prod (ratMatrices E Unit Unit).qms

/-- The contribution of a rational vector x of V to the constant term along the line of A: the
mean of its term over the radical if x is isotropic, else 0. -/
def constTermAt x f := if xᴴ * V.J * x = 0 then ⨍ y,
  A.thetaTerm V 1 1 f (lineRadical A (y, 0)) x 1 ∂(ratMatrices ..).qms else 0

attribute [-instance] locallyCompact_of_proper DiscreteUniformity.instDiscreteTopology
attribute [local simp] Splitting.thetaTerm sourceTerm_radicalElt star_eq_conjTranspose lineLevi
  radicalElt_mul_kAdelic radicalElt_inv

lemma constTermAt_eq_integral x f : constTermAt A x f = ∫ q,
  A.thetaTerm V a b f (lineRadical A q) x 1 ∂radicalMeasure := by
  erw [constTermAt, ← mul_boole, ← isDualFamily_ratMatrices.quotMean_eq_ite,
    ← average_quotMeasure_eq_quotMean _ volume (isDualFamily_ratMatrices.periodic _),
    ← integral_prod_mul]
  simp [↓gram_at_point_eq_map, ← mul_assoc, ← map_mul, -coe_units_inv]
  simp [trace, entrywise, mul_comm]

lemma hasSum_constTermAt {f} : HasSum (fun x ↦ constTermAt A (replicateCol _ x) f)
    (∫ q, pairTheta _ V a b f (lineRadical A q, 1) ∂radicalMeasure) := by
  simp_rw [constTermAt_eq_integral A a b, Splitting.thetaTerm]
  exact (piCongrRight fun _ ↦ funUnique ..).hasSum_iff.1 (hasSum_integral_of_dominated_convergence _
    (by fun_prop)
    (by simpa [↓sourceTerm_radicalElt, ↓sourceTerm_eq_mixedTerm] using fun _ ↦ .of_forall fun _ ↦
    norm_apply_le ..) (.of_forall fun _ ↦ ((summable_norm_mixedTerm ..).mul_left _).comp_injective
    uncurry_injective) (by simp) (.of_forall fun _ ↦ hasSum_theta_sourceTerm ..))

lemma constTermAt_zero f : constTermAt A 0 f = θ _ (A.sourceTerm V 0 f) := by simp [constTermAt]

open MatMul

lemma constTermAt_smul_k {ξ} (h : ξ ≠ 0) {f} : constTermAt A (ξ • X.k) f =
  θ _ (lineTerm A X true (toAdele ξ) f) := by
  let φ : Matrix n Unit (𝔸 E) →+ _ := .mk' (toAdele ξ • matToVec ·ᴴ) (by simp)
  have h₀ y : y ∈ ratMatrices .. → φ y ∈ _root_.GRH.ratVectors .. :=
    .imp' (ξ • matToVec ·ᴴ) (by aesop)
  erw [Splitting.zeroTerm_apply, ← quotMean_comp _ φ (isContPeriodic_along_k ..) h₀
    (⟨conjTranspose <| toAdele ξ⁻¹ • vecToMat ·, _⟩) _, ← average_quotMeasure_eq_quotMean _ volume
    ⟨_, by grind -ring -linarith [(isContPeriodic_along_k ..).2]⟩, constTermAt]
  · have isotropic : X.kᴴ * (V'.J * X.k) = 0 := by
      rw [← Matrix.mul_assoc, X.gram_kk]
    simp only [conjTranspose_smul, smul_mul, Matrix.mul_smul, isotropic, smul_zero, ↓reduceIte,
    thetaTerm, coe_units_inv, _root_.smul_eq_mul, ← map_mul, implies_true, X.k.map_smulₛₗ _
    toAdele, sourceTerm_radicalElt, star_toAdele, conjTranspose_mul, conjTranspose_map_toAdele,
    Matrix.mul_assoc, smul_smul, Algebra.mul_smul_comm, zero_mul, trace_zero, mul_zero,
    AddChar.map_zero_eq_one, Circle.coe_one, matToVec_smul, one_smul, θ_apply, ϱ_apply,
    Heisenberg.β_zero_left, zero_add, one_mul, kAdelic, ContinuousLinearMap.coe_coe, mulVec_zero,
    ↓homTarget_kAdelic, dualFrame, AddMonoidHom.mk'_apply, mulVec_smul,
    kronecker_mulVec_eq_matToVec, vecToMat_matToVec, φ]
  · simp only [kAdelic, coe_units_inv, ContinuousLinearMap.coe_coe, mulVec_zero,
    ↓homTarget_kAdelic, dualFrame, AddMonoidHom.mk'_apply, mulVec_smul,
    kronecker_mulVec_eq_matToVec, vecToMat_matToVec, Matrix.mul_assoc, zero_add, φ]
    fun_prop [matToVec]
  · simp only [conjTranspose_smul, star_toAdele, star_inv₀, AddMonoidHom.mk'_apply, star_star,
    conjTranspose_conjTranspose, matToVec_smul, matToVec_vecToMat, smul_smul, ← map_mul, ne_eq,
    h, not_false_eq_true, mul_inv_cancel₀, map_one, one_smul, implies_true, φ]
  · simp only [AddMonoidHom.mk'_apply, φ]
    fun_prop [matToVec]

/-- If the theta kernel of f is `IsTargetBounded`, the constant term at g, along the isotropic line
of A, of its theta integral over [U(V)] is the integral over h of the sum over rational x of the
terms `constTermAt` of ω(g,h)f. -/
lemma integral_thetaIntegral_lineRadical {f} (h : IsTargetBounded _ V f) g : ∫ q,
  thetaIntegral _ V a b f (lineRadical A q * g) ∂radicalMeasure = ∫ h, ∑' x, constTermAt A
  (replicateCol _ x) (pairWeil _ V a b (g, h) f) ∂V.quotMeasure := h.elim fun _ ⟨_, h⟩ ↦ by
  choose _ k _ _ o e using exists_isCompact_rat_mul_radicalElt_mem A
  simpa [(hasSum_constTermAt A a b).tsum_eq, ← pairTheta_mul] using! integral_integral_swap
    (.of_bound (by fun_prop) _ (.of_forall fun _ ↦ (h ..).trans ((exists_mul_height_pow_le
    (k.image_auto (· * g)) _).choose_spec _ _ (o ..) ⟨_, e .., mul_assoc ..⟩)))

omit [WeilData E] in
private lemma lineFrame_iff_mem_stabilizer (γ : U V'.J) :
    γ ∈ stabilizer _ (E ∙ X.k.col ()) ↔
      ∃ ξ : Eˣ, X.ActsOnFrame (V'.ratEmbed γ) (scalar _ ↑ξ) := by
  have frame (ξ : Eˣ) :
      X.ActsOnFrame (V'.ratEmbed γ) (scalar _ ↑ξ) ↔
        ∀ i : r', ((V'.ratEmbed γ).mat *ᵥ V'.vecAtPoint (X.k.col ())) i =
          V'.vecAtPoint (X.k.col ()) i * toAdele ξ.val := by
    simp only [ActsOnFrame, ← ext_iff, Unique.forall_iff, scalar_apply, mul_diagonal]
    rfl
  have span : γ ∈ stabilizer _ (E ∙ X.k.col ()) ↔
      ∃ ξ : Eˣ, ξ • X.k.col () = γ.val.val *ᵥ X.k.col () := by
    rw [← span_singleton_eq_span_singleton, eq_comm]
    simp [Subgroup.smul_def, Units.smul_def, smul_span]
  simp only [span, frame, ← V'.vecAtPoint_injective.eq_iff, ← ratEmbed_mulVec_vecAtPoint]
  simp [Units.smul_def, funext_iff, mul_comm (toAdele _), eq_comm]

omit [WeilData E] in
private lemma exists_lineFrame_iff_mem_stabilizer (g : G E t') :
    (g ∈ V'.Γ ∧ ∃ ξ : Eˣ, X.ActsOnFrame g (scalar _ ↑ξ)) ↔
      g ∈ (stabilizer _ (E ∙ X.k.col ())).map V'.ratEmbed := by
  constructor
  · rintro ⟨hg, hframe⟩
    change g ∈ V'.ratEmbed.range at hg
    obtain ⟨γ, rfl⟩ := hg
    exact Subgroup.mem_map.2 ⟨γ, (lineFrame_iff_mem_stabilizer X γ).2 hframe, rfl⟩
  · intro hg
    obtain ⟨γ, hs, rfl⟩ := Subgroup.mem_map.1 hg
    exact ⟨⟨γ, rfl⟩, (lineFrame_iff_mem_stabilizer X γ).1 hs⟩

omit [WeilData E] in
private lemma rationalLevi_mem_Gamma (X : V'.Splitting V Unit)
    {g : G E t'} {g₀ : G E t} {M : U V'.J} (e : V'.ratEmbed M = g)
    (v : g₀.mat = HMul.hMul (α := Matrix r r' (𝔸 E)) (β := Matrix r' r (𝔸 E))
      X.iCoord (HMul.hMul (α := Matrix r' r' (𝔸 E)) (β := Matrix r' r (𝔸 E))
        g.mat X.iAdelic)) : g₀ ∈ V.Γ := by
  apply V.mem_Γ_iff_range.2
  apply mem_ratMatrices.1
  refine ⟨V.J⁻¹ * X.iᴴ * V'.J * M.val.val * X.i, ?_⟩
  simp [← e, iCoord, v, iAdelic, mat_ratEmbed, V'.map_J, map_J_inv, Space.ratMap]

private lemma mul_lineLevi_inv_eq_radical {g : G E t'} {ξ : Eˣ}
    (hg : g ∈ V'.Γ) (h : X.ActsOnFrame g (scalar _ ↑ξ)) :
    ∃ u ∈ principalAdeleUnits E, ∃ g₀ ∈ V.Γ, ∃ c b,
      X.radicalElt c b = g * lineLevi X (u, g₀) := by
  change g ∈ V'.ratEmbed.range at hg
  obtain ⟨M, hM⟩ := hg
  obtain ⟨c, b, t, p, e, u, v⟩ := X.exists_eq_radicalElt_mul_levi h
  have hp := rationalLevi_mem_Gamma X hM v
  have ht : t = .scalar Unit (ξ.map toAdele.toMonoidHom) := Units.ext u
  let a := GeneralLinearGroup.scalar Unit (ξ.map toAdele.toMonoidHom)
  have hinv : lineLevi X (ξ.map toAdele.toMonoidHom, p⁻¹) = (X.levi (t, p))⁻¹ := by
    rw [← map_inv, ht]
    change X.levi (GeneralLinearGroup.scalar Unit (ξ.map toAdele.toMonoidHom)⁻¹, p⁻¹) =
      X.levi (a⁻¹, p⁻¹)
    rw [map_inv]
  refine ⟨_, ⟨ξ, rfl⟩, p⁻¹, inv_mem hp, c, b, ?_⟩
  rw [hinv, e, _root_.mul_inv_cancel_right]


private def hermitianPart (b : Matrix Unit Unit (𝔸 E)) :
    selfAdjoint (Matrix Unit Unit (𝔸 E)) :=
  ⟨_, .add_star_self (toAdele (2⁻¹ : E) • b)⟩

private def radicalParameter (p : Matrix r Unit (𝔸 E) × selfAdjoint (Matrix Unit Unit (𝔸 E))) :=
  X.radicalElt p.1 p.2.val

private lemma radicalElt_mem_range (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)) :
    X.radicalElt c b ∈ Set.range (radicalParameter X) :=
  ⟨(c, hermitianPart b), G.ext_mat (by
    simp only [radicalParameter, radicalElt, one_classical, Matrix.mul_assoc, hermitianPart,
      star_smul, star_toAdele, star_inv₀, star_ofNat, star_eq_conjTranspose, conjTranspose_add,
      conjTranspose_smul, conjTranspose_conjTranspose, smul_add, Matrix.mul_add,
      Matrix.mul_smul, Matrix.add_mul, smul_mul, G.mat_ofMat, sub_right_inj,
      _root_.add_left_inj]; match_scalars <;> grind)⟩

private lemma isClosedEmbedding_radicalParameter :
    Topology.IsClosedEmbedding (radicalParameter X) :=
  LeftInverse.isClosedEmbedding (f := fun g ↦ (-X.iCoord * g.mat * X.lAdelic,
    hermitianPart (-toAdele (j : E) • X.kCoord * g.mat * X.lAdelic))) (g := radicalParameter X)
    (by
      rintro ⟨_, _, b⟩
      simp only [radicalParameter, radicalElt, one_classical, Matrix.mul_assoc, IsHermitian.eq
        b, smul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, smul_mul, G.mat_ofMat,
        Matrix.mul_sub, Matrix.mul_one, Matrix.neg_mul, coord_mul_frame_mul, sub_neg_eq_add,
        neg_zero, add_zero, smul_zero, sub_zero, coord_mul_frame, zero_add, hermitianPart,
        _root_.neg_smul, smul_neg, Matrix.sub_mul, Matrix.mul_zero, mul_one, zero_sub,
        neg_add_rev, neg_neg, star_add, star_smul, star_toAdele, star_inv₀, star_ofNat, star_j,
        map_neg, star_eq_conjTranspose, conjTranspose_mul, stdForm_conjTranspose,
        conjTranspose_conjTranspose, _root_.inv_neg, Prod.mk.injEq, Subtype.mk.injEq, true_and]
      match_scalars <;> grind)
    (by unfold hermitianPart; fun_prop) (by unfold radicalParameter; fun_prop)

private def radicalSubgroup : Subgroup (G E t') :=
  Subgroup.ofDiv (Set.range (radicalParameter X)) .of_subtype (by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
    rw [radicalParameter, radicalParameter]
    rw [radicalElt_inv, radicalElt_mul]
    exact radicalElt_mem_range X ..)

private def radicalHomeomorph :
    (Matrix r Unit (𝔸 E) × selfAdjoint (Matrix Unit Unit (𝔸 E))) ≃ₜ radicalSubgroup X :=
  (isClosedEmbedding_radicalParameter X).toHomeomorph

private lemma isHaarMeasure_radical : IsHaarMeasure ((volume.prod addHaar).map
    (radicalHomeomorph X)) := by
  let e := radicalHomeomorph X
  refine { IsFiniteMeasureOnCompacts.map _ e,
      e.continuous_toFun.isOpenPosMeasure_map e.surjective with
    map_mul_left_eq_self := ?_ }
  refine fun ⟨_, x, rfl⟩ ↦ ((e.measurable.measurePreserving _).of_semiconj
    ((measurePreserving_add_left _ x.1).skew_product (g := fun c b ↦
    x.2 + hermitianPart (toAdele (j : E) • x.1ᴴ * stdForm E t * c) + b)
    (Continuous.measurable ?_) ?_) (by
    intro
    ext1
    change radicalParameter X _ = _ * radicalParameter X _
    apply G.ext_mat
    simp only [radicalParameter, radicalElt, one_classical, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, conjTranspose_add, hermitianPart, smul_mul, star_smul, star_toAdele,
      star_inv₀, star_ofNat, star_j, map_neg, star_eq_conjTranspose, conjTranspose_mul,
      stdForm_conjTranspose, conjTranspose_conjTranspose, _root_.neg_smul, smul_neg,
      AddSubgroup.coe_add, conjTranspose_smul, conjTranspose_neg, neg_neg, smul_add,
      Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, G.mat_ofMat, G.mat_mul, Matrix.mul_sub,
      mul_one, Matrix.sub_mul, one_mul, coord_mul_frame_mul, Matrix.mul_zero, sub_zero,
      Algebra.smul_mul_assoc, smul_zero, add_zero, Algebra.mul_smul_comm]
    clear * -
    match_scalars <;> grind) ?_).map_eq <;>
    first | fun_prop [hermitianPart] | simp [map_add_left_eq_self]

omit [WeilData E] in
private lemma continuous_lineLevi : Continuous (lineLevi X) := by
  have hmat (p : (𝔸 E)ˣ × G E t) : (lineLevi X p).mat =
      X.kAdelic * diagonal (fun _ : Unit ↦ p.1⁻¹.val) * X.kCoord +
      X.iAdelic * p.2.mat * X.iCoord +
      X.lAdelic * (diagonal fun _ : Unit ↦ p.1.val)ᴴ * X.lCoord := by
    simp [lineLevi, Splitting.levi, G.mat_ofMat]
  simp only [G.continuous_iff, hmat]
  fun_prop

private lemma integral_lineStabilizer : ∃ c ≠ (0 : ℝ), ∀ F : G E t' → ℂ, Measurable F →
    (∀ n ∈ radicalSubgroup X, ∀ h, F (n * h) = F h) →
    ((stabilizer _ (E ∙ X.k.col ())).map V'.ratEmbed).FixesLeft F →
    let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := fun p ↦
      (ideleAbs p.1.1 ^ (Fintype.card r + 1) : ℝ) * F (lineLevi X p.1 * p.2)
    let ν := (((principalAdeleUnits E).qms haar).prod V.quotMeasure).prod haar
    Integrable Θ ν →
    let μ := ((stabilizer _ (E ∙ X.k.col ())).map V'.ratEmbed).qms volume
    Integrable F μ ∧ integral μ F = c * integral ν Θ := by
  have m := exists_lineFrame_iff_mem_stabilizer X
  let η := radicalParameter X
  have h := isClosedEmbedding_radicalParameter X
  have ⟨_, κ, K⟩ := exists_isCompact_rat_mul_radicalElt_mem X
  let e := radicalHomeomorph X
  have := isHaarMeasure_radical X
  have ρ (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)) :
      X.radicalElt c b ∈ radicalSubgroup X := radicalElt_mem_range X c b
  refine integral_orbitMeasure_iwasawa (ideleAbs ·.1 ^ (Fintype.card r + 1)) volume
    (haar.prod volume) haar (lineLevi X) h.isClosed_range (by fun_prop) (by simp)
    (continuous_lineLevi X) (X.iwasawa · |>.elim fun _ ⟨hk, a, _, _,
    _, _, p, h⟩ ↦ ⟨⟨_, ρ ..⟩, (a.det⁻¹, p), ⟨_, hk⟩⁻¹, eq_mul_inv_of_mul_eq (h.trans congr(_ *
    X.levi $(by ext <;> simp)))⟩) (fun p f o ↦ (e.measurableEmbedding |>.lintegral_map _).trans
    (congr(∫⁻ _, f $(mul_inv_eq_of_eq_mul (levi_conj_radicalElt ..)) ∂_).trans
    (((MeasurePreserving.prod ⟨Continuous.measurable (by fun_prop), volume_map_mul_mul_adele _
    (star _)⟩ ⟨by fun_prop, map_conjugate_selfAdjoint addHaar⟩).lintegral_comp
    (o.comp h.measurable)).trans ?_))) (fun (a, g) ⟨_, e⟩ ↦ by
    simpa [Splitting.levi, η, radicalParameter, radicalElt,
    ← G.isClosedEmbedding_mat.toIsEmbedding.injective.eq_iff, ← ext_iff] using congr((X.kCoord *
    ($e).mat * X.kAdelic,
    X.iCoord * ($e).mat * X.iAdelic)).symm) ((principalAdeleUnits E).subtype_injective.prodMap
    Subtype.val_injective) (((principalAdeleUnits E).qms haar).prod V.quotMeasure) (fun f h ↦ ?_)
    (fun ⟨⟨_, ξ, rfl⟩, _, h⟩ ↦ (m _).1 ⟨congr(X.levi ($(by ext : 2; simp), _) ∈ _).mp (X.levi_mem_Γ
    (.scalar _ ξ⁻¹) h), ξ⁻¹, by exact levi_mul_kAdelic ..⟩) (fun g hg ↦ by
      obtain ⟨hr, ξ, hf⟩ := (m g).2 hg
      obtain ⟨u, hu, p, hp, c, b, hb⟩ := mul_lineLevi_inv_eq_radical X hr hf
      exact ⟨(⟨u, hu⟩, ⟨p, hp⟩), hb ▸ ρ c b⟩) ⟨_, κ.preimage_val h.isClosed_range,
    fun ⟨_, _, rfl⟩ ↦ (K ..).elim fun _ ⟨_, a, b⟩ ↦ ⟨⟨_, ρ ..⟩,
    (m (radicalElt ..)).1 ⟨a, 1, by simp⟩, b⟩⟩
  · simp only [MonoidHom.coe_comp, coe_invMonoidHom, MonoidHom.coe_fst, Function.comp_apply,
      map_inv, star_inv, det_star, GeneralLinearGroup.det_scalar, Fintype.card_unique, pow_succ',
      pow_zero, mul_one, inv_pow, MonoidHom.CompTriple.comp_eq, MonoidHom.coe_snd, map_mul,
      map_pow, ideleAbs_star, ideleAbs_eq_one_of_mem_unitary (x :=
      p.2.toUnitary.val.det) p.2.det.property,
      inv_inv, ideleAbs_nonneg_and_ne_zero, ENNReal.ofReal_pow, prod_smul_right, prod_smul_left,
      lintegral_smul_measure, _root_.smul_eq_mul, ENNReal.ofReal_mul,
      e.measurableEmbedding.lintegral_map, mul_assoc]
    rfl
  · rw [lintegral_prod, ← lintegral_orbitMeasure_lintegral (ν := @count (principalAdeleUnits E) _),
      lintegral_prod] <;> try fun_prop
    congr!
    simp (disch := fun_prop) only [↓lintegral_count,
      ← lintegral_orbitMeasure_lintegral (ν := @count V.Γ _), lintegral_tsum,
      Subgroup.coe_subtype, tsum_prod', Prod.map_apply, Prod.mk_mul_mk]
    rfl

/-- Unfolding: for some real c ≠ 0, if the term x = 0 vanishes, ∫_{[U(V′)]} Σ_x `constTermAt`
x (ω(g,h)f) dh is c times the integral of |t|^(rk V+1) Σ_{ξ∈E^×} θ(`lineTerm`) over
ideles mod E^×, [U(V)] and the maximal compact subgroup, when this integrand is integrable.

Known result: Tower property: constant term of a theta lift along an isotropic line. -/
lemma exists_unfold_constant_term : ∃ c ≠ (0 : ℝ), ∀ a b f g, let F h := pairWeil _ V' a b (g, h) f
  let T β ξ (p : _ × maxCompact E t') := θ _ (lineTerm A X β ξ (F (lineLevi X p.1 * p.2)))
  let Θ p := (ideleAbs p.1.1 ^ (Fintype.card r + 1) : ℝ) * ∑' ξ : Eˣ, T true ↑ξ p
  let ν := (((principalAdeleUnits E).qms haar).prod V.quotMeasure).prod haar
  (∀ h, constTermAt A 0 (F h) = 0) → Integrable Θ ν →
    ∫ h, ∑' x, constTermAt A (replicateCol _ x) (F h) ∂V'.quotMeasure = c * integral ν Θ := by
  have := Surjective.countable (inferInstance : IsNoetherian E (r' → E)).noetherian
  obtain ⟨c, hc, H⟩ := integral_lineStabilizer X
  refine ⟨c, hc, fun a b f g o i ↦ ?_⟩
  let k y h := ∑' x : (E ∙ ·) ⁻¹' {y}, constTermAt A (replicateCol _ x.val) (pairWeil _ _ a b (g,
    h) f)
  have ek : k (E ∙ X.k.col ()) = _ := funext fun h ↦ (((ofInjective _ ((smul_left_injective _ (mt
    (congrArg (_ * replicateCol _ ·)) (X.gram_lk.trans_ne (by simp)))).comp val_injective)).trans
    (subtypeEquivRight fun _ ↦ span_singleton_eq_span_singleton.symm.trans comm)).tsum_eq
    _).symm.trans (tsum_congr (constTermAt_smul_k A X ·.ne_zero))
  have hk γ y h : k (γ • y) (V'.ratEmbed γ * h) = k y h := (((toPerm γ).subtypeEquiv fun x ↦ .trans
    (smul_left_cancel_iff γ).symm (by erw [smul_span]; simp)).tsum_eq _).symm.trans (tsum_congr fun
    x ↦ by simpa [constTermAt_eq_integral A a b,
    rep_apply_apply] using! congr(integral _ fun _ ↦ $(thetaTerm_ratEmbed_mul ..)))
  have km y : Measurable (k y) :=
    .tsum fun _ ↦ by simpa [constTermAt_eq_integral A a b, -sourceTerm_radicalElt] using
    (Continuous.stronglyMeasurable (by fun_prop)).integral_prod_left.measurable
  let lines : Set (Submodule E (r' → E)) :=
    {y | E ∙ X.k.col () ∈ orbit (U V'.J) y}
  refine (integral_tsum_orbit (D := lines) V'.ratEmbed_injective (by rfl) km hk rfl
    (fun _ ↦ .rfl)).elim
    fun f O ↦ (H _ (km _) (fun n e h ↦ ?_) f (ek ▸ i)).elim fun p q ↦ .trans (congrArg _ (funext fun
    h ↦ ((hasSum_subtype_iff_of_support_subset fun y hy ↦ ?_).2 ((hasSum_constTermAt A a
    b).summable.hasSum.tsum_fiberwise _)).tsum_eq.symm)) (ek ▸ q ▸ (O (.inr p)).2.1)
  · obtain ⟨⟨⟨⟩, rfl⟩, p, q, r⟩ := e, A.sourceTerm_levi V' (a / upsilonU1) b 1 1 n,
      (X.homTarget_zeroTerm_pairWeil W · (b / upsilonU1) n 1 1 · · 1),
      map_mul (pairWeil W' V' a b) (1, n) (g, h)
    clear * - p q r ek
    simp_all only [lineTerm, ↓reduceIte, ContinuousLinearMap.comp_apply, θ_apply,
      Fintype.card_unique, pow_one, div_mul_cancel, Prod.mk_one_one, map_one, Circle.coe_one,
      inv_one, Real.sqrt_one, Complex.ofReal_one, one_pow, mul_one, radicalElt_inv, val_one,
      one_classical, Matrix.mul_one, one_smul, ActsOnFrame, radicalElt_mul_kAdelic,
      radicalElt_mul_iAdelic, Matrix.mul_add, coord_mul_frame, coord_mul_frame_mul, add_zero,
      G.mat_one, one_apply_eq_self, forall_const, Subtype.forall, Prod.mk_mul_mk, one_mul,
      mul_apply_eq_comp, Matrix.mul_smul, radicalParameter]
  · obtain ⟨⟨x, rfl⟩, hx⟩ := not_forall.1 (hy <| tsum_congr · |>.trans tsum_zero)
    exact (V'.witt (.of_ne_zero (x := x) (hx <| · ▸ o _)) ⟨_, X.gram_lk⟩ (X.gram_kk ▸ by_contra
      (hx <| ite_eq_right ·))).imp fun _ e ↦ (map_span ..).trans (by simp [← e]; rfl)

end

end GRH
