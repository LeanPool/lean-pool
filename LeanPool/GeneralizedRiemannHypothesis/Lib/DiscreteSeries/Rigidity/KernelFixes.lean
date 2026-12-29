/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.CuspKernel.SchurOrthogonality

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).

This file: Discrete series projector on representations: idempotent, fixes highest vectors,
positivity, kills other K-types. -/

@[expose] public section

namespace GRH

open Matrix MeasureTheory ComplexConjugate Complex Norms.L2Operator ComplexOrder GlModule Submodule
  WithLp HCParam
attribute [-simp] _root_.mul_apply
variable {n} [Fintype n] {ε A X} {l : @HCParam n ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)
attribute [local simp] dsKernel mul_assoc maxCompactU.coe_inv weightMinors_pos div_eq_inv_mul
  conj_weightMinors integral_smul integral_add ne_of_gt strongIntegral_apply casimir RingHom.map_mul

@[fun_prop] lemma continuous_dsKernel : Continuous l.dsKernel := by fun_prop [dsKernel]

/-- For a parameter l = 2λ of any gap h, the complex conjugate of e_{−λ}(x) equals e_λ(x) for
every x in U(diag ε), where e_λ = deg_λ · conj ψ_λ. -/
lemma conj_dsKernel_neg {h} (hg : l.HasGap h) x : conj ((-l).dsKernel x) =
  l.dsKernel x := by simp [formalDegree]

/-- For a representation π of U(diag ε) by bounded operators and a function f, the operator π(f)
with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists. -/
noncomputable def integratedRep := strongIntegral volume fun g ↦ f g • π g

variable {π f} [Nonempty n] {M Y W} [AddCommGroup M] [Module ℂ M] {B ι v c} {ρ : GlModule n M}
  (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (hf :
  Integrable fun g ↦ f g * ‖g.val.val‖ ^ A) (hv : l.IsKHighest ρ l.lowestKType v) (hc :
  ι (ρ.casimirK 1 v) = ofReal c • ι v) (hl : l.casimirValue ≤ c)
attribute [local fun_prop] IsUnitaryRep.continuous

lemma re_integral_pos [NeZero ν] {f} (i : Integrable f ν) (h : ∀ w, 0 < re (f w)) :
    0 < (integral ν f).re := (integral_re i).subst ((integral_pos_iff_support_of_nonneg (h · |>.le)
  i.re).2 (by simp_all [Function.support, neZero_iff]))

include hu hd in
omit [Nonempty n] in
/-- Let l have some gap, π be as in `IsUnitaryRep` with derivative ρ along ι, and v be K-highest of
K-dominant weight ν. Then ∫_K conj(m_ν(k)) φ(π(k)ιv) dk = c_ν φ(ιv), c_ν = ∫_K |m_ν|², for
every continuous linear functional φ. -/
lemma HCParam.IsKHighest.integral_conj_weightMinors_smul {h} {ν : HCParam ε} (hx :
  l.IsKHighest ρ ν v) [hg : l.HasGap h] (hν : IsKDominant ε (-l) ν) (φ :
  _ →L[ℂ] ℂ) : ∫ k, conj (weightMinors ν k) * φ (π k (ι v)) ∂haarK ε = ν.kTypeNormSq * φ (ι v) := by
  simpa [mul_comm] using (isHolOfWeight_coeffMap hg.neg.injective (fun _ ↦ by simpa) (fun _ ↦
    hd.isCoeffMap φ) (.mkPiAlgebra ..)).integral_mul_conj_weightMinors hg.neg.injective hν

include hu hf in
lemma integrable_smul_rep x : Integrable fun g ↦ f g • π g x := by simpa [Pi.smul_def', smul_smul]
  using (hf.smul_bdd (_ * ‖x‖) (f := fun g ↦ (‖g.val.val‖ ^ A : ℂ)⁻¹ • π g x) (by fun_prop)
  (.of_forall fun g ↦ by grw [norm_smul, (π g).le_opNorm, hu.growth.choose_spec]; simp [field]))

variable [CompleteSpace X]

include hu hf in lemma map_integratedRep (T : X →L[ℂ] Y) x : T (integratedRep π f x) = ∫ g,
  f g • T (π g x) := by simp [integratedRep, ← T.integral_comp_comm, integrable_smul_rep hu hf]

include hg

/-- For n ≥ 1 and l = 2λ of gap 500n³ + A, the function e_λ = deg_λ·conj(ψ_λ) on U(diag ε) is a
continuous integrable minimal idempotent in the sense of `IsIdempotentKernel`. -/
lemma HCParam.HasLargeGap.isIdempotentKernel_dsKernel : IsIdempotentKernel l.dsKernel :=
  ⟨by fun_prop, by simpa using! hg.integrable_norm_pow_smul_dsKernel 0,
    by simp [↓dsCoeff_inv], by simp, fun x y ↦ by
      have integrand (z : USign ε) :
          l.dsKernel z * l.dsKernel ((z * x)⁻¹ * y) = l.formalDegree *
            (l.formalDegree * (l.dsCoeff ↑(y⁻¹ * z * x) * conj (l.dsCoeff z))) := by
        simp [↓← dsCoeff_inv, mul_comm, mul_left_comm, mul_assoc]
      have value : l.dsKernel x⁻¹ / l.dsKernel 1 * l.dsKernel y =
          l.formalDegree * (l.dsCoeff ↑y⁻¹ * l.dsCoeff x) := by
        simp [↓dsCoeff_inv, ne_of_gt]
        ring
      simp only [integrand, integral_const_mul, dsCoeff_schur_orthogonality hg y⁻¹ x, value]⟩

/-- For n ≥ 1 and l = 2λ of gap 500n³ + A, some smooth compactly supported α on U(diag ε) has ∫
α(x⁻¹) e_λ(x⁻¹g) dx = e_λ(g) for all g. -/
lemma HCParam.HasLargeGap.exists_bump_conv_dsKernel : ∃ α : Bumps ε, ∀ g, ∫ x,
  α.val.val x⁻¹ * l.dsKernel (x⁻¹ * g) = l.dsKernel g := (exists_smear_dsCoeffSmooth_eq hg
  l.dsGenerator).imp fun _ e ↦ (by simpa [↓← dsCoeff_inv, mul_left_comm] using congr($e ·⁻¹))

include hu hd

/-- Integration by parts: for λ of gap 500n³+A and π as in `IsUnitaryRep` with derivative ρ along ι,
some linear P from U(𝔤)ψ_{−λ} to bounded operators has P(ψ_{−λ}) = π(e_λ) and P(f)ι(Yv) =
−P(Yf)ι(v) for all Y in gl_n(ℂ), f, v. -/
lemma exists_integration_by_parts : ∃ P : _ →ₗ[ℂ] _, integratedRep π l.dsKernel = P dsGenerator ∧
    ∀ Y f v, P f (ι (ρ Y v)) = -P ((-l).dsAction Y f) (ι v) := by
  have i f := integrable_smul_rep hu (HasLargeGap.integrable_norm_pow_smul hg.neg f)
  let P : (-l).DsModule →ₗ[ℂ] _ := by use! (integratedRep π ·.val) <;> simp [DFunLike.ext_iff,
    integratedRep, i, add_smul, mul_smul, Integrable.fun_smul]
  have k Y (f : (-l).DsModule) v := by simpa [i, add_eq_zero_iff_eq_neg, -map_mul, integral_sub,
    (i ..).comp_mul_right, integral_mul_right_eq_self fun g ↦ f.val.val g • π g (ι v)] using
    ((integral_skew_product (map_mul_right_eq_self _ <|
    expU <| · • Y) (((i ..).add (i ((-l).dsAction Y f) _)).comp_snd _)).2.symm
    |>.trans (congrArg _ (funext fun g ↦ (intervalIntegral.integral_of_le zero_le_one).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hasDerivAt_rightDeriv_expU ..).smul
    (hd.isCoeffMap 1 g Y v t)) (Continuous.intervalIntegrable (by fun_prop) ..)))))
  use l.formalDegree • P, (congrArg _ (funext (by simp))).trans (P.map_smul ..),
    (eq_unitaryLiePart_add_I_smul ε · ▸ by simp_intro .. [↓map_add, P, integratedRep, *]; abel)

lemma integratedRep_dsKernel_casimir : integratedRep π l.dsKernel (ι (ρ.casimirK 1 v)) =
  ofReal l.casimirValue • integratedRep π l.dsKernel (ι v) := by
  obtain ⟨⟨P⟩, _⟩ := exists_integration_by_parts hg hu hd,
    hg.neg
  suffices integratedRep π l.dsKernel (ι (ρ.casimirK 1 v)) =
      P ((-l).dsAction.casimirK 1 (-l).dsGenerator) (ι v) by
    rw [this]
    simpa [*, twoRho_neg, casimirValue] using!
      congr(P $(casimirK_generatedBy casimir_dsCoeffSmooth _) _)
  simp only [casimir, Pi.one_apply, Finset.filter_true, LinearMap.coe_sum,
    FunLike.coe_mul_eq_comp, Finset.sum_apply, Function.comp_apply, map_sum] at *
  simpa [*] using
    (Finset.sum_comm :
      (∑ i : n, ∑ j : n, P ((-l).dsAction (Matrix.single j i 1)
        ((-l).dsAction (Matrix.single i j 1) (-l).dsGenerator)) (ι v)) = _)

lemma integratedRep_eq_zero_of_notMem_rootCone {ν} (hv : l.IsKHighest ρ ν v) (q :
  ν - l.lowestKType ∉ l.rootCone) y : integratedRep π l.dsKernel (π y (ι v)) = 0 := by
  by_contra p; choose _ _ _ _ e u using hu.exists_innerProductSpace
  have hν : IsKDominant ε (-l) ν :=
    fun a b _ _ ↦ have := hd.form_E_eq_sign_mul hu b a v _ ▸ e .. ▸ inner_self_nonneg
    by simp_all [ρ.apply_apply_eq_swap_add_bracket, IsKHighest, hu.pos (ι v) (by grind)]
  absurd hu.pos _ p; rw [map_integratedRep hu hg.integrable_norm_pow_smul_dsKernel,
    ← integral_inv_eq_self]
  rcases (hv.integral_conj_weightMinors_smul hu hd hν <| B ·),
    (integral_conj_weightMinors_mul_dsCoeff hg y · hν (.inr q) |>.trans
    (ite_eq_right (q <| by simp [·, rootCone]))), fun w ↦
    (_root_.GRH.integral_conv (y * ·.val)⁻¹ (ν := haarK ε)
    (k := (conj <| weightMinors ν ·)) integrable_of_compactSpace
    (hg.integrable_norm_pow_smul l.dsGenerator 0) (F := fun g : USign ε ↦ B w (π g⁻¹ (ι v)))
    (.of ⟨_, fun g ↦ by grw [← e, norm_inner_le_norm, u]⟩)).elim (·.symm.trans)
  simp_all [↓dsCoeff_inv, hu.form_apply_eq_form_inv_apply, ← real_smul]

include hv in lemma re_integratedRep_dsKernel_pos (hp : ∀ z, z.val.val.PosDef →
    0 < B (ι v) (π z (ι v))) : 0 < (B (ι v) (integratedRep π l.dsKernel (ι v))).re := by
  have hR w g := hv.integral_conj_weightMinors_smul hu hd hg.isKDominant_lowestKType (B w ∘L π g)
  have hL w := congr(conj $(by simpa [hu.form_apply_eq_form_inv_apply] using hR w 1))
  have hL' := hL
  simp only [← integral_conj, RingHom.map_mul, conj_weightMinors,
    conjTranspose_conjTranspose, hu.conj_symm, conj_ofReal] at hL'
  clear hL
  refine (integral_skew_product (fun q ↦
      ((measurePreserving_mul_right _ q.2).mul_left _ q.1⁻¹).map_eq)
    (((B (ι v)).integrable_comp (integrable_smul_rep hu hg.integrable_norm_pow_smul_dsKernel
    (ι v))).comp_snd ((haarK ε).prod (haarK ε)))).elim (re_integral_pos · (fun g ↦
    ?_) |>.trans_eq <| by simp [↓·, map_integratedRep hu hg.integrable_norm_pow_smul_dsKernel])
  obtain ⟨κ, z, hz, ⟨⟨⟩⟩⟩ := exists_polar g
  have P (u : USign ε) := hz.conjTranspose_mul_mul_same (mulVec_injective_of_invertible u)
  simp only [dsKernel, mul_assoc, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
    coe_units_inv, maxCompactU.coe_inv, fun p ↦ (by simpa using dsCoeff_polar hg (p⁻¹ * κ) ·⁻¹ hz),
    ← integral_const_mul, ← integral_conj, RingHom.map_mul, map_inv₀, conj_ofReal,
    conj_weightMinors, conjTranspose_mul, hz.1.eq, conjTranspose_conjTranspose, map_smul,
    smul_eq_mul, ← integral_mul_const, gt_iff_lt]
  rw [integral_integral_swap ?j]
  on_goal 1 => refine re_integral_pos (.integral_prod_right ?j) fun u ↦ (pos_iff.1 ?_).1
  · rw [← integral_mul_left_eq_self _ (κ * u, u), integral_prod_symm _ ?integrable]
    · suffices normalized : 0 < (weightMinors (-paramAddRho l)
          (u.val.val.val⁻¹ * (z.val.val * u.val.val.val)))⁻¹ *
          ∫ k : maxCompactU ε, weightMinors l.lowestKType k.val.val.val⁻¹ *
            B (ι v) (π (u : USign ε)⁻¹ (π z (π u (π k (ι v))))) ∂haarK ε by
        simpa [← maxCompactU.coe_inv, mul_left_comm (weightMinors _ (Units.val _)),
          mul_left_comm _ (ofReal _), hL'] using normalized
      have average := hR (ι v) ((u : USign ε)⁻¹ * z * u)
      simp only [ContinuousLinearMap.comp_apply, ← rep_apply_apply, conj_weightMinors,
        ← maxCompactU.coe_inv] at average
      grw [average]
      have positive := hp ((u : USign ε)⁻¹ * z * u) (by simpa [mul_assoc] using P (u : USign ε))
      have weightPositive := weightMinors_pos (P (u : USign ε)) (-paramAddRho l)
      exact mul_pos
        (inv_pos.mpr (by simpa only [mul_assoc, ← maxCompactU.coe_inv] using weightPositive))
        (mul_pos (by simp) (by simpa [← rep_apply_apply] using positive))
    · exact integrable_of_compactSpace (by fun_prop (disch := simp [← mul_assoc]))
  · exact integrable_of_compactSpace (by fun_prop (disch := simp [P, ← mul_assoc]))

omit hg hu hd [CompleteSpace X] [Nonempty n] in
private lemma unitaryCasimir_product {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {ρ₁ : GlModule n H₁} {ρ₂ : GlModule n H₂} (h₁ : IsUnitaryCasimirGe l ρ₁)
    (h₂ : IsUnitaryCasimirGe l ρ₂) :
    ∃ P : GlModule n (WithLp 2 (H₁ × H₂)),
      (∀ (Y : Matrix n n ℂ) (w : WithLp 2 (H₁ × H₂)),
        P Y w = toLp 2 (ρ₁ Y w.fst, ρ₂ Y w.snd)) ∧ IsUnitaryCasimirGe l P := by
  let P : GlModule n (WithLp 2 (H₁ × H₂)) :=
    GlModule.mk ((WithLp.linearEquiv 2 ..).symm.conj.toLinearMap ∘ₗ .prodMapLinear .. ∘ₗ ρ₁.ρ.prod
        ρ₂.ρ)
      (by simp [DFunLike.ext_iff, map_bracket, WithLp.ext_iff])
  have p (Y : Matrix n n ℂ) (w : WithLp 2 (H₁ × H₂)) :
      P Y w = toLp 2 (ρ₁ Y w.fst, ρ₂ Y w.snd) := rfl
  have I : IsUnitaryCasimirGe l P := by
    constructor
    · intro a b w z
      change inner ℂ (P (Matrix.single a b 1) w) z =
        _ * inner ℂ w (P (Matrix.single b a 1) z)
      rw [p, p, prod_inner_apply, prod_inner_apply, mul_add]
      exact congrArg₂ (· + ·)
        (h₁.1 a b w.fst z.fst)
        (h₂.1 a b w.snd z.snd)
    · intro w
      have casimirComponents : P.casimirK 1 w =
          toLp 2 (ρ₁.casimirK 1 w.fst, ρ₂.casimirK 1 w.snd) := by
        simp [casimir, p, WithLp.ext_iff, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
      rw [casimirComponents, prod_norm_sq_eq_of_L2, mul_add, prod_inner_apply, add_re]
      exact add_le_add (h₁.2 w.fst)
        (h₂.2 w.snd)
  exact ⟨P, p, I⟩

omit hg hu hd [CompleteSpace X] [Nonempty n] in
private lemma highest_product {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [Module ℂ H₂] {ρ₁ : GlModule n H₁} {ρ₂ : GlModule n H₂}
    {P : GlModule n (WithLp 2 (H₁ × H₂))} {x₁ : H₁} {x₂ : H₂}
    (p : ∀ (Y : Matrix n n ℂ) (w : WithLp 2 (H₁ × H₂)),
      P Y w = toLp 2 (ρ₁ Y w.fst, ρ₂ Y w.snd))
    (h₁ : l.IsKHighest ρ₁ l.lowestKType x₁) (h₂ : l.IsKHighest ρ₂ l.lowestKType x₂) (t : ℂ) :
    l.IsKHighest P l.lowestKType (toLp 2 (x₁, t • x₂)) := by
  constructor
  · intro i
    change P (Matrix.single i i 1) _ = (l.lowestKType i : ℂ) • _
    rw [p, ← toLp_smul]
    apply congrArg (toLp 2)
    exact Prod.ext (h₁.1 i) (by
      change ρ₂.E i i (t • x₂) = _
      rw [map_smul, h₂.1 i, smul_comm]
      rfl)
  · intro i j hsign horder
    change P (Matrix.single i j 1) _ = 0
    rw [p]
    change toLp 2 (ρ₁.E i j x₁,
      ρ₂.E i j (t • x₂)) = 0
    rw [h₁.2 i j hsign horder, map_smul, h₂.2 i j hsign horder, smul_zero]
    rfl

include hv hc hl

attribute [local simp] WithLp.ext_iff IsKHighest in
attribute [-simp] Complex.coe_smul coe_inner Subtype.forall casimir ne_of_gt in
omit [CompleteSpace X] in
/-- Rigidity: let λ have gap 500n³+A, π, B satisfy `IsUnitaryRep` with exponent A, ρ be the
derivative of π along ι, v K-highest of weight Λ, ι(Ωv) = c·ιv, c ≥ `HCParam.casimirValue` real.
Then B(ιv, π(g)ιv) = B(ιv, ιv)ψ_λ(g).

Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors. -/
lemma coeff_eq_dsCoeff_of_isKHighest g : B (ι v) (π g (ι v)) = B (ι v) (ι v) * l.dsCoeff g := by
  obtain ⟨⟨H, _, _, j, f, U⟩⟩ := hu.exists_innerProductSpace, hd.form_E_eq_sign_mul hu; let x :=
    (j.toLinearMap ∘ₗ ι).rangeRestrict v
  have ⟨σ, q⟩ := ρ.onRange (j.toLinearMap ∘ₗ ι) fun X v h ↦
    inner_self_eq_zero (𝕜 := ℂ).1 (by
    nth_rw 1 [apply_eq_sum]; simp_all [sum_inner, inner_smul_left])
  have generatedApply X y : σ.generatedBy x X y = ⟨_, _⟩ := rfl
  obtain ⟨⟨_, normGenerator, b⟩⟩ := hg.isUnitaryCasimirGe_dsAction, isKHighest_dsGenerator hg,
    (⟨fun a b ⟨⟨_, v, rfl⟩, _⟩ ⟨⟨_, w, rfl⟩, _⟩ ↦ by
        simp only [generatedApply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
            Function.comp_apply,
          ClosedSubmodule.coe_inner, Units.val_mul, Int.cast_mul, mul_assoc]
        erw [q, q]
        simp [*], by
    intro; grw [hl, casimirK_generatedBy (c := c) (by ext; simp_all [x, casimir,
      ← map_sum])]; simp [sq]⟩ : IsUnitaryCasimirGe l (σ.generatedBy x))
  obtain ⟨P, p, I⟩ := unitaryCasimir_product
    ‹IsUnitaryCasimirGe l (σ.generatedBy x)› ‹IsUnitaryCasimirGe l l.dsAction›
  let generator : σ.filtration 1 x 0 := ⟨x, self_mem_filtration⟩
  let image := (j.toLinearMap ∘ₗ ι).rangeRestrict
  have act (Y : Matrix n n ℂ) : ((σ.generatedBy x) Y generator).val = image (ρ Y v) := q _ _
  have highest : l.IsKHighest (σ.generatedBy x) l.lowestKType generator := by
    constructor
    · intro i
      apply Subtype.ext
      change ((σ.generatedBy x) (Matrix.single i i 1) generator).val =
        (l.lowestKType i : ℂ) • image v
      rw [act, hv.1 i]
      exact map_smul image _ _
    · intro i j hsign horder
      apply Subtype.ext
      change ((σ.generatedBy x) (Matrix.single i j 1) generator).val = (0 : _)
      rw [act, hv.2 i j hsign horder, map_zero]
  let vector (t : ℂ) : WithLp 2 (σ.filtration 1 x 0 × l.DsModule) :=
    toLp 2 (generator, t • l.dsGenerator)
  have W (t : ℂ) : l.IsKHighest P l.lowestKType (vector t) :=
    highest_product p highest (isKHighest_dsGenerator hg) t
  have perpendicular : vector (-inner ℂ x x) ∈ (P.filtration ε (vector 1) 0)ᗮ :=
    (W 1).filtration_le_of_word_mem (innerSLFlip ℂ _).ker
      (by simp +contextual [I.1, (W _).2, -neg_smul])
      (by simp [vector, generator, word, normGenerator, inner_smul_right])
  let coefficient (g : USign ε) : WithLp 2 (σ.filtration 1 x 0 × l.DsModule) →ₗ[ℂ] ℂ :=
    { toFun w := B (ι v) (π g (j.symm w.fst)) - inner ℂ x x * w.snd.val.val g
      map_add' w w' := by simp [mul_add, add_sub_add_comm]
      map_smul' t w := by simp [mul_sub, mul_left_comm] }
  have value (g : USign ε) (w : WithLp 2 (σ.filtration 1 x 0 × l.DsModule)) :
      coefficient g w = B (ι v) (π g (j.symm w.fst)) - inner ℂ x x * w.snd.val.val g := rfl
  have derivative : P.IsCoeffMap coefficient := by
    rintro g Y ⟨⟨⟨_, u, rfl⟩, membership⟩, w⟩ t
    simp only [value, p, WithLp.toLp_fst, WithLp.toLp_snd, generatedApply]
    refine .sub ?_ (.const_mul _ (hasDerivAt_rightDeriv_expU w.val g Y t))
    have projected : j.symm (σ Y (image u)).val = ι (ρ Y u) := by
      rw [show σ Y (image u) = image (ρ Y u) from q Y u]
      exact j.symm_apply_apply _
    erw [projected]
    simpa using hd.isCoeffMap (B (ι v)) g Y u t
  have bounded (g : USign ε) (w : WithLp 2 (σ.filtration 1 x 0 × l.DsModule)) :
      ‖coefficient g w‖ ≤ (‖j (ι v)‖ + ‖inner ℂ x x‖) * ‖w‖ := by
    have first : ‖B (ι v) (π g (j.symm w.fst))‖ ≤ ‖j (ι v)‖ * ‖w‖ := by
      grw [← f, norm_inner_le_norm, U, j.apply_symm_apply, norm_coe, norm_coe,
        WithLp.norm_fst_le]
    grw [value, norm_sub_le, norm_mul, first, b, WithLp.norm_snd_le, add_mul]
  have atIdentity (s : ℕ) (w : WithLp 2 (σ.filtration 1 x 0 × l.DsModule))
      (hw : w ∈ P.filtration ε (vector 1) s) : coefficient 1 w = 0 := by
    have perpendicular' : vector (-inner ℂ x x) ∈ (P.filtration ε (vector 1) s)ᗮ :=
      mem_orthogonal_filtration_of_casimirK 0 I (W 1) _ (W _).casimirK_eq_smul
        (by simp) perpendicular s
    have first : inner ℂ generator w.fst = B (ι v) (j.symm w.fst) := by
      rw [← f, j.apply_symm_apply, coe_inner, coe_inner]
      rfl
    have second : inner ℂ l.dsGenerator w.snd = w.snd.val.val 1 := by
      rw [← hg.toL2_spec.2.1, map_one]
      rfl
    have valueAtIdentity : inner ℂ (vector (-inner ℂ x x)) w = coefficient 1 w := by
      simp [value, vector, first, second, ↓inner_smul_left, sub_eq_add_neg]
    rw [← valueAtIdentity]
    exact inner_left_of_mem_orthogonal hw perpendicular'
  have vanish := (W 1).coeffMap_eq_zero I derivative bounded atIdentity g
  have normSquare : inner ℂ x x = B (ι v) (ι v) := f _ _
  rw [value, normSquare] at vanish
  simpa [vector, generator, x, sub_eq_zero] using vanish

include hf in
/-- Rigidity: let λ have gap 500n³+A, π satisfy `IsUnitaryRep` with exponent A, ρ be its derivative
along ι, x K-highest of weight Λ, ι(Ωx) = c·ιx, c ≥ |λ|²−|ρ|². Then π(f) fixes ιx if ‖g‖^A f
is integrable and f∗e_λ = e_λ.

Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors. -/
lemma integratedRep_fix_of_isKHighest (hr : ∀ g, ∫ y, f y * l.dsKernel (y⁻¹ * g) = l.dsKernel g) :
  integratedRep π f (ι v) = ι v := by
  by_contra k; rcases coeff_eq_dsCoeff_of_isKHighest hg hu hd hv hc hl, hr 1,
    hu.pos _ (sub_ne_zero.2 k)
  simp_all [by simpa using dsCoeff_inv hg, map_integratedRep hu, hu.form_apply_eq_form_inv_apply _
    (π _ _), rep_apply_apply, -map_mul, ← hu.conj_symm _ ((_ : X →L[ℂ] X) _), mul_left_comm (f _)]

/-- Rigidity: let ρ differentiate π (`IsUnitaryRep`) along ι, l = 2λ have gap 500n³ + A, v be
K-highest of weight Λ, and ι(Ωv) = c·ιv for the full Casimir Ω. If c ≥ c(λ) and ιv ≠ 0, then
c = c(λ). -/
lemma eq_casimirValue_of_ge (o : ι v ≠ 0) : c =
  l.casimirValue := by simpa [*, -casimir, smul_left_inj, (integratedRep_fix_of_isKHighest hg hu hd
  hg.integrable_norm_pow_smul_dsKernel hv hc hl hg.isIdempotentKernel_dsKernel.convolution_self)]
  using integratedRep_dsKernel_casimir hg hu hd (v := v)

end GRH
