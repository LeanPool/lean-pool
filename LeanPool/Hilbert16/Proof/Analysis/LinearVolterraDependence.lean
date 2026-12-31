/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import LeanPool.Hilbert16.Proof.Analysis.VolterraOperatorBounds

/-!
# Continuous parameter dependence for a linear Volterra equation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 265–267 (variational equation) and 269–274 (regular transitions);
`coord/PROOF_ROUTE.md`, Section 2, item 4. DAG node: `G09D_LinearVolterraDependence`.

This is the continuous-coefficient operator equation used to construct the candidate
initial-state derivative in `G09D_LocalC1Dependence`. Both the state and parameter
spaces may be infinite-dimensional Banach spaces. No derivative of the coefficient
family is required. All integrals and norms are Mathlib's existing Bochner interval
integrals and continuous-linear-map operator norms.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- A uniformly bounded continuous coefficient family on a sufficiently short time
interval has one continuous family of operator-valued Volterra solutions, with a
uniform norm bound and a quantitative comparison between parameters.

Source: §2.4, lines 265–267 and 269–274, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; `coord/PROOF_ROUTE.md`,
Section 2, item 4; the seven proof steps of `G09D_LinearVolterraDependence`.

Write `q=h*L` and `C=(1-q)⁻¹`. The hypotheses give `0≤q<1`, so `C` is positive.
The coefficient in the comparison estimate is exactly `h*C²=h*(1-q)⁻²`.
Each real supremum is `sSup` of the displayed norm image of `[-h,h]`. These image
sets are nonempty and bounded by compactness and continuity. The pointwise norm
bound is included alongside its equivalent supremum bound for use in local ODE
estimates. No norm or regularity assertion concerns points outside `U × [-h,h]`.

The solution equation uses the original coefficient family in the stated composition
order. Uniqueness is `EqOn` on the closed interval for any continuous integral-equation
solution, so arbitrary total extensions need not agree. The derivative statement is
only for interior times. Empty parameter domains, zero coefficient bound, and the
zero Banach space are permitted; neither Banach space is assumed finite-dimensional.

Proof (to be formalized in stage 3):

1. Put `I=[-h,h]`, viewed as a compact subtype, and `H=C(I,End(E))` with its existing
   supremum norm. This is a nonempty Banach space; the zero path supplies nonemptiness.
   For `x∈U`, restrict `A x` to a continuous path `aₓ∈H`. The coefficient bound gives
   `‖aₓ‖∞≤L`. `G09D_VolterraOperatorBounds` supplies the actual self-map
   `Tₓ(b)(t)=Id+∫₀ᵗ aₓ(c(u))∘b(c(u)) du`, where `c` clamps time to `I`.
   Its path estimate gives Lipschitz constant `q=hL<1` on the entire complete `H`.

2. `M_G09D_ContractionFixedPointExists` supplies a fixed point `jₓ` of `Tₓ` for each
   `x∈U`. Use this one selected family throughout. For another fixed point `b`,
   `M_G09D_ContractionResidualEstimate` bounds `dist(b,jₓ)` by
   `dist(b,Tₓ(b))/(1-q)=0`. Thus the fixed point is unique in `H`, without any
   prior regularity assumption on its dependence on `x`.

3. Apply the residual estimate at the zero path. Since `Tₓ(0)` is the constant
   identity path, `‖jₓ‖∞≤‖const Id‖∞/(1-q)≤C`. Here `‖Id_E‖≤1` suffices,
   also when `E` is the zero space. Evaluation at time zero gives `jₓ(0)=Id`.
   The supremum norm controls every path value. Its identification with the real
   supremum of the norm image on `I` gives both displayed norm bounds.

4. Fix `x,w∈U`. Apply the residual estimate for `Tₓ` at `j_w`. The fixed-point
   equation for `j_w` and the coefficient estimate from the operator-bounds child
   give `dist(j_w,Tₓ(j_w))≤h‖aₓ-a_w‖∞‖j_w‖∞≤hC‖aₓ-a_w‖∞`.
   Dividing by `1-q` yields `‖jₓ-j_w‖∞≤hC²‖aₓ-a_w‖∞`. Express the norms of
   the continuous difference paths as suprema of their norm images to obtain the
   claimed formula. Only a residual at a bounded fixed point was used; the difference
   of the two operators need not be uniformly bounded on all of `H`.

5. Restrict the parameter to its subtype `U`. Joint continuity of `A` on `U×I`
   is exactly continuity of the uncurried coefficient paths. Apply
   `M_G09D_ContinuousPathParameter` to obtain continuity of `x↦aₓ` into `H`.
   Its compact-open topology is the supremum-norm topology because `I` is compact.
   The comparison estimate in step 4 now proves continuity of `x↦jₓ` into `H`.
   This uses no local compactness of the parameter Banach space.

6. Set `J x t=jₓ(c(t))` for `x∈U` and zero for `x∉U`. On `U×I` it is just
   the selected path value. At `(x₀,t₀)` use
   `‖jₓ(t)-jₓ₀(t₀)‖≤‖jₓ-jₓ₀‖∞+‖jₓ₀(t)-jₓ₀(t₀)‖`.
   The first term tends to zero by step 5 and the second by continuity of the fixed
   path `jₓ₀`. This proves joint continuity including both time endpoints. If `U`
   is empty the zero extension already satisfies every quantified assertion.

7. For `t∈I`, clamping is the identity on the entire interval between zero and `t`.
   The fixed-point equation therefore becomes the stated equation for the original
   `A` and `J`, including negative times. The clamped integrand is globally continuous,
   hence interval integrable and strongly measurable at each endpoint. The general
   operator-valued FTC recorded by `M_G14_IntegralPrimitiveDerivative` gives the
   derivative of its primitive. At each interior time this primitive plus `Id`
   agrees with `J x` on a neighborhood, so its derivative transfers to `J x` and is
   `(A x t).comp (J x t)`. Finally, any continuous competitor satisfying the displayed
   integral equation restricts to a fixed point of `Tₓ` in `H`. Step 2 identifies
   it with `jₓ`, proving equality on `I` without restricting its values outside `I`.
-/
theorem linearVolterraDependence
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F]
    (U : Set F) (h L : ℝ) (A : F → ℝ → (E →L[ℝ] E))
    (_hU : IsOpen U) (hh : 0 < h) (hL : 0 ≤ L) (hsmall : h * L < 1)
    (hA : ContinuousOn (fun z : F × ℝ ↦ A z.1 z.2) (U ×ˢ Icc (-h) h))
    (hbound : ∀ x ∈ U, ∀ t ∈ Icc (-h) h, ‖A x t‖ ≤ L) :
    ∃ J : F → ℝ → (E →L[ℝ] E),
      let I : Set ℝ := Icc (-h) h
      let C : ℝ := (1 - h * L)⁻¹
      ContinuousOn (fun z : F × ℝ ↦ J z.1 z.2) (U ×ˢ I) ∧
      (∀ x ∈ U, J x 0 = ContinuousLinearMap.id ℝ E) ∧
      (∀ x ∈ U, ∀ t ∈ I,
        J x t = ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..t, (A x u).comp (J x u)) ∧
      (∀ x ∈ U, ∀ t ∈ I, ‖J x t‖ ≤ C) ∧
      (∀ x ∈ U, sSup ((fun t ↦ ‖J x t‖) '' I) ≤ C) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo (-h) h, HasDerivAt (J x) ((A x t).comp (J x t)) t) ∧
      (∀ x ∈ U, ∀ w ∈ U,
        sSup ((fun t ↦ ‖J x t - J w t‖) '' I) ≤
          h * C ^ 2 * sSup ((fun t ↦ ‖A x t - A w t‖) '' I)) ∧
      (∀ x ∈ U, ∀ B : ℝ → (E →L[ℝ] E), ContinuousOn B I →
        (∀ t ∈ I,
          B t = ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..t, (A x u).comp (B u)) →
        EqOn B (J x) I) := by
  classical
  let I : Set ℝ := Icc (-h) h
  let H := C(I, E →L[ℝ] E)
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hh.le, hh.le⟩
  let c : ℝ → I := projIcc (-h) h ((neg_nonpos.mpr hh.le).trans hh.le)
  have hc (t : I) : c t = t := projIcc_val _ t
  have hccont : Continuous c := continuous_projIcc
  have hAc : Continuous (fun z : U × I ↦ A z.1 z.2) :=
    hA.comp_continuous (continuous_subtypeVal.prodMap continuous_subtypeVal)
      (fun z ↦ ⟨z.1.property, z.2.property⟩)
  let a : U → H := fun x ↦ ⟨fun t ↦ A x t,
    hAc.comp (continuous_const.prodMk continuous_id)⟩
  have ha : Continuous a := ContinuousMap.continuous_of_continuous_uncurry a hAc
  have hab (x : U) : ‖a x‖ ≤ L :=
    (ContinuousMap.norm_le _ hL).mpr (fun t ↦ hbound x x.property t t.property)
  obtain ⟨V, hV, hVzero, hVinit, _hVpath, hVcoeff, hVcontr⟩ :=
    volterraOperatorBounds (E := E) h hh
  let q : NNReal := ⟨h * L, mul_nonneg hh.le hL⟩
  let C : ℝ := (1 - h * L)⁻¹
  have hd : 0 < 1 - h * L := sub_pos.mpr hsmall
  have hcontr (x : U) : ContractingWith q (V (a x)) :=
    hVcontr (a x) L hL (hab x) hsmall
  let j : U → H := fun x ↦ (hcontr x).fixedPoint (V (a x))
  have hj (x : U) : V (a x) (j x) = j x := (hcontr x).fixedPoint_isFixedPt
  have hdist (f g : H) : dist f g = ‖f - g‖ := dist_eq_norm f g
  have hzero (p : H) : dist (0 : H) p = ‖p‖ := by
    rw [hdist, zero_sub]
    exact norm_neg p
  have hjnorm (x : U) : ‖j x‖ ≤ C := by
    have he := (hcontr x).dist_le_of_fixedPoint 0 (hj x)
    rw [hVzero] at he
    rw [hzero, hzero] at he
    have hi : ‖ContinuousMap.const I (ContinuousLinearMap.id ℝ E)‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr (fun _ ↦ ContinuousLinearMap.norm_id_le)
    have hdiv := div_le_div_of_nonneg_right hi hd.le
    rw [one_div] at hdiv
    exact he.trans hdiv
  have hjdiff (x w : U) : ‖j x - j w‖ ≤ h * C ^ 2 * ‖a x - a w‖ := by
    have he := (hcontr x).dist_le_of_fixedPoint (j w) (hj x)
    have hr : dist (j w) (V (a x) (j w)) ≤ h * ‖a x - a w‖ * C := by
      rw [dist_comm, hdist]
      calc
        _ = ‖V (a x) (j w) - V (a w) (j w)‖ := by rw [hj w]
        _ ≤ _ := (hVcoeff (a x) (j w) (a w)).trans
          (mul_le_mul_of_nonneg_left (hjnorm w) (mul_nonneg hh.le (norm_nonneg (a x - a w))))
    have he' : ‖j x - j w‖ ≤ (h * ‖a x - a w‖ * C) / (1 - h * L) := by
      rw [hdist, norm_sub_rev (j w) (j x)] at he
      exact he.trans (div_le_div_of_nonneg_right hr hd.le)
    calc
      _ ≤ (h * ‖a x - a w‖ * C) / (1 - h * L) := he'
      _ = _ := by dsimp [C]; ring
  have hjcont : Continuous j := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    change Filter.Tendsto j (nhds x) (nhds (j x))
    apply (tendsto_iff_dist_tendsto_zero (f := j) (a := j x)).mpr
    have hcmp (w : U) : dist (j w) (j x) ≤ h * C ^ 2 * dist (a w) (a x) := by
      rw [hdist, hdist]
      exact hjdiff w x
    apply squeeze_zero (fun _ ↦ dist_nonneg) hcmp
    have had := Filter.Tendsto.dist (f := a) (g := fun _ : U ↦ a x)
      (ha.tendsto x) tendsto_const_nhds
    simpa only [dist_self, mul_zero] using had.const_mul (h * C ^ 2)
  let J : F → ℝ → (E →L[ℝ] E) := fun x t ↦
    if hx : x ∈ U then j ⟨x, hx⟩ (c t) else 0
  have hJ (x : U) (t : ℝ) : J x t = j x (c t) := by simp [J, x.property]
  have hJon (x : U) (t : I) : J x t = j x t := by rw [hJ, hc]
  have hJoint : Continuous (fun z : U × I ↦ J z.1 z.2) := by
    have hcont : Continuous (fun z : U × I ↦ j z.1 z.2) :=
      (hjcont.comp continuous_fst).eval continuous_snd
    simpa only [hJon] using hcont
  have hJcont : ContinuousOn (fun z : F × ℝ ↦ J z.1 z.2) (U ×ˢ I) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let r : ↥(U ×ˢ I) → U × I := fun z ↦
      (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
    have hr : Continuous r := by dsimp [r]; fun_prop
    exact hJoint.comp hr
  have hseg (t : I) : uIcc (0 : ℝ) t ⊆ I :=
    ordConnected_Icc.uIcc_subset h0 t.property
  have heq (x : U) (t : I) :
      J x t = ContinuousLinearMap.id ℝ E +
        ∫ u in (0 : ℝ)..(t : ℝ), (A x u).comp (J x u) := by
    rw [hJon, ← hj x]
    rw [hV]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    have hui := hseg t hu
    have hcu : c u = ⟨u, hui⟩ := projIcc_of_mem _ hui
    change (A x (c u)).comp (j x (c u)) = (A x u).comp (J x u)
    rw [hJ, hcu]
  have hnormsup (f : ℝ → (E →L[ℝ] E)) (b : H)
      (hb : ∀ t : I, b t = f t) : sSup ((fun t ↦ ‖f t‖) '' I) = ‖b‖ := by
    rw [b.norm_eq_iSup_norm]
    change sSup ((fun t ↦ ‖f t‖) '' I) = sSup (range (fun t : I ↦ ‖b t‖))
    congr 1
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, congrArg norm (hb ⟨t, ht⟩)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, (congrArg norm (hb t)).symm⟩
  refine ⟨J, hJcont, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hJon ⟨x, hx⟩ ⟨0, h0⟩, ← hj ⟨x, hx⟩]
    exact hVinit _ _
  · intro x hx t ht
    exact heq ⟨x, hx⟩ ⟨t, ht⟩
  · intro x hx t ht
    rw [hJon ⟨x, hx⟩ ⟨t, ht⟩]
    exact ((j ⟨x, hx⟩).norm_coe_le_norm ⟨t, ht⟩).trans (hjnorm ⟨x, hx⟩)
  · intro x hx
    rw [hnormsup (J x) (j ⟨x, hx⟩) (fun t ↦ (hJon ⟨x, hx⟩ t).symm)]
    exact hjnorm ⟨x, hx⟩
  · intro x hx t ht
    let x' : U := ⟨x, hx⟩
    let g : ℝ → (E →L[ℝ] E) := fun u ↦ (a x' (c u)).comp (j x' (c u))
    have hg : Continuous g :=
      ((a x').continuous.comp hccont).clm_comp ((j x').continuous.comp hccont)
    have hdg := (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add
        (ContinuousLinearMap.id ℝ E)
    have htg : g t = (A x t).comp (J x t) := by
      dsimp [g, a, x']
      rw [hJ ⟨x, hx⟩ t, hc ⟨t, ht.1.le, ht.2.le⟩]
      rfl
    rw [htg] at hdg
    apply hdg.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    let s' : I := ⟨s, hs.1.le, hs.2.le⟩
    rw [hJon x' s', ← hj x']
    exact hV (a x') (j x') s'
  · intro x hx w hw
    rw [hnormsup (fun t ↦ J x t - J w t) (j ⟨x, hx⟩ - j ⟨w, hw⟩)
      (fun t ↦ by rw [hJon ⟨x, hx⟩ t, hJon ⟨w, hw⟩ t]; rfl)]
    rw [hnormsup (fun t ↦ A x t - A w t) (a ⟨x, hx⟩ - a ⟨w, hw⟩) (fun _ ↦ rfl)]
    exact hjdiff ⟨x, hx⟩ ⟨w, hw⟩
  · intro x hx B hB hBeq
    let x' : U := ⟨x, hx⟩
    let b : H := ⟨fun t ↦ B t, continuousOn_iff_continuous_domRestrict.mp hB⟩
    have hb : V (a x') b = b := by
      apply ContinuousMap.ext
      intro t
      rw [hV]
      change ContinuousLinearMap.id ℝ E +
        (∫ u in (0 : ℝ)..(t : ℝ), (A x (c u)).comp (B (c u))) = B t
      rw [hBeq t t.property]
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp only
      rw [show c u = ⟨u, hseg t hu⟩ from projIcc_of_mem _ (hseg t hu)]
    have hb' : b = j x' := by
      have he := (hcontr x').dist_le_of_fixedPoint b (hj x')
      rw [hb, dist_self, zero_div] at he
      exact dist_le_zero.mp he
    intro t ht
    rw [hJon x' ⟨t, ht⟩, ← hb']
    rfl

end Hilbert16
