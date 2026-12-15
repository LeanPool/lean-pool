/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43RateGeometry

/-!
# Repeated-spectrum threshold rate support

The threshold-support bound joins the physical spectral integral to the
completion objective for arbitrary compatible rates and cut frames.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE43ThresholdSupport
open C003B.BlockGap C149.DRE43Completion C149.TwoEigenvalueGeometricWrapper

/-- The source's literal Y: integral of the physical inverse-dual projection
mass of the actual threshold eigenspaces. -/
def physicalRateOutput {k : Type*} [Fintype k] [DecidableEq k]
    (C₀ C₁ : Matrix k k ℂ) (c beta : ℝ)
    (E₀ E₁ : Matrix.unitaryGroup k ℂ) (gamma₀ gamma₁ : k → ℝ) : ℝ :=
  ∫ t in 0..beta,
    rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
      (C149.PhysicalHS.cqVectors c)ᴴ)*
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c)
          (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))))

/-- Delta is nonnegative on the actual repeated-spectrum physical domain,
so its closed completion margin implies A>=0. -/
lemma repeated_delta_nonneg (p q c : ℝ) (hq : 0 < q) (hqp : q < p)
    (hc : 0 ≤ c) (hc1 : c < 1) :
    0 ≤ C149.DRE43TraceScalar.chi (p/q)*
      ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2)) := by
  have hp : 0<p := hq.trans hqp
  have hs : 0<p+q := add_pos hp hq
  have hr0 : 0≤(p-q)/(p+q) := div_nonneg (sub_nonneg.mpr hqp.le) hs.le
  have hr1 : (p-q)/(p+q)<1 := (div_lt_one hs).mpr (by linarith)
  have hr2 : ((p-q)/(p+q))^2≤1 := by nlinarith
  have hc2 : c^2<1 := by nlinarith
  have ha : 0≤1-c^2 := by linarith
  have hd : 0<1-c^2*((p-q)/(p+q))^2 := by nlinarith [sq_nonneg c]
  have hh : 1-c^2 ≤ (1-c^2)/(1-c^2*((p-q)/(p+q))^2) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg ha (mul_nonneg (sq_nonneg c) (sq_nonneg ((p-q)/(p+q))))]
  exact mul_nonneg (C149.DRE43TraceScalar.chi_nonneg
    ((one_le_div hq).mpr hqp.le)) (sub_nonneg.mpr hh)

/-- Native Proposition43.4's threshold-support join before the independent
plane/rank envelope. Exponents have arbitrary intermediate rates, arbitrary
complex eigenbases, exact compatibility, and the crossed physical caps. The
whole W is the actual positive eigenspace of G1, and F is its actual weighted
orthogonal complement. Comparisons are arbitrary PSD matrices summing to tau.
The conclusion is the literal physical spectral integral Y-lambda X<=K(F,W),
including lambda=a,delta=0. There is no minimax exchange. -/
theorem repeated_rate_support
    {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (hN : 0 < N) (p q c alpha beta lambda : ℝ)
    (hq : 0 < q) (hqp : q < p) (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 < alpha) (hbeta : alpha < beta) (hlambda : 0 ≤ lambda)
    (hmargin : lambda ≤ 1 - c ^ 2 - C149.DRE43TraceScalar.chi (p / q) *
      ((1 - c ^ 2) / (1 - c ^ 2 * ((p - q) / (p + q)) ^ 2) - (1 - c ^ 2)))
    (E₀ E₁ : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ)
    (gamma₀ gamma₁ : (Fin N ⊕ Fin N) → ℝ)
    (hgamma₀ : ∀ i, 0 ≤ gamma₀ i) (hgamma₁ : ∀ i, 0 ≤ gamma₁ i)
    (hcap₀ : ∀ i, gamma₀ i ≤ beta) (hcap₁ : ∀ i, gamma₁ i ≤ alpha)
    (hcompat : rateMatrix E₀ gamma₀ * repeatedHelper N p q * rateMatrix E₁ gamma₁ = 0)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hCsum : C₀ + C₁ = repeatedHelper N p q)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (hF : Fᴴ * F = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F
      (cutFrame E₁ (rateCut gamma₁ 0))) :
    physicalRateOutput C₀ C₁ c beta E₀ E₁ gamma₀ gamma₁ -
      lambda*rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) ≤
      objective (repeatedHelper N p q) c alpha beta lambda F
        (cutFrame E₁ (rateCut gamma₁ 0)) := by
  let tau := repeatedHelper N p q
  let W := cutFrame E₁ (rateCut gamma₁ 0)
  let g : ℝ → ℝ := fun t => comparisonMass C₀ C₁ c
    (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
  let k : ℝ → ℝ := fun t => mass C₀ (cutFrame E₀ (rateCut gamma₀ t))
  let l : ℝ → ℝ := fun t => mass C₁ (cutFrame E₁ (rateCut gamma₁ t))
  have hg : ∀ u v, IntervalIntegrable g volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁
      (fun S => comparisonMass C₀ C₁ c (cutFrame E₀ S.1) (cutFrame E₁ S.2)) u v
  have hk : ∀ u v, IntervalIntegrable k volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁ (fun S => mass C₀ (cutFrame E₀ S.1)) u v
  have hl : ∀ u v, IntervalIntegrable l volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁ (fun S => mass C₁ (cutFrame E₁ S.2)) u v
  have hlambdaRange : lambda ∈ Icc 0 (1 - c ^ 2) := by
    refine ⟨hlambda, ?_⟩
    have hdelta := repeated_delta_nonneg p q c hq hqp hc hc1
    linarith only [hmargin, hdelta]
  have hA : 0 ≤ 1 - c ^ 2 - lambda := sub_nonneg.mpr hlambdaRange.2
  have hpoint (s : ℝ) (hs : s∈Ioo 0 alpha) :
      alpha*(g s-lambda*(k s+l s))+(beta-alpha)*(1-c^2-lambda)*k s ≤
        objective tau c alpha beta lambda F W := by
    let U := cutFrame E₀ (rateCut gamma₀ s)
    let Z := cutFrame E₁ (rateCut gamma₁ s)
    have hU := cutFrame_isometry E₀ (rateCut gamma₀ s)
    have hZ := cutFrame_isometry E₁ (rateCut gamma₁ s)
    have hW := cutFrame_isometry E₁ (rateCut gamma₁ 0)
    have hUF : F*Fᴴ*U=U := projection_eq_of_complement tau F W U hF hComp
      (rate_cross_zero E₀ E₁ gamma₀ gamma₁ tau hcompat s 0 hs.1.le le_rfl)
    have hZW : W*Wᴴ*Z=Z := by
      apply cutFrame_projector_contains
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      simp only [rateCut,Finset.mem_filter,Finset.mem_univ,true_and]
      exact lt_trans hs.1 hi'
    exact (pointwise_cap tau C₀ C₁ c alpha beta lambda hc hc1 halpha.le
      (halpha.trans hbeta).le hA hC₀ hC₁ hCsum U Z hU hZ).trans
      (repeatedHelper_completion_closed N hN p q c alpha beta lambda hq hqp hc hc1
        halpha.le hbeta.le hA F W U Z hF hW hU hZ hUF hZW hComp hmargin)
  have hlate (t : ℝ) (ht : t∈Ioo alpha beta) : l t=0 ∧ g t=(1-c^2)*k t := by
    have hempty := rateCut_eq_empty gamma₁ alpha t hcap₁ ht.1.le
    let _ : IsEmpty ↥(rateCut gamma₁ t) := by
      rw [hempty]
      infer_instance
    constructor
    · dsimp only [l]
      rw [cutFrame_mass,hempty]
      simp
    · exact comparisonMass_empty_right C₀ C₁ c hc hc1 _ _
  have hnest : ∀ s∈Ioo 0 alpha, ∀ t∈Ioo alpha beta, k t≤k s := by
    intro s hs t ht
    exact rate_mass_antitone gamma₀ E₀ C₀ hC₀ (le_of_lt (hs.2.trans ht.1))
  have hsupport := nested_threshold_integral alpha beta (1-c^2) lambda
    (objective tau c alpha beta lambda F W) halpha hbeta hA g k l hg hk hl
    hpoint hlate hnest
  have hY : physicalRateOutput C₀ C₁ c beta E₀ E₁ gamma₀ gamma₁ =
      ∫ t in 0..beta,g t := by
    unfold physicalRateOutput
    apply intervalIntegral.integral_congr
    intro t _
    exact physical_mass_eq C₀ C₁ c hc hc1 _ _
      (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _)
  have hX : (∫ t in 0..beta,k t+l t) =
      rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) := by
    rw [intervalIntegral.integral_add (hk 0 beta) (hl 0 beta),rTr_add]
    rw [show (∫ t in 0..beta,k t)=rTr (C₀*rateMatrix E₀ gamma₀) from
      rate_input_integral gamma₀ E₀ C₀ beta hgamma₀ hcap₀]
    rw [show (∫ t in 0..beta,l t)=rTr (C₁*rateMatrix E₁ gamma₁) from
      rate_input_integral gamma₁ E₁ C₁ beta hgamma₁ (fun i => (hcap₁ i).trans hbeta.le)]
  rw [hY,←hX]
  exact hsupport

end C149.DRE43ThresholdSupport
