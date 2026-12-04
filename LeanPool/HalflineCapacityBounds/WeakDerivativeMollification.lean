/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.DirichletGraphZeroExtension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! Weak Derivative Mollification for the accepted finite-energy statements. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff
namespace CXS6105f.DirichletCore

/-- Genuine full-line weak derivative, with compact C1 tests allowed across zero.
This definition does not contain Dirichlet graph membership or approximation. -/
def FullLineWeakDerivative (U V : ℝ → ℂ) : Prop :=
  ∀ (φ : ℝ → ℝ), Differentiable ℝ φ → Continuous (deriv φ) →
    HasCompactSupport φ →
    Integrable (fun x => φ x • V x) volume ∧
    Integrable (fun x => deriv φ x • U x) volume ∧
    (∫ x, φ x • V x) = -(∫ x, deriv φ x • U x)

lemma translated_reflected_compact {ρ : ℝ → ℝ} (hcρ : HasCompactSupport ρ) (x : ℝ) :
    HasCompactSupport (fun y => ρ (x-y)) := by
  have hc : Continuous (fun y : ℝ => x - y) := continuous_const.sub continuous_id
  apply HasCompactSupport.of_support_subset_isCompact (hcρ.isCompact.image hc)
  intro y hy
  refine ⟨x-y, subset_tsupport ρ hy, ?_⟩
  dsimp
  ring

/-- The derivative of an actual smooth convolution is convolution with the
actual weak derivative. No classical differentiability of U is assumed. -/
theorem weak_derivative_hasDerivAt_convolution
    {U V : ℝ → ℂ} (hU : LocallyIntegrable U volume)
    (hweak : FullLineWeakDerivative U V)
    (ρ : ℝ → ℝ) (hcρ : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ) (x : ℝ) :
    HasDerivAt (ρ ⋆[lsmul ℝ ℝ, volume] U)
      ((ρ ⋆[lsmul ℝ ℝ, volume] V) x) x := by
  let ψ : ℝ → ℝ := fun y => ρ (x-y)
  have hψ : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hdψ : deriv ψ = fun y => -(deriv ρ (x-y)) := by
    funext y
    have h := (hρ.differentiable (by simp) (x-y)).hasDerivAt.comp y
      ((hasDerivAt_const y x).sub (hasDerivAt_id y))
    have hd := h.deriv
    change deriv (fun y => ρ (x-y)) y = deriv ρ (x-y) * (0-1) at hd
    simpa only [zero_sub, mul_neg_one] using hd
  have hw := hweak ψ (hψ.differentiable (by simp))
    (hψ.continuous_deriv (by simp)) (translated_reflected_compact hcρ x) |>.2.2
  have he : ((deriv ρ ⋆[lsmul ℝ ℝ, volume] U) x) =
      ((ρ ⋆[lsmul ℝ ℝ, volume] V) x) := by
    rw [convolution_eq_swap, convolution_eq_swap]
    change (∫ y, deriv ρ (x-y) • U y) = ∫ y, ρ (x-y) • V y
    rw [hdψ] at hw
    simp only [neg_smul, integral_neg, neg_neg] at hw
    exact hw.symm
  exact he ▸ hcρ.hasDerivAt_convolution_left (lsmul ℝ ℝ)
    (hρ.of_le (by simp)) hU x

/-- The same convolution is genuinely smooth under the local-L1 hypothesis. -/
theorem weak_derivative_convolution_smooth
    {U : ℝ → ℂ} (hU : LocallyIntegrable U volume)
    (ρ : ℝ → ℝ) (hcρ : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (ρ ⋆[lsmul ℝ ℝ, volume] U) :=
  hcρ.contDiff_convolution_left (lsmul ℝ ℝ) hρ hU

/-- Compact positive support survives convolution with a sufficiently small
compact kernel, before taking any L2 limit. -/
theorem convolution_zero_outside_interval
    (U : ℝ → ℂ) (ρ : ℝ → ℝ) (a b ε : ℝ)
    (hρz : ∀ y, y ∉ Icc (-ε) ε → ρ y = 0)
    (hUz : ∀ y, y ∉ Ioo a b → U y = 0) :
    ∀ x, x ∉ Ioo (a-ε) (b+ε) →
      (ρ ⋆[lsmul ℝ ℝ, volume] U) x = 0 := by
  intro x hx
  rw [convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  change ρ y • U (x-y) = 0
  by_cases hy : ρ y = 0
  · rw [hy, zero_smul]
  have hymem : y ∈ Icc (-ε) ε := by
    by_contra hyn
    exact hy (hρz y hyn)
  have hxymem : x-y ∉ Ioo a b := by
    intro hxy
    apply hx
    simp only [mem_Icc] at hymem
    simp only [mem_Ioo] at hxy ⊢
    constructor <;> linarith
  rw [hUz (x-y) hxymem, smul_zero]

/-- After a compact interior weak-state cutoff, mollification produces an
actual member of the unchanged compact-C1 core. The derivative component is
convolution with the genuine weak derivative, not an independent approximant.
This theorem supplies no approximation/limit hypothesis. -/
theorem weak_derivative_mollified_has_core_graph
    {U V : ℝ → ℂ} (hU : LocallyIntegrable U volume)
    (hweak : FullLineWeakDerivative U V)
    (ρ : ℝ → ℝ) (hcρ : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    (a b ε : ℝ) (ha : 0 < a - ε) (hab : a - ε ≤ b + ε)
    (hρz : ∀ y, y ∉ Icc (-ε) ε → ρ y = 0)
    (hUz : ∀ y, y ∉ Ioo a b → U y = 0) :
    ∃ g ∈ smoothCoreGraph,
      (∀ᵐ x ∂HalflineGround.halfline,
        g.1 x = (ρ ⋆[lsmul ℝ ℝ, volume] U) x) ∧
      (∀ᵐ x ∂HalflineGround.halfline,
        g.2.1 x = x • (ρ ⋆[lsmul ℝ ℝ, volume] U) x) ∧
      (∀ᵐ x ∂HalflineGround.halfline,
        g.2.2 x = (ρ ⋆[lsmul ℝ ℝ, volume] V) x) := by
  let f : ℝ → ℂ := ρ ⋆[lsmul ℝ ℝ, volume] U
  have hf : ContDiff ℝ ∞ f := weak_derivative_convolution_smooth hU ρ hcρ hρ
  have hz : ∀ x, x ∉ Ioo (a-ε) (b+ε) → f x = 0 :=
    convolution_zero_outside_interval U ρ a b ε hρz hUz
  obtain ⟨g, hg, -, h0, h1, h2⟩ := smooth_core_has_graph_point
    (a-ε) (b+ε) ha hab f (hf.differentiable (by simp))
    (hf.continuous_deriv (by simp)) hz
  refine ⟨g, hg, h0, h1, ?_⟩
  filter_upwards [h2] with x hx
  exact hx.trans (weak_derivative_hasDerivAt_convolution hU hweak ρ hcρ hρ x).deriv

/-- A genuine full-line L2 weak derivative of the literal zero extension
vanishes on the negative open half-line. An arbitrary full-line L2 derivative
is thus not silently required to be a zero extension in the hypothesis. -/
theorem zeroExtend_weak_derivative_zero_on_negative
    (F : HL2) (V : Lp ℂ 2 (volume : Measure ℝ))
    (hweak : FullLineWeakDerivative (zeroExtend F) (fun x => V x)) :
    ∀ᵐ x ∂volume, x < 0 → V x = 0 := by
  apply isOpen_Iio.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp V).locallyIntegrable (by norm_num)).locallyIntegrableOn (Iio 0))
  intro φ hφ hcφ hsup
  have hw := hweak φ (hφ.differentiable (by simp))
    (hφ.continuous_deriv (by simp)) hcφ |>.2.2
  rw [hw]
  suffices hzero : (∫ x, deriv φ x • zeroExtend F x) = 0 by rw [hzero, neg_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  by_cases hx : 0 < x
  · have hdφ : deriv φ x = 0 := by
      apply deriv_of_notMem_tsupport
      intro hs
      have hxneg : x < 0 := hsup hs
      linarith
    simp only [hdφ, zero_smul, Pi.zero_apply]
  · simp [zeroExtend, hx]

end CXS6105f.DirichletCore
