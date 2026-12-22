/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3Samples

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3Regime

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3EndpointAnalytic

/-! # Join the actual C.3 signals to the short verified analytic endgame -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.FastPairC6 C153.BoundedPhysical C153.ThreeStateC1 C153.FiniteSampleCH
open C153.RegularFastSlow C153.RegularTwoState

theorem positive_metric_pivot (x : ParityInput) (h : 0 ≤ parityEta x) :
    (1+(parityEta x : ℂ)) ≠ 0 := by
  intro hh
  have he := congrArg Complex.re hh
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at he
  linarith

private theorem quadratic_surjective (a b : ℂ) (hb : b ≠ 0) :
    Function.Surjective (fun y : ℂ => a*y+b*y^2) := by
  intro z
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (a^2+4*b*z) (by norm_num : (0:ℕ)<2)
  let y := (q-a)/(2*b)
  refine ⟨y,?_⟩
  have he : 2*b*y+a=q := by
    unfold y
    field_simp
    ring
  calc
    a*y+b*y^2 = ((2*b*y+a)^2-a^2)/(4*b) := by field_simp; ring
    _ = z := by rw [he,hq]; field_simp; ring

theorem drift_scaled_polynomial_surjective (x : ParityInput) (hη : 0 ≤ parityEta x)
    (ε : ℝ) (hε : ε ≠ 0) :
    Function.Surjective (fun y : ℂ => (ε:ℂ)*Complex.I*y/(1+(parityEta x : ℂ))) := by
  intro z
  have hp := positive_metric_pivot x hη
  let a : ℂ := (ε:ℂ)*Complex.I
  let q : ℂ := 1+(parityEta x : ℂ)
  have hc : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hε) Complex.I_ne_zero
  refine ⟨z*q/a,?_⟩
  change a*(z*q/a)/q = z
  rw [div_eq_iff hp, mul_comm a, div_mul_cancel₀ _ hc]

theorem diffusion_scaled_polynomial_surjective (x : ParityInput) (hη : 0 ≤ parityEta x) (b : ℝ) :
    Function.Surjective (fun y : ℂ => (2*Complex.I*(b:ℂ)*y-2*y^2)/(1+(parityEta x : ℂ))) := by
  let p : ℂ := 1+(parityEta x : ℂ)
  have hp : p ≠ 0 := positive_metric_pivot x hη
  have hQ : (-(2:ℂ))/p ≠ 0 := div_ne_zero (by norm_num) hp
  have h := quadratic_surjective (2*Complex.I*(b:ℂ)/p) (-(2:ℂ)/p) hQ
  have he : (fun y : ℂ => (2*Complex.I*(b:ℂ)*y-2*y^2)/(1+(parityEta x : ℂ))) =
      (fun y => (2*Complex.I*(b:ℂ)/p)*y+(-(2:ℂ)/p)*y^2) := by
    funext y
    unfold p
    ring
  rwa [he]

/-- Read off the exact real parity seed from the negative and
near-multiplicative actual samples. -/
theorem actual_moving_parity_seed (m : ℕ → PhysicalThree) (s : ℕ → ℝ) (x : ParityInput)
    (F : ℂ → ℂ) (hσ : paritySigma x = 1 ∨ paritySigma x = -1) (hη : 0 ≤ parityEta x)
    (hF₀ : F 0 = 0) (hl : actualMovingSamples m s x F)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (r : ℝ) (hr : 0 < r)
    (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k) :
    movingObservation x ⬝ᵥ movingEntrance x = 1 ∧
      movingGenerator x 0 0 1 ≠ 0 ∧
      (zeroSampleVariance (movingObservation x) (movingEntrance x)
        (movingGenerator x 0)).re < 0 := by
  have hneg := moving_zero_parity_negative m s x F hF₀ hl r hr hpar
  have hp2 := moving_exact_samples_of_defect m s x F hl δ hδ hdef 0 2 (Or.inl rfl)
  have hp3 := moving_exact_samples_of_defect m s x F hl δ hδ hdef 0 3 (Or.inr rfl)
  simp only [Complex.ofReal_zero,hF₀] at hp2 hp3
  exact parity_from_samples (movingObservation x) (movingEntrance x) (movingGenerator x 0)
    (moving_observation_real x) (moving_entrance_real x hσ hη) (moving_G0_real x hσ hη)
    hp2 hp3 hneg

/-- Feed the actual physical moving samples, not arbitrary endpoint
assertions, into the verified analytic rank-one contradiction. -/
theorem contradiction_of_actual_moving_samples (m : ℕ → PhysicalThree) (s : ℕ → ℝ)
    (x : ParityInput) (F : ℂ → ℂ) (hσ : paritySigma x = 1 ∨ paritySigma x = -1)
      (hη : 0 ≤ parityEta x)
    (hF : ∀ y, AnalyticAt ℂ F y) (hF₀ : F 0 = 0)
    (hsurj : Function.Surjective (fun y : ℂ => F y / (1 + (parityEta x : ℂ))))
    (hl : actualMovingSamples m s x F) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k) : False := by
  let G₀ := movingGenerator x 0
  let c := movingObservation x
  let w := movingEntrance x
  let P := fun z => F z/(1+(parityEta x : ℂ))
  have hP (y : ℂ) : AnalyticAt ℂ P y := by
    simpa only [P,div_eq_mul_inv] using (hF y).fun_mul
      (analyticAt_const (v := (1+(parityEta x : ℂ))⁻¹))
  have hP0 : P 0 = 0 := by simp only [P,hF₀,zero_div]
  have hSeed := actual_moving_parity_seed m s x F hσ hη hF₀ hl δ hδ r hr hpar hdef
  have hVarNZ : zeroSampleVariance c w G₀ ≠ 0 :=
    fun hh => (ne_of_lt hSeed.2.2) (congrArg Complex.re hh)
  apply entire_rankOne_samples_impossible G₀ c w P hP hsurj hP0 hSeed.1 hSeed.2.1 hVarNZ
  intro y
  have hp := moving_exact_samples_of_defect m s x F hl δ hδ hdef y 2 (Or.inl rfl)
  rw [moving_G_rank_one x hσ hη (F y)] at hp
  exact hp

/-- The actual diverging-h Section C.3 alternative is impossible under
the checked C.1 pair-rate hypotheses, positive parity gap and vanishing
physical three-sample defect. The drift/diffusion split and parity
compactification are conclusions, not externally assumed limits. -/
theorem diverging_h_moving_impossible (m : ℕ → PhysicalThree) (K : ℝ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k) : False := by
  rcases moving_regime_reindex m with ⟨f,ε,hf,hε,hdr,hsgn⟩ | ⟨f,b,hf,hb⟩
  · obtain ⟨g,hg,x,he⟩ := parity_subsequence (m ∘ f) K (hf.eventually h) (hd₂.comp hf)
    let n := (m ∘ f) ∘ g
    have hfg := hf.comp hg.tendsto_atTop
    have hn : ∀ᶠ k in atTop, PairHypotheses (n k) K := hfg.eventually h
    have h₂ : Tendsto (fun k => d₂ (n k)) atTop atTop := hd₂.comp hfg
    have h₃ : Tendsto (fun k => harmonicMass (n k)) atTop atTop := hh.comp hfg
    have hσ := sigma_values n K x he hn h₂
    have hη := (parityEta_in_unit n K x he hn).1
    have hε₀ : ε ≠ 0 := by rcases hε with rfl|rfl <;> norm_num
    have hS := actual_drift_samples n K ε x he hn h₂ h₃ (hdr.comp hg.tendsto_atTop)
      (hg.tendsto_atTop.eventually hsgn)
    let F : ℂ → ℂ := fun y => (ε:ℂ)*Complex.I*y
    have hF (y : ℂ) : AnalyticAt ℂ F y := analyticAt_const.fun_mul analyticAt_id
    exact contradiction_of_actual_moving_samples n (fun k => driftScale (n k)) x F hσ hη hF
      (by simp [F]) (drift_scaled_polynomial_surjective x hη ε hε₀) hS
      (δ ∘ f ∘ g) (hδ.comp hfg) r hr (fun k => hpar (f (g k))) (fun k z hz => hdef (f (g k)) z hz)
  · obtain ⟨g,hg,x,he⟩ := parity_subsequence (m ∘ f) K (hf.eventually h) (hd₂.comp hf)
    let n := (m ∘ f) ∘ g
    have hfg := hf.comp hg.tendsto_atTop
    have hn : ∀ᶠ k in atTop, PairHypotheses (n k) K := hfg.eventually h
    have h₂ : Tendsto (fun k => d₂ (n k)) atTop atTop := hd₂.comp hfg
    have h₃ : Tendsto (fun k => harmonicMass (n k)) atTop atTop := hh.comp hfg
    have hσ := sigma_values n K x he hn h₂
    have hη := (parityEta_in_unit n K x he hn).1
    have hS := actual_diffusion_samples n K b x he hn h₂ h₃ (hb.comp hg.tendsto_atTop)
    let F : ℂ → ℂ := fun y => 2*Complex.I*(b:ℂ)*y-2*y^2
    have hF (y : ℂ) : AnalyticAt ℂ F y :=
      (analyticAt_const.fun_mul analyticAt_id).fun_sub
        (analyticAt_const.fun_mul (analyticAt_id.pow 2))
    exact contradiction_of_actual_moving_samples n (fun k => diffusionScale (n k)) x F hσ hη hF
      (by simp [F]) (diffusion_scaled_polynomial_surjective x hη b) hS
      (δ ∘ f ∘ g) (hδ.comp hfg) r hr (fun k => hpar (f (g k))) (fun k z hz => hdef (f (g k)) z hz)

end C153.MovingC3
