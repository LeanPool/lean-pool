/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3ParityData

/-! # The actual signed fast link and physical entrance/observation at parity -/

@[expose] public section

noncomputable section
open Matrix Filter Finset Set
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.FastPairC6 C153.BoundedLostMass C153.ThreeStateC1 C153.FiniteSampleCH
open C153.RegularFastSlow C153.RegularTwoState

/-- The signed limiting fast-to-slow link at parity. -/
def paritySigma (x : ParityInput) : ℝ := (parityNormalized x 1 0).re

/-- The signed fast-to-slow column with zero third-phase entry. -/
def signedU (x : ParityInput) : Vec := ![(paritySigma x : ℂ),0]

/-- The signed slow-to-fast row with zero third-phase entry. -/
def signedV (x : ParityInput) : Vec := ![((parityEta x * paritySigma x : ℝ) : ℂ),0]

/-- The corrected slow metric for the actual moving limit. -/
def movingMetric (x : ParityInput) : Mat := metric (signedU x) (signedV x)

/-- The physical readout row in the signed moving coordinates. -/
def movingObservation (x : ParityInput) : Vec := observation (signedV x)

/-- Transform the limiting actual preparation into the signed slow coordinates. -/
def movingEntrance (x : ParityInput) : Vec :=
  (movingMetric x)⁻¹ *ᵥ
    ((fun i : Fin 2 => (parityPrep x i.succ : ℂ)) + (parityPrep x 0 : ℂ) • signedU x)

theorem parity_signed_fast_lower (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K) :
    d₁ m*(d₂ m-K) ≤ signedRate m 1 0*signedRate m 0 1 := by
  have ht := h.minor12
  unfold principalMinor at ht
  rw [mul_comm (signedRate m 1 0)]
  nlinarith

theorem abs_fast_link_ratio_gap (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K) :
    0 ≤ 1-|signedRate m 1 0|/d₁ m ∧ 1-|signedRate m 1 0|/d₁ m ≤ K/d₂ m := by
  have hD : 0 < d₁ m := h.positive₂.trans_le h.order12
  have hU := (signedRate_abs_le_unsigned m 1 0).trans
    (unsignedRate_le_diagonal m (by decide : (1 : Fin 3) ≠ 0))
  have hV := (signedRate_abs_le_unsigned m 0 1).trans
    (unsignedRate_le_diagonal m (by decide : (0 : Fin 3) ≠ 1))
  have hP : signedRate m 1 0*signedRate m 0 1 ≤ |signedRate m 1 0| * d₂ m := by
    calc
      _ ≤ |signedRate m 1 0*signedRate m 0 1| := le_abs_self _
      _ = |signedRate m 1 0| * |signedRate m 0 1| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have hgap : d₁ m-|signedRate m 1 0| ≤ K*d₁ m/d₂ m := by
    apply (le_div_iff₀ h.positive₂).2
    nlinarith [parity_signed_fast_lower m K h]
  have he : 1-|signedRate m 1 0|/d₁ m = (d₁ m-|signedRate m 1 0|)/d₁ m := by
    rw [sub_div, div_self hD.ne']
  rw [he]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hU) hD.le
  · apply (div_le_iff₀ hD).2
    exact hgap.trans_eq (by ring)

theorem signed_product_ratio_gap (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K) :
    0 ≤ unsignedRate m 0 1/d₁ m - (signedRate m 1 0/d₁ m)*(signedRate m 0 1/d₁ m) ∧
    unsignedRate m 0 1/d₁ m - (signedRate m 1 0/d₁ m)*(signedRate m 0 1/d₁ m) ≤ K/d₁ m := by
  have hD : 0 < d₁ m := h.positive₂.trans_le h.order12
  have hq := unsignedRate_le_diagonal m (by decide : (1 : Fin 3) ≠ 0)
  have hp := unsignedRate_le_diagonal m (by decide : (0 : Fin 3) ≠ 1)
  have hSigned : signedRate m 1 0*signedRate m 0 1 ≤ unsignedRate m 1 0*unsignedRate m 0 1 := by
    calc
      _ ≤ |signedRate m 1 0*signedRate m 0 1| := le_abs_self _
      _ = |signedRate m 1 0| * |signedRate m 0 1| := abs_mul _ _
      _ ≤ _ := mul_le_mul (signedRate_abs_le_unsigned m 1 0) (signedRate_abs_le_unsigned m 0 1)
        (abs_nonneg _) (unsignedRate_nonneg _ _ _)
  have hUpper := hSigned.trans
    (mul_le_mul_of_nonneg_right hq (unsignedRate_nonneg m 0 1))
  have hLower := parity_signed_fast_lower m K h
  have he :
      unsignedRate m 0 1/d₁ m - (signedRate m 1 0/d₁ m)*(signedRate m 0 1/d₁ m) =
        (unsignedRate m 0 1*d₁ m-signedRate m 1 0*signedRate m 0 1)/(d₁ m)^2 := by
    field_simp
  rw [he]
  refine ⟨div_nonneg (by linarith) (sq_nonneg _), ?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hD)).2
  have hU := mul_le_mul_of_nonneg_right hp hD.le
  have hEq : K/d₁ m*(d₁ m)^2 = K*d₁ m := by field_simp
  rw [hEq]
  nlinarith

theorem normalized_parity_offdiag (m : PhysicalThree) (i j : Fin 3) (hij : i ≠ j) :
    (normalizedTilt m (-1) i j).re = signedRate m i j/d₁ m := by
  change ((parityGenerator m i j) / (d₁ m : ℂ)).re = _
  rw [parityGenerator_offdiag_rates m hij, Complex.div_ofReal_re, Complex.ofReal_re]

theorem signed_ratio_limit (m : ℕ → PhysicalThree) (x : ParityInput) (he : ParityLimits m x)
    (i j : Fin 3) (hij : i ≠ j) :
    Tendsto (fun k => signedRate (m k) i j/d₁ (m k)) atTop (𝓝 ((parityNormalized x i j).re)) := by
  simpa only [Function.comp_def, normalized_parity_offdiag _ _ _ hij] using
    (Complex.continuous_re.tendsto _).comp (he.matrix i j)

theorem sigma_abs_one (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput) (he : ParityLimits m x)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) : |paritySigma x| = 1 := by
  have ht : Tendsto (fun k => K/d₂ (m k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp hd₂)
  have hb := h.mono fun k hk => abs_fast_link_ratio_gap (m k) K hk
  have hzero := squeeze_zero' (hb.mono fun _ hk => hk.1) (hb.mono fun _ hk => hk.2) ht
  have h1 : Tendsto (fun k => |signedRate (m k) 1 0|/d₁ (m k)) atTop (𝓝 1) := by
    simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hzero
  have hσ := (signed_ratio_limit m x he 1 0 (by decide)).abs
  have h' : Tendsto (fun k => |signedRate (m k) 1 0|/d₁ (m k)) atTop (𝓝 (|paritySigma x|)) := by
    apply hσ.congr'
    filter_upwards [h] with k hk
    rw [abs_div, abs_of_nonneg (hk.positive₂.le.trans hk.order12)]
  exact tendsto_nhds_unique h' h1

theorem sigma_values (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput) (he : ParityLimits m x)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) :
    paritySigma x = 1 ∨ paritySigma x = -1 := by
  have hσ := sigma_abs_one m K x he h hd₂
  by_cases hp : 0 ≤ paritySigma x
  · left; rwa [abs_of_nonneg hp] at hσ
  · right
    rw [abs_of_neg (lt_of_not_ge hp)] at hσ
    linarith

theorem parityEta_in_unit (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput) (he : ParityLimits m x)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) : 0 ≤ parityEta x ∧ parityEta x ≤ 1 := by
  have hb := h.mono fun k hk => normalized_escape12_nonneg_le (m k) K hk
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds he.η (hb.mono fun _ hk => hk.1),
    le_of_tendsto he.η (hb.mono fun _ hk => hk.2)⟩

theorem signed_slow_to_fast (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput)
  (he : ParityLimits m x)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) :
    (parityNormalized x 0 1).re = parityEta x*paritySigma x := by
  have hd₁ := d₁_tendsto_atTop m K h hd₂
  have hKd : Tendsto (fun k => K/d₁ (m k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hd₁)
  have hg := h.mono fun k hk => signed_product_ratio_gap (m k) K hk
  have hz := squeeze_zero' (hg.mono fun _ hk => hk.1) (hg.mono fun _ hk => hk.2) hKd
  have hU := signed_ratio_limit m x he 1 0 (by decide)
  have hV := signed_ratio_limit m x he 0 1 (by decide)
  have hq : parityEta x - paritySigma x*(parityNormalized x 0 1).re = 0 :=
    tendsto_nhds_unique (he.η.sub (hU.mul hV)) hz
  rcases sigma_values m K x he h hd₂ with hs|hs
  · rw [hs] at hq ⊢
    linarith
  · rw [hs] at hq ⊢
    linarith

theorem parity_spectator_UV_zero (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) :
    parityNormalized x 2 0 = 0 ∧ parityNormalized x 0 2 = 0 := by
  have hband : (-1:ℂ) ∈ band 2 := by norm_num [band,Set.mem_ofPred_eq]
  have hU₂ : Tendsto (fun k => normalizedTilt (m k) (-1) 2 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz : Tendsto (fun k => 2*K/d₂ (m k)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hd₂)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
    filter_upwards [h] with k hk
    have hp : 0 < d₁ (m k) := hk.positive₂.trans_le hk.order12
    change ‖actualU (m k) (-1) 1/(d₁ (m k) : ℂ)‖ ≤ _
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    calc
      _ ≤ 2*(K*d₁ (m k)/d₂ (m k)) := U_third_bound (m k) K 2 hk (by norm_num) (-1) hband
      _ = _ := by ring
  have hV₂ : Tendsto (fun k => normalizedTilt (m k) (-1) 0 2) atTop (𝓝 0) := by
    have hv : ∀ᶠ k in atTop, ‖actualV (m k) (-1) 1‖ ≤ 2*(2*K) :=
      h.mono fun k hk => V_third_bound (m k) K 2 hk (by norm_num) (-1) hband
    exact bounded_over_divergent (fun k => actualV (m k) (-1) 1) (fun k => d₁ (m k)) _
      hv (d₁_tendsto_atTop m K h hd₂)
  exact ⟨tendsto_nhds_unique (he.matrix 2 0) hU₂,tendsto_nhds_unique (he.matrix 0 2) hV₂⟩

theorem signed_readback_shapes (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) :
    (∀ i, parityNormalized x i.succ 0 = signedU x i) ∧
      (∀ j, parityNormalized x 0 j.succ = signedV x j) := by
  obtain ⟨hu,hv⟩ := parity_spectator_UV_zero m K x he h hd₂
  constructor
  · intro i
    fin_cases i
    · simp [signedU,paritySigma,parityNormalized]
    · exact hu
  · intro j
    fin_cases j
    · change parityNormalized x 0 1 = ((parityEta x*paritySigma x : ℝ) : ℂ)
      exact Complex.ext (signed_slow_to_fast m K x he h hd₂) (by simp [parityNormalized])
    · exact hv

theorem movingMetric_det (x : ParityInput) (hσ : paritySigma x = 1 ∨ paritySigma x = -1) :
    (movingMetric x).det = 1+(parityEta x : ℂ) := by
  have hM (i j : Fin 2) : movingMetric x i j = (1:Mat) i j+signedU x i*signedV x j := rfl
  rcases hσ with hs|hs <;>
    norm_num [Matrix.det_fin_two,hM,Matrix.one_apply,signedU,signedV,hs]

theorem moving_signed_observation (x : ParityInput) :
    movingObservation x = ![1+((parityEta x*paritySigma x : ℝ):ℂ),1] := by
  funext i
  fin_cases i <;> simp [movingObservation,observation,signedV]

theorem moving_signed_entrance (x : ParityInput) :
    movingEntrance x =
      (movingMetric x)⁻¹ *ᵥ
        ![((parityPrep x 1+paritySigma x*parityPrep x 0 : ℝ):ℂ),(parityPrep x 2 : ℂ)] := by
  unfold movingEntrance
  congr 1
  funext i
  fin_cases i <;>
    simp [signedU,Pi.add_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,mul_comm]

end C153.MovingC3
