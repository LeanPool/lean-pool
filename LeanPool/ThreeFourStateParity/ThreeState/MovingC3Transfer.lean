/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3Harmonics

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3Signed

/-! # Physical fixed-y C.5 transfer for both moving C.3 scales -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.FastPairC6 C153.BoundedLostMass C153.ThreeStateC1 C153.FiniteSampleCH
open C153.RegularFastSlow C153.RegularTwoState

/-- The limiting parity center with a harmonic correction on its first diagonal. -/
def movingCenter (x : ParityInput) (b : ℂ) : Mat :=
  fun i j => parityCenter x i j + if i = 0 ∧ j = 0 then b else 0

/-- The reduced moving generator obtained from the center and corrected metric. -/
def movingGenerator (x : ParityInput) (b : ℂ) : Mat :=
  reduced (movingCenter x b) (signedU x) (signedV x)

theorem ratio_limits_at_moving_points (m : ℕ → PhysicalThree) (K : ℝ) (z : ℕ → ℂ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop)
    (hz : Tendsto z atTop (𝓝 (-1))) :
    Tendsto (fun k => actualD (m k) (z k)/(fastExit (m k) : ℂ)) atTop (𝓝 1) ∧
    Tendsto (fun k => actualD (m k) (z k)/(d₁ (m k) : ℂ)) atTop (𝓝 1) := by
  have hDA : Tendsto (fun k => actualD (m k) (z k)/(fastExit (m k) : ℂ)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have huni := Metric.tendstoUniformlyOn_iff.1 (D_ratio_uniform m K 2 (by norm_num) h hd₂) ε hε
    filter_upwards [huni,moving_eventually_in_band hz] with k hk hzk
    rw [dist_comm]
    exact hk (z k) hzk
  have hA : Tendsto (fun k => (fastExit (m k) : ℂ)/(d₁ (m k) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp (exit_ratio_real_limit m K h hd₂)
  refine ⟨hDA,?_⟩
  have ht := hDA.mul hA
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [h,tendsto_atTop.1 hd₂ (2*K)] with k hk hlarge
  have hAₖ : (fastExit (m k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (positive_fastExit (m k) K hk hlarge).ne'
  field_simp

theorem normalizedTilt_moving_limit (m : ℕ → PhysicalThree) (K : ℝ)
    (x : ParityInput) (z : ℕ → ℂ) (he : ParityLimits m x)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) (hz : Tendsto z atTop (𝓝 (-1)))
    (i j : Fin 3) :
    Tendsto (fun k => normalizedTilt (m k) (z k) i j) atTop (𝓝 (parityNormalized x i j)) := by
  simpa only [sub_add_cancel,zero_add] using
    (normalizedTilt_freezes m K z h hz i j).add (he.matrix i j)

private theorem projected_moving_limit (a b : ℕ → ℂ) (d : ℕ → ℝ) (l : ℂ)
    (ha : Tendsto (fun k => a k / (d k : ℂ)) atTop (𝓝 l))
    (hb : Tendsto (fun k => b k / (d k : ℂ)) atTop (𝓝 1))
    (hd : Tendsto d atTop atTop) :
    Tendsto (fun k => a k/b k) atTop (𝓝 l) := by
  have h := ha.div hb one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [tendsto_atTop.1 hd 1] with k hk
  have hp : 0 < d k := (by norm_num : (0:ℝ) < 1).trans_le hk
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hp.ne') _ _

theorem moving_UV_limits (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput) (z : ℕ → ℂ)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (hz : Tendsto z atTop (𝓝 (-1))) :
    Tendsto (fun k => physicalChartU (m k) (z k)) atTop (𝓝 (signedU x)) ∧
    Tendsto (fun k => physicalChartV (m k) (z k)) atTop (𝓝 (signedV x)) := by
  obtain ⟨hU,hV⟩ := signed_readback_shapes m K x he h hd₂
  have hD := (ratio_limits_at_moving_points m K z h hd₂ hz).2
  have hd₁ := d₁_tendsto_atTop m K h hd₂
  constructor
  · apply tendsto_pi_nhds.2
    intro i
    have h := normalizedTilt_moving_limit m K x z he h hz i.succ 0
    rw [hU i] at h
    exact projected_moving_limit (fun k => actualU (m k) (z k) i) (fun k => actualD (m k) (z k))
      (fun k => d₁ (m k)) _ h hD hd₁
  · apply tendsto_pi_nhds.2
    intro j
    have h := normalizedTilt_moving_limit m K x z he h hz 0 j.succ
    rw [hV j] at h
    exact projected_moving_limit (fun k => actualV (m k) (z k) j) (fun k => actualD (m k) (z k))
      (fun k => d₁ (m k)) _ h hD hd₁

theorem moving_center_limit (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput) (z : ℕ → ℂ)
    (l : ℂ) (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (hz : Tendsto z atTop (𝓝 (-1)))
    (hL : Tendsto (fun k => highModes (m k) (z k)) atTop (𝓝 l)) :
    Tendsto (fun k => physicalChartC (m k) (z k)) atTop (𝓝 (movingCenter x l)) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have hfreeze := C6_remainder_freezes m K z h hd₂ hz i j
  have hbase : ∀ k, C6Remainder (m k) (-1) i j = physicalChartC (m k) (-1) i j := by
    intro k
    simp only [C6Remainder,highModes_at_parity,ite_self,sub_zero]
  have hrem : Tendsto (fun k => C6Remainder (m k) (z k) i j) atTop (𝓝 (parityCenter x i j)) := by
    simpa only [hbase,sub_add_cancel,zero_add] using hfreeze.add (he.center i j)
  by_cases hj : i = 0 ∧ j = 0
  · simpa only [C6Remainder,ite_eq_left hj,sub_add_cancel,movingCenter] using hrem.add hL
  · simpa only [C6Remainder,ite_eq_right hj,sub_zero,movingCenter,add_zero] using hrem

/-- The normalized slow block limit retains only the physical first diagonal. -/
def movingEscaled (x : ParityInput) (i j : Fin 2) : ℂ :=
  if i = 0 ∧ j = 0 then -(parityEta x : ℂ) else 0

theorem moving_E_limit (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput) (z : ℕ → ℂ)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (hz : Tendsto z atTop (𝓝 (-1)))
    (i j : Fin 2) :
    Tendsto (fun k => actualE (m k) (z k) i j/(d₁ (m k) : ℂ)) atTop (𝓝 (movingEscaled x i j)) := by
  have hd₁ := d₁_tendsto_atTop m K h hd₂
  have hb := moving_eventually_in_band hz
  by_cases hdom : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hdom
    have hS : ∀ᶠ k in atTop, ‖slowSelfAndThird (m k) (z k)‖ ≤ (2+(2:ℝ))*K := by
      filter_upwards [h,hb] with k hk hbk
      exact slowSelfAndThird_norm (m k) K 2 hk (by norm_num) (z k) hbk
    have hsmall := bounded_over_divergent (fun k => slowSelfAndThird (m k) (z k))
      (fun k => d₁ (m k)) _ hS hd₁
    have hη : Tendsto (fun k => (unsignedRate (m k) 0 1 : ℂ)/(d₁ (m k) : ℂ))
        atTop (𝓝 (parityEta x : ℂ)) := by
      simpa only [Function.comp_def,Complex.ofReal_div] using
        (Complex.continuous_ofReal.tendsto _).comp he.η
    simpa only [slow11_large_piece,add_div,neg_div,movingEscaled,and_self,ite_true,add_zero]
      using hη.neg.add hsmall
  · have hS : ∀ᶠ k in atTop, ‖actualE (m k) (z k) i j‖ ≤ 2*(1+(2:ℝ))*K := by
      filter_upwards [h,hb] with k hk hbk
      exact E_off_dominant_bound (m k) K 2 hk (by norm_num) (z k) hbk i j (not_and_or.mp hdom)
    simpa only [movingEscaled,ite_eq_right hdom] using
      bounded_over_divergent (fun k => actualE (m k) (z k) i j) (fun k => d₁ (m k)) _ hS hd₁

theorem moving_trace_limit (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput) (z : ℕ → ℂ)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (hz : Tendsto z atTop (𝓝 (-1))) :
    Tendsto (fun k => ((m k).tilted (z k)).trace.re/d₁ (m k)) atTop (𝓝 (-(1+parityEta x))) := by
  have hD := (ratio_limits_at_moving_points m K z h hd₂ hz).2
  have hE₀ := moving_E_limit m K x z he h hd₂ hz 0 0
  have hE₁ := moving_E_limit m K x z he h hd₂ hz 1 1
  have hraw := hD.neg.add (hE₀.add hE₁)
  norm_num [movingEscaled] at hraw
  have hTr : Tendsto (fun k => ((m k).tilted (z k)).trace/(d₁ (m k) : ℂ))
      atTop (𝓝 (-(1+(parityEta x : ℂ)))) := by
    rw [neg_add_rev, add_comm]
    apply hraw.congr
    intro k
    rw [actual_trace_split]
    simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,add_div,neg_div]
  simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.neg_re,Complex.add_re,
    Complex.ofReal_re,Complex.one_re] using (Complex.continuous_re.tendsto _).comp hTr

/-- Actual positive-time C.5 transfer along a moving sequence, including
the signed physical observation and preparation. The sole harmonic
input is the genuine rate-derived scalar limit, provided below in each
of the two physical regimes. -/
theorem actual_moving_C5_of_harmonics (m : ℕ → PhysicalThree) (K : ℝ) (x : ParityInput) (z : ℕ → ℂ)
    (l : ℂ) (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (hz : Tendsto z atTop (𝓝 (-1)))
    (hL : Tendsto (fun k => highModes (m k) (z k)) atTop (𝓝 l)) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun k => physicalEndpoint (m k) (z k) t) atTop
      (𝓝 (movingObservation x ⬝ᵥ
        (NormedSpace.exp (t • movingGenerator x l) *ᵥ movingEntrance x))) := by
  have hη := (parityEta_in_unit m K x he h).1
  have hT : (movingMetric x).det ≠ 0 := by
    rw [movingMetric_det x (sigma_values m K x he h hd₂)]
    intro hzero
    have hh := congrArg Complex.re hzero
    simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at hh
    linarith
  have hπ₁ : Tendsto (fun k => ((m k).preparation 0 : ℂ)) atTop (𝓝 (parityPrep x 0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (he.prep 0)
  have hπS : Tendsto (fun k (i : Fin 2) => ((m k).preparation i.succ : ℂ)) atTop
      (𝓝 (fun i => (parityPrep x i.succ : ℂ))) :=
    tendsto_pi_nhds.2 fun i => (Complex.continuous_ofReal.tendsto _).comp (he.prep i.succ)
  obtain ⟨hU,hV⟩ := moving_UV_limits m K x z he h hd₂ hz
  exact physical_C5_along_regular_data m z 1 (movingCenter x l) (signedU x) (signedV x)
    (parityPrep x 0 : ℂ) (fun i => (parityPrep x i.succ : ℂ)) (-(1+parityEta x)) t
    ht one_ne_zero (by linarith) (d₁_tendsto_atTop m K h hd₂)
    (ratio_limits_at_moving_points m K z h hd₂ hz).2
    (moving_trace_limit m K x z he h hd₂ hz) hU hV
    (moving_center_limit m K x z l he h hd₂ hz hL) hT hπ₁ hπS

theorem actual_drift_C5 (m : ℕ → PhysicalThree) (K ε : ℝ) (x : ParityInput)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (hd : Tendsto (fun k => |imbalance (m k)| / Real.sqrt (harmonicMass (m k))) atTop atTop)
    (hsign : ∀ᶠ k in atTop, imbalance (m k) = ε * |imbalance (m k)|)
    (y : ℂ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun k => physicalEndpoint (m k) (movingPoint (driftScale (m k)) y) t) atTop
      (𝓝 (movingObservation x ⬝ᵥ
        (NormedSpace.exp (t • movingGenerator x ((ε:ℂ)*Complex.I*y)) *ᵥ movingEntrance x))) :=
  actual_moving_C5_of_harmonics m K x _ _ he h hd₂
    (movingPoint_tendsto _ (drift_scale_limits m ε hh hd hsign).1 y)
    (actual_drift_harmonics m ε hh hd hsign y) t ht

theorem actual_diffusion_C5 (m : ℕ → PhysicalThree) (K b : ℝ) (x : ParityInput)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (hb : Tendsto (fun k => imbalance (m k) / Real.sqrt (harmonicMass (m k))) atTop (𝓝 b))
    (y : ℂ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun k => physicalEndpoint (m k) (movingPoint (diffusionScale (m k)) y) t) atTop
      (𝓝 (movingObservation x ⬝ᵥ
        (NormedSpace.exp (t • movingGenerator x (2*Complex.I*(b:ℂ)*y-2*y^2)) *ᵥ
          movingEntrance x))) :=
  actual_moving_C5_of_harmonics m K x _ _ he h hd₂
    (movingPoint_tendsto _ (diffusion_scale_limits m b hh hb).1 y)
    (actual_diffusion_harmonics m b hh hb y) t ht

end C153.MovingC3
