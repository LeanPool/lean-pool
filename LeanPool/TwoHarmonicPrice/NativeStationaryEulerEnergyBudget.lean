/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStationarySampledEnergyLimit
public import LeanPool.TwoHarmonicPrice.NativePeriodicMobilityEnergy
public import LeanPool.TwoHarmonicPrice.NativeSignedEulerContinuousLimit
public import LeanPool.TwoHarmonicPrice.NativeOriginalBrownianSampledEulerHistory

/-! # The stationary energy limit of the actual forward Euler history -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace C201.AppendixB.Path

private theorem physicalDate_mono (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    Monotone (nativeUniformPhysicalDate a b n) := by
  intro k l hkl
  unfold nativeUniformPhysicalDate
  exact
    add_le_add (le_refl _)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkl) (sub_nonneg.mpr hab))
        (by positivity))

private theorem uniformPhysicalDate_nnreal (a b : ℝ≥0) (hab : a ≤ b) (n : ℕ) :
    nativeUniformPhysicalDate (a : ℝ) (b : ℝ) n = fun k : ℕ ↦
      ((a + (k : ℝ≥0) * ((b - a) / (n : ℝ≥0)) : ℝ≥0) : ℝ) := by
  funext k
  simp only [nativeUniformPhysicalDate, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_sub hab, NNReal.coe_natCast]
  ring

private theorem signedNode_eq_of_driver_eq_on_dates {Ω d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → I → ℝ) (T : ℕ → ℝ)
    (W Z : ℝ → Ω → I → ℝ) (Y : Ω → d → ℝ) {k : ℕ} (h : ∀ l ≤ k, W (T l) = Z (T l)) :
    nativeSignedLiftEulerNode sign β v σ T W Y k =
      nativeSignedLiftEulerNode sign β v σ T Z Y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext ω
    simp only [nativeSignedLiftEulerNode, h k (Nat.le_succ k), h (k + 1) le_rfl,
      congrFun (ih (fun l hl ↦ h l (hl.trans (Nat.le_succ k)))) ω]

/-- For the same physical clocks and literal forward nodes as the native
Gaussian history bound, expected mobility cost converges to the duration
times the torus stationary mean. The actual continuous Euler limit and
its torus marginal laws supply the convergence and stationarity assumptions.
The two conclusions give the real budget and its extended-real history charge. -/
theorem nativeOriginalBrownianSampledEulerHistory_energy_tendsto {Ω I : Type*} {d : ℕ}
    [mΩ : MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P] (a b : ℝ≥0)
    (hab : a ≤ b) (β v : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) I ℝ)
    (W : ℝ → Ω → I → ℝ) (Y : Ω → Fin d → ℝ) (hβ : ∀ i, Measurable (fun x ↦ β x i))
    (hv : ∀ i, Continuous (fun x ↦ v x i)) (hσ : ∀ i j, Continuous (fun x ↦ σ x i j))
    (hY : Measurable Y) (hW : ∀ (r : ℝ≥0) i, Measurable (fun ω ↦ W r ω i))
    (hM : ∀ x, (σ x * (σ x).transpose).PosDef) (period : Fin d → ℝ) (pp : ∀ i, 0 < period i)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x)
    (π : Measure (LiftedPathTorus period)) (X : Icc (a : ℝ) (b : ℝ) → Ω → Fin d → ℝ)
    (hX : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hLaw : ∀ t, HasLaw (fun ω ↦ liftedPathTorusQuotient period (X t ω)) π P)
    (hU :
      let ab : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
      let A (n : ℕ) (t : Icc (a : ℝ) (b : ℝ)) :=
        nativeSignedLiftEulerPath .forward β v σ (nativeUniformPhysicalDate a b n)
          (fun s ↦ W (projIcc (a : ℝ) (b : ℝ) ab s)) Y n t
      ∀ᵐ ω ∂P,
        TendstoUniformly (fun j t ↦ A (nativeEulerLimitGrid j) t ω) (fun t ↦ X t ω) atTop) :
    let n := nativeEulerLimitGrid
    let h (j : ℕ) : ℝ≥0 := (b - a) / (n j : ℝ≥0)
    let T (j k : ℕ) : ℝ := ((a + (k : ℝ≥0) * h j : ℝ≥0) : ℝ)
    let budget : ℝ :=
      ((b : ℝ) - (a : ℝ)) * ∫ q, nativeEulerTorusMobilityEnergy period v σ q ∂π
    Tendsto
        (fun j ↦
          ∫ ω,
            (h j : ℝ) *
              ∑ k : Fin (n j),
                nativeEulerMobilityEnergy v σ
                  (nativeSignedLiftEulerNode .forward β v σ (T j) W Y k ω) ∂P)
        atTop (𝓝 budget) ∧
      Tendsto
        (fun j ↦
          ∫⁻ ω,
            ∑ k : Fin (n j),
              nativeGaussianEulerEnergyCharge v σ (h j)
                (nativeSignedLiftEulerNode .forward β v σ (T j) W Y k ω) ∂P)
        atTop (𝓝 (ENNReal.ofReal budget)) := by
  let ab : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
  let n := nativeEulerLimitGrid
  let h (j : ℕ) : ℝ≥0 := (b - a) / (n j : ℝ≥0)
  let T (j k : ℕ) : ℝ := ((a + (k : ℝ≥0) * h j : ℝ≥0) : ℝ)
  let H : ℝ := (b : ℝ) - (a : ℝ)
  let W' (s : ℝ) := W (projIcc (a : ℝ) (b : ℝ) ab s)
  let τ (j : ℕ) (k : Fin (n j)) := nativeUniformWindowTime ab (n j) k
  let E (j : ℕ) (k : Fin (n j)) := nativeSignedLiftEulerNode .forward β v σ (T j) W Y k
  let e := nativeEulerMobilityEnergy v σ
  let et := nativeEulerTorusMobilityEnergy period v σ
  let μ : ℝ := ∫ q, et q ∂π
  have hn (j : ℕ) : 0 < n j := by
    dsimp [n, nativeEulerLimitGrid]
    positivity
  have hT (j : ℕ) : nativeUniformPhysicalDate a b (n j) = T j :=
    uniformPhysicalDate_nnreal a b hab (n j)
  have hStep (j : ℕ) : (h j : ℝ) = H / (n j : ℝ) := by
    simp only [h, H, NNReal.coe_div, NNReal.coe_sub hab, NNReal.coe_natCast]
  have hW' (s : ℝ) (i : I) : Measurable (fun ω ↦ W' s ω i) := by
    let r : ℝ≥0 :=
      ⟨(projIcc (a : ℝ) (b : ℝ) ab s : ℝ),
        (NNReal.coe_nonneg a).trans (projIcc (a : ℝ) (b : ℝ) ab s).2.1⟩
    exact hW r i
  have hNode (j : ℕ) (k : Fin (n j)) :
    nativeSignedLiftEulerNode .forward β v σ (nativeUniformPhysicalDate a b (n j)) W' Y k =
      E j k := by
    dsimp only [E]
    rw [← hT j]
    apply signedNode_eq_of_driver_eq_on_dates .forward β v σ _ W' W Y
    intro l hl
    have hl' : l ≤ n j := hl.trans k.isLt.le
    have hdate := native_uniform_window_time_val ab (hn j) hl'
    have hMem : nativeUniformPhysicalDate a b (n j) l ∈ Icc (a : ℝ) (b : ℝ) :=
      hdate ▸ (nativeUniformWindowTime ab (n j) l).2
    dsimp only [W']
    rw [projIcc_of_mem ab hMem]
  have hNodeMeas (j : ℕ) (k : Fin (n j)) : Measurable (E j k) := by
    rw [← hNode j k]
    exact
      native_signed_lift_euler_node_adapted .forward β v σ _ (physicalDate_mono a b ab (n j))
        W' Y (fun _ ↦ mΩ) monotone_const hY hW' hβ (fun i ↦ (hv i).measurable)
        (fun i l ↦ (hσ i l).measurable) k
  have hPath (j : ℕ) (k : Fin (n j)) (ω : Ω) :
    nativeSignedLiftEulerPath .forward β v σ (nativeUniformPhysicalDate a b (n j)) W' Y (n j)
        (τ j k) ω =
      E j k ω := by
    let S := nativeUniformPhysicalDate (a : ℝ) (b : ℝ) (n j)
    have hm := physicalDate_mono a b ab (n j)
    rw [show (τ j k : ℝ) = S k from native_uniform_window_time_val ab (hn j) k.isLt.le]
    rw [congrFun
        (native_signed_lift_euler_path_on_cell .forward β v σ S hm W' Y (n j) k k.isLt (S k)
          le_rfl (hm (Nat.le_succ k)))
        ω]
    exact
      (native_signed_lift_segment_left .forward β v σ S W' Y k ω).trans
        (congrFun (hNode j k) ω)
  have hUnif : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k, dist (X (τ j k) ω) (E j k ω) < ε := by
    filter_upwards [hU] with ω hu
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hu ε hε] with j hj
    intro k
    rw [← hPath j k ω]
    exact hj (τ j k)
  have he : Continuous e := continuous_nativeEulerMobilityEnergy v σ hv hσ hM
  obtain ⟨C, hC⟩ := bounded_nativeEulerMobilityEnergy period pp v σ vp sp he
  have het : Continuous et := continuous_nativeEulerTorusMobilityEnergy period v σ vp sp he
  have stationary (t : Icc (a : ℝ) (b : ℝ)) : (∫ ω, e (X t ω) ∂P) = μ := by
    simpa only [Function.comp_def, et, e,
      nativeEulerTorusMobilityEnergy_quotient period v σ vp sp] using
      (hLaw t).integral_comp het.measurable.aestronglyMeasurable
  have hMean :=
    native_stationary_sampled_observation_mean_tendsto P n hn τ E X hNodeMeas hX hXc hUnif e
      he hC stationary
  have hReal :
    Tendsto (fun j ↦ ∫ ω, (h j : ℝ) * ∑ k : Fin (n j), e (E j k ω) ∂P) atTop (𝓝 (H * μ)) := by
    refine
      (tendsto_const_nhds.mul hMean :
            Tendsto (fun j ↦ H * ((∫ ω, ∑ k, e (E j k ω) ∂P) / (n j : ℝ))) atTop
              (𝓝 (H * μ))).congr
        ?_
    intro j
    rw [integral_const_mul, hStep]
    ring
  refine ⟨hReal, ?_⟩
  have nonneg (j : ℕ) (k : Fin (n j)) (ω : Ω) : 0 ≤ (h j : ℝ) * e (E j k ω) :=
    mul_nonneg (NNReal.coe_nonneg _) (nativeEulerMobilityEnergy_nonneg v σ _ (hM _))
  have costInt (j : ℕ) (k : Fin (n j)) : Integrable (fun ω ↦ e (E j k ω)) P :=
    (integrable_const C).mono' (he.measurable.comp (hNodeMeas j k)).aestronglyMeasurable
      (.of_forall fun _ ↦ hC _)
  have chargeReadback (j : ℕ) :
    (∫⁻ ω, ∑ k : Fin (n j), nativeGaussianEulerEnergyCharge v σ (h j) (E j k ω) ∂P) =
      ENNReal.ofReal (∫ ω, (h j : ℝ) * ∑ k : Fin (n j), e (E j k ω) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal
        ((integrable_finsetSum _ (fun k _ ↦ costInt j k)).const_mul (h j : ℝ))]
    · apply lintegral_congr
      intro ω
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ nonneg j k ω)]
      rfl
    · exact
        .of_forall fun ω ↦
          by
          change 0 ≤ (h j : ℝ) * ∑ k : Fin (n j), e (E j k ω)
          rw [Finset.mul_sum]
          exact Finset.sum_nonneg fun k _ ↦ nonneg j k ω
  exact
    ((ENNReal.continuous_ofReal.tendsto _).comp hReal).congr fun j ↦ (chargeReadback j).symm

end C201.AppendixB.Path
