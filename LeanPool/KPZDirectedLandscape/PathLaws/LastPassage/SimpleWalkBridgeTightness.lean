/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.BridgeInterpolant
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.RealWindowCover
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactHolderMomentTails
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.Provider.Tightness
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Tightness of interpolated simple-walk bridges on a compact time interval. -/

@[expose] public section

noncomputable section

namespace PathLaws

open RandomWalk MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

private theorem interval_cover (T : ℝ) (hT : 0 < T) :
    ∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (univ : Set (Icc (0 : ℝ) T)) →
      (Metric.coveringNumber η (univ : Set (Icc (0 : ℝ) T)) : ℝ≥0∞) ≤
        ENNReal.ofReal (4 * T * (η : ℝ) ^ (-1 : ℝ)) := by
  -- The radius-T real window contains the whole time interval.
  let W := {u : Icc (0 : ℝ) T // |(u : ℝ)| ≤ T}
  let g : Icc (0 : ℝ) T → W := fun u =>
    ⟨u, by rw [abs_of_nonneg u.property.1]; exact u.property.2⟩
  have hg : Isometry g := by intro u v; rfl
  have hsurj : Function.Surjective g := fun u => ⟨u.val, Subtype.ext rfl⟩
  have hrange : g '' univ = univ := by rw [image_univ, hsurj.range_eq]
  obtain ⟨_, hcov⟩ := real_window_coveringNumber_le (Icc (0 : ℝ) T) isClosed_Icc T hT
  intro η hη hd
  rw [← hg.coveringNumber_image, hrange]
  apply hcov η hη
  rwa [← hrange, hg.diam_image]

/-- The constructed interpolated bridge laws have uniform eventual Hölder tails
at any exponent strictly between zero and one quarter, supplying the tightness
input to the bridge invariance principle in Corwin–Hammond §6, proof of
Lemmas 2.6–2.7. -/
theorem walkBridgeInterpolantLaw_eventually_holder_tails
    (T : ℝ) (hT : 0 < T) (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (z : ℕ → ℤ) (x : ℕ → ℝ) (z₀ : ℝ)
    (hfeasible : ∀ n, (walkBridgeCarrier (m n) (z n)).Nonempty)
    (hm_tendsto : Tendsto m atTop atTop)
    (hz : Tendsto (fun n => (z n : ℝ) * Real.sqrt (T / (m n : ℝ))) atTop (𝓝 z₀)) :
    ∃ N : ℕ, ∀ θ : ℝ, θ ∈ Ioo 0 (1 / 4) → ∀ r : ℝ, 0 < r →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ n ≥ N,
        walkBridgeInterpolantLaw T hT (m n) (hm n) (x n) (z n)
          {f | ∃ s t, L * dist s t ^ θ < dist (f s) (f t)} ≤ ENNReal.ofReal r := by
  let μ : ℕ → Measure C(Icc (0 : ℝ) T, ℝ) :=
    fun n => walkBridgeInterpolantLaw T hT (m n) (hm n) (x n) (z n)
  -- The eventual fourth moment gives the positive quarter-power window for chaining.
  obtain ⟨A, hA, hmoment⟩ := walkBridgeInterpolantLaw_eventually_fourth_moment
    T hT m hm z x z₀ hfeasible hm_tendsto hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmoment
  let J := {n : ℕ // N ≤ n}
  have hlin (n : J) (s t : Icc (0 : ℝ) T) :
      (∫⁻ f, ENNReal.ofReal (dist (f s) (f t) ^ (4 : ℝ)) ∂μ n) ≤
        ENNReal.ofReal (A * dist s t ^ (2 : ℝ)) := by
    obtain ⟨hi, hb⟩ := hN n n.property s t
    have hpow (f : C(Icc (0 : ℝ) T, ℝ)) : dist (f s) (f t) ^ (4 : ℝ) = (f t - f s) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        dist_comm, Real.dist_eq, ← abs_pow, abs_of_nonneg (by positivity)]
    simp_rw [hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun f => (show Even (4 : ℕ) by decide).pow_nonneg (f t - f s))]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.rpow_two] using hb)
  -- Chain the fourth moments with the one-dimensional covering bound.
  refine ⟨N, fun θ hθ r hr => ?_⟩
  have hθ' : θ ∈ Ioo (0 : ℝ) ((2 - 1) / 4) := by
    rwa [show (2 : ℝ) - 1 = 1 by norm_num]
  obtain ⟨L, hL, htail⟩ := uniform_holder_tails_of_increment_moments
    (4 * T) 1 4 2 A (by positivity) (by norm_num) (by norm_num)
    (by norm_num) hA (interval_cover T hT) (fun n : J => μ n) hlin θ hθ' r hr
  exact ⟨L, hL, fun n hn => htail ⟨n, hn⟩⟩

/-- Diffusively rescaled simple-walk bridges with convergent endpoints form a
tight family on continuous paths, giving the tightness input to the bridge
invariance principle in Corwin–Hammond §6, proof of Lemmas 2.6–2.7. -/
theorem isTightMeasureSet_walkBridgeInterpolantLaw
    (T : ℝ) (hT : 0 < T) (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (z : ℕ → ℤ) (x : ℕ → ℝ) (x₀ z₀ : ℝ)
    (hfeasible : ∀ n, (walkBridgeCarrier (m n) (z n)).Nonempty)
    (hm_tendsto : Tendsto m atTop atTop)
    (hx : Tendsto x atTop (𝓝 x₀))
    (hz : Tendsto (fun n => (z n : ℝ) * Real.sqrt (T / (m n : ℝ))) atTop (𝓝 z₀)) :
    IsTightMeasureSet (range fun n =>
      walkBridgeInterpolantLaw T hT (m n) (hm n) (x n) (z n)) := by
  classical
  let μ : ℕ → Measure C(Icc (0 : ℝ) T, ℝ) :=
    fun n => walkBridgeInterpolantLaw T hT (m n) (hm n) (x n) (z n)
  have hprob (n : ℕ) : IsProbabilityMeasure (μ n) :=
    walkBridgeInterpolantLaw_isProbabilityMeasure T hT (m n) (hm n) (x n) (z n)
      (hfeasible n)
  let P : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ) := fun n => ⟨μ n, hprob n⟩
  obtain ⟨N, hholder⟩ := walkBridgeInterpolantLaw_eventually_holder_tails
    T hT m hm z x z₀ hfeasible hm_tendsto hz
  let J := {n : ℕ // N ≤ n}
  let S : Set (ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ)) := range fun n : J => P n
  have htail : IsTightMeasureSet ((fun Q : ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ) =>
      (Q : Measure C(Icc (0 : ℝ) T, ℝ))) '' S) := by
    apply (isTightMeasureSet_continuousMap_Icc_iff_provider 0 T hT.le S).2
    constructor
    · -- The initial evaluations are the bounded deterministic starting positions.
      intro ρ _
      obtain ⟨M, hM, hbound⟩ := (Metric.isBounded_range_of_tendsto x hx).exists_pos_norm_le
      refine ⟨M, hM.le, ?_⟩
      rintro Q ⟨n, rfl⟩
      change μ n {f : C(Icc (0 : ℝ) T, ℝ) | M < |f ⟨0, le_rfl, hT.le⟩|} ≤ ρ
      unfold μ walkBridgeInterpolantLaw
      have hmeas : MeasurableSet {f : C(Icc (0 : ℝ) T, ℝ) |
          M < |f ⟨0, le_rfl, hT.le⟩|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (ContinuousMap.measurable_eval _))
      rw [Measure.map_apply Measurable.of_discrete hmeas]
      have hempty : walkInterpolant T hT (m n) (hm n) (x n) ⁻¹'
          {f | M < |f ⟨0, le_rfl, hT.le⟩|} = ∅ := by
        ext e
        simp only [mem_preimage, mem_ofPred_eq, walkInterpolant_zero, mem_empty_iff_false,
          iff_false, not_lt]
        simpa only [Real.norm_eq_abs] using hbound (x n) ⟨n, rfl⟩
      rw [hempty, measure_empty]
      exact bot_le
    · -- Convert a common Hölder tail into the short-increment tail in the criterion.
      intro ε hε ρ hρ
      let θ : ℝ := 1 / 8
      have hθ : θ ∈ Ioo (0 : ℝ) (1 / 4) := by norm_num [θ]
      have hr_exists : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ρ := by
        by_cases htop : ρ = ⊤
        · exact ⟨1, by norm_num, htop ▸ le_top⟩
        · exact ⟨ρ.toReal, ENNReal.toReal_pos hρ.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
      obtain ⟨r, hr, hrρ⟩ := hr_exists
      obtain ⟨L, hL, hLtail⟩ := hholder θ hθ r hr
      let δ := (ε / (L + 1)) ^ (1 / θ)
      have hbase : 0 < ε / (L + 1) := div_pos hε (by linarith)
      have hδ : 0 < δ := Real.rpow_pos_of_pos hbase _
      have hθpos := hθ.1
      have hδpow : δ ^ θ = ε / (L + 1) := by
        dsimp [δ]
        rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hθpos.ne', Real.rpow_one]
      refine ⟨δ, hδ, ?_⟩
      rintro Q ⟨n, rfl⟩
      refine (measure_mono ?_).trans ((hLtail n n.property).trans hrρ)
      rintro f ⟨s, t, hst, hinc⟩
      refine ⟨s, t, lt_of_le_of_lt ?_ hinc⟩
      calc
        L * dist s t ^ θ ≤ L * δ ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hst hθpos.le) hL
        _ ≤ ε := by rw [hδpow]; calc
          L * (ε / (L + 1)) ≤ (L + 1) * (ε / (L + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hbase.le
          _ = ε := by field_simp
  -- The finitely many preliminary measures are individually tight.
  have hsingle (n : ℕ) : IsTightMeasureSet {μ n} := by
    have : IsProbabilityMeasure (μ n) := hprob n
    exact isTightMeasureSet_singleton
  have hprefix (k : ℕ) : IsTightMeasureSet (μ '' Iio k) := by
    induction k with
    | zero =>
      exact (hsingle 0).subset (by simp)
    | succ k ih =>
      apply (ih.union (hsingle k)).subset
      rintro ν ⟨n, hn, rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
      · exact Or.inl ⟨n, hlt, rfl⟩
      · exact Or.inr rfl
  -- Combine the tight tail with the preliminary laws.
  apply ((hprefix N).union htail).subset
  rintro ν ⟨n, rfl⟩
  by_cases hn : n < N
  · exact Or.inl ⟨n, hn, rfl⟩
  · exact Or.inr ⟨P n, ⟨⟨n, le_of_not_gt hn⟩, rfl⟩, rfl⟩

end PathLaws

end

end
