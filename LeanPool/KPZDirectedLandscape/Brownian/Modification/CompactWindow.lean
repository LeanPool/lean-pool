/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import all LeanPool.KPZDirectedLandscape.Brownian.Modification.Interpolation
import all LeanPool.KPZDirectedLandscape.Brownian.Modification.DenseLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! Extend the uniformly continuous dyadic sample paths on a measurable conull event. -/

namespace KPZDirectedLandscape.Brownian

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private noncomputable def dyadicWindowSet (S : ℝ≥0) : Set (ModWindow S) :=
  ⋃ n : ℕ, range (dyadicNode S n)

private theorem monotone_dyadicWindow_ranges (S : ℝ≥0) :
    Monotone fun n => range (dyadicNode S n) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨i, rfl⟩
  exact ⟨dyadicRefine n i, dyadicNode_refine S n i⟩

private theorem dyadicPair_le_seminorm {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ)
    (x y : dyadicWindowSet S) (ω : Ω) :
    dyadicPair X x.val y.val ω ≤ dyadicSeminorm (S := S) X ω := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp x.property
  obtain ⟨n, hn⟩ := mem_iUnion.mp y.property
  obtain ⟨i, hi⟩ := monotone_dyadicWindow_ranges S (le_max_left m n) hm
  obtain ⟨j, hj⟩ := monotone_dyadicWindow_ranges S (le_max_right m n) hn
  rw [← hi, ← hj]
  exact le_iSup_of_le (max m n) (le_iSup_of_le i (le_iSup_of_le j le_rfl))

private theorem exists_close_dyadicNode {S : ℝ≥0} (n : ℕ) (t : ModWindow S) :
    ∃ i : Fin (dyadicSize n + 1), dist (dyadicNode S n i) t ≤ dyadicStep S n := by
  have ht : (t.val : ℝ) ≤ meshTime (dyadicStep S n) (dyadicSize n) := by
    rw [dyadicStep_end]
    exact t.property.2
  obtain ⟨i, hi, hlo, hhi⟩ := exists_mesh_cell (dyadicStep S n)
    (show 0 < dyadicSize n by positivity) t.val.coe_nonneg ht
  refine ⟨⟨i, by omega⟩, ?_⟩
  rw [Subtype.dist_eq, NNReal.dist_eq]
  change |(meshTime (dyadicStep S n) i : ℝ) - t.val| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hlo), meshTime_succ] at *
  linarith only [hhi]

private noncomputable def dyadicApproximant {S : ℝ≥0} (t : ModWindow S) (n : ℕ) :
    dyadicWindowSet S :=
  ⟨dyadicNode S n (exists_close_dyadicNode n t).choose,
    mem_iUnion.mpr ⟨n, mem_range_self _⟩⟩

private theorem dyadicApproximant_dist {S : ℝ≥0} (t : ModWindow S) (n : ℕ) :
    dist (dyadicApproximant t n : ModWindow S) t ≤ (S : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [← dyadicStep_coe]
  exact (exists_close_dyadicNode n t).choose_spec

private theorem tendsto_dyadicApproximant {S : ℝ≥0} (t : ModWindow S) :
    Tendsto (fun n => (dyadicApproximant t n : ModWindow S)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (S : ℝ)
  rw [mul_zero] at h
  exact tendsto_const_nhds.squeeze h (fun _ => dist_nonneg) (dyadicApproximant_dist t)

private theorem dense_dyadicWindowSet (S : ℝ≥0) : Dense (dyadicWindowSet S) := by
  rw [Metric.dense_iff]
  intro t r hr
  obtain ⟨n, hn⟩ := (tendsto_dyadicApproximant t).eventually (Metric.ball_mem_nhds t hr) |>.exists
  exact ⟨dyadicApproximant t n, hn, (dyadicApproximant t n).property⟩

private theorem uniformContinuous_dyadicCoordinates {Ω : Type*} {S : ℝ≥0}
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (hω : dyadicSeminorm (S := S) X ω < ⊤) :
    UniformContinuous (fun x : dyadicWindowSet S => X x.val ω) := by
  let M := (dyadicSeminorm (S := S) X ω).toReal
  have hmod (x y : dyadicWindowSet S) :
      dist (X x.val ω) (X y.val ω) ^ 4 ≤ M * dist x y ^ (1 / 2 : ℝ) := by
    by_cases h : x = y
    · simp [h]
    · have hxy : 0 < dist x y := dist_pos.mpr h
      have hden : 0 < dist x y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxy _
      have hq := dyadicPair_le_seminorm X x y ω
      change ENNReal.ofReal (dist (X x.val ω) (X y.val ω) ^ 4 /
        dist x y ^ (1 / 2 : ℝ)) ≤ _ at hq
      exact (div_le_iff₀ hden).mp ((ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hq)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hcont : Continuous fun r : ℝ => M * r ^ (1 / 2 : ℝ) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))
  have hz : (fun r : ℝ => M * r ^ (1 / 2 : ℝ)) 0 = 0 := by
    simp
  have he : ∀ᶠ r : ℝ in 𝓝 0, M * r ^ (1 / 2 : ℝ) < ε ^ 4 :=
    hcont.continuousAt.eventually (gt_mem_nhds (hz.trans_lt (pow_pos hε 4)))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have hb : dist x y ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy
  exact lt_of_not_ge fun h =>
    ((pow_le_pow_left₀ hε.le h 4).trans (hmod x y)).not_gt (hsmall _ hb)

private theorem ae_tendsto_dyadicCoordinates {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (A : ℝ≥0)
    (hA : ∀ s t, modFourth P (X s) (X t) ≤ ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - s) ^ 2))
    {S : ℝ≥0} (t : ModWindow S) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (dyadicApproximant t n).val ω) atTop (𝓝 (X t ω)) := by
  let Y (n : ℕ) := X (dyadicApproximant t n).val
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, dist (Y n ω) (X t ω) < ε := by
    let B (n : ℕ) := {ω | ε ≤ dist (Y n ω) (X t ω)}
    let c : ℝ≥0∞ := ENNReal.ofReal ((A : ℝ) * (S : ℝ) ^ 2 / ε ^ 4)
    have hbound (n : ℕ) : P (B n) ≤ c * (1 / 4 : ℝ≥0∞) ^ n := by
      let F (ω : Ω) := ENNReal.ofReal (dist (Y n ω) (X t ω) ^ 4)
      have hm : Measurable F := (((hX _).dist (hX t)).pow_const 4).ennreal_ofReal
      have hmom : (∫⁻ ω, F ω ∂P) ≤
          ENNReal.ofReal ((A : ℝ) * dist ((dyadicApproximant t n).val : ModWindow S) t ^ 2) := by
        rw [show (∫⁻ ω, F ω ∂P) = modFourth P (X t) (Y n) by
          simp only [F, modFourth, Real.dist_eq]]
        rw [Subtype.dist_eq, NNReal.dist_eq, sq_abs]
        exact hA t (dyadicApproximant t n).val
      have he : 0 < ε ^ 4 := pow_pos hε _
      have hdist := dyadicApproximant_dist t n
      have hsq := pow_le_pow_left₀ dist_nonneg hdist 2
      have hreal : (A : ℝ) * dist ((dyadicApproximant t n).val : ModWindow S) t ^ 2 / ε ^ 4 ≤
          ((A : ℝ) * (S : ℝ) ^ 2 / ε ^ 4) * (1 / 4 : ℝ) ^ n := by
        calc
          _ ≤ (A : ℝ) * ((S : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 / ε ^ 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq A.coe_nonneg) he.le
          _ = _ := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul,
              show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
            ring
      calc
        P (B n) ≤ P {ω | ENNReal.ofReal (ε ^ 4) ≤ F ω} :=
          measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω 4)
        _ ≤ (∫⁻ ω, F ω ∂P) / ENNReal.ofReal (ε ^ 4) :=
          meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.mpr he).ne'
            ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((A : ℝ) * dist ((dyadicApproximant t n).val : ModWindow S) t ^ 2 /
            ε ^ 4) := by
          rw [ENNReal.ofReal_div_of_pos he]
          gcongr
        _ ≤ _ := by
          have hr : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
            norm_num
          simpa only [c, ENNReal.ofReal_mul (show 0 ≤ (A : ℝ) * (S : ℝ) ^ 2 / ε ^ 4 by positivity),
            ENNReal.ofReal_pow (show 0 ≤ (1 / 4 : ℝ) by norm_num), hr] using
            ENNReal.ofReal_le_ofReal hreal
    have hsum : (∑' n, P (B n)) < ⊤ :=
      (ENNReal.tsum_le_tsum hbound).trans_lt (by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (tsum_geometric_lt_top.mpr (by norm_num)))
    simpa only [B, mem_ofPred_eq, not_le] using ae_eventually_notMem hsum.ne
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop,
      dist (Y n ω) (X t ω) < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k => htail _ (by positivity)
  filter_upwards [hall] with ω hω
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact eventually_atTop.1 ((hω k).mono fun _ hn => hn.trans hk)

private noncomputable def dyadicGoodEvent {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (S : ℝ≥0) : Set Ω := {ω | dyadicSeminorm (S := S) X ω < ⊤}

private noncomputable def dyadicExtendedPath {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (S : ℝ≥0) (ω : Ω) : C(ModWindow S, ℝ) := by
  classical
  let D := dense_dyadicWindowSet S
  exact if h : ω ∈ dyadicGoodEvent X S then
    ⟨D.extend (fun x => X x.val ω),
      (D.uniformContinuous_extend (uniformContinuous_dyadicCoordinates X ω h)).continuous⟩
  else ContinuousMap.const _ 0

private noncomputable def compactWindowModification {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (S : ℝ≥0) (ω : Ω) : C(ModWindow S, ℝ) :=
  if S = 0 then ContinuousMap.const _ (X 0 ω) else dyadicExtendedPath X S ω

private theorem compactWindowModification_spec {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (A : ℝ≥0)
    (hA : ∀ s t, modFourth P (X s) (X t) ≤ ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - s) ^ 2))
    (S : ℝ≥0) :
    Measurable (compactWindowModification X S) ∧ ∀ t : ModWindow S,
      (fun ω => compactWindowModification X S ω t) =ᵐ[P] X t := by
  classical
  rcases (zero_le : 0 ≤ S).eq_or_lt with h | hS
  · subst S
    refine ⟨ContinuousMap.measurable_iff_eval.2 fun _ => ?_, fun t => ?_⟩
    · simpa [compactWindowModification] using hX 0
    · have ht : (t : ℝ≥0) = 0 := le_antisymm t.property.2 t.property.1
      simp [compactWindowModification, ht]
  have hpath : compactWindowModification X S = dyadicExtendedPath X S :=
    funext fun _ => ite_eq_right hS.ne'
  rw [hpath]
  let G := dyadicGoodEvent X S
  let f := dyadicExtendedPath X S
  have hmG : MeasurableSet G :=
    measurableSet_lt (measurable_dyadicSeminorm X hX) measurable_const
  have hae : ∀ᵐ ω ∂P, ω ∈ G := ae_dyadicSeminorm_lt_top P X hX A hA hS
  have hf (ω : Ω) (x : dyadicWindowSet S) (hω : ω ∈ G) :
      f ω x = X x.val ω := by
    have hω' : ω ∈ dyadicGoodEvent X S := hω
    simp only [f, dyadicExtendedPath, dite_eq_left hω']
    exact (dense_dyadicWindowSet S).extend_of_ind (uniformContinuous_dyadicCoordinates X ω hω) x
  have htend (t : ModWindow S) (ω : Ω) :
      Tendsto (fun n => G.piecewise (X (dyadicApproximant t n).val) (fun _ => 0) ω)
        atTop (𝓝 (f ω t)) := by
    by_cases hω : ω ∈ G
    · have hlim : Tendsto (fun n => f ω (dyadicApproximant t n).val)
          atTop (𝓝 (f ω t)) :=
        (f ω).continuous.continuousAt.tendsto.comp (tendsto_dyadicApproximant t)
      simpa only [Set.piecewise_eq_of_mem G _ _ hω, hf ω _ hω] using hlim
    · have hω' : ω ∉ dyadicGoodEvent X S := hω
      simp [Set.piecewise, f, dyadicExtendedPath, hω, hω']
  refine ⟨ContinuousMap.measurable_iff_eval.2 fun t => ?_, fun t => ?_⟩
  · exact measurable_of_tendsto_metrizable
      (fun n => (hX (dyadicApproximant t n).val).piecewise hmG measurable_const)
      (tendsto_pi_nhds.2 (htend t))
  · filter_upwards [hae, ae_tendsto_dyadicCoordinates P X hX A hA t] with ω hω ht
    exact tendsto_nhds_unique
      (by simpa only [Set.piecewise_eq_of_mem G _ _ hω] using htend t ω) ht

end KPZDirectedLandscape.Brownian
