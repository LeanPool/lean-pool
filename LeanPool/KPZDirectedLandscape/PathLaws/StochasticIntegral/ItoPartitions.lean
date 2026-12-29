/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.PartitionLimits
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoLocal
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Ito.TimeIntegrals

/-! # Stochastic partition limits for the Itô formula

Weighted Brownian quadratic sums and interval-masked left approximations
for [BI-3.4a] and [BI-4.5].
-/

@[expose] public section
namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Weighted Brownian coordinate products converge to their covariance
time integral. This combines P15's centered estimate with the ordinary
Riemann sums of [BI-3.4a], and includes pathwise integrability. -/
theorem IsBrownianVectorOn.tendsto_weighted_increment_product
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (H : Set.Iic T → Ω → ℝ)
    (hHadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (H u))
    (hHcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C)
    (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) (i j : ι) :
    (∀ᵐ ω ∂P, Integrable (fun v => a i j * H v ω) (occupationTimeMeasure T)) ∧
      TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
        H ((p n).point k.castSucc) ω *
          ((B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i) *
            (B ((p n).point k.succ) ω j - B ((p n).point k.castSucc) ω j))) atTop
        (fun ω => ∫ v, a i j * H v ω ∂occupationTimeMeasure T) := by
  have : IsProbabilityMeasure P := hB.probability
  let Q := fun n => (p n).centeredQuadraticSum B a H i j
  let D := fun n ω => a i j * ∑ k : Fin (p n).count,
    H ((p n).point k.castSucc) ω *
      ((((p n).point k.succ).val : ℝ) - (((p n).point k.castSucc).val : ℝ))
  have hmH (u : Set.Iic T) : Measurable (H u) := (hHadapted u).mono (ℱ.le _) le_rfl
  have hmB (u : Set.Iic T) : Measurable (B u) := (hB.adapted u).mono (ℱ.le _) le_rfl
  have hmQ (n : ℕ) : Measurable (Q n) := by
    change Measurable (fun ω => ∑ k : Fin (p n).count, H ((p n).point k.castSucc) ω *
      ((B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i) *
        (B ((p n).point k.succ) ω j - B ((p n).point k.castSucc) ω j) -
        a i j * ((((p n).point k.succ).val : ℝ) - (((p n).point k.castSucc).val : ℝ))))
    fun_prop
  have hmD (n : ℕ) : Measurable (D n) := by dsimp only [D]; fun_prop
  have hQ : TendstoInMeasure P Q atTop (fun _ => 0) :=
    (hB.tendsto_centeredQuadraticSum_provider p hmesh (fun _ => H) C hC
      (fun _ => ⟨fun _ => hHadapted _, fun k => hbound.mono (fun ω hω => hω _)⟩) i j).2.2
  have hDlim : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop
      (𝓝 (∫ v, a i j * H v ω ∂occupationTimeMeasure T)) := by
    filter_upwards [hHcontinuous] with ω hc
    have ht := ((TimePartition.tendsto_timeSum p hmesh (fun v => H v ω) hc).2).const_mul (a i j)
    simpa only [D, integral_const_mul] using ht
  have hD := tendstoInMeasure_of_tendsto_ae (fun n => (hmD n).aestronglyMeasurable) hDlim
  have hjoin := tendstoInMeasure_real_binary Q D (fun _ => 0)
    (fun ω => ∫ v, a i j * H v ω ∂occupationTimeMeasure T) hmQ hmD hQ hD
    (fun z => z.1 + z.2) (by fun_prop)
  have he (n : ℕ) (ω : Ω) : Q n ω + D n ω = ∑ k : Fin (p n).count,
      H ((p n).point k.castSucc) ω *
        ((B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i) *
          (B ((p n).point k.succ) ω j - B ((p n).point k.castSucc) ω j)) := by
    dsimp only [Q, D, TimePartition.centeredQuadraticSum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hHcontinuous] with ω hc
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  · simpa only [he, zero_add] using hjoin

/-- Bounded continuous adapted bilinear weights contract Brownian
quadratic sums to the covariance integral; [BI-3.4a]. -/
theorem IsBrownianVectorOn.tendsto_bilinear_quadraticSum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (L : Set.Iic T → Ω → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hadapted : ∀ u, Measurable[ℱ u.val] (L u))
    (hcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => L u ω))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂P, ∀ u, ‖L u ω‖ ≤ C)
    (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) :
    (∀ᵐ ω ∂P, Integrable (fun u => ∑ i, ∑ j, a i j *
      L u ω (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (occupationTimeMeasure T)) ∧
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      L ((p n).point k.castSucc) ω
        (B ((p n).point k.succ) ω - B ((p n).point k.castSucc) ω)
        (B ((p n).point k.succ) ω - B ((p n).point k.castSucc) ω)) atTop
      (fun ω => ∫ u, ∑ i, ∑ j, a i j *
        L u ω (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          ∂occupationTimeMeasure T) := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let H := fun i j u ω => L u ω (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hHa i j u : Measurable[ℱ u.val] (H i j u) := by dsimp only [H]; fun_prop
  have hHc i j : ∀ᵐ ω ∂P, Continuous (fun u => H i j u ω) := by
    filter_upwards [hcontinuous] with ω hc
    dsimp only [H]
    fun_prop
  have hHb i j : ∀ᵐ ω ∂P, ∀ u, |H i j u ω| ≤ C := by
    filter_upwards [hbound] with ω hb u
    exact (L u ω).le_opNorm₂ _ _ |>.trans (by
      simpa only [PiLp.norm_single, norm_one, mul_one] using hb u)
  have hlim i j := hB.tendsto_weighted_increment_product (H i j) (hHa i j)
    (hHc i j) C hC (hHb i j) p hmesh i j
  have hmi u : Measurable (B u) := (hB.adapted u).mono (ℱ.le _) le_rfl
  have hmL u : Measurable (L u) := (hadapted u).mono (ℱ.le _) le_rfl
  have hm i j n : Measurable (fun ω => ∑ k : Fin (p n).count,
      H i j ((p n).point k.castSucc) ω *
        ((B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i) *
          (B ((p n).point k.succ) ω j - B ((p n).point k.castSucc) ω j))) := by
    dsimp only [H]
    fun_prop
  have ht := tendstoInMeasure_real_sum _ _
    (fun i n => Finset.measurable_sum _ (fun j _ => hm i j n))
    (fun i => tendstoInMeasure_real_sum _ _ (hm i) (fun j => (hlim i j).2))
  have hint : ∀ᵐ ω ∂P, ∀ i j, Integrable (fun u => a i j * H i j u ω)
      (occupationTimeMeasure T) := ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => (hlim i j).1))
  have heq : (fun ω => ∑ i, ∑ j, ∫ u, a i j * H i j u ω ∂occupationTimeMeasure T) =ᵐ[P]
      (fun ω => ∫ u, ∑ i, ∑ j, a i j * H i j u ω ∂occupationTimeMeasure T) := by
    filter_upwards [hint] with ω hi
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  refine ⟨hint.mono (fun ω hi => integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))), ?_⟩
  apply ht.congr _ heq
  intro n
  apply Filter.EventuallyEq.of_eq
  funext ω
  have hb (k : Fin (p n).count) := bilinear_eq_sum_coordinates
    (L ((p n).point k.castSucc) ω)
    (B ((p n).point k.succ) ω - B ((p n).point k.castSucc) ω)
    (B ((p n).point k.succ) ω - B ((p n).point k.castSucc) ω)
  simp only [PiLp.sub_apply] at hb
  simp_rw [hb]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (Fin (p n).count)))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [H]
  ring

/-- Left-endpoint step approximations of a continuous path with an interval
mask converge outside the initial point and the two mask endpoints;
these three singletons are null, as used for [BI-4.5]. -/
theorem TimePartition.ae_tendsto_leftStep_interval_mask {T : ℝ≥0}
    (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (G : Set.Iic T → ℝ) (hG : Continuous G) (σ τ : Set.Iic T) :
    ∀ᵐ v ∂occupationTimeMeasure T,
      Tendsto (fun n => (p n).leftStep (fun u => if σ < u ∧ u ≤ τ then G u else 0) v)
        atTop (𝓝 (if σ < v ∧ v ≤ τ then G v else 0)) := by
  have hpos : ∀ᵐ v ∂occupationTimeMeasure T, (0 : ℝ≥0) < v.val := by
    filter_upwards [(occupationTimeMeasure T).ae_ne ⟨0, T.val_nonneg⟩] with v hv
    exact pos_iff_ne_zero.mpr (fun hz => hv (Subtype.ext hz))
  filter_upwards [hpos, (occupationTimeMeasure T).ae_ne σ,
    (occupationTimeMeasure T).ae_ne τ] with v hv hvσ hvτ
  -- Select the cell, use continuity there, and exclude only the mask boundaries.
  choose k hk using (fun n => (p n).exists_cell v hv)
  have hlim := TimePartition.tendsto_masked_cell_left p hmesh G hG σ τ v hvσ hvτ k hk
  simpa only [TimePartition.leftStep_eq _ _ v _ (hk _)] using hlim

/-- The stopped left-endpoint approximations converge in squared time
integral. Continuity bounds the coefficient, and only the two mask
endpoints can be discontinuities; this supplies [BI-4.5]'s deterministic approximation. -/
theorem TimePartition.tendsto_integral_sq_leftStep_interval_mask {T : ℝ≥0}
    (p : ℕ → TimePartition T) (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (G : Set.Iic T → ℝ) (hG : Continuous G) (σ τ : Set.Iic T) :
    (∀ n, Integrable (fun v => ((p n).leftStep
      (fun u => if σ < u ∧ u ≤ τ then G u else 0) v -
        (if σ < v ∧ v ≤ τ then G v else 0)) ^ 2) (occupationTimeMeasure T)) ∧
    Tendsto (fun n => ∫ v, ((p n).leftStep
      (fun u => if σ < u ∧ u ≤ τ then G u else 0) v -
        (if σ < v ∧ v ≤ τ then G v else 0)) ^ 2 ∂occupationTimeMeasure T)
      atTop (𝓝 0) := by
  classical
  let H (v : Set.Iic T) := if σ < v ∧ v ≤ τ then G v else 0
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  let R := max M 0
  have hR : 0 ≤ R := le_max_right _ _
  have hbH (v) : ‖H v‖ ≤ R := by
    dsimp only [H]
    split_ifs
    · exact (hM v (Set.mem_univ _)).trans (le_max_left _ _)
    · simpa only [norm_zero] using hR
  have hmH : Measurable H := by
    have heq : H = (Ioc σ τ).indicator G := by
      funext v
      simp only [H, Set.indicator_apply, Set.mem_Ioc]
    rw [heq]
    exact hG.measurable.indicator measurableSet_Ioc
  have hm (n) : AEStronglyMeasurable (fun v => ((p n).leftStep H v - H v) ^ 2)
      (occupationTimeMeasure T) := by
    have hs : Measurable ((p n).leftStep H) := by
      unfold TimePartition.leftStep
      exact Finset.measurable_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ioc)
    exact ((hs.sub hmH).pow_const 2).aestronglyMeasurable
  have hb (n) : ∀ᵐ v ∂occupationTimeMeasure T,
      ‖((p n).leftStep H v - H v) ^ 2‖ ≤ (2 * R) ^ 2 := by
    filter_upwards [(occupationTimeMeasure T).ae_ne ⟨0, T.val_nonneg⟩] with v hv
    have hv0 : (0 : ℝ≥0) < v.val := pos_iff_ne_zero.mpr (fun hz => hv (Subtype.ext hz))
    obtain ⟨k, hk⟩ := (p n).exists_cell v hv0
    rw [(p n).leftStep_eq H v k hk, Real.norm_of_nonneg (sq_nonneg _)]
    have he := (norm_sub_le (H ((p n).point k.castSucc)) (H v)).trans
      (add_le_add (hbH _) (hbH v))
    have hs := mul_self_le_mul_self (norm_nonneg _) (he.trans_eq (two_mul R).symm)
    simpa only [Real.norm_eq_abs, ← sq, sq_abs] using hs
  have hl := TimePartition.ae_tendsto_leftStep_interval_mask p hmesh G hG σ τ
  have hlim : ∀ᵐ v ∂occupationTimeMeasure T,
      Tendsto (fun n => ((p n).leftStep H v - H v) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hl] with v hv
    simpa only [H, sub_self, zero_pow (by decide : 2 ≠ 0)] using (hv.sub_const (H v)).pow 2
  refine ⟨fun n => (integrable_const ((2 * R) ^ 2)).mono' (hm n) (hb n), ?_⟩
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ => (2 * R) ^ 2) hm (integrable_const _) hb hlim

end PathLaws
end
