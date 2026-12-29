/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoDefinitions
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.PartitionLimits

/-! # Deterministic limits in the Itô partition proof

Left-step approximations, Stieltjes sums, finite-variation errors and the
Taylor telescope for [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Every positive time belongs to a partition cell, even when partition
points repeat. This identifies the left samples in [BI-3.4a]. -/
theorem TimePartition.exists_cell {T : ℝ≥0} (p : TimePartition T)
    (v : Set.Iic T) (hv : (0 : ℝ≥0) < v.val) :
    ∃ k : Fin p.count, p.point k.castSucc < v ∧ v ≤ p.point k.succ := by
  classical
  let S := Finset.univ.filter (fun j : Fin (p.count + 1) => v ≤ p.point j)
  have hS : S.Nonempty := ⟨Fin.last p.count, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, p.last]
    exact v.property⟩
  let j := S.min' hS
  have hjv : v ≤ p.point j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hj0 : j.val ≠ 0 := by
    intro he
    have hj : j = 0 := Fin.ext he
    rw [hj, p.first] at hjv
    exact not_le_of_gt hv hjv
  let k : Fin p.count := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hsucc : k.succ = j := Fin.ext (by dsimp only [k, Fin.val_succ]; omega)
  refine ⟨k, ?_, hsucc ▸ hjv⟩
  by_contra hno
  have hprev : k.castSucc ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hno⟩
  have hmin := Finset.min'_le S k.castSucc hprev
  have hval : j.val ≤ k.val := hmin
  dsimp only [k] at hval
  omega

/-- Literal left-endpoint step approximation on a finite partition. Its
value at the initial endpoint is zero; the time and continuous Stieltjes
measures give that singleton zero mass in [BI-3.4a]. -/
noncomputable def TimePartition.leftStep {T : ℝ≥0} (p : TimePartition T)
    {E : Type*} [AddCommMonoid E] (G : Set.Iic T → E) (v : Set.Iic T) : E :=
  ∑ k : Fin p.count, (Set.Ioc (p.point k.castSucc) (p.point k.succ)).indicator
    (fun _ => G (p.point k.castSucc)) v

/-- On each nonempty partition cell the step approximation is its actual
left-endpoint value. Distinct cells do not overlap; [BI-3.4a]. -/
theorem TimePartition.leftStep_eq {T : ℝ≥0} (p : TimePartition T)
    {E : Type*} [AddCommMonoid E] (G : Set.Iic T → E)
    (v : Set.Iic T) (k : Fin p.count)
    (hv : p.point k.castSucc < v ∧ v ≤ p.point k.succ) :
    p.leftStep G v = G (p.point k.castSucc) := by
  classical
  unfold TimePartition.leftStep
  rw [Finset.sum_eq_single k]
  · rw [Set.indicator_apply]
    exact ite_eq_left hv
  · intro l _ hl
    apply Set.indicator_of_notMem
    intro hv'
    rcases lt_or_gt_of_ne hl with hlk | hkl
    · have hord : l.succ ≤ k.castSucc := by exact_mod_cast hlk
      exact not_lt_of_ge (hv'.2.trans (p.monotone_point hord)) hv.1
    · have hord : k.succ ≤ l.castSucc := by exact_mod_cast hkl
      exact not_lt_of_ge (hv.2.trans (p.monotone_point hord)) hv'.1
  · exact fun hk => (hk (Finset.mem_univ _)).elim

/-- Continuous paths are recovered by left-endpoint step approximations
along vanishing-mesh partitions, away from the null initial endpoint.
This is the deterministic approximation used in [BI-3.4a]. -/
theorem TimePartition.tendsto_leftStep {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E]
    (G : Set.Iic T → E) (hG : Continuous G)
    (v : Set.Iic T) (hv : (0 : ℝ≥0) < v.val) :
    Tendsto (fun n => (p n).leftStep G v) atTop (𝓝 (G v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hG.continuousAt ε hε
  have hm : Tendsto (fun n => ((p n).mesh : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hmesh
  filter_upwards [hm.eventually_lt_const hδ] with n hn
  obtain ⟨k, hk⟩ := (p n).exists_cell v hv
  rw [(p n).leftStep_eq G v k hk]
  apply hclose
  have hleftv : ((((p n).point k.castSucc).val : ℝ)) ≤ (v.val : ℝ) := hk.1.le
  rw [Subtype.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleftv)]
  have hcell : (((p n).point k.succ).val : ℝ) - (((p n).point k.castSucc).val : ℝ) ≤
      ((p n).mesh : ℝ) := by
    have hh := Finset.le_sup (s := Finset.univ)
      (f := fun j : Fin (p n).count => ((p n).point j.succ).val - ((p n).point j.castSucc).val)
      (Finset.mem_univ k)
    change (((p n).point k.succ).val - ((p n).point k.castSucc).val : ℝ≥0) ≤ (p n).mesh at hh
    have hc := NNReal.coe_le_coe.mpr hh
    rwa [NNReal.coe_sub ((p n).monotone_point (Fin.castSucc_le_succ k))] at hc
  have hkv : (v.val : ℝ) ≤ (((p n).point k.succ).val : ℝ) := hk.2
  linarith only [hkv, hcell, hn]

/-- Continuous left-endpoint Stieltjes sums converge to the vector-measure
integral along every sequence of partitions with vanishing mesh; [BI-3.4a]. -/
theorem TimePartition.tendsto_stieltjesSum
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {T : ℝ≥0} [CompactIccSpace (Set.Iic T)] (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (A : Set.Iic T → E) (hA : Continuous A)
    (hvar : BoundedVariationOn A Set.univ)
    (L : Set.Iic T → E →L[ℝ] G) (hL : Continuous L) :
    hvar.vectorMeasure.Integrable L ∧
      Tendsto (fun n => ∑ k : Fin (p n).count,
        L ((p n).point k.castSucc)
          (A ((p n).point k.succ) - A ((p n).point k.castSucc))) atTop
        (𝓝 (∫ᵛ v, L v ∂[(ContinuousLinearMap.apply ℝ G).flip; hvar.vectorMeasure])) := by
  classical
  let μ := hvar.vectorMeasure
  let B : (E →L[ℝ] G) →L[ℝ] E →L[ℝ] G := (ContinuousLinearMap.apply ℝ G).flip
  have hLint : μ.Integrable L :=
    hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : μ.variation {⟨0, T.val_nonneg⟩} = 0 := by
    rw [hvar.variation_vectorMeasure_singleton,
      hA.continuousAt.continuousWithinAt.rightLim_eq,
      hA.continuousAt.continuousWithinAt.leftLim_eq, sub_self, eNorm_zero]
  have hpos : ∀ᵐ v ∂μ.variation, (0 : ℝ≥0) < v.val := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with v hv
    apply pos_iff_ne_zero.mpr
    intro hv0
    apply hv
    exact Subtype.ext hv0
  have hsm (n : ℕ) : StronglyMeasurable ((p n).leftStep L) := by
    unfold TimePartition.leftStep
    exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun (k : Fin (p n).count) _ =>
      (stronglyMeasurable_const : StronglyMeasurable
        (fun _ : Set.Iic T => L ((p n).point k.castSucc))).indicator
          (measurableSet_Ioc : MeasurableSet
            (Set.Ioc ((p n).point k.castSucc) ((p n).point k.succ))))
  have hbound : ∃ C, ∀ᶠ n in atTop, ∀ᵐ v ∂μ.variation,
      ‖(p n).leftStep L v‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
    refine ⟨C, Filter.Eventually.of_forall (fun n => ?_)⟩
    filter_upwards [hpos] with v hv
    obtain ⟨k, hk⟩ := (p n).exists_cell v hv
    rw [(p n).leftStep_eq L v k hk]
    exact hC _ (Set.mem_univ _)
  have hlimit := VectorMeasure.tendsto_integral_filter_of_norm_le_const (B := B)
    (μ := μ) (Filter.Eventually.of_forall (fun n => (hsm n).aestronglyMeasurable))
    hbound (hpos.mono (fun v hv => TimePartition.tendsto_leftStep p hmesh L hL v hv))
  have hsum (n : ℕ) : (∫ᵛ v, (p n).leftStep L v ∂[B; μ]) =
      ∑ k : Fin (p n).count, L ((p n).point k.castSucc)
        (A ((p n).point k.succ) - A ((p n).point k.castSucc)) := by
    unfold TimePartition.leftStep
    rw [VectorMeasure.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [VectorMeasure.integral_eq_setToFun,
        setToFun_indicator_const (dominatedFinMeasAdditive_cbmApplyMeasure μ B)
          measurableSet_Ioc (measure_ne_top _ _) _]
      change L ((p n).point k.castSucc)
        (hvar.vectorMeasure (Set.Ioc ((p n).point k.castSucc) ((p n).point k.succ))) = _
      rw [hvar.vectorMeasure_Ioc ((p n).monotone_point (Fin.castSucc_le_succ k)),
        hA.continuousAt.continuousWithinAt.rightLim_eq,
        hA.continuousAt.continuousWithinAt.rightLim_eq]
    · intro k _
      exact (integrable_const _).indicator measurableSet_Ioc
  refine ⟨hLint, ?_⟩
  simpa only [hsum] using hlimit

/-- Uniform deterministic partitions supply the vanishing-mesh sequence
used in the telescoping proof of [BI-3.4a]. -/
noncomputable def TimePartition.uniform (T : ℝ≥0) (n : ℕ) : TimePartition T where
  count := n + 1
  point j := ⟨T * j.val / (n + 1), by
    change T * j.val / (n + 1) ≤ T
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ j.isLt) (zero_le : (0 :
      ℝ≥0) ≤ T)⟩
  monotone_point := by
    intro j k hjk
    change T * j.val / (n + 1) ≤ T * k.val / (n + 1)
    gcongr
    exact_mod_cast hjk
  first := by apply Subtype.ext; simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]
  last := by
    apply Subtype.ext
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one,
      mul_div_cancel_right₀ T (show (n + 1 : ℝ≥0) ≠ 0 by positivity)]

/-- The mesh of a uniform partition tends to zero, also when the horizon
is zero; [BI-3.4a]. -/
theorem TimePartition.tendsto_mesh_uniform (T : ℝ≥0) :
    Tendsto (fun n => (TimePartition.uniform T n).mesh) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  have hbound (n : ℕ) : ((TimePartition.uniform T n).mesh : ℝ) ≤ (T : ℝ) / (n + 1) := by
    have hb : (TimePartition.uniform T n).mesh ≤ T / (n + 1) := by
      apply Finset.sup_le
      intro k _
      change (T * ((k.val + 1 : ℕ) : ℝ≥0) / (n + 1) - T * k.val / (n + 1) : ℝ≥0) ≤ T / (n + 1)
      rw [Nat.cast_add, Nat.cast_one]
      rw [show T * (k.val + 1) / (n + 1) = T * k.val / (n + 1) + T / (n + 1) by ring,
        add_tsub_cancel_left]
    exact_mod_cast hb
  have hlim : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun _ => NNReal.coe_nonneg _) hbound hlim

/-- Coordinate vectors recover a Euclidean vector; [BI-3.4a]. -/
theorem euclidean_eq_sum_single
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    v = ∑ i, v i • EuclideanSpace.single i 1 := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Bilinear forms expand into their full coordinate contraction, with no
symmetry or nondegeneracy assumption; [BI-3.4a]. -/
theorem bilinear_eq_sum_coordinates
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ ι) :
    L v w = ∑ i, ∑ j, L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * v i * w j := by
  conv_lhs => rw [euclidean_eq_sum_single v, euclidean_eq_sum_single w]
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Continuous bounded bilinear weights do not change the vanishing of
quadratic terms containing finite-variation increments; [BI-3.4a]. -/
theorem TimePartition.tendsto_bilinear_finiteVariation_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (B A : Set.Iic T → E) (hB : Continuous B) (hA : Continuous A)
    (hvar : BoundedVariationOn A Set.univ)
    (L : Set.Iic T → E →L[ℝ] E →L[ℝ] ℝ) (C : ℝ)
    (hL : ∀ u, ‖L u‖ ≤ C) :
    Tendsto (fun n => ∑ k : Fin (p n).count,
      (L ((p n).point k.castSucc)
          ((B ((p n).point k.succ) + A ((p n).point k.succ)) -
            (B ((p n).point k.castSucc) + A ((p n).point k.castSucc)))
          ((B ((p n).point k.succ) + A ((p n).point k.succ)) -
            (B ((p n).point k.castSucc) + A ((p n).point k.castSucc))) -
        L ((p n).point k.castSucc)
          (B ((p n).point k.succ) - B ((p n).point k.castSucc))
          (B ((p n).point k.succ) - B ((p n).point k.castSucc))))
      atTop (𝓝 0) := by
  let b := fun n (k : Fin (p n).count) => B ((p n).point k.succ) - B ((p n).point k.castSucc)
  let a := fun n (k : Fin (p n).count) => A ((p n).point k.succ) - A ((p n).point k.castSucc)
  have hbilin (l : E →L[ℝ] E →L[ℝ] ℝ) (hl : ‖l‖ ≤ C) (x y : E) :
      ‖l (x + y) (x + y) - l x x‖ ≤ C * (2 * ‖x‖ * ‖y‖ + ‖y‖ * ‖y‖) := by
    have he : l (x + y) (x + y) - l x x = l x y + l y x + l y y := by
      simp only [map_add, add_apply]
      ring
    have h₁ : ‖l x y‖ ≤ C * ‖x‖ * ‖y‖ := (l.le_opNorm₂ x y).trans (by gcongr)
    have h₂ : ‖l y x‖ ≤ C * ‖y‖ * ‖x‖ := (l.le_opNorm₂ y x).trans (by gcongr)
    have h₃ : ‖l y y‖ ≤ C * ‖y‖ * ‖y‖ := (l.le_opNorm₂ y y).trans (by gcongr)
    rw [he]
    calc
      _ ≤ (‖l x y‖ + ‖l y x‖) + ‖l y y‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
        (le_refl _))
      _ ≤ (C * ‖x‖ * ‖y‖ + C * ‖y‖ * ‖x‖) + C * ‖y‖ * ‖y‖ :=
        add_le_add (add_le_add h₁ h₂) h₃
      _ = _ := by ring
  have hba := TimePartition.tendsto_sum_norm_mul_norm_of_boundedVariation_provider p hmesh B A hB
    hvar
  have haa := TimePartition.tendsto_sum_norm_mul_norm_of_boundedVariation_provider p hmesh A A hA
    hvar
  have hmajor : Tendsto (fun n => C *
      (2 * (∑ k : Fin (p n).count, ‖b n k‖ * ‖a n k‖) +
        (∑ k : Fin (p n).count, ‖a n k‖ * ‖a n k‖))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, b, a] using
      (tendsto_const_nhds.mul ((hba.const_mul 2).add haa))
  apply squeeze_zero_norm (fun n => ?_) hmajor
  have hinc (k : Fin (p n).count) :
      ((B ((p n).point k.succ) + A ((p n).point k.succ)) -
        (B ((p n).point k.castSucc) + A ((p n).point k.castSucc))) = b n k + a n k := by
    dsimp only [b, a]
    abel
  simp_rw [hinc]
  calc
    _ ≤ ∑ k : Fin (p n).count,
        ‖L ((p n).point k.castSucc) (b n k + a n k) (b n k + a n k) -
          L ((p n).point k.castSucc) (b n k) (b n k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin (p n).count, C * (2 * ‖b n k‖ * ‖a n k‖ + ‖a n k‖ * ‖a n k‖) := by
      apply Finset.sum_le_sum
      intro k _
      exact hbilin _ (hL _) _ _
    _ = _ := by simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_assoc]

/-- The exact time-space Taylor telescope underlying the partition proof
of [BI-3.4a]. The displayed remainder is P15's actual Taylor remainder. -/
theorem C12Function.partition_telescope
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T)
    (p : TimePartition T) (X : Set.Iic T → EuclideanSpace ℝ ι) :
    F.toFun (T : ℝ) (X ⟨T, le_rfl⟩) - F.toFun 0 (X ⟨0, T.val_nonneg⟩) =
      ∑ k : Fin p.count,
        (F.toFun ((p.point k.succ).val : ℝ) (X (p.point k.succ)) -
            F.toFun ((p.point k.castSucc).val : ℝ) (X (p.point k.succ)) +
          F.gradient (p.point k.castSucc) (X (p.point k.castSucc))
            (X (p.point k.succ) - X (p.point k.castSucc)) +
          (1 / 2 : ℝ) * spatialHessian
            ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩
            (p.point k.castSucc) (X (p.point k.castSucc))
            (X (p.point k.succ) - X (p.point k.castSucc))
            (X (p.point k.succ) - X (p.point k.castSucc)) +
          spatialTaylorRemainder
            ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩
            (p.point k.castSucc) (X (p.point k.castSucc))
            (X (p.point k.succ) - X (p.point k.castSucc))) := by
  have hfirst := Fin.sum_univ_succ (fun j : Fin (p.count + 1) =>
    F.toFun ((p.point j).val : ℝ) (X (p.point j)))
  have hlast := Fin.sum_univ_castSucc (fun j : Fin (p.count + 1) =>
    F.toFun ((p.point j).val : ℝ) (X (p.point j)))
  rw [p.first] at hfirst
  rw [p.last] at hlast
  have htel : F.toFun (T : ℝ) (X ⟨T, le_rfl⟩) - F.toFun 0 (X ⟨0, T.val_nonneg⟩) =
      ∑ k : Fin p.count, (F.toFun ((p.point k.succ).val : ℝ) (X (p.point k.succ)) -
        F.toFun ((p.point k.castSucc).val : ℝ) (X (p.point k.castSucc))) := by
    rw [Finset.sum_sub_distrib]
    simp only [NNReal.coe_zero] at hfirst
    linarith only [hfirst, hlast]
  rw [htel]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [C12Function.gradient, spatialTaylorRemainder, spatialHessian]
  rw [show X (p.point k.castSucc) + (X (p.point k.succ) - X (p.point k.castSucc)) =
    X (p.point k.succ) by abel]
  ring

end PathLaws

end
