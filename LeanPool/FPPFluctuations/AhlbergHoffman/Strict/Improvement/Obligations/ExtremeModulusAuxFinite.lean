/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtremeModulusAux

/-!
# Finitely many increments (second assertion)

For increments `z_i` whose sum is close to `N a` and whose norms sum to about `N`, the probability
measure
`∑ (μ(z_i) / S) δ_{z_i / μ(z_i)}` on the sphere has barycenter `(∑ z_i) / S` close to `a`, so its
mass on
`S_μ ∖ U` is at most the modulus. Multiplying by `S ≤ (1 + d₀) N` bounds the norm mass outside `U`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise

namespace AhlbergHoffman.Strict.Improvement.ExtremeModulusAux

variable {planeMeasurable : MeasurableSpace Plane}
variable [planeBorel : @BorelSpace Plane inferInstance planeMeasurable]

/-- The finite combination `∑_{i ∈ T} w_i δ_{x_i}` of point masses. -/
noncomputable def diracSum {ι : Type*} (T : Finset ι) (w : ι → ℝ) (x : ι → Plane) :
    @Measure Plane planeMeasurable := by
  letI : MeasurableSpace Plane := planeMeasurable
  exact ∑ i ∈ T, ENNReal.ofReal (w i) • Measure.dirac (x i)

omit planeBorel in
theorem diracSum_apply {ι : Type*} (T : Finset ι) (w : ι → ℝ) (x : ι → Plane) {A : Set Plane} :
    letI : MeasurableSpace Plane := planeMeasurable
    MeasurableSet A →
      diracSum (planeMeasurable := planeMeasurable) T w x A =
        ∑ i ∈ T, ENNReal.ofReal (w i) * A.indicator 1 (x i) := by
  let _ : MeasurableSpace Plane := planeMeasurable
  intro hA
  unfold diracSum
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]

omit planeBorel in
theorem diracSum_univ {ι : Type*} (T : Finset ι) (w : ι → ℝ) (x : ι → Plane)
    (hw0 : ∀ i ∈ T, 0 ≤ w i) (hw : ∑ i ∈ T, w i = 1) :
    diracSum (planeMeasurable := planeMeasurable) T w x univ = 1 := by
  let _ : MeasurableSpace Plane := planeMeasurable
  rw [diracSum_apply T w x MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw0, hw, ENNReal.ofReal_one]

theorem integral_diracSum {ι : Type*} (T : Finset ι) (w : ι → ℝ) (x : ι → Plane)
    (hw0 : ∀ i ∈ T, 0 ≤ w i) :
    letI : MeasurableSpace Plane := planeMeasurable
    ∫ z, z ∂(diracSum (planeMeasurable := planeMeasurable) T w x) = ∑ i ∈ T, w i • x i := by
  let _ : MeasurableSpace Plane := planeMeasurable
  unfold diracSum
  rw [integral_finsetSum_measure
    (fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 i hi)]

/-- The second assertion of Lemma 8.1. -/
theorem sum_bound (μ : PlaneNorm) (a : Plane) (U : Set Plane)
    (hU : ∃ V : Set Plane, IsOpen V ∧ U = V ∩ {z : Plane | μ.val z = 1})
    (N d₀ : ℝ) (hN : 0 < N) (hd0 : 0 ≤ d₀) (hd1 : d₀ < 1 / 2) (m : ℕ) (z : Fin m → Plane)
    (h1 : ‖(∑ i, z i) - N • a‖ ≤ d₀ * N) (h2 : |(∑ i, μ.val (z i)) - N| ≤ d₀ * N) :
    letI : DecidablePred (fun i => z i ≠ 0 ∧ (μ.val (z i))⁻¹ • z i ∉ U) := Classical.decPred _
    ENNReal.ofReal
        (∑ i ∈ Finset.univ.filter (fun i => z i ≠ 0 ∧ (μ.val (z i))⁻¹ • z i ∉ U), μ.val (z i)) ≤
      ENNReal.ofReal ((1 + d₀) * N) * modulus planeMeasurable μ a U (2 * (1 + ‖a‖) * d₀) := by
  let _ : MeasurableSpace Plane := planeMeasurable
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin m → Plane, ∀ i, x i = (μ.val (z i))⁻¹ • z i := ⟨_, fun _ => rfl⟩
  simp only [← hx]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ i, μ.val (z i) := ⟨_, rfl⟩
  rw [← hσ] at h2
  set T : Finset (Fin m) := Finset.univ.filter (fun i => z i ≠ 0) with hT
  have hpos : ∀ i, z i ≠ 0 → 0 < μ.val (z i) := fun i hi =>
    AhlbergHoffman.Convex.pos_of_ne_zero μ.property hi
  have hσT : σ = ∑ i ∈ T, μ.val (z i) := by
    rw [hσ, hT, Finset.sum_filter_of_ne]
    intro i _ hi h0
    exact hi (by rw [h0, map_zero])
  have hσlow : (1 - d₀) * N ≤ σ := by linarith [(abs_le.1 h2).1]
  have hσup : σ ≤ (1 + d₀) * N := by linarith [(abs_le.1 h2).2]
  have hσhalf : N ≤ 2 * σ := by nlinarith [mul_nonneg hN.le (sub_nonneg.2 hd1.le)]
  have hσpos : 0 < σ := by linarith
  -- the measure
  have hw0 : ∀ i ∈ T, 0 ≤ μ.val (z i) / σ := fun i _ => div_nonneg (apply_nonneg _ _) hσpos.le
  have hwsum : ∑ i ∈ T, μ.val (z i) / σ = 1 := by
    rw [← Finset.sum_div, ← hσT, div_self hσpos.ne']
  have hxS : ∀ i ∈ T, x i ∈ {z : Plane | μ.val z = 1} := by
    intro i hi
    have hz : z i ≠ 0 := (Finset.mem_filter.1 hi).2
    change μ.val (x i) = 1
    rw [hx, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (hpos i hz),
      inv_mul_cancel₀ (hpos i hz).ne']
  set ν : Measure Plane := diracSum T (fun i => μ.val (z i) / σ) x with hν
  have hνprob : IsProbabilityMeasure ν := ⟨diracSum_univ T _ x hw0 hwsum⟩
  have hνS : ν {z : Plane | μ.val z = 1}ᶜ = 0 := by
    rw [hν, diracSum_apply _ _ _ (isClosed_sphere μ).measurableSet.compl]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [indicator_of_notMem (Set.notMem_compl_iff.2 (hxS i hi)), mul_zero]
  have hbary : ∫ z, z ∂ν = σ⁻¹ • ∑ i, z i := by
    rw [hν, integral_diracSum T _ x hw0]
    have : ∀ i ∈ T, (μ.val (z i) / σ) • x i = σ⁻¹ • z i := by
      intro i hi
      have hz : z i ≠ 0 := (Finset.mem_filter.1 hi).2
      rw [hx, smul_smul]
      congr 1
      field_simp [(hpos i hz).ne']
    rw [Finset.sum_congr rfl this, ← Finset.smul_sum, hT, Finset.sum_filter_of_ne]
    intro i _ hi
    exact hi
  have hdist : ‖(∫ z, z ∂ν) - a‖ ≤ 2 * (1 + ‖a‖) * d₀ := by
    rw [hbary]
    have e1 : σ⁻¹ • (∑ i, z i) - a = σ⁻¹ • ((∑ i, z i) - σ • a) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hσpos.ne', one_smul]
    have e2 : (∑ i, z i) - σ • a = ((∑ i, z i) - N • a) + (N - σ) • a := by
      module
    have e3 : ‖(∑ i, z i) - σ • a‖ ≤ d₀ * N * (1 + ‖a‖) := by
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      nlinarith [norm_nonneg a, (abs_nonneg (σ - N)), mul_le_mul_of_nonneg_right h2 (norm_nonneg a)]
    rw [e1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσpos]
    calc σ⁻¹ * ‖(∑ i, z i) - σ • a‖ ≤ σ⁻¹ * (d₀ * N * (1 + ‖a‖)) :=
          mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 hσpos.le)
      _ = (σ⁻¹ * N) * (d₀ * (1 + ‖a‖)) := by ring
      _ ≤ 2 * (d₀ * (1 + ‖a‖)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hd0 (by positivity))
          rw [inv_mul_le_iff₀ hσpos]
          linarith
      _ = 2 * (1 + ‖a‖) * d₀ := by ring
  have hmass :
      ν ({z : Plane | μ.val z = 1} \ U) ≤ modulus planeMeasurable μ a U (2 * (1 + ‖a‖) * d₀) :=
    le_iSup₂_of_le ν ⟨hνprob, hνS, hdist⟩ le_rfl
  -- the mass of `ν` on `S_μ ∖ U`
  have hFm : MeasurableSet ({z : Plane | μ.val z = 1} \ U) := by
    obtain ⟨V, hV, rfl⟩ := hU
    have : {z : Plane | μ.val z = 1} \ (V ∩ {z : Plane | μ.val z = 1}) =
        {z : Plane | μ.val z = 1} ∩ Vᶜ := by
      ext z
      simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
      tauto
    rw [this]
    exact ((isClosed_sphere μ).inter hV.isClosed_compl).measurableSet
  have hνF : ν ({z : Plane | μ.val z = 1} \ U) =
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => z i ≠ 0 ∧ x i ∉ U), μ.val (z i) / σ) := by
    rw [hν, diracSum_apply _ _ _ hFm]
    have hfilt : Finset.univ.filter (fun i => z i ≠ 0 ∧ x i ∉ U) = T.filter (fun i => x i ∉ U) := by
      rw [hT, Finset.filter_filter]
    have step : ∑ i ∈ T, ENNReal.ofReal (μ.val (z i) / σ) *
          ({z : Plane | μ.val z = 1} \ U).indicator 1 (x i) =
        ∑ i ∈ T, if x i ∉ U then ENNReal.ofReal (μ.val (z i) / σ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hU' : x i ∈ U
      · simp [hU']
      · have hmem : x i ∈ ({z : Plane | μ.val z = 1} \ U) := ⟨hxS i hi, hU'⟩
        simp [hU', indicator_of_mem hmem]
    rw [step, ← Finset.sum_filter, ← hfilt, ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact div_nonneg (apply_nonneg _ _) hσpos.le
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => z i ≠ 0 ∧ x i ∉ U), μ.val (z i) =
      σ * ∑ i ∈ Finset.univ.filter (fun i => z i ≠ 0 ∧ x i ∉ U), μ.val (z i) / σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => z i ≠ 0 ∧ x i ∉ U), μ.val (z i) / σ :=
    Finset.sum_nonneg fun i _ => div_nonneg (apply_nonneg _ _) hσpos.le
  rw [hsum, ENNReal.ofReal_mul hσpos.le, ← hνF]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hσup) hmass

end AhlbergHoffman.Strict.Improvement.ExtremeModulusAux
