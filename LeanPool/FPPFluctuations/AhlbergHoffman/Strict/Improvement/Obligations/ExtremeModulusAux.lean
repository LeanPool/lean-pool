/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtremeModulusAuxBasic

/-!
# The uniform modulus at an extreme point (first assertion)

For a norm `μ` on the plane, an extreme point `a` of `{μ ≤ 1}` and a relatively open neighborhood
`U` of `a`
in `S_μ = {μ = 1}`, the quantity `modulus μ a U t` is the supremum of `ν (S_μ ∖ U)` over the
probability
measures `ν` on `S_μ` with barycenter within `t` of `a`. We show that it tends to `0` with `t`.

Let `F = S_μ ∖ U` and `C = conv F`, which is compact and omits `a` by extremality. For `0 < e < 1`,
the compact
set `e C + (1 - e) K` with `K = {μ ≤ 1}` omits `a` and contains the barycenter of every probability
measure on
`S_μ` that gives `F` mass at least `e`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise

namespace AhlbergHoffman.Strict.Improvement.ExtremeModulusAux

/-- The uniform modulus at `a` (the function `ω_U` of Lemma 8.1). -/
noncomputable def modulus (planeMeasurable : MeasurableSpace Plane) (μ : PlaneNorm) (a : Plane)
    (U : Set Plane) (t : ℝ) : ℝ≥0∞ := by
  letI : MeasurableSpace Plane := planeMeasurable
  exact ⨆ (ν : Measure Plane) (_ : IsProbabilityMeasure ν ∧ ν {z : Plane | μ.val z = 1}ᶜ = 0 ∧
    ‖(∫ z, z ∂ν) - a‖ ≤ t), ν ({z : Plane | μ.val z = 1} \ U)

theorem convex_unitBall (μ : PlaneNorm) : Convex ℝ {z : Plane | μ.val z ≤ 1} := by
  intro x hx y hy s t hs ht hst
  have h1 : μ.val (s • x + t • y) ≤ s * μ.val x + t * μ.val y := by
    calc μ.val (s • x + t • y) ≤ μ.val (s • x) + μ.val (t • y) := map_add_le_add _ _ _
      _ = s * μ.val x + t * μ.val y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
          abs_of_nonneg ht]
  change μ.val (s • x + t • y) ≤ 1
  have hx' : μ.val x ≤ 1 := hx
  have hy' : μ.val y ≤ 1 := hy
  nlinarith

theorem isCompact_unitBall (μ : PlaneNorm) : IsCompact {z : Plane | μ.val z ≤ 1} :=
  AhlbergHoffman.Convex.isCompact_unitBall μ.property

theorem isClosed_sphere (μ : PlaneNorm) : IsClosed {z : Plane | μ.val z = 1} :=
  isClosed_eq (AhlbergHoffman.Convex.continuous_seminorm μ.val) continuous_const

theorem sphere_subset_unitBall (μ : PlaneNorm) :
    {z : Plane | μ.val z = 1} ⊆ {z : Plane | μ.val z ≤ 1} := fun _ hz => le_of_eq hz

variable {planeMeasurable : MeasurableSpace Plane}
variable [planeBorel : @BorelSpace Plane inferInstance planeMeasurable]

/-- The identity is integrable for a probability measure carried by a bounded set. -/
theorem integrable_id_of_ae_mem :
    letI : MeasurableSpace Plane := planeMeasurable
    ∀ {ν : Measure Plane} [IsFiniteMeasure ν] {K : Set Plane},
      IsCompact K → (∀ᵐ z ∂ν, z ∈ K) → Integrable (fun z : Plane => z) ν := by
  let _ : MeasurableSpace Plane := planeMeasurable
  intro ν _ K hK hν
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  exact Integrable.of_bound measurable_id.aestronglyMeasurable R (hν.mono fun z hz => hR z hz)

/-- The barycenter of a probability measure on `K` that gives `F ⊆ K` mass at least `e` lies in
`e conv F + (1 - e) K`. -/
theorem barycenter_mem {K F : Set Plane} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (h0 : (0 : Plane) ∈ K) (hFK : F ⊆ K) :
    letI : MeasurableSpace Plane := planeMeasurable
    ∀ (_ : MeasurableSet F) {ν : Measure Plane} [IsProbabilityMeasure ν],
      (∀ᵐ z ∂ν, z ∈ K) → ∀ {e : ℝ}, 0 < e → e < 1 → ENNReal.ofReal e ≤ ν F → IsCompact F →
        ∫ z, z ∂ν ∈ e • convexHull ℝ F + (1 - e) • K := by
  let _ : MeasurableSpace Plane := planeMeasurable
  intro hFm ν _ hν e he0 he1 hF hFc
  have hint : Integrable (fun z : Plane => z) ν :=
    integrable_id_of_ae_mem (planeMeasurable := planeMeasurable) hKc hν
  have hCc : IsCompact (convexHull ℝ F) := isCompact_convexHull hFc
  have hCK : convexHull ℝ F ⊆ K := convexHull_min hFK hKconv
  have hFne : ν F ≠ 0 := by
    intro h
    rw [h] at hF
    exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm hF bot_le)) (not_le.2 he0)
  have hCne : (convexHull ℝ F).Nonempty := (convexHull_nonempty_iff).2 (nonempty_of_measure_ne_zero
  hFne)
  obtain ⟨c, hc, hcF⟩ := setIntegral_mem_smul (convex_convexHull ℝ F) hCc.isClosed hCne
    (measure_ne_top ν F) (ae_restrict_of_forall_mem hFm fun x hx => subset_convexHull ℝ F hx)
    hint.integrableOn
  obtain ⟨k, hk, hkG⟩ := setIntegral_mem_smul hKconv hKc.isClosed ⟨0, h0⟩
    (measure_ne_top ν Fᶜ) (ae_restrict_of_ae hν) hint.integrableOn
  have hsplit := integral_add_compl hFm hint
  set p := ν.real F with hp
  have hq : ν.real Fᶜ = 1 - p := probReal_compl_eq_one_sub hFm
  have hep : e ≤ p := by
    rw [hp, measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν F)).1 hF
  have hp1 : p ≤ 1 := by
    rw [hp]
    exact measureReal_le_one
  have hden : 0 < 1 - e := by linarith
  set α : ℝ := (p - e) / (1 - e) with hα
  set β : ℝ := (1 - p) / (1 - e) with hβ
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hden.le
  have hαβ : α + β = 1 := by
    rw [hα, hβ, ← add_div, show p - e + (1 - p) = 1 - e by ring]
    exact div_self hden.ne'
  have hk' : α • c + β • k ∈ K := hKconv (hCK hc) hk hα0 hβ0 hαβ
  refine ⟨e • c, smul_mem_smul_set hc, (1 - e) • (α • c + β • k), smul_mem_smul_set hk', ?_⟩
  simp only at hcF hkG
  rw [← hsplit, ← hcF, ← hkG, hq]
  have h1 : (1 - e) * α = p - e := by rw [hα]; field_simp
  have h2 : (1 - e) * β = 1 - p := by rw [hβ]; field_simp
  rw [smul_add, smul_smul, smul_smul, h1, h2]
  module

/-- Near the extreme point `a`, a probability measure on the sphere that gives `S_μ ∖ U` mass at
least `e`
cannot have its barycenter. -/
theorem exists_radius (μ : PlaneNorm) (a : Plane)
    (ha : a ∈ Set.extremePoints ℝ {z : Plane | μ.val z ≤ 1})
    (U : Set Plane) (hU : ∃ V : Set Plane, IsOpen V ∧ U = V ∩ {z : Plane | μ.val z = 1})
    (haU : a ∈ U)
    {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    letI : MeasurableSpace Plane := planeMeasurable
    ∃ δ > 0, ∀ ν : Measure Plane, IsProbabilityMeasure ν → ν {z : Plane | μ.val z = 1}ᶜ = 0 →
      ‖(∫ z, z ∂ν) - a‖ < δ → ν ({z : Plane | μ.val z = 1} \ U) < ENNReal.ofReal e := by
  let _ : MeasurableSpace Plane := planeMeasurable
  obtain ⟨V, hV, rfl⟩ := hU
  set K : Set Plane := {z : Plane | μ.val z ≤ 1} with hKdef
  set S : Set Plane := {z : Plane | μ.val z = 1} with hSdef
  set F : Set Plane := S \ (V ∩ S) with hFdef
  have hKc : IsCompact K := isCompact_unitBall μ
  have hKconv : Convex ℝ K := convex_unitBall μ
  have hFeq : F = S ∩ Vᶜ := by
    ext z
    simp only [hFdef, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  have hFclosed : IsClosed F := by
    rw [hFeq]
    exact (isClosed_sphere μ).inter hV.isClosed_compl
  have hFK : F ⊆ K := fun z hz => sphere_subset_unitBall μ hz.1
  have hFc : IsCompact F := hKc.of_isClosed_subset hFclosed hFK
  have hCc : IsCompact (convexHull ℝ F) := isCompact_convexHull hFc
  have hKa : Convex ℝ (K \ {a}) := (hKconv.mem_extremePoints_iff_convex_sdiff.1 ha).2
  have hFKa : F ⊆ K \ {a} := by
    intro z hz
    refine ⟨hFK hz, fun h => hz.2 ?_⟩
    rw [mem_singleton_iff.1 h]
    exact haU
  have hCKa : convexHull ℝ F ⊆ K \ {a} := convexHull_min hFKa hKa
  set W : Set Plane := e • convexHull ℝ F + (1 - e) • K with hWdef
  have hWc : IsCompact W := (hCc.smul e).add (hKc.smul (1 - e))
  have haW : a ∉ W := by
    rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨k, hk, rfl⟩, h⟩
    exact convex_combination_ne hKconv ha (hCKa hc).1 (fun h' => (hCKa hc).2 h') hk he0 he1 h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hWc.isClosed.isOpen_compl a haW
  refine ⟨δ, hδ, fun ν hν hνS hdist => ?_⟩
  have hνK : ∀ᵐ z ∂ν, z ∈ K := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hνS
    exact fun h => hz (sphere_subset_unitBall μ h)
  by_contra hlt
  rw [not_lt] at hlt
  have hFm : MeasurableSet F := hFclosed.measurableSet
  have hmem := barycenter_mem (planeMeasurable := planeMeasurable) hKc hKconv (by simp [hKdef])
    hFK hFm hνK he0 he1 hlt hFc
  have : (∫ z, z ∂ν) ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdist
  exact hball this hmem

theorem exists_real_between {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ENNReal.ofReal e ≤ ε := by
  by_cases h : ε = ∞
  · exact ⟨1 / 2, by norm_num, by norm_num, by rw [h]; exact le_top⟩
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' h
    refine ⟨min (1 / 2) ε.toReal, lt_min (by norm_num) hpos, (min_le_left _ _).trans_lt (by
    norm_num), ?_⟩
    calc ENNReal.ofReal (min (1 / 2) ε.toReal) ≤ ENNReal.ofReal ε.toReal :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ε := ENNReal.ofReal_toReal h

/-- The first assertion of Lemma 8.1: the modulus tends to `0`. -/
theorem tendsto_modulus (μ : PlaneNorm) (a : Plane)
    (ha : a ∈ Set.extremePoints ℝ {z : Plane | μ.val z ≤ 1})
    (U : Set Plane) (hU : ∃ V : Set Plane, IsOpen V ∧ U = V ∩ {z : Plane | μ.val z = 1})
    (haU : a ∈ U) :
    Tendsto (modulus planeMeasurable μ a U) (𝓝[≥] 0) (𝓝 0) := by
  let _ : MeasurableSpace Plane := planeMeasurable
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he0, he1, heε⟩ := exists_real_between hε
  obtain ⟨δ, hδ, h⟩ := exists_radius (planeMeasurable := planeMeasurable) μ a ha U hU haU he0 he1
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht
  refine iSup_le fun ν => iSup_le fun hν => ?_
  exact (h ν hν.1 hν.2.1 (lt_of_le_of_lt hν.2.2 ht)).le.trans heε

end AhlbergHoffman.Strict.Improvement.ExtremeModulusAux
