/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BK.Quantile
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.WeightedBK.Config
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Weighted BK on a finite edge set, including atomic laws

Uniform quantiles are rounded up using finitely many independent fair bits. Strict witness
inequalities persist at every sufficiently fine precision almost surely. The increasing union of
the eventual intersections is the set version of the Fatou step.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BK

open AhlbergHoffman.BK R413.WeightedBK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

/-- The quantile configuration associated with independent uniforms. -/
def quantileConfig (ω : ι → ℝ≥0) : ι → ℝ≥0 := fun e => quantile F (ω e)

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure F] in
theorem measurable_quantileConfig : Measurable (quantileConfig (ι := ι) F) :=
  measurable_pi_iff.2 fun e => measurable_quantile.comp (measurable_pi_apply e)

omit [DecidableEq ι] in
theorem map_quantileConfig :
    (Measure.pi fun _ : ι => uniformLaw).map (quantileConfig F) =
      Measure.pi (fun _ : ι => F) := by
  unfold quantileConfig
  rw [Measure.pi_map_pi (fun _ => measurable_quantile.aemeasurable)]
  simp_rw [map_quantile_uniformLaw]

/-- The strict event tested on the upper dyadic quantiles. The top bin is
excluded, as is the irrelevant value of the quantile at one. -/
def quantileBitEv (r : ℕ) (Wt : Finset (Finset ι × ℝ)) : Set (ι × Fin r → Bool) :=
  {β | ∃ p ∈ Wt,
    (∀ e ∈ p.1, valB (fun i => β (e, i)) + 1 < 2 ^ r ∧
      theta uniformLaw r (valB (fun i => β (e, i)) + 1) < 1) ∧
    ∑ e ∈ p.1, (quantile F (theta uniformLaw r
      (valB (fun i => β (e, i)) + 1)) : ℝ) < p.2}

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure F] in
theorem isLowerSet_quantileBitEv (r : ℕ) (Wt : Finset (Finset ι × ℝ)) :
    IsLowerSet (quantileBitEv F r Wt) := by
  rintro β β' hle ⟨p, hp, htop, hsum⟩
  have hv : ∀ e, valB (fun i => β' (e, i)) ≤ valB (fun i => β (e, i)) :=
    fun e => valB_mono fun i => hle (e, i)
  have ht : ∀ e ∈ p.1, theta uniformLaw r (valB (fun i => β' (e, i)) + 1) ≤
      theta uniformLaw r (valB (fun i => β (e, i)) + 1) := fun e he =>
    theta_le_theta uniformLaw_singleton (Nat.succ_pos _)
      (Nat.add_le_add_right (hv e) 1) (htop e he).1
  refine ⟨p, hp, fun e he => ⟨(Nat.add_le_add_right (hv e) 1).trans_lt
    (htop e he).1, (ht e he).trans_lt (htop e he).2⟩, ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum fun e he => ?_) hsum
  exact NNReal.coe_le_coe.2 (monotoneOn_quantile
    ((ht e he).trans_lt (htop e he).2) (htop e he).2 (ht e he))

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure F] in
theorem preimage_quantileBitEv_subset (r : ℕ) (Wt : Finset (Finset ι × ℝ)) :
    bitsMap uniformLaw r ⁻¹' quantileBitEv F r Wt ⊆
      quantileConfig F ⁻¹' pathEv Wt := by
  rintro ω ⟨p, hp, htop, hsum⟩
  have hv : ∀ e, valB (fun i => bitsMap uniformLaw r ω (e, i)) = bin uniformLaw r (ω e) :=
    fun e => valB_bitsT r (ω e)
  simp_rw [hv] at htop hsum
  refine ⟨p, hp, lt_of_le_of_lt (Finset.sum_le_sum fun e he => ?_) hsum⟩
  have hle := le_theta_bin uniformLaw_singleton (htop e he).1
  exact NNReal.coe_le_coe.2 (monotoneOn_quantile
    (hle.trans_lt (htop e he).2) (htop e he).2 hle)

/-- Disjoint witnesses after rounding all uniform parameters upwards. -/
def quantileRoundEv (r : ℕ) {q : ℕ} (Wt : Fin q → Finset (Finset ι × ℝ)) :
    Set (ι → ℝ≥0) :=
  {ω | ∃ w : Fin q → Finset ι × ℝ, (∀ k, w k ∈ Wt k) ∧
    Pairwise (fun k l => Disjoint (w k).1 (w l).1) ∧
    ∀ k, (∀ e ∈ (w k).1, bin uniformLaw r (ω e) + 1 < 2 ^ r ∧
      theta uniformLaw r (bin uniformLaw r (ω e) + 1) < 1) ∧
      ∑ e ∈ (w k).1, (quantile F
        (theta uniformLaw r (bin uniformLaw r (ω e) + 1)) : ℝ) < (w k).2}

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure F] in
theorem quantileRoundEv_subset (r : ℕ) {q : ℕ} (Wt : Fin q → Finset (Finset ι × ℝ)) :
    quantileRoundEv F r Wt ⊆ bitsMap uniformLaw r ⁻¹'
      disjointOccFamily (fun k => quantileBitEv F r (Wt k)) := by
  rintro ω ⟨w, hw, hd, hr⟩
  refine ⟨fun k => (w k).1 ×ˢ Finset.univ, fun k l hkl =>
    Finset.disjoint_product.2 (Or.inl (hd hkl)), fun k β' hβ' => ?_⟩
  have hv : ∀ e ∈ (w k).1, valB (fun i => β' (e, i)) = bin uniformLaw r (ω e) := by
    intro e he
    have heq : (fun i => β' (e, i)) = bitsT uniformLaw r (ω e) := by
      funext i
      exact hβ' (e, i) (Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩)
    rw [heq, valB_bitsT]
  refine ⟨w k, hw k, fun e he => (hv e he) ▸ (hr k).1 e he, ?_⟩
  rw [Finset.sum_congr rfl fun e he => by rw [hv e he]]
  exact (hr k).2

omit [IsProbabilityMeasure F] [DecidableEq ι] in
theorem measure_quantileRoundEv_le (r : ℕ) {q : ℕ}
    (Wt : Fin q → Finset (Finset ι × ℝ)) :
    Measure.pi (fun _ : ι => uniformLaw) (quantileRoundEv F r Wt) ≤
      ∏ k, Measure.pi (fun _ : ι => uniformLaw) (quantileConfig F ⁻¹' pathEv (Wt k)) := by
  have hm : ∀ S : Set (ι × Fin r → Bool), MeasurableSet S := fun S => S.toFinite.measurableSet
  calc Measure.pi (fun _ : ι => uniformLaw) (quantileRoundEv F r Wt)
      ≤ Measure.pi (fun _ : ι => uniformLaw)
        (bitsMap uniformLaw r ⁻¹' disjointOccFamily (fun k => quantileBitEv F r (Wt k))) :=
          measure_mono (quantileRoundEv_subset F r Wt)
    _ = bernoulliPi (fun _ : ι × Fin r => half)
        (disjointOccFamily (fun k => quantileBitEv F r (Wt k))) := by
      rw [← map_bitsMap_eq_bernoulliPi uniformLaw_singleton r,
        Measure.map_apply (measurable_bitsMap uniformLaw_singleton r) (hm _)]
    _ ≤ ∏ k, bernoulliPi (fun _ : ι × Fin r => half) (quantileBitEv F r (Wt k)) :=
      measure_disjointOccFamily_le_of_isLowerSet _ _ fun k => isLowerSet_quantileBitEv F r (Wt k)
    _ = ∏ k, Measure.pi (fun _ : ι => uniformLaw)
        (bitsMap uniformLaw r ⁻¹' quantileBitEv F r (Wt k)) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← map_bitsMap_eq_bernoulliPi uniformLaw_singleton r,
        Measure.map_apply (measurable_bitsMap uniformLaw_singleton r) (hm _)]
    _ ≤ ∏ k, Measure.pi (fun _ : ι => uniformLaw) (quantileConfig F ⁻¹' pathEv (Wt k)) :=
      Finset.prod_le_prod fun k _ => measure_mono (preimage_quantileBitEv_subset F r (Wt k))

/-- Upper dyadic rounding converges at every good uniform parameter. -/
theorem tendsto_uniform_round {u : ℝ≥0} (hu : u ∈ goodSet uniformLaw) :
    Tendsto (fun r => theta uniformLaw r (bin uniformLaw r u + 1)) atTop (𝓝 u) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_theta_bin_le uniformLaw_singleton hu
      (show (0 : ℝ≥0) < 1 by norm_num)] with r hr
    exact ha.trans_le (le_theta_bin uniformLaw_singleton hr.1)
  · intro a ha
    obtain ⟨δ, hδ, hδa⟩ := exists_between ha
    have hpos : 0 < δ - u := tsub_pos_iff_lt.2 hδ
    filter_upwards [eventually_theta_bin_le uniformLaw_singleton hu hpos] with r hr
    exact hr.2.trans_lt (by simpa only [add_tsub_cancel_of_le hδ.le] using hδa)

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure F] in
theorem eventually_quantile_round {ω : ι → ℝ≥0}
    (hg : ∀ e, ω e ∈ goodSet uniformLaw ∧ ω e < 1 ∧ ContinuousAt (quantile F) (ω e))
    {W : Finset ι} {β : ℝ} (hs : ∑ e ∈ W, (quantile F (ω e) : ℝ) < β) :
    ∀ᶠ r in atTop,
      (∀ e ∈ W, bin uniformLaw r (ω e) + 1 < 2 ^ r ∧
        theta uniformLaw r (bin uniformLaw r (ω e) + 1) < 1) ∧
      ∑ e ∈ W, (quantile F (theta uniformLaw r (bin uniformLaw r (ω e) + 1)) : ℝ) < β := by
  have hc e := tendsto_uniform_round (hg e).1
  have hs' : Tendsto (fun r => ∑ e ∈ W,
      (quantile F (theta uniformLaw r (bin uniformLaw r (ω e) + 1)) : ℝ)) atTop
      (𝓝 (∑ e ∈ W, (quantile F (ω e) : ℝ))) :=
    tendsto_finsetSum _ fun e _ => NNReal.continuous_coe.continuousAt.tendsto.comp
      ((hg e).2.2.tendsto.comp (hc e))
  have he : ∀ᶠ r in atTop, ∀ e ∈ W,
      bin uniformLaw r (ω e) + 1 < 2 ^ r ∧
        theta uniformLaw r (bin uniformLaw r (ω e) + 1) < 1 := by
    apply (eventually_all_finset W).2
    intro e _
    filter_upwards [eventually_theta_bin_le uniformLaw_singleton (hg e).1
      (show (0 : ℝ≥0) < 1 by norm_num), (hc e).eventually (gt_mem_nhds (hg e).2.1)] with r hr ht
    exact ⟨hr.1, ht⟩
  exact he.and (hs'.eventually (gt_mem_nhds hs))

omit [Fintype ι] [DecidableEq ι] in
/-- Strict finite-witness disjoint occurrence is an open event. -/
theorem isOpen_disjEv {q : ℕ} (Wt : Fin q → Finset (Finset ι × ℝ)) :
    IsOpen (disjEv Wt) := by
  have heq : disjEv Wt = ⋃ w : Fin q → Finset ι × ℝ,
      ⋃ (_ : ∀ k, w k ∈ Wt k),
      ⋃ (_ : Pairwise (fun k l => Disjoint (w k).1 (w l).1)),
      ⋂ k, {ω : ι → ℝ≥0 | ∑ e ∈ (w k).1, (ω e : ℝ) < (w k).2} := by
    ext ω
    simp only [disjEv, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨w, hw, hd, hs⟩
      exact ⟨w, hw, hd, hs⟩
    · rintro ⟨w, hw, hd, hs⟩
      exact ⟨w, hw, hd, hs⟩
  rw [heq]
  refine isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iInter_of_finite fun k => isOpen_lt ?_ continuous_const
  exact continuous_finsetSum _ fun e _ => NNReal.continuous_coe.comp (continuous_apply e)

omit [DecidableEq ι] in
/-- Weighted BK for a finite product of arbitrary probability laws on weights. -/
theorem measure_disjEv_le {q : ℕ} (Wt : Fin q → Finset (Finset ι × ℝ)) :
    Measure.pi (fun _ : ι => F) (disjEv Wt) ≤
      ∏ k, Measure.pi (fun _ : ι => F) (pathEv (Wt k)) := by
  let Q := Measure.pi (fun _ : ι => uniformLaw)
  let S : Set (ι → ℝ≥0) := {ω | ∀ e, ω e ∈ goodSet uniformLaw ∧
    ω e < 1 ∧ ContinuousAt (quantile F) (ω e)}
  have hgood : ∀ᵐ ω ∂Q, ω ∈ S := by
    apply ae_all_iff.2
    intro e
    have hg : ∀ᵐ u ∂uniformLaw, u ∈ goodSet uniformLaw := by
      exact ae_iff.2 (measure_compl_goodSet uniformLaw_singleton)
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => uniformLaw) (i := e)).eventually
      (hg.and (uniformLaw_ae_lt_one.and ae_continuousAt_quantile))
  have hsub : (quantileConfig F ⁻¹' disjEv Wt) ∩ S ⊆
      ⋃ R : ℕ, ⋂ r ≥ R, quantileRoundEv F r Wt := by
    rintro ω ⟨⟨w, hw, hd, hs⟩, hg⟩
    have he : ∀ᶠ r in atTop, ∀ k,
        (∀ e ∈ (w k).1, bin uniformLaw r (ω e) + 1 < 2 ^ r ∧
          theta uniformLaw r (bin uniformLaw r (ω e) + 1) < 1) ∧
        ∑ e ∈ (w k).1, (quantile F
          (theta uniformLaw r (bin uniformLaw r (ω e) + 1)) : ℝ) < (w k).2 :=
      eventually_all.2 fun k => eventually_quantile_round F hg (hs k)
    obtain ⟨R, hR⟩ := eventually_atTop.1 he
    exact mem_iUnion.2 ⟨R, mem_iInter₂.2 fun r hr => ⟨w, hw, hd, hR r hr⟩⟩
  have hm : Monotone fun R : ℕ => ⋂ r ≥ R, quantileRoundEv F r Wt := by
    intro R R' hRR'
    exact biInter_mono (s := Set.Ici R') (s' := Set.Ici R)
      (fun r hr => hRR'.trans (show R' ≤ r from hr)) fun _ _ => le_rfl
  calc Measure.pi (fun _ : ι => F) (disjEv Wt)
      = Q (quantileConfig F ⁻¹' disjEv Wt) := by
        rw [← map_quantileConfig F,
          Measure.map_apply (measurable_quantileConfig F) (isOpen_disjEv Wt).measurableSet]
    _ = Q ((quantileConfig F ⁻¹' disjEv Wt) ∩ S) := by
        apply measure_congr
        filter_upwards [hgood] with ω hω
        exact (and_iff_left hω).symm
    _ ≤ Q (⋃ R : ℕ, ⋂ r ≥ R, quantileRoundEv F r Wt) := measure_mono hsub
    _ = ⨆ R : ℕ, Q (⋂ r ≥ R, quantileRoundEv F r Wt) := hm.measure_iUnion
    _ ≤ ∏ k, Q (quantileConfig F ⁻¹' pathEv (Wt k)) := iSup_le fun R =>
        (measure_mono (biInter_subset_of_mem (s := Set.Ici R) (le_refl R))).trans
          (measure_quantileRoundEv_le F R Wt)
    _ = ∏ k, Measure.pi (fun _ : ι => F) (pathEv (Wt k)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← map_quantileConfig F, Measure.map_apply (measurable_quantileConfig F)
          (R413.measurableSet_pathEv (Wt k))]

end AhlbergHoffman.Strict.BK
