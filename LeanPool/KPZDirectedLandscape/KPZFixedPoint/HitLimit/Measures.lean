/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.DiscreteHit
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.GaussianHit
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.Floor

/-!
# Measurable packed and Gaussian first-hit laws

Restricting the joint law to successful hits gives the pushforward on the
anchor, hit time and hit height.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Push forward the starting-height and walk measure on the event where a hit occurs. -/
noncomputable def hitPointMeasure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (H : ℝ → Ω → Option (ℝ × ℝ)) : Measure HitPoint :=
  ((volume.prod ν).restrict {p | (H p.1 p.2).isSome}).map
    (fun p => (p.1, (H p.1 p.2).getD (0, 0)))

/-- The measure of hitting points for the packed discrete walk. -/
noncomputable def packedHitMeasure {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) : Measure HitPoint :=
  hitPointMeasure (geometricSteps (TASEP.packedSites h ε).card) (packedFirstHit h ε)

/-- The measure of hitting points for the Gaussian walk on the reflected wedge. -/
noncomputable def continuumHitMeasure {k : ℕ} (h : TASEP.PackedWedge k) : Measure HitPoint :=
  let g := packedReflectionWedge h (h.time 0)
  hitPointMeasure (gridGaussian g.sites) (rootLeftFirstHit g)

private theorem measurable_hitByFilter {Ω ι β : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace β] (P : ι → Ω → Prop) [∀ i p, Decidable (P i p)]
    (hP : ∀ i, MeasurableSet {p | P i p}) (G : Finset ι → Ω → β)
    (hG : ∀ s, Measurable (G s)) :
    Measurable (fun p => G (Finset.univ.filter fun i => P i p) p) := by
  classical
  intro u hu
  have hfiber (s : Finset ι) :
      {p | (Finset.univ.filter fun i => P i p) = s} =
        ⋂ i : ι, {p | P i p ↔ i ∈ s} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hmeas (s : Finset ι) : MeasurableSet {p | (Finset.univ.filter fun i => P i p) = s} := by
    rw [hfiber]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ s
    · simpa only [hi, iff_true] using hP i
    · simpa only [hi, iff_false, compl_ofPred] using (hP i).compl
  have heq : (fun p => G (Finset.univ.filter fun i => P i p) p) ⁻¹' u =
      ⋃ s : Finset ι, {p | (Finset.univ.filter fun i => P i p) = s} ∩ (G s ⁻¹' u) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp => ⟨_, rfl, hp⟩, fun ⟨s, hs, hp⟩ => hs.symm ▸ hp⟩
  rw [heq]
  exact MeasurableSet.iUnion fun s => (hmeas s).inter (hG s hu)

/-- Measurable outputs built from the cemetery and finitely many possible hit labels. -/
theorem measurable_packedFirstHit_output {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) {β : Type*} [MeasurableSpace β]
    (G : HitPoint → β) (hG : Measurable G) (b : β) :
    Measurable (fun p : ℝ × (Fin (TASEP.packedSites h ε).card → ℕ) =>
      ((packedFirstHit h ε p.1 p.2).map (fun q => G (p.1, q))).getD b) := by
  classical
  let Y (d : Fin (TASEP.packedSites h ε).card)
      (p : ℝ × (Fin (TASEP.packedSites h ε).card → ℕ)) :=
    discreteWalkPosition p.2 (packedStart h ε p.1) d.val
  have hY (d : Fin (TASEP.packedSites h ε).card) : Measurable (Y d) := by
    apply Measurable.sub
    · exact measurable_const.sub
        (measurable_fst.div_const _).floor
    · apply Finset.measurable_sum
      intro j _
      split_ifs
      · exact ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp
          ((measurable_pi_apply j).comp measurable_snd)).add measurable_const
      · exact measurable_const
  let P (d : Fin (TASEP.packedSites h ε).card)
      (p : ℝ × (Fin (TASEP.packedSites h ε).card → ℕ)) :=
    (TASEP.configOfSites (TASEP.packedSites h ε)).val d < Y d p
  let Q (d : Fin (TASEP.packedSites h ε).card)
      (p : ℝ × (Fin (TASEP.packedSites h ε).card → ℕ)) : ℝ × ℝ :=
    (ε.val * d.val, Real.sqrt ε.val *
      ((packedAnchor h ε - Y d p - 2 * (d.val : ℤ) : ℤ) : ℝ))
  have hQ (d : Fin (TASEP.packedSites h ε).card) : Measurable (Q d) :=
    measurable_const.prodMk
      (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
        ((measurable_const.sub (hY d)).sub_const _)).const_mul _)
  let A (s : Finset (Fin (TASEP.packedSites h ε).card)) p :=
    (((s.sort (· ≤ ·)).head?).map (fun d => G (p.1, Q d p))).getD b
  suffices hh : Measurable (fun p => A (Finset.univ.filter fun d => P d p) p) by
    simpa only [packedFirstHit, A, P, Q, Y, Option.map_map, Function.comp_def] using hh
  apply measurable_hitByFilter P (fun d => measurableSet_lt measurable_const (hY d)) A
  intro s
  unfold A
  cases (s.sort (· ≤ ·)).head? with
  | none => exact measurable_const
  | some d => exact hG.comp (measurable_fst.prodMk (hQ d))

theorem measurable_rootLeftFirstHit_output (h : FiniteWedge)
    {β : Type*} [MeasurableSpace β] (G : HitPoint → β) (hG : Measurable G) (b : β) :
    Measurable (fun p : ℝ × (h.sites → ℝ) =>
      ((rootLeftFirstHit h p.1 p.2).map (fun q => G (p.1, q))).getD b) := by
  classical
  let X (d : h.sites) (p : ℝ × (h.sites → ℝ)) := p.1 + gridBrownian h.sites p.2 d
  have hX (d : h.sites) : Measurable (X d) := by
    apply measurable_fst.add
    unfold gridBrownian
    apply Finset.measurable_sum
    intro j _
    split_ifs
    · exact (measurable_pi_apply j).comp measurable_snd
    · exact measurable_const
  let P (d : h.sites) (p : ℝ × (h.sites → ℝ)) := d.val ≤ 0 ∧ X d p ≤ h.height d
  let A (s : Finset h.sites) p :=
    (((s.sort (· ≥ ·)).head?).map (fun d => G (p.1, (-d.val, X d p)))).getD b
  suffices hh : Measurable (fun p => A (Finset.univ.filter fun d => P d p) p) by
    simpa only [rootLeftFirstHit, A, P, X, Option.map_map, Function.comp_def] using hh
  refine measurable_hitByFilter P ?_ A ?_
  · intro d
    by_cases hd : d.val ≤ 0
    · simpa only [P, hd, true_and] using measurableSet_le (hX d) measurable_const
    · simp [P, hd]
  · intro s
    unfold A
    cases (s.sort (· ≥ ·)).head? with
    | none => exact measurable_const
    | some d => exact hG.comp (measurable_fst.prodMk (measurable_const.prodMk (hX d)))

theorem measurable_rootLeftFirstHit_testAt (h : FiniteWedge) (z : ℝ)
    (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Measurable (fun w : h.sites → ℝ => ((rootLeftFirstHit h z w).map F).getD 0) := by
  let G (p : HitPoint) := F p.2
  have hG : Measurable G := by
    change Measurable (F ∘ (Prod.snd : HitPoint → ℝ × ℝ))
    exact F.continuous.measurable.comp measurable_snd
  let f (w : h.sites → ℝ) : ℝ × (h.sites → ℝ) := (z, w)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  let R (p : ℝ × (h.sites → ℝ)) :=
    ((rootLeftFirstHit h p.1 p.2).map (fun q => G (p.1, q))).getD (0 : ℝ)
  have hR : Measurable R := measurable_rootLeftFirstHit_output h G hG 0
  change Measurable (R ∘ f)
  exact hR.comp hf

/-- The anchor projection of the compact support bounds all test rewards. -/
theorem norm_hitOutput_le {Ω : Type*} (H : ℝ → Ω → Option (ℝ × ℝ))
    (F : BoundedContinuousFunction HitPoint ℝ) (z : ℝ) (w : Ω) :
    ‖((H z w).map (fun q => F (z, q))).getD 0‖ ≤
      (Prod.fst '' tsupport F).indicator (fun _ => ‖F‖) z := by
  cases hh : H z w with
  | none =>
    simp only [Option.map_none, Option.getD_none, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => norm_nonneg F) z
  | some q =>
    simp only [Option.map_some, Option.getD_some]
    by_cases hz : z ∈ Prod.fst '' tsupport F
    · rw [Set.indicator_of_mem hz]
      exact F.norm_coe_le_norm _
    · rw [Set.indicator_of_notMem hz]
      have hzero : F (z, q) = 0 := by
        by_contra hn
        exact hz ⟨(z, q), subset_tsupport _ hn, rfl⟩
      simp only [hzero, norm_zero, le_refl]

theorem integrable_hitOutput {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (H : ℝ → Ω → Option (ℝ × ℝ))
    (F : BoundedContinuousFunction HitPoint ℝ) (hF : HasCompactSupport F)
    (hG : Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => F (p.1, q))).getD 0)) :
    Integrable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => F (p.1, q))).getD 0)
      (volume.prod ν) := by
  let K := Prod.fst '' tsupport F
  have hK : IsCompact K := hF.image continuous_fst
  have hi : IntegrableOn (fun _ : ℝ × Ω => ‖F‖) (K ×ˢ univ) (volume.prod ν) :=
    integrableOn_const (by rw [Measure.prod_prod, measure_univ, mul_one]; exact hK.measure_ne_top)
  apply (hi.integrable_indicator (hK.measurableSet.prod MeasurableSet.univ)).mono'
    hG.aestronglyMeasurable
  filter_upwards with p
  have he : (K ×ˢ (univ : Set Ω)).indicator (fun _ => ‖F‖) p =
      K.indicator (fun _ => ‖F‖) p.1 := by
    by_cases hp : p.1 ∈ K
    · rw [indicator_of_mem (show p ∈ K ×ˢ univ from ⟨hp, mem_univ _⟩),
        indicator_of_mem hp]
    · rw [indicator_of_notMem (show p ∉ K ×ˢ univ from fun hm => hp hm.1),
        indicator_of_notMem hp]
  rw [he]
  exact norm_hitOutput_le H F p.1 p.2

theorem integral_hitPointMeasure_eq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : ∀ {β : Type} [MeasurableSpace β] (G : HitPoint → β), Measurable G →
      ∀ b : β, Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => G (p.1, q))).getD b))
    (F : BoundedContinuousFunction HitPoint ℝ) (hF : HasCompactSupport F) :
    (∫ p, F p ∂hitPointMeasure ν H) =
      ∫ z, ∫ w, ((H z w).map (fun q => F (z, q))).getD 0 ∂ν := by
  let s : Set (ℝ × Ω) := {p | (H p.1 p.2).isSome}
  let f (p : ℝ × Ω) : HitPoint := (p.1, (H p.1 p.2).getD (0, 0))
  have hs : MeasurableSet s := by
    have hg := hH (fun _ => (1 : ℝ)) measurable_const 0 (measurableSet_singleton 1)
    convert hg using 1
    ext p
    cases hp : H p.1 p.2 <;> simp [s, hp]
  have hf : Measurable f := by
    apply measurable_fst.prodMk
    have he : (fun p : ℝ × Ω => (H p.1 p.2).getD (0, 0)) =
        (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => (p.1, q).2)).getD (0, 0)) := by
      funext p
      cases H p.1 p.2 <;> rfl
    rw [he]
    exact hH Prod.snd measurable_snd (0, 0)
  change (∫ p, F p ∂((volume.prod ν).restrict s).map f) = _
  rw [integral_map hf.aemeasurable F.continuous.measurable.aestronglyMeasurable,
    ← integral_indicator hs]
  have he : s.indicator (fun p => F (f p)) =
      (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => F (p.1, q))).getD 0) := by
    funext p
    cases hp : H p.1 p.2 <;> simp [s, f, hp]
  rw [he, integral_prod]
  exact integrable_hitOutput ν H F hF (hH F F.continuous.measurable 0)

theorem packed_probability_integral_close {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) {U V α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ w, ‖f w‖ ≤ U) (hV : ∀ w, ‖g w‖ ≤ V) {B : Set Ω} (hB : MeasurableSet B)
    (hclose : ∀ w ∉ B, |f w - g w| ≤ α) :
    |(∫ w, f w ∂μ) - ∫ w, g w ∂μ| ≤ α + (U + V) * μ.real B := by
  have hi : Integrable f μ :=
    (integrable_const U).mono' hf.aestronglyMeasurable (ae_of_all _ hU)
  have hj : Integrable g μ :=
    (integrable_const V).mono' hg.aestronglyMeasurable (ae_of_all _ hV)
  have hBint := (integrable_const (μ := μ) (U + V)).indicator hB
  have hp (w : Ω) : ‖f w - g w‖ ≤ α + B.indicator (fun _ => U + V) w := by
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      exact (norm_sub_le _ _).trans (by linarith only [hU w, hV w, hα])
    · rw [indicator_of_notMem hw, add_zero, Real.norm_eq_abs]
      exact hclose w hw
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const α).add hBint) (ae_of_all _ hp)).trans ?_
  change (∫ x, α + B.indicator (fun _ => U + V) x ∂μ) ≤ _
  rw [integral_add (integrable_const _) hBint, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hB, smul_eq_mul, mul_comm (μ.real B)]

end KPZDirectedLandscape.KPZFixedPoint
