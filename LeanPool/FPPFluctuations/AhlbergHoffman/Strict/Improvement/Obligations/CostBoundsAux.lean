/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowAuxMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLeAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CostBoundsAuxLocal

/-! # Assembly of the local cost bound -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace AhlbergHoffman.Strict.Improvement.CostBoundsAux
open GaugeTailAux (LocalAt tube_subset gaugeWindow_subset localMajorant_of_le)

theorem costBounds_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m : ℕ) (L ρ : ℝ), ∃ R : ℝ, 0 < R ∧ ∀ s : ℚ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type}
      (S : Finset (RoadCopy Λ)) (o : Plane) (lo hi : RoadCopy Λ → ℝ),
      S.card ≤ m →
      (∀ c ∈ S, hi c - lo c ≤ L ∧
        ∀ t ∈ Icc (lo c) (hi c), ‖abCoord g (copyNominal g n c t - o)‖ ≤ ρ) →
      letI := worldMeasurableSpace π.U Λ
      ∃ U : World π.U Λ → ℝ≥0∞, Measurable U ∧
        (∀ x y, U (mergeWorld {y : Plane | ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ R} x y) = U x) ∧
        ∫⁻ x, U x ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (C * π.value) ∧
        ∀ᵐ x ∂(worldLaw P π.U Λ),
          (∀ c ∈ S, ∀ u u' : ℝ,
            lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
            lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
            ENNReal.ofReal |correctedCost π c x u u'| ≤ U x) ∧
          (∀ c ∈ S, ∀ c' ∈ S, ∀ u u' : ℝ,
            lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
            lo c' ≤ (copyWalk π c' x).val.2 u' → (copyWalk π c' x).val.2 u' ≤ hi c' →
            walkPoint (copyWalk π c x) u = walkPoint (copyWalk π c' x) u' →
            ENNReal.ofReal |gaugeAt π c x u - gaugeAt π c' x u'| ≤ U x) := by
  classical
  obtain ⟨δ, hδ, ha⟩ := windowAux_mean P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ, hδ, fun m L ρ => ?_⟩
  obtain ⟨C, hC, hmean⟩ := ha m L ρ
  refine ⟨|ρ| + |L| + 41, by positivity, fun _s => ⟨C, hC, fun g _hgs hg => ?_⟩⟩
  obtain ⟨Na, hNa⟩ := hmean g hg
  obtain ⟨Nb, hNb⟩ := windowQuantities_le_aux P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨Nq, hNq⟩ := windowQuantities_local P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨max Na (max Nb Nq), fun n hn π Λ S o lo hi hS hwin => ?_⟩
  have hna : Na ≤ n := le_trans (le_max_left _ _) hn
  have hnb : Nb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnq : Nq ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  -- the copies with a nonempty window
  let S' : Finset (RoadCopy Λ) := S.filter (fun c => lo c ≤ hi c)
  have hS'S : ∀ c ∈ S', c ∈ S ∧ lo c ≤ hi c := fun c hc => Finset.mem_filter.1 hc
  have hcard : S'.card ≤ m := (Finset.card_filter_le _ _).trans hS
  have hwin' : ∀ c ∈ S', lo c ≤ hi c ∧ hi c - lo c ≤ L ∧
      ∀ t ∈ Icc (lo c) (hi c), ‖abCoord g (copyNominal g n c t - o)‖ ≤ ρ := fun c hc =>
    ⟨(hS'S c hc).2, (hwin c (hS'S c hc).1).1, (hwin c (hS'S c hc).1).2⟩
  have hho : ∀ c ∈ S', ‖abCoord g (copyNominal g n c (lo c) - o)‖ ≤ ρ := fun c hc =>
    (hwin' c hc).2.2 (lo c) ⟨le_rfl, (hwin' c hc).1⟩
  let I : Set Plane := {y : Plane | ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ |ρ| + |L| + 41}
  let A : World π.U Λ → ℝ≥0∞ := fun x =>
    2 * ∑ c ∈ S', ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
        (ENNReal.ofReal |periodSlope π c x i| +
          ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i)
            (copyCut π c x (i + 1)))) +
      ∑ c ∈ S', ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, ∑ d ∈ S', ∑ j ∈ Finset.Icc ⌊lo d⌋ ⌊hi d⌋,
        ENNReal.ofReal |markedGauge π d x j - markedGauge π c x i -
          ((occurrencePotential f.h n x.1 (copyWalk π d x) (copyCut π d x j)).toReal -
            (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal)|
  have hAm : Measurable A := by
    have hcm := fun (c : RoadCopy Λ) (t : ℝ) (i : ℤ) =>
      copyQuantities_measurable P F hPF p hp hMoment hAtom μ hμ f g n π c t i
    apply Measurable.add
    · apply measurable_const.mul
      refine Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun i _ => ?_
      exact ((continuous_abs.measurable.comp (hcm c 0 i).2.2.2.1).ennreal_ofReal).add
        (hcm c 0 i).2.2.2.2.ennreal_ofReal
    · refine Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun d _ => Finset.measurable_sum _ fun j _ => ?_
      exact (continuous_abs.measurable.comp
        (((hcm d 0 j).2.2.1.sub (hcm c 0 i).2.2.1).sub
          ((hcm d j j).2.1.sub (hcm c i i).2.1))).ennreal_ofReal
  have hle : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i, zFam π S' lo hi i x ≤ A x := by
    filter_upwards [hNb n hnb π S' lo hi] with x hx
    exact zFam_le_of_bounds π S' lo hi x _ hx.1 hx.2
  have hq : ∀ c ∈ S', ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ),
      LocalAt π c (lo c) (hi c) I x y := fun c hc =>
    hNq n hnq π c (lo c) (hi c) I
      (tube_subset g n c o (lo c) (hi c) L ρ _ (hwin' c hc).2.1 (hho c hc) le_rfl)
      (fun i h1 h2 => gaugeWindow_subset g n c o (lo c) (hi c) L ρ _ (hwin' c hc).2.1 (hho c hc)
        le_rfl
        i h1 h2)
  have hloc : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ),
      ∀ i, zFam π S' lo hi i x ≤ zFam π S' lo hi i (mergeWorld I x y) := by
    have h1 : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ c ∈ S', ∀ᵐ y ∂(worldLaw P π.U Λ),
        LocalAt π c (lo c) (hi c) I x y := (Filter.eventually_all_finset S').2 hq
    filter_upwards [h1] with x hx
    have h2 : ∀ᵐ y ∂(worldLaw P π.U Λ), ∀ c ∈ S', LocalAt π c (lo c) (hi c) I x y :=
      (Filter.eventually_all_finset S').2 hx
    filter_upwards [h2] with y hy
    exact zFam_le_merge π S' lo hi I x y hy
  obtain ⟨V, hVm, hVloc, hVint, hVle⟩ :=
    localMajorant_of_le P F hPF π.U I A hAm (zFam π S' lo hi) hloc hle
  refine ⟨V, hVm, hVloc, ?_, ?_⟩
  · rw [hVint]
    exact hNa n hna π S' o lo hi hcard hwin'
  · filter_upwards [hVle] with x hx
    have h := bounds_of_zFam_le π S' lo hi x (V x) hx
    refine ⟨fun c hc u u' h1 h2 h3 h4 =>
      h.1 c (Finset.mem_filter.2 ⟨hc, h1.trans h2⟩) u u' h1 h2 h3 h4, ?_⟩
    intro c hc d hd u u' h1 h2 h3 h4 hp
    exact h.2 c (Finset.mem_filter.2 ⟨hc, h1.trans h2⟩)
      d (Finset.mem_filter.2 ⟨hd, h3.trans h4⟩) u u' h1 h2 h3 h4 hp

end AhlbergHoffman.Strict.Improvement.CostBoundsAux
