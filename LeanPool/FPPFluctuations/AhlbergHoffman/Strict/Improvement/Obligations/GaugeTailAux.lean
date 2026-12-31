/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowRawLeAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowAuxPrimeMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowInBox
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DeficitMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeTailAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeTailAuxLocal

/-!
# Assembly of `gaugeTail`

Source: Part V, Lemma 4.4 and Section 4.3. Let `C₁` be the larger of the thresholds of `windowInBox`
(for the window `[lo - 1, hi + 1]`) and
`windowAux'_mean`, and let `A'` be the auxiliary sum with the lower deficit of the box `{|z_i - n
o_i| ≤ C₁ n}`. It is measurable
(`copyQuantities_measurable`, `deficit_measurable`), has mean `C (β + n^{9/10})`
(`windowAux'_mean`), and almost surely majorizes the
family of the gauges and signed excesses of the occurrences in the windows (`windowInBox`,
`windowRaw_le_aux`). The family is
almost surely unchanged under resampling outside the ball `{‖abCoord g ((1/n) y - o)‖ ≤ R}`, `R =
|ρ| + |L| + 41`
(`windowQuantities_local`, with the geometry of `GaugeTailAuxBasic`). The conditional mean of `A'`
given the inputs in the ball
(`GaugeTailAuxLocal.localMajorant_of_le`) is the local variable `V`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.GaugeTailAux

theorem gaugeTail_main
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
      ∃ V : World π.U Λ → ℝ≥0∞, Measurable V ∧
        (∀ x y, V (mergeWorld {y : Plane | ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ R} x y) = V x) ∧
        ∫⁻ x, V x ∂(worldLaw P π.U Λ) ≤
          ENNReal.ofReal (C * (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) ∧
        ∀ᵐ x ∂(worldLaw P π.U Λ),
          (∀ c ∈ S, ∀ u : ℝ,
            lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
            ENNReal.ofReal |gaugeAt π c x u| ≤ V x) ∧
          (∀ c ∈ S, ∀ u u' : ℝ,
            lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
            lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
            ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤ V x) := by
  classical
  obtain ⟨δa, hδa, ha⟩ := windowAux'_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δb, hδb, hb⟩ := windowInBox P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δa δb, lt_min hδa hδb, fun m L ρ => ?_⟩
  obtain ⟨C₁₀, hC₁₀, hC⟩ := ha m L ρ
  obtain ⟨C₁₀', hC₁₀', hB⟩ := hb (|ρ| + |L| + 1)
  refine ⟨|ρ| + |L| + 41, by positivity, fun s => ?_⟩
  obtain ⟨C, hCpos, hCs⟩ := hC (max C₁₀ C₁₀') (le_max_left _ _) s
  refine ⟨C, hCpos, fun g hgs hg => ?_⟩
  obtain ⟨Na, hNa⟩ := hCs g hgs (hg.mono (min_le_left _ _))
  obtain ⟨Nb, hNb⟩ := hB (max C₁₀ C₁₀') (le_max_right _ _) g (hg.mono (min_le_right _ _))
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
  let C₁ : ℝ := max C₁₀ C₁₀'
  let a : Plane := (n : ℝ) • o
  let I : Set Plane := {y : Plane | ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ |ρ| + |L| + 41}
  -- the auxiliary sum with the lower deficit
  let K : Config → ℝ≥0∞ := fun ω =>
    ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
            (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * (n : ℝ)) ∧ (∀ i : Fin 2, |xy.2.val i - a i| ≤
              C₁ * (n : ℝ))},
          ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
              (metricGraphPassageTime ω xy.val.1 xy.val.2 :
            ℝ))
  let A' : World π.U Λ → ℝ≥0∞ := fun x =>
    ∑ c ∈ S', ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
      (2 * ENNReal.ofReal |markedGauge π c x i| + ENNReal.ofReal |markedGauge π c x (i + 1)| +
        2 * ENNReal.ofReal |copyForward π c x i 1| + 2 * K x.1)
  have hmean : ∫⁻ x, A' x ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (C * (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) :=
    hNa n hna π S' o lo hi hcard hwin'
  have hAm : Measurable A' := by
    refine Finset.measurable_sum _ (fun c _ => Finset.measurable_sum _ (fun i _ => ?_))
    have hcm := fun k : ℤ =>
      copyQuantities_measurable P F hPF p hp hMoment hAtom μ hμ f g n π c 0 k
    have hgm : ∀ k : ℤ, Measurable (fun x : World π.U Λ => markedGauge π c x k) :=
      fun k => (hcm k).2.2.1
    have hfm : Measurable (fun x : World π.U Λ => copyForward π c x i 1) := by
      have hfe : (fun x : World π.U Λ => copyForward π c x i 1) = fun x =>
          periodSlope π c x i + markedGauge π c x (i + 1) - markedGauge π c x i := by
        funext x
        unfold periodSlope
        ring
      rw [hfe]
      exact ((hcm i).2.2.2.1.add (hgm (i + 1))).sub (hgm i)
    have hKm : Measurable (fun x : World π.U Λ => K x.1) :=
      (deficit_measurable μ C₁ n a).comp measurable_fst
    have hab (k : ℤ) : Measurable (fun x : World π.U Λ => ENNReal.ofReal |markedGauge π c x k|) :=
      (continuous_abs.measurable.comp (hgm k)).ennreal_ofReal
    have hfab : Measurable (fun x : World π.U Λ => ENNReal.ofReal |copyForward π c x i 1|) :=
      (continuous_abs.measurable.comp hfm).ennreal_ofReal
    exact (((measurable_const.mul (hab i)).add (hab (i + 1))).add
      (measurable_const.mul hfab)).add (measurable_const.mul hKm)
  -- the window lies almost surely in the box
  have hbox : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ c ∈ S', ∀ u : ℝ,
      lo c - 1 ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c + 1 →
        ∀ i : Fin 2, |walkPoint (copyWalk π c x) u i - a i| ≤ C₁ * (n : ℝ) := by
    refine (Filter.eventually_all_finset S').2 (fun c hc => ?_)
    exact hNb n hnb π c o (lo c - 1) (hi c + 1) (fun t ht =>
      nominal_near g n c o (lo c) (hi c) L ρ (hwin' c hc).2.1 (hho c hc) t ht)
  -- the family is almost surely bounded by `A'`
  have hle : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i, zFam π S' lo hi i x ≤ A' x := by
    filter_upwards [hbox] with x hx
    have hraw := windowRaw_le_aux P F hPF p hp hMoment hAtom μ hμ f g n π S' lo hi a C₁ x hx
    exact zFam_le_of_bounds π S' lo hi x _ hraw.1 hraw.2
  -- the family is almost surely local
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
    localMajorant_of_le P F hPF π.U I A' hAm (zFam π S' lo hi) hloc hle
  refine ⟨V, hVm, hVloc, ?_, ?_⟩
  · rw [hVint]
    exact hmean
  · filter_upwards [hVle] with x hx
    have h := bounds_of_zFam_le π S' lo hi x (V x) hx
    exact ⟨fun c hc u h1 h2 => h.1 c (Finset.mem_filter.2 ⟨hc, h1.trans h2⟩) u h1 h2,
      fun c hc u u' h1 h2 h1' h2' =>
        h.2 c (Finset.mem_filter.2 ⟨hc, h1.trans h2⟩) u u' h1 h2 h1' h2'⟩

end AhlbergHoffman.Strict.Improvement.GaugeTailAux
