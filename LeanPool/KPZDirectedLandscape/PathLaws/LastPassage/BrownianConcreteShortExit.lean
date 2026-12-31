/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitExchange
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianReverseTop
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianDifferencePath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitMax
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLowerTailRate
import Mathlib.Tactic

/-! The short horizontal loss estimate in Brownian tail route Step 4, on the
common input of `eq:BDPstatcoupling`, using DOV `P:mono-inc` and KH
`cor:BLPP-Burke`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

private theorem measurable_shortExitBulkValue_zero (n : ℕ+) (T : ℝ≥0) :
    Measurable (shortExitBulkValue n 0 T zero_le) := by
  have hc : Continuous (fun g => rateOneVerticalProfiles n g
      ⟨n.val - 1, by have := n.pos; omega⟩) := by
    apply continuous_pi
    intro i
    exact (ContinuousMap.continuous_precomp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply _)
  change Measurable (fun g => shortExitBulkValue n 0 T zero_le g)
  simp only [shortExitBulkValue_zero]
  exact (measurable_lastPassage_profiles (horizontalInterval T T.val_nonneg)).comp hc.measurable

private theorem brownian_path_comp_measurePreserving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → C(ℝ≥0, ℝ)}
    (hX : IsBrownianReal (fun u ω => X ω u) P) {f : Ω' → Ω}
    (hf : MeasurePreserving f Q P) :
    IsBrownianReal (fun u ω => X (f ω) u) Q := by
  -- Compose each finite evaluation law with the actual projection law.
  refine ⟨⟨fun I => (hX.toIsPreBrownianReal.hasLaw I).comp hf.hasLaw⟩,
    Filter.Eventually.of_forall fun ω => (X (f ω)).continuous⟩

/-- A short horizontal advantage above half the lower-tail scale has the sum
of the reverse wrong-exit and Brownian maximum bounds. Brownian tail route
Step 4; `eq:BDPstatcoupling`, DOV `P:mono-inc`, KH `cor:BLPP-Burke`. -/
theorem brownian_concrete_short_exit_probability
    (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (m : ℝ) (hm : 0 < m)
    (hsmall : Real.sqrt m * (n.val : ℝ) ^ ((2 : ℝ) / 3) ≤ (n.val : ℝ) / 4) :
    let N := (n.val : ℝ)
    let T := (n.val : ℝ≥0)
    let p₀ := Real.sqrt m * N ^ ((2 : ℝ) / 3)
    let p := Real.toNNReal p₀
    let x := m * N ^ ((1 : ℝ) / 3)
    let a := 1 + 2 * ((1 / 32 : ℝ) * (p₀ / N))
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    μ₁.real {eg | x / 2 < Hshort n a p T eg.2 - shortExitBulkValue n 0 T zero_le eg.2} ≤
      Real.exp (-(m ^ ((3 : ℝ) / 2) / (128 * 32^3))) +
        4 * Real.exp (-(m ^ ((3 : ℝ) / 2) / 64)) := by
  intro N T p₀ p x a μ₁
  classical
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hT : 0 < T := by dsimp [T]; exact_mod_cast n.pos
  obtain ⟨hp₀, hxscale, hscale, hscale'⟩ :=
    LastPassage.brownian_lower_tail_scale_identities hm hN
  change 0 < p₀ at hp₀
  change x = p₀ ^ 2 / N at hxscale
  change p₀ ^ 3 / N ^ 2 = m ^ ((3 : ℝ) / 2) at hscale
  change p₀ ^ 3 / N ^ 2 = x ^ 2 / p₀ at hscale'
  have hpcoe : (p : ℝ) = p₀ := Real.coe_toNNReal _ hp₀.le
  have hp : 0 < p := by exact_mod_cast (show (0 : ℝ) < p by rw [hpcoe]; exact hp₀)
  have hpT : p ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by
    change p₀ ≤ N
    change p₀ ≤ N / 4 at hsmall
    linarith only [hsmall, hN])
  have hx : 0 < x := by rw [hxscale]; positivity
  let δ := (1 / 32 : ℝ) * (p₀ / N)
  let r := 1 - δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : δ ≤ (1 : ℝ) / 2 := by
    change p₀ ≤ N / 4 at hsmall
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hN).2
    nlinarith only [hsmall, hN]
  have hr : 0 < r := by dsimp [r]; linarith only [hδbound]
  have hchar : Real.sqrt ((n.val : ℝ) / (T : ℝ)) = 1 := by
    change Real.sqrt (N / N) = 1
    rw [div_self hN.ne', Real.sqrt_one]
  have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let ν := rectangleBrownianInputLaw n P
  let W := P.map (fun M => rectangleBrownianInput M 0)
  have hrow := (rectangle_input_law n P hB hind).2.2.1 0
  have hmrow := brownian_continuousPath_aemeasurable P _ hrow
  have : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff hmrow).2 inferInstance
  let Q := W.prod P
  let g := shortExitOriginalInputs n T r hr
  let R := fun M : StationaryOCY.LastPassageModel n.val =>
    (fun i => boundaryIncrement i M,
      fun i => rectanglePathDilation r hr (rectangleBrownianInput M i))
  -- The original and reverse vectors have their accepted laws on this sample.
  have hg : HasLaw g ν Q := shortExit_original_input_hasLaw n T r hr P hB hind
  have hR : HasLaw R μ₁ P := shortExit_rectangle_input_hasLaw n r hr P hB hind
  have hRQ : HasLaw (fun ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val => R ω.2)
      μ₁ Q := hR.comp measurePreserving_snd.hasLaw
  let E := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) |
    x / 2 < Hshort n a p T g - shortExitBulkValue n 0 T zero_le g}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_Hshort n a p T).sub (measurable_shortExitBulkValue_zero n T))
  let F := {eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) |
    rectangleVerticalValue n r hr T eg ≤ rectangleHorizontalValue n r T eg.2}
  have hF : MeasurableSet F := measurableSet_le (measurable_rectangleVerticalValue n r hr T)
    ((measurable_rectangleHorizontalValue n r T).comp measurable_snd)
  -- Below the characteristic one, a reverse horizontal winner is rare, ties included.
  have hwrong := brownian_concrete_wrong_exit_probability_below n T hT P hB hind δ hδ (by
    rw [hchar]; exact hδbound)
  dsimp only at hwrong
  simp only [hchar] at hwrong
  have hewrong : -(T : ℝ) * δ ^ 3 / (128 * 1) =
      -(m ^ ((3 : ℝ) / 2) / (128 * 32^3)) := by
    change -N * δ ^ 3 / (128 * 1) = _
    dsimp [δ]
    rw [← hscale]
    field_simp
  rw [hewrong] at hwrong
  have hbad : Q.real {ω | R ω.2 ∈ F} ≤
      Real.exp (-(m ^ ((3 : ℝ) / 2) / (128 * 32^3))) :=
    (hRQ.measureReal_eq hF).le.trans hwrong
  -- Burke supplies one continuous centered top process and one simultaneous identity.
  obtain ⟨D, hmD, hD, hDid⟩ := exists_reverse_top_brownian_path n T r hr P hB hind
  have hW : IsBrownianReal (fun u (w : C(ℝ≥0, ℝ)) => w u) W :=
    brownian_continuousPath_map P _ hrow
  have hWQ : IsBrownianReal
      (fun u (ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val) => ω.1 u) Q :=
    brownian_path_comp_measurePreserving hW measurePreserving_fst
  have hDQ : IsBrownianReal
      (fun u (ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val) => D ω.2 u) Q :=
    brownian_path_comp_measurePreserving hD measurePreserving_snd
  have hi : IndepFun
      (fun ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val => ω.1)
      (fun ω => D ω.2) Q := indepFun_prod₀ measurable_id.aemeasurable hmD
  let B := fun ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val =>
    brownianDifferencePath ω.1 (D ω.2)
  have hdiff : IsBrownianReal (fun u ω => B ω u) Q :=
    brownianDifferencePath_isBrownianReal hWQ hDQ hi
  have hzero : ∀ᵐ ω ∂Q, ω.1 0 = 0 := hWQ.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hid : ∀ᵐ ω ∂Q, ∀ u : ℝ≥0, u ≤ T →
      coupledRectangleValue n r r hr T (R ω.2) -
        coupledRectangleValue n r r hr (T - u) (R ω.2) - r * (u : ℝ) = D ω.2 u :=
    measurePreserving_snd.quasiMeasurePreserving.ae hDid
  -- Bound the unconditional existential event as an outer measure.
  let G := {ω | ∃ u : ℝ≥0, u ≤ p ∧
    x / 2 ≤ Real.sqrt 2 * B ω u + (a - r) * u}
  have hdr : a - r = 3 * δ := by dsimp [a, r, δ]; ring
  have hd : 0 ≤ a - r := by rw [hdr]; positivity
  have hdrift : (a - r) * (p : ℝ) ≤ x / 4 := by
    have he : (a - r) * p₀ = (3 / 32 : ℝ) * x := by
      rw [hdr, hxscale]
      dsimp [δ]
      ring
    rw [hpcoe, he]
    linarith only [hx]
  have hmax := brownian_short_exit_max_le Q B hdiff p hp x (a - r) hx hd hdrift
  have hemax : -(x ^ 2) / (64 * (p : ℝ)) = -(m ^ ((3 : ℝ) / 2) / 64) := by
    rw [hpcoe]
    calc
      _ = -(x ^ 2 / p₀) / 64 := by ring
      _ = _ := by rw [← hscale', hscale]; ring
  rw [hemax] at hmax
  have hmaxreal : Q.real G ≤ 4 * Real.exp (-(m ^ ((3 : ℝ) / 2) / 64)) := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmax
    simpa only [measureReal_def, G, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 4 * Real.exp (-(m ^ ((3 : ℝ) / 2) / 64)))] using ht
  -- Off the bad event, exchange bounds the strict witness on these very rows.
  have hsub : ∀ᵐ ω ∂Q, g ω ∈ E → ω ∈ {ω | R ω.2 ∈ F} ∪ G := by
    filter_upwards [hid, hzero] with ω hω hz
    intro hloss
    by_cases hbadω : R ω.2 ∈ F
    · exact Or.inl hbadω
    · right
      have hwin : rectangleHorizontalValue n r T (R ω.2).2 ≤
          rectangleVerticalValue n r hr T (R ω.2) := (lt_of_not_ge hbadω).le
      obtain ⟨u, hu, hval⟩ := exists_shortExit_advantage_lt_rectangle_bound
        n a r hr p T hpT (g ω) (R ω.2)
        (shortExit_bulk_profiles_eq_reverse n T r hr ω) hwin (x / 2) hloss
      have hgzero (t : ℝ≥0) : g ω 0 t = ω.1 t :=
        congrArg (fun w : C(ℝ≥0, ℝ) => w t) (shortExitOriginalInputs_zero n T r hr ω)
      rw [hω u (hu.trans hpT), hgzero u, hgzero 0, hz, sub_zero] at hval
      have he : Real.sqrt 2 * B ω u = ω.1 u - D ω.2 u := by
        dsimp only [B]
        rw [brownianDifferencePath_apply]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      exact ⟨u, hu, by rw [he]; exact hval.le⟩
  have hproj : HasLaw Prod.snd ν μ₁ := measurePreserving_snd.hasLaw
  -- Project away the unused exponentials, transport the original vector, and take a union.
  calc
    μ₁.real {eg | x / 2 < Hshort n a p T eg.2 - shortExitBulkValue n 0 T zero_le eg.2} =
        ν.real E := hproj.measureReal_eq hE
    _ = Q.real {ω | g ω ∈ E} := (hg.measureReal_eq hE).symm
    _ ≤ Q.real ({ω | R ω.2 ∈ F} ∪ G) := by
      simpa only [measureReal_def] using
        ENNReal.toReal_mono (measure_ne_top Q _)
          (measure_mono_ae (s := {ω | g ω ∈ E}) (t := {ω | R ω.2 ∈ F} ∪ G) hsub)
    _ ≤ Q.real {ω | R ω.2 ∈ F} + Q.real G := measureReal_union_le _ _
    _ ≤ _ := add_le_add hbad hmaxreal

end PathLaws.DL

end
