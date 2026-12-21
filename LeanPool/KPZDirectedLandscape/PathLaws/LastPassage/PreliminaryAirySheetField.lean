/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCoupledIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteEndpointContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanExtremalDisjointness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReadout
import Mathlib.MeasureTheory.Measure.Map

/-! # The preliminary Airy sheet in DOV Section 8 -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory

/-- The continuous ordered endpoint map used in the whole-plane extension. -/
noncomputable def preliminarySheetInterval (N : ℕ+)
    (p : ℝ × ℝ) : TimeInterval :=
  ⟨(airySheetPhysicalStart N p.1,
    max (airySheetPhysicalStart N p.1) (rescaledMelonTime N p.2)), le_max_left _ _⟩

/-- The centered preliminary Airy-sheet readout of DOV (1.1) and E:Sn,
using the factor-two drift from the accepted preliminary-sheet centering
repair. The continuous extension uses a collapsed interval when the end
precedes the start. -/
noncomputable def preliminaryAirySheet {n : ℕ} (f : RowProfiles n) : C(ℝ × ℝ, ℝ) :=
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  ⟨fun p => rescaledMelonScale N * (lastPassage f (preliminarySheetInterval N p) -
      2 * Real.sqrt (N : ℝ) - 2 * (p.2 - p.1) * rescaledMelonScale N), by
    have hclock : Continuous (preliminarySheetInterval N) := by
      unfold preliminarySheetInterval airySheetPhysicalStart rescaledMelonTime
      fun_prop
    exact continuous_const.mul (((continuous_lastPassage_endpoints f).comp hclock).sub
      continuous_const |>.sub (continuous_const.mul (continuous_snd.sub continuous_fst) |>.mul
      continuous_const))⟩

/-- DOV §8: at ordered physical endpoints the preliminary sheet uses the literal last-passage interval. -/
theorem preliminaryAirySheet_apply {n : ℕ} (f : RowProfiles n) (x y : ℝ)
    (hxy : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y) :
    let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    preliminaryAirySheet f (x, y) = rescaledMelonScale N *
      (lastPassage f ⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), hxy⟩ -
        2 * Real.sqrt (N : ℝ) - 2 * (y - x) * rescaledMelonScale N) := by
  intro N
  have hclock : preliminarySheetInterval N (x, y) =
      ⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), hxy⟩ :=
    Subtype.ext (Prod.ext rfl (max_eq_right hxy))
  change rescaledMelonScale N * (lastPassage f (preliminarySheetInterval N (x, y)) - _ - _) = _
  rw [hclock]

/-- DOV L:Sn-tight: every compact set eventually has ordered physical endpoints. -/
theorem preliminaryAirySheet_guard_on_compact (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p ∈ K,
      airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ p.1 ≤
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ p.2 := by
  have hc : IsCompact ((fun p : ℝ × ℝ => p.2 - p.1) '' K) :=
    hK.image (continuous_snd.sub continuous_fst)
  -- The end minus the start is the clock at the coordinate difference.
  filter_upwards [rescaledMelonTime_guard_on_compact _ hc] with n hn p hp
  have h := hn (p.2 - p.1) ⟨p, hp, rfl⟩
  unfold rescaledMelonTime airySheetPhysicalStart at *
  nlinarith

/-- The preliminary Airy-sheet readout varies continuously with its row
profiles, by `continuous_lastPassage` and the endpoint map in DOV §8. -/
theorem continuous_preliminaryAirySheet {n : ℕ} :
    Continuous (fun f : RowProfiles n => preliminaryAirySheet f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (RowProfiles n) × (ℝ × ℝ) =>
    rescaledMelonScale (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) *
      (lastPassage q.1 (preliminarySheetInterval ⟨n + 1, Nat.succ_pos n⟩ q.2) -
        2 * Real.sqrt ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) -
        2 * (q.2.2 - q.2.1) * rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩))
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hclock : Continuous (preliminarySheetInterval N) := by
    unfold preliminarySheetInterval airySheetPhysicalStart rescaledMelonTime
    fun_prop
  have hend : Continuous (fun q : RowProfiles n × (ℝ × ℝ) =>
      (q.1, preliminarySheetInterval N q.2)) := by
    exact continuous_fst.prodMk (hclock.comp continuous_snd)
  have hpass : Continuous (fun q : RowProfiles n × (ℝ × ℝ) =>
      lastPassage q.1 (preliminarySheetInterval N q.2)) :=
    continuous_lastPassage.comp hend
  -- Combine the joint last-passage value with the continuous centering terms.
  exact continuous_const.mul (hpass.sub continuous_const |>.sub
    (continuous_const.mul (continuous_snd.snd.sub continuous_snd.fst) |>.mul continuous_const))

/-- Continuous dependence makes the field readout almost-everywhere measurable
for every almost-everywhere measurable random row profile, by DOV §8. -/
theorem aemeasurable_preliminaryAirySheet {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (F : Ω → RowProfiles n) (P : Measure Ω)
    (hF : AEMeasurable F P) :
    AEMeasurable (fun ω => preliminaryAirySheet (F ω)) P := by
  -- Compose the continuous field-valued map with the given random profile.
  exact (continuous_preliminaryAirySheet.measurable.comp_aemeasurable hF)

/-- A measurable random row profile has a measurable preliminary Airy-sheet
readout, by DOV §8. -/
theorem measurable_preliminaryAirySheet {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (F : Ω → RowProfiles n) (hF : Measurable F) :
    Measurable (fun ω => preliminaryAirySheet (F ω)) := by
  -- Compose the continuous field-valued map with the measurable profile map.
  exact continuous_preliminaryAirySheet.measurable.comp hF

/-- The pushforward of a probability law on row profiles by the preliminary
Airy-sheet readout is again a probability measure, as in DOV §8. -/
theorem isProbabilityMeasure_map_preliminaryAirySheet {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (F : Ω → RowProfiles n) (hF : AEMeasurable F P) :
    IsProbabilityMeasure (P.map (fun ω => preliminaryAirySheet (F ω))) := by
  -- The map criterion transfers total mass one along an a.e. measurable map.
  exact (Measure.isProbabilityMeasure_map_iff
    (aemeasurable_preliminaryAirySheet F P hF)).2 inferInstance

/-- A measurable random profile pushes a probability measure forward to a
probability law on preliminary Airy-sheet fields, as in DOV §8. -/
theorem isProbabilityMeasure_map_preliminaryAirySheet_of_measurable {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (F : Ω → RowProfiles n) (hF : Measurable F) :
    IsProbabilityMeasure (P.map (fun ω => preliminaryAirySheet (F ω))) := by
  -- Measurability supplies the a.e. measurability required by the map theorem.
  exact isProbabilityMeasure_map_preliminaryAirySheet P F hF.aemeasurable

/-- DOV §8: the actual two-sided Brownian rows induce a probability law on fields. -/
theorem isProbabilityMeasure_map_preliminaryAirySheet_brownian {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P) :
    IsProbabilityMeasure (P.map (fun ω => preliminaryAirySheet (fun i => B i ω))) := by
  -- Assemble the rowwise measurable Brownian paths into the actual profile.
  have hpaths : AEMeasurable (fun ω i => B i ω) P :=
    AEMeasurable.of_eval fun i => (hB i).aemeasurable_and_zero_provider.1
  exact isProbabilityMeasure_map_preliminaryAirySheet P _ hpaths

private theorem lastPassage_eq_forwardHalfPath {n : ℕ} (f : RowProfiles n)
    (a : TimeInterval) (ha : 0 ≤ a.val.1) :
    lastPassage f a = lastPassage (fun i =>
      (forwardIncrementHalfPath 0 (f i)).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩) a := by
  let g : RowProfiles n := fun i =>
    (forwardIncrementHalfPath 0 (f i)).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  let t : RowProfiles n := fun i => ⟨fun u => f i (a.val.1 + u) - f i a.val.1,
    ((f i).continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩
  -- Translate both profiles to the same target; row anchors cancel there.
  have hf := lastPassage_translate_rows f t a.val.1 a.val.2 a.property (fun i => f i a.val.1)
    (by intro i u _; rfl)
  have hg := lastPassage_translate_rows g t a.val.1 a.val.2 a.property (fun i => g i a.val.1)
    (by
      intro i u hu
      change f i (a.val.1 + u) - f i a.val.1 =
        forwardIncrementHalfPath 0 (f i) (Real.toNNReal (a.val.1 + u)) -
        forwardIncrementHalfPath 0 (f i) (Real.toNNReal a.val.1)
      simp only [forwardIncrementHalfPath_apply, zero_add,
        Real.coe_toNNReal _ (add_nonneg ha hu), Real.coe_toNNReal _ ha]
      ring)
  exact hf.trans hg.symm

/-- On the admissible physical corner, DOV E:Sn uses the same preliminary
sheet increment after the canonical Pitman transform of the forward half-paths.
DOV E:Wfff and P:wm-equivalent preserve the full row; this increment enters
E:Sn before the common-point argument transfers it to a suffix. -/
theorem preliminaryAirySheet_increment_eq_melon {n : ℕ} (f : RowProfiles n)
    (x y z : ℝ) (hx : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x)
    (hy : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y)
    (hz : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ z) :
    let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    let w := pitmanCanonicalAction (fun i => forwardIncrementHalfPath 0 (f i.rev))
    preliminaryAirySheet f (x, z) - preliminaryAirySheet f (x, y) =
      airySheetFiniteIncrement N w (airySheetPhysicalStart N x) y z hx hy hz := by
  intro N w
  let a := airySheetPhysicalStart N x
  let g : RowProfiles n := fun i =>
    (w i.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  -- Restrict to forward paths and apply full-row Pitman preservation.
  have hp (b : ℝ) (hb : a ≤ b) : lastPassage f ⟨(a, b), hb⟩ =
      lastPassage g ⟨(a, b), hb⟩ := by
    rw [lastPassage_eq_forwardHalfPath f _ hx]
    simpa only [Fin.rev_rev, g, w, ContinuousMap.comp, ContinuousMap.coe_mk, Function.comp_def]
      using pitmanCanonicalAction_single_lastPassage (n + 1 : ℕ)
      (fun i => forwardIncrementHalfPath 0 (f i.rev)) ⟨(a, b), hb⟩ hx
  -- The slice from the first to the last row is the entire profile.
  have hrows : rowSlice g 0 (Fin.last n) (by simp) = g := by
    funext i
    change g ⟨0 + i.val, _⟩ = g i
    exact congrArg g (Fin.ext (by simp))
  have hscale : rescaledMelonScale N * rescaledMelonScale N = (N : ℝ) ^ (1 / 3 : ℝ) := by
    unfold rescaledMelonScale
    rw [← Real.rpow_add (by positivity : 0 < (N : ℝ))]
    norm_num
  -- At both endpoints the Pitman transform preserves the finite value.
  rw [preliminaryAirySheet_apply f x z hz, preliminaryAirySheet_apply f x y hy]
  rw [hp _ hz, hp _ hy]
  change rescaledMelonScale N * (lastPassage g ⟨(a, rescaledMelonTime N z), hz⟩ -
      2 * Real.sqrt (N : ℝ) - 2 * (z - x) * rescaledMelonScale N) -
    rescaledMelonScale N * (lastPassage g ⟨(a, rescaledMelonTime N y), hy⟩ -
      2 * Real.sqrt (N : ℝ) - 2 * (y - x) * rescaledMelonScale N) = rescaledMelonScale N *
    (lastPassage (rowSlice g 0 (Fin.last n) (by simp)) ⟨(a, rescaledMelonTime N z), hz⟩ -
      lastPassage (rowSlice g 0 (Fin.last n) (by simp)) ⟨(a, rescaledMelonTime N y), hy⟩) - _
  -- Subtract the two centerings and rewrite the squared scale.
  rw [hrows, ← hscale]
  ring_nf
  rfl

end PathLaws.DL
