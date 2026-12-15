/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.Crude.ContactRoute
import LeanPool.FPPFluctuations.Lattice.Contact.Lag
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Tonelli's theorem, the lag band, and the lattice area bound for contact centers. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace FPPLattice

open CurvatureVariance

namespace StripCompetition

variable (K : StripCompetition)

private noncomputable def crudeContactCount (h : ℝ) (c : ℝ) (ω : Config 1) : ℝ≥0∞ :=
  ∑' p : Vertex 1, ({z : ℝ × Config 1 | K.IsContact z.2 z.1 h p}).indicator
    (fun _ => 1) (c, ω)

private theorem crude_measurable_contactCount (h : ℝ) :
    Measurable (Function.uncurry (K.crudeContactCount h)) :=
  Measurable.tsum fun p => measurable_const.indicator (K.crude_measurableSet_isContact h p)

private theorem crude_integral_contactCount_field (P : Measure (Config 1)) (h c : ℝ) :
    (∫⁻ ω, K.crudeContactCount h c ω ∂P) = ∑' p, P {ω | K.IsContact ω c h p} := by
  have hm (p : Vertex 1) : MeasurableSet {ω | K.IsContact ω c h p} := by
    change MeasurableSet (Prod.mk c ⁻¹' {z : ℝ × Config 1 | K.IsContact z.2 z.1 h p})
    exact measurable_prodMk_left (K.crude_measurableSet_isContact h p)
  change (∫⁻ ω, ∑' p : Vertex 1,
    ({ω | K.IsContact ω c h p} : Set (Config 1)).indicator (fun _ => 1) ω ∂P) = _
  rw [lintegral_tsum (fun p => (measurable_const.indicator (hm p)).aemeasurable)]
  exact tsum_congr fun p => (lintegral_indicator_const (hm p) 1).trans (one_mul _)

private theorem crude_integral_contactCount_lag (h : ℝ) (ω : Config 1) :
    (∫⁻ c, K.crudeContactCount h c ω) = ∑' p, volume {c : ℝ | K.IsContact ω c h p} := by
  have hm (p : Vertex 1) : MeasurableSet {c : ℝ | K.IsContact ω c h p} := by
    change MeasurableSet ((fun c => (c, ω)) ⁻¹' {z : ℝ × Config 1 | K.IsContact z.2 z.1 h p})
    exact measurable_prodMk_right (K.crude_measurableSet_isContact h p)
  change (∫⁻ c, ∑' p : Vertex 1,
    ({c | K.IsContact ω c h p} : Set ℝ).indicator (fun _ => 1) c) = _
  rw [lintegral_tsum (fun p => (measurable_const.indicator (hm p)).aemeasurable)]
  exact tsum_congr fun p => (lintegral_indicator_const (hm p) 1).trans (one_mul _)

theorem crude_contactMass_eq (P : Measure (Config 1)) [IsProbabilityMeasure P] (h : ℝ) :
    K.contactMass P h = ∫⁻ ω, ∑' p : Vertex 1, volume {c : ℝ | K.IsContact ω c h p} ∂P := by
  calc
    _ = ∫⁻ c, ∫⁻ ω, K.crudeContactCount h c ω ∂P :=
      lintegral_congr fun c => (K.crude_integral_contactCount_field P h c).symm
    _ = ∫⁻ ω, (∫⁻ c : ℝ, K.crudeContactCount h c ω) ∂P :=
      lintegral_lintegral_swap (K.crude_measurable_contactCount h).aemeasurable
    _ = _ := lintegral_congr (K.crude_integral_contactCount_lag h)

theorem crude_lag_count_le (ω : Config 1) {h : ℝ} (hh : 0 ≤ h)
    {a b : ℝ} (ha : famMin K.N ω K.I₁ K.G₁ K.F = (a : EReal))
    (hb : famMin K.N ω K.I₂ K.G₂ K.F = (b : EReal))
    (B : Finset (Vertex 1)) (hB : ∀ c p, K.IsContact ω c h p → p ∈ B) :
    (∑' p, volume {c : ℝ | K.IsContact ω c h p}) ≤ (B.card : ℝ≥0∞) * ENNReal.ofReal (6 * h) := by
  classical
  have hband := K.volume_setOf_exists_isContact_le ω hh
    (by rw [ha]; exact EReal.coe_ne_bot _) (by rw [ha]; exact EReal.coe_ne_top _)
    (by rw [hb]; exact EReal.coe_ne_bot _) (by rw [hb]; exact EReal.coe_ne_top _)
  rw [tsum_eq_sum (s := B) (fun p hp => ?_)]
  · calc
      _ ≤ ∑ _p ∈ B, ENNReal.ofReal (6 * h) := Finset.sum_le_sum fun p _ =>
        (measure_mono (show {c : ℝ | K.IsContact ω c h p} ⊆
          {c : ℝ | ∃ z, K.IsContact ω c h z} from fun c hc => ⟨p, hc⟩)).trans hband
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · have he : {c : ℝ | K.IsContact ω c h p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun c hc => hp (hB c p hc)
    rw [he, measure_empty]

end StripCompetition

theorem crude_card_radius_box_le (p : Vertex 1) {C n h Y : ℝ} (hC : 0 ≤ C)
    (hn : 0 ≤ n) (hh : 0 ≤ h) (hY : 1 ≤ Y) :
    ((stripCompareBox p ⌈C * (n + 3 * h + Y)⌉₊).card : ℝ) ≤
      (2 * C * (n + 4) + 3) ^ 2 * (1 + h) ^ 2 * Y ^ 2 := by
  let R := C * (n + 3 * h + Y)
  let Q := (1 + h) * Y
  have hY₀ := zero_le_one.trans hY
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith only [mul_nonneg hh hY₀, hY]
  have hHQ : h ≤ Q := by
    dsimp [Q]
    nlinarith only [mul_nonneg hh (sub_nonneg.mpr hY), hY]
  have hYQ : Y ≤ Q := by dsimp [Q]; nlinarith only [mul_nonneg hh hY₀]
  have hR : R ≤ C * ((n + 4) * Q) := by
    apply mul_le_mul_of_nonneg_left _ hC
    nlinarith only [mul_le_mul_of_nonneg_left hQ hn, hHQ, hYQ]
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hceil : 2 * (⌈R⌉₊ : ℝ) + 1 ≤ (2 * C * (n + 4) + 3) * Q := by
    nlinarith only [Nat.ceil_lt_add_one hR₀, hR, hQ]
  calc
    _ ≤ (2 * (⌈R⌉₊ : ℝ) + 1) ^ 2 := by exact_mod_cast stripCompare_card_box_le p ⌈R⌉₊
    _ ≤ ((2 * C * (n + 4) + 3) * Q) ^ 2 := by gcongr
    _ = _ := by dsimp [Q]; ring

end FPPLattice
