/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Elementary facts of the whole-space capacity

Four elementary facts about the Sobolev `p`-capacity `capacity p E` of an arbitrary set
`E ⊆ ℝⁿ`: it is monotone, it is the infimum of the capacities of the
open supersets of `E`, it dominates Lebesgue outer measure with coefficient one, and every polar
set lies in a Borel (indeed `Gδ`) polar set.

The helper `Q1_volume_le_ofReal_norm_rpow` proves the volume bound for one admissible pair
`(w, G)`: `volume G ≤ ∫⁻_G |w|^p ≤ ‖w.value‖^p ≤ ‖w‖^p`.
-/

public section

section Q1Helpers

open MeasureTheory

namespace PLaplace.Capacity

/-- For an admissible pair `(w, G)` of the whole-space capacity, `volume G ≤ ‖w‖ ^ p`. -/
theorem Q1_volume_le_ofReal_norm_rpow {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (G : Set (Fin n → ℝ))
    (hw : ∀ᵐ x ∂(volume.restrict G), 1 ≤ w.value x) :
    volume G ≤ ENNReal.ofReal (‖w‖ ^ p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  set μ : Measure (Fin n → ℝ) :=
    volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))
  -- `volume G ≤ ∫⁻_G ‖w.value‖ₑ ^ p`
  have h1 : volume G ≤ ∫⁻ x in G, ‖w.value x‖ₑ ^ p := by
    calc volume G = ∫⁻ _ in G, (1 : ENNReal) := by
          rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ x in G, ‖w.value x‖ₑ ^ p := by
          refine lintegral_mono_ae ?_
          filter_upwards [hw] with x hx
          refine ENNReal.one_le_rpow ?_ hp0
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.one_le_ofReal.2 (hx.trans (le_abs_self _))
  -- `∫⁻_G ‖w.value‖ₑ ^ p ≤ ∫⁻ ‖w.value‖ₑ ^ p ∂μ = eLpNorm w.value p μ ^ p`
  have h2 : ∫⁻ x in G, ‖w.value x‖ₑ ^ p ≤ eLpNorm w.value (ENNReal.ofReal p) μ ^ p := by
    rw [eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable _), hpr, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp0]
    exact lintegral_mono' (Measure.restrict_mono (fun x _ => by simp) le_rfl) le_rfl
  -- `eLpNorm w.value p μ ^ p = ofReal (‖w.value‖ ^ p) ≤ ofReal (‖w‖ ^ p)`
  have h3 : eLpNorm w.value (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (‖w.value‖ ^ p) := by
    rw [Lp.norm_def, ENNReal.toReal_rpow, ENNReal.ofReal_toReal
      (ENNReal.rpow_ne_top_of_nonneg hp0.le (Lp.eLpNorm_ne_top _))]
  have h4 : ‖w.value‖ ≤ ‖w‖ := WithLp.norm_fst_le (x := (w : WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p) μ × Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ)))
  calc volume G ≤ eLpNorm w.value (ENNReal.ofReal p) μ ^ p := h1.trans h2
    _ = ENNReal.ofReal (‖w.value‖ ^ p) := h3
    _ ≤ ENNReal.ofReal (‖w‖ ^ p) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) h4 hp0.le)

end PLaplace.Capacity

end Q1Helpers

open MeasureTheory
open scoped ContDiff ENNReal

namespace PLaplace.Capacity

/-- The whole-space capacity is monotone. -/
theorem wholeCap_mono {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    Monotone (capacity (n := n) p) := by
  have _ : 1 < p := hp
  intro E F hEF
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨G, hG, hFG, h⟩ := hw
  exact iInf₂_le w ⟨G, hG, hEF.trans hFG, h⟩

/-- The whole-space capacity of an arbitrary set is the infimum of the capacities of its open
supersets. -/
theorem wholeCap_eq_iInf_open {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (E : Set (Fin n → ℝ)) :
    capacity p E = ⨅ (G : Set (Fin n → ℝ)) (_ : IsOpen G) (_ : E ⊆ G), capacity p G := by
  refine le_antisymm (le_iInf₂ fun G _ => le_iInf fun hEG => wholeCap_mono hp hEG) ?_
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨G, hG, hEG, h⟩ := hw
  refine (iInf₂_le G hG).trans ((iInf_le _ hEG).trans ?_)
  exact iInf₂_le w ⟨G, hG, subset_rfl, h⟩

/-- Lebesgue outer measure is at most the whole-space capacity, with coefficient one. -/
theorem volume_le_wholeCap {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (E : Set (Fin n → ℝ)) :
    volume E ≤ capacity p E := by
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨G, _, hEG, h⟩ := hw
  exact (measure_mono hEG).trans (Q1_volume_le_ofReal_norm_rpow hp w G h)

/-- Every polar set has a Borel polar superset. -/
theorem exists_polar_borel_superset {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {E : Set (Fin n → ℝ)} (h : IsPolar p E) :
    ∃ H : Set (Fin n → ℝ), E ⊆ H ∧ MeasurableSet H ∧ IsPolar p H := by
  have hG : ∀ j : ℕ, ∃ G : Set (Fin n → ℝ), IsOpen G ∧ E ⊆ G ∧
      capacity p G < ((j : ℝ≥0∞))⁻¹ := by
    intro j
    have hlt : capacity p E < ((j : ℝ≥0∞))⁻¹ := by
      rw [show capacity p E = 0 from h]
      exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j)
    rw [wholeCap_eq_iInf_open hp E] at hlt
    obtain ⟨G, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hGo, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hEG, hlt⟩ := iInf_lt_iff.1 hlt
    exact ⟨G, hGo, hEG, hlt⟩
  choose G hGo hEG hGlt using hG
  refine ⟨⋂ j, G j, Set.subset_iInter hEG,
    MeasurableSet.iInter fun j => (hGo j).measurableSet, ?_⟩
  by_contra hne
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hne
  exact (lt_irrefl _) ((wholeCap_mono hp (Set.iInter_subset G j)).trans_lt
    ((hGlt j).trans hj))

end PLaplace.Capacity

end
