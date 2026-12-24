/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
import LeanPool.KPZDirectedLandscape.TASEP.Height.Labels
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds2

/-!
# Eligible tags and a common threshold domain

For small mesh the one-based labels are in range and decrease as the
observations increase. Thus the transposed transfer term is ordered as in
equation (3.22) of the Acta edition of MQR. Lower thresholds give a common real
domain for tuple integrals.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- At an eligible tag, the natural label is the one-based particle index. -/
theorem packedLabel_eq_succ_of_observationLabel {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (x b : ℝ) (i : Fin (TASEP.packedSites h ε).card)
    (hi : (i.val : ℤ) + 1 = TASEP.observationLabel h ε r x b) :
    packedLabel h ε r x b = i.val + 1 := by
  unfold packedLabel
  rw [← hi]
  omega

/-- On the eventual eligible embeddings, the transfer indicator in the
transposed kernel has the spatial order of its two arguments. -/
theorem packed_labels_eventually_reversed {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (hξ : Function.Injective ξ) :
    ∀ᶠ ε : TASEP.Positive in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ∃ labels : Fin m ↪ Fin (TASEP.packedSites h ε).card,
        (∀ i, ((labels i).val : ℤ) + 1 = TASEP.observationLabel h ε r (ξ i) (b i)) ∧
        ∀ i l, labels l < labels i ↔ ξ i < ξ l := by
  have hsep (i l : Fin m) :
      ∀ᶠ ε : TASEP.Positive in comap Subtype.val (𝓝[>] (0 : ℝ)),
        ξ i < ξ l → TASEP.observationLabel h ε r (ξ l) (b l) <
          TASEP.observationLabel h ε r (ξ i) (b i) := by
    by_cases hlt : ξ i < ξ l
    · have hpos : 0 < 2 * (ξ l - ξ i) := mul_pos (by norm_num) (sub_pos.mpr hlt)
      have hlim := TASEP.packed_label_diff_scaled_tendsto h r (ξ i) (ξ l) (b i) (b l)
      filter_upwards [hlim.eventually_const_lt hpos] with ε hdiff _
      have hreal := pos_of_mul_pos_right hdiff ε.property.le
      have hlt' : (TASEP.observationLabel h ε r (ξ l) (b l) : ℝ) <
          (TASEP.observationLabel h ε r (ξ i) (b i) : ℝ) := by linarith only [hreal]
      exact_mod_cast hlt'
    · exact Eventually.of_forall fun _ hlt' => (hlt hlt').elim
  filter_upwards [TASEP.packed_labels_eventually h r ξ b hξ,
    eventually_all.mpr (fun i => eventually_all.mpr (hsep i))] with ε hlabels horder
  obtain ⟨labels, hl⟩ := hlabels
  refine ⟨labels, hl, fun i l => ?_⟩
  have hforward (p q : Fin m) (hpq : ξ p < ξ q) : labels q < labels p := by
    have hlt := horder p q hpq
    rw [← hl p, ← hl q] at hlt
    change (labels q).val < (labels p).val
    omega
  refine ⟨fun hij => ?_, hforward i l⟩
  rcases lt_trichotomy (ξ i) (ξ l) with hlt | heq | hgt
  · exact hlt
  · exact (hij.ne (congrArg labels (hξ heq).symm)).elim
  · exact ((hforward l i hgt).not_gt hij).elim

/-- A higher threshold is a restriction of the measure on the common lower
half-lines. -/
theorem restrict_packed_fredholmMeasure {m : ℕ} {a b : Fin m → ℝ} (hab : a ≤ b) :
    (fredholmMeasure a).restrict (Fredholm.thresholdSet b) = fredholmMeasure b := by
  rw [fredholmMeasure, Measure.restrict_restrict (Fredholm.measurableSet_thresholdSet b)]
  change (Measure.count.prod volume).restrict (Fredholm.thresholdSet b ∩ Fredholm.thresholdSet a) =
    (Measure.count.prod volume).restrict (Fredholm.thresholdSet b)
  congr 1
  exact Set.inter_eq_left.mpr fun z hz => (hab z.1).trans_lt hz

/-- The same restriction acts in every coordinate of the sampled minor. -/
theorem restrict_packed_fredholmMinorMeasure {m : ℕ} {a b : Fin m → ℝ} (hab : a ≤ b) (j : ℕ) :
    (fredholmMinorMeasure a j).restrict (Set.univ.pi fun _ : Fin j => Fredholm.thresholdSet b) =
      fredholmMinorMeasure b j := by
  let _ : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
  unfold fredholmMinorMeasure
  rw [Measure.restrict_pi_pi]
  simp only [restrict_packed_fredholmMeasure hab]

end KPZDirectedLandscape.KPZFixedPoint
