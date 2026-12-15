/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJIidAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessLocalAux

/-! # Locality in the enlarged observation region -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccessJIidAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Enlarging a centered cell neighborhood by the distance between its centers. -/
theorem observation_subset {b z : ℤ × ℤ} {K r : ℕ} (hb : b ∈ neighbors K z) :
    observationRegion g n r b ⊆ observationRegion g n (3 * K + r) z := by
  intro y hy i
  simp only [neighbors, Finset.mem_product, Finset.mem_Icc] at hb
  fin_cases i
  · have h := hy 0
    change (b.1 : ℝ) - r ≤ abCoord g ((1 / (n : ℝ)) • y) 0 ∧
      abCoord g ((1 / (n : ℝ)) • y) 0 < b.1 + r + 1 at h
    change (z.1 : ℝ) - (3 * K + r : ℕ) ≤ abCoord g ((1 / (n : ℝ)) • y) 0 ∧
      abCoord g ((1 / (n : ℝ)) • y) 0 < z.1 + (3 * K + r : ℕ) + 1
    push_cast
    have h1 : (z.1 : ℝ) - 3 * K ≤ b.1 := by exact_mod_cast hb.1.1
    have h2 : (b.1 : ℝ) ≤ z.1 + 3 * K := by exact_mod_cast hb.1.2
    constructor <;> linarith only [h.1, h.2, h1, h2]
  · have h := hy 1
    change (b.2 : ℝ) - r ≤ abCoord g ((1 / (n : ℝ)) • y) 1 ∧
      abCoord g ((1 / (n : ℝ)) • y) 1 < b.2 + r + 1 at h
    change (z.2 : ℝ) - (3 * K + r : ℕ) ≤ abCoord g ((1 / (n : ℝ)) • y) 1 ∧
      abCoord g ((1 / (n : ℝ)) • y) 1 < z.2 + (3 * K + r : ℕ) + 1
    push_cast
    have h1 : (z.2 : ℝ) - 3 * K ≤ b.2 := by exact_mod_cast hb.2.1
    have h2 : (b.2 : ℝ) ≤ z.2 + 3 * K := by exact_mod_cast hb.2.2
    constructor <;> linarith only [h.1, h.2, h1, h2]

theorem observation_mono {r R : ℕ} (h : r ≤ R) (z : ℤ × ℤ) :
    observationRegion g n r z ⊆ observationRegion g n R z := by
  intro y hy i
  have hr : (r : ℝ) ≤ R := by exact_mod_cast h
  exact ⟨le_trans (sub_le_sub_left hr _) (hy i).1,
    lt_of_lt_of_le (hy i).2 (by linarith only [hr])⟩

/-- Distinct sites of one translate have disjoint enlarged input regions. -/
theorem disjoint_regions (S R : ℕ) (hS : 2 * R < S) (c : ℤ × ℤ) {z z' : ℤ × ℤ}
    (hz : (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2)
    (hz' : (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2) (hne : z ≠ z') :
    Disjoint (observationRegion g n R z) (observationRegion g n R z') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have h0 := hy 0
  have h1 := hy 1
  have h0' := hy' 0
  have h1' := hy' 1
  simp only [cellCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h0' h1'
  exact hne (Prod.ext
    (AccessFieldIidAux.eq_of_mem_cells hS hz.1 hz'.1 h0.1 h0.2 h0'.1 h0'.2)
    (AccessFieldIidAux.eq_of_mem_cells hS hz.2 hz'.2 h1.1 h1.2 h1'.1 h1'.2))

/-- The real access field is local in any larger observation region. -/
theorem accessField_local (π : RoadPair P g n) (S rObs R : ℕ) (hR : rObs ≤ R)
    (z : ℤ × ℤ) (x y : World π.U (Bool × ℤ)) :
    accessField π S rObs z (mergeWorld (observationRegion g n R z) x y) =
      accessField π S rObs z x := by
  unfold accessField boxCharge condMean
  simp only [WindowQuantitiesLocal.mergeWorld_mergeWorld_left (observation_mono hR z)]

/-- The local box of a neighboring cut lies in the enlarged box. -/
theorem cut_region_subset (ap : AccessParams) (r₀ : ℕ) {b z : ℤ × ℤ}
    (hb : b ∈ neighbors ap.K z) :
    observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b ⊆
      observationRegion g n (7 * ap.K + ap.rObs + ap.H + r₀ + 12) z := by
  have h := observation_subset (g := g) (n := n)
    (r := 4 * ap.K + ap.rObs + ap.H + r₀ + 12) hb
  have he : 3 * ap.K + (4 * ap.K + ap.rObs + ap.H + r₀ + 12) =
      7 * ap.K + ap.rObs + ap.H + r₀ + 12 := by omega
  rwa [he] at h

/-- Every neighboring cut excess is local in the enlarged box. -/
theorem ae_cutExcess_local
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
    (π : RoadPair P g n) (hn : 2 * latticeConstant g ≤ (n : ℝ))
    (ap : AccessParams) (r₀ : ℕ) (hm : 4 < ap.m) (hH : ap.H = 4 * (ap.m + 2))
    (hK : 20 * (ap.H + r₀ + 10) < ap.K) (z b : ℤ × ℤ) (hb : b ∈ neighbors ap.K z) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ y : World π.U (Bool × ℤ),
      cutExcess π ap b (mergeWorld
        (observationRegion g n (7 * ap.K + ap.rObs + ap.H + r₀ + 12) z) x y) =
      cutExcess π ap b x := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have ht := ae_all_iff.2 fun ℓ : Bool × ℤ =>
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 ℓ)
  filter_upwards [ht] with x hx y
  apply (CutExcessLocalAux.selection_eq π ap b x _ ?_).2
  intro face j hj
  have hj' : j ≤ ap.m := by
    have := (Finset.mem_Icc.mp hj).2
    change j ≤ max ap.m 1 at this
    omega
  have h := CutExcessLocalAux.candidate_eq hn π ap r₀ hH hK b face j hj'
    x (mergeWorld (observationRegion g n (7 * ap.K + ap.rObs + ap.H + r₀ + 12) z) x y) (hx _)
  rwa [WindowQuantitiesLocal.mergeWorld_mergeWorld_of_subset (cut_region_subset ap r₀ hb)] at h

/-- Simultaneously, the tail fields use only their enlarged input regions. -/
theorem ae_field_local
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
    (π : RoadPair P g n) (hn : 2 * latticeConstant g ≤ (n : ℝ))
    (ap : AccessParams) (r₀ : ℕ) (hm : 4 < ap.m) (hH : ap.H = 4 * (ap.m + 2))
    (hK : 20 * (ap.H + r₀ + 10) < ap.K) (cS : ℝ) (z : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      field π ap cS z (mergeWorld
        (observationRegion g n (7 * ap.K + ap.rObs + ap.H + r₀ + 12) z) x y) =
      field π ap cS z x := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hE := ae_all_iff.2 fun b => ae_all_iff.2 fun hb : b ∈ neighbors ap.K z =>
    ae_cutExcess_local F hPF p hp hMoment hAtom hμ π hn ap r₀ hm hH hK z b hb
  filter_upwards [hE] with x hx
  apply Eventually.of_forall
  intro y
  unfold field
  rw [accessField_local π ap.S ap.rObs _ (by omega) z x y]
  rw [Finset.sum_congr rfl (fun b hb => hx b hb y)]

end AhlbergHoffman.Strict.Improvement.AccessJIidAux
