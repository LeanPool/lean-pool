/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjoint
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedCellsSparseAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxMeas

/-! # Disjoint observation regions and local cut excess -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CutExcessTailSumAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Separated cell boxes are disjoint. -/
theorem disjoint_regions (ρ : ℕ) {z z' : ℤ × ℤ}
    (hsep : (2 * (ρ : ℤ) + 2 ≤ |z.1 - z'.1|) ∨
      (2 * (ρ : ℤ) + 2 ≤ |z.2 - z'.2|)) :
    Disjoint (observationRegion g n ρ z) (observationRegion g n ρ z') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have hc (k : Fin 2) : |cellCoord z k - cellCoord z' k| < 2 * (ρ : ℝ) + 2 := by
    have h := hy k
    have h' := hy' k
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  rcases hsep with h | h
  · have hh := hc 0
    simp only [cellCoord, Matrix.cons_val_zero] at hh
    have h' : 2 * (ρ : ℝ) + 2 ≤ |(z.1 : ℝ) - z'.1| := by exact_mod_cast h
    exact (not_lt_of_ge h') hh
  · have hh := hc 1
    simp only [cellCoord, Matrix.cons_val_one, Matrix.cons_val_zero] at hh
    have h' : 2 * (ρ : ℝ) + 2 ≤ |(z.2 : ℝ) - z'.2| := by exact_mod_cast h
    exact (not_lt_of_ge h') hh

/-- A fixed finite coloring separates all locality boxes. -/
theorem locality_coloring (ρ : ℕ) :
    ∃ col : ℤ × ℤ → Fin ((2 * ρ + 2) ^ 2),
      ∀ {z z'}, col z = col z' → z ≠ z' →
        Disjoint (observationRegion g n ρ z) (observationRegion g n ρ z') := by
  let d : ℕ+ := ⟨2 * ρ + 2, by omega⟩
  obtain ⟨col, hc⟩ := MarkedCellsSparseAux.exists_coloring d
  have hd : ((d * d : ℕ+) : ℕ) = (2 * ρ + 2) ^ 2 := by
    change (2 * ρ + 2) * (2 * ρ + 2) = (2 * ρ + 2) ^ 2
    ring
  refine ⟨fun z => Fin.cast hd (col z), ?_⟩
  intro z z' he hne
  have he' : col z = col z' := by simpa only [Fin.cast_inj] using he
  apply disjoint_regions ρ
  simpa only [d, PNat.mk_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc z z' he' hne

/-- Locality holds uniformly in the real normalization parameter. -/
theorem ae_local (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
    (π : RoadPair P g n) (ap : AccessParams) (r₀ : ℕ)
    (hm : 4 < ap.m) (hH : ap.H = 4 * (ap.m + 2))
    (hK : 20 * (ap.H + r₀ + 10) < ap.K)
    (hn : 2 * latticeConstant g ≤ (n : ℝ)) (b : ℤ × ℤ) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      cutExcess π ap b (mergeWorld
        (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y) =
        cutExcess π ap b x := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hall := ae_all_iff.mpr (fun ℓ : Bool × ℤ =>
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 ℓ))
  filter_upwards [hall] with x hx
  exact Filter.Eventually.of_forall fun y => by
    apply (CutExcessLocalAux.selection_eq π ap b x _ ?_).2
    intro face j hj
    have hj' : j ≤ ap.m := by
      have := (Finset.mem_Icc.mp hj).2
      change j ≤ max ap.m 1 at this
      omega
    exact CutExcessLocalAux.candidate_eq hn π ap r₀ hH hK b face j hj' x y (hx _)

end AhlbergHoffman.Strict.Improvement.CutExcessTailSumAux
