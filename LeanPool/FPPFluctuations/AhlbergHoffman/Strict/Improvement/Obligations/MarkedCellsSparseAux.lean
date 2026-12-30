/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedCellsSparseAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparsePath
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MetricLowerDeficitProb

/-!
# Proof of `markedCells_sparse`

* `measure_isMarkedCell_le`: a marked cell is a lower deviation of the passage time among vertex
pairs of a box of side
  `C₁ n` (the restricted passage time dominates the passage time).
* `eventually_measure_isMarkedCell_le`: by `metric_lowerDeficit_prob`, `P(z marked) ≤ n⁻⁸` for all
large `n`.
* `markedCells_sparse_aux`: `sparse_path` with `q = (2 C_K + 1)²` color classes, `p = n⁻⁸` and `L =
A N` gives
  `E maxMarkedCells ≤ C (A N + 1) n⁻⁴ ≤ ε N / n³` for `n` large.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.MarkedCellsSparseAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- A marked cell is a lower deviation of the passage time among vertex pairs of a box of side `C₁
n` of the plane.
-/
theorem measure_isMarkedCell_le (P : Measure Config) (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (z : ℤ
  × ℤ) :
    P {ω : Config | IsMarkedCell g n CK z ω} ≤
      ⨆ a : Plane, P {ω : Config | ∃ x y : ℤ × ℤ,
          (∀ i : Fin 2, |toPlane x i - a i| ≤ boxRadius g CK * ((n : ℕ) : ℝ)) ∧
          (∀ i : Fin 2, |toPlane y i - a i| ≤ boxRadius g CK * ((n : ℕ) : ℝ)) ∧
          (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - ((n : ℕ) : ℝ) ^ (9 / 10 : ℝ)} :=
            by
  refine le_iSup_of_le (boxCenter g n z) (measure_mono ?_)
  rintro ω ⟨x, y, hx, hy, hlt⟩
  refine ⟨x, y, inWindow_coord_le g n CK hx, inWindow_coord_le g n CK hy, ?_⟩
  have h1 := (passageTime_le_restrictedPassage ω (windowEdges g n CK z) x y).trans_lt hlt
  have h2 := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 h1
  simpa using h2

/-- For `n` large, every cell is marked with probability at most `n⁻⁸` (`metric_lowerDeficit_prob`).
-/
theorem eventually_measure_isMarkedCell_le (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (g : RoadGeometry f) (CK : ℕ) :
    ∃ N₁ : ℕ, ∀ n : ℕ+, N₁ ≤ (n : ℕ) → ∀ z : ℤ × ℤ,
      P {ω : Config | IsMarkedCell g n CK z ω} ≤ ENNReal.ofReal (1 / ((n : ℕ) : ℝ) ^ 8) := by
  have hT := metric_lowerDeficit_prob P F hPF p hp hMoment hAtom μ hμ (boxRadius g CK)
    (boxRadius_pos g CK) 8
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) <
    1)))
  refine ⟨N₁, fun n hn z => ?_⟩
  have h1 := hN₁ (n : ℕ) hn
  have h2 := measure_isMarkedCell_le P g n CK z
  have hn0 : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have h3 : ENNReal.ofReal (1 / ((n : ℕ) : ℝ) ^ 8) = (((n : ℕ) : ℝ≥0∞) ^ 8)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hn0.le,
      ENNReal.ofReal_natCast]
  rw [h3]
  refine h2.trans (ENNReal.le_inv_iff_mul_le.2 ?_)
  rw [mul_comm]
  exact h1.le

/-- The expected largest number of marked cells met by a path of `A N` steps is at most `ε N / n³`
for `n` large.
-/
theorem markedCells_sparse_aux (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (g : RoadGeometry f) (CK A : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n → ∀ Nn : ℕ, 1 ≤ Nn →
      ∫⁻ ω, maxMarkedCells g n CK ω (A * Nn) ∂P ≤ ENNReal.ofReal (ε * (Nn : ℝ) / (n : ℝ) ^ 3) := by
  classical
  intro ε hε
  let m : ℕ+ := ⟨2 * CK + 1, Nat.succ_pos _⟩
  have hm : (m : ℤ) = 2 * (CK : ℤ) + 1 := by
    change ((2 * CK + 1 : ℕ) : ℤ) = _
    push_cast
    rfl
  obtain ⟨col, hcol⟩ := exists_coloring m
  obtain ⟨C, hC, hsp⟩ := sparse_path (m * m)
  obtain ⟨N₁, hN₁⟩ := eventually_measure_isMarkedCell_le P F hPF p hp hMoment hAtom hμ g CK
  refine ⟨⟨max N₁ ⌈C * ((A : ℝ) + 1) / ε⌉₊ + 1, Nat.succ_pos _⟩, fun n hn Nn hNn => ?_⟩
  have hn' : max N₁ ⌈C * ((A : ℝ) + 1) / ε⌉₊ + 1 ≤ (n : ℕ) := (PNat.coe_le_coe _ _).2 hn
  have hpn := hN₁ n (by omega)
  have hsp1 := (hsp Config P (fun z => {ω : Config | IsMarkedCell g n CK z ω})
    (fun z => measurableSet_isMarkedCell g n CK z) col
    (fun r => iIndepSet_isMarkedCell hPF g n CK col
      (fun z z' h1 h2 => by simpa [hm] using hcol z z' h1 h2) r)
    (1 / ((n : ℕ) : ℝ) ^ 8) hpn).1 (A * Nn)
  have hint : ∀ ω : Config, maxMarkedCells g n CK ω (A * Nn) =
      ⨆ (y : ℤ × ℤ) (γ : grid.Walk 0 y) (_ : γ.length ≤ A * Nn),
        ∑ z ∈ γ.support.toFinset, ({ω : Config | IsMarkedCell g n CK z ω}).indicator (1 : Config →
          ℝ≥0∞) ω := by
    intro ω
    simp only [maxMarkedCells, Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
  calc ∫⁻ ω, maxMarkedCells g n CK ω (A * Nn) ∂P
      = ∫⁻ ω, ⨆ (y : ℤ × ℤ) (γ : grid.Walk 0 y) (_ : γ.length ≤ A * Nn),
        ∑ z ∈ γ.support.toFinset, ({ω : Config | IsMarkedCell g n CK z ω}).indicator (1 : Config →
          ℝ≥0∞) ω ∂P :=
          lintegral_congr hint
    _ ≤ ENNReal.ofReal (C * (((A * Nn : ℕ) : ℝ) + 1) * Real.sqrt (1 / ((n : ℕ) : ℝ) ^ 8)) := hsp1
    _ ≤ ENNReal.ofReal (ε * (Nn : ℝ) / (n : ℝ) ^ 3) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hN : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
      have hNpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by linarith
      have hNn1 : (1 : ℝ) ≤ (Nn : ℝ) := by exact_mod_cast hNn
      have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      have hsq : Real.sqrt (1 / ((n : ℕ) : ℝ) ^ 8) = 1 / ((n : ℕ) : ℝ) ^ 4 := by
        rw [show 1 / ((n : ℕ) : ℝ) ^ 8 = (1 / ((n : ℕ) : ℝ) ^ 4) ^ 2 by field_simp,
          Real.sqrt_sq (by positivity)]
      rw [hsq]
      have hceil : C * ((A : ℝ) + 1) / ε ≤ ((n : ℕ) : ℝ) := by
        have h1 := Nat.le_ceil (C * ((A : ℝ) + 1) / ε)
        have h2 : ⌈C * ((A : ℝ) + 1) / ε⌉₊ ≤ (n : ℕ) := by omega
        exact h1.trans (by exact_mod_cast h2)
      have hCA : C * ((A : ℝ) + 1) ≤ ε * ((n : ℕ) : ℝ) := by
        have := (div_le_iff₀ hε).1 hceil
        linarith
      have hkey : C * (((A * Nn : ℕ) : ℝ) + 1) ≤ ε * ((n : ℕ) : ℝ) * (Nn : ℝ) := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hCA (by linarith : (0 : ℝ) ≤ Nn)]
      calc C * (((A * Nn : ℕ) : ℝ) + 1) * (1 / ((n : ℕ) : ℝ) ^ 4)
          = C * (((A * Nn : ℕ) : ℝ) + 1) / ((n : ℕ) : ℝ) ^ 4 := by ring
        _ ≤ ε * ((n : ℕ) : ℝ) * (Nn : ℝ) / ((n : ℕ) : ℝ) ^ 4 := by gcongr
        _ = ε * (Nn : ℝ) / ((n : ℕ) : ℝ) ^ 3 := by field_simp

end AhlbergHoffman.Strict.Improvement.MarkedCellsSparseAux
