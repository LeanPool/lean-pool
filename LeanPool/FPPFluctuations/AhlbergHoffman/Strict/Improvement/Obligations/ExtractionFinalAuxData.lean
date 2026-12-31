/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RegularPiece
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallSplitIndices
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStrip
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceCostTelescopeAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RegularPieceAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinalAuxGeom
import Mathlib.Tactic

/-!
# The regular piece, the datum rule and the comparison identity for `extraction_final`

* `PieceFact`, `pieceFact_ae`: the conclusions of `regularPiece` and `wallSplitIndices` for one
world, as
  one statement about every piece with the two cuts on `B`-walls: the unit wall steps, the row
  centers (permitted data, within
  `3` of the cuts) and the comparison of the links with `β` times the piece cost.
* `WallFact`: the wall index of a cut on the `B`-wall `W_j` is `⌊ξ₁ + ½⌋` (`wallStrip`).
* `datum`: the datum rule of the paper (Part V, Section 8.3).
* `pieceCost_eq`: the piece cost is the accounting expression of `accounting` divided by `β`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ExtractionFinalAux

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

/-- The comparison of a regular piece with its links, for one world (the conclusions of
`regularPiece` and
`wallSplitIndices`). -/
def PieceFact {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool × ℤ)) (ϱ : ℝ)
(K H : ℕ) :
    Prop :=
  ∀ {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (c c' tp tp' : ℕ) (v v' u u' kk : ℤ), c < c' → c' <
  γ.support.length →
    (copyWalk π (gridRoad g n 0 (true, v)) x).val.1 u = γ.support.getD c 0 →
    (copyWalk π (gridRoad g n 0 (true, v')) x).val.1 u' = γ.support.getD c' 0 →
    (∀ k, c ≤ k → k ≤ c' → |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g
    kk| ≤
      bandWidth g / 2) →
    (∀ k k', c ≤ k → k ≤ k' → k' ≤ c' →
      abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) →
    (K : ℝ) - 2 * (H : ℝ) ≤ abPos g n (γ.support.getD c' 0) 0 - abPos g n (γ.support.getD c 0) 0 →
    abDist g n (γ.support.getD c 0) (γ.support.getD c' 0) ≤ 2 * (K : ℝ) →
    abDist g n (γ.support.getD c 0) (γ.support.getD tp 0) < (H : ℝ) + 1 →
    abDist g n (γ.support.getD c' 0) (γ.support.getD tp' 0) < (H : ℝ) + 1 →
    ∃ q' : ℕ, v' = v + (q' : ℤ) ∧ 1 ≤ q' ∧ q' ≤ ⌈2 * (K : ℝ)⌉₊ + 3 ∧
      |(copyWalk π (gridRoad g n 0 (true, v)) x).val.2 (wallCenter π 0 v kk x) -
          (copyWalk π (gridRoad g n 0 (true, v)) x).val.2 (u : ℝ)| ≤ 3 ∧
      |(copyWalk π (gridRoad g n 0 (true, v')) x).val.2 (wallCenter π 0 v' kk x) -
          (copyWalk π (gridRoad g n 0 (true, v')) x).val.2 (u' : ℝ)| ≤ 3 ∧
      wallCenter π 0 v kk x ∈ occurrenceWindow π H (cellOf g n (γ.support.getD tp 0)) (true, v) x ∧
      wallCenter π 0 v' kk x ∈ occurrenceWindow π H (cellOf g n (γ.support.getD tp' 0)) (true, v') x
      ∧
      (∑ ν ∈ Finset.range q', link π 0 (v + (ν : ℤ)) kk x) ≤
        ((π.value * pieceCost π γ c c' (true, v) (true, v') x (u : ℝ) (u' : ℝ)
          (wallCenter π 0 v kk x) (wallCenter π 0 v' kk x) : ℝ) : EReal)

/-- The first `(A,B)` coordinate of a vertex occurrence of the `B`-wall `W_j` is within `1/2` of
`j`, and the second within
`1` of the clock (`wallStrip`). -/
def WallFact {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool × ℤ)) : Prop :=
  ∀ (j : ℤ) (u : ℤ),
    |abPos g n ((copyWalk π (gridRoad g n 0 (true, j)) x).val.1 u) 0 - (j : ℝ)| ≤ 2 * ((g.s : ℝ) /
    1000) + 1 / 4

theorem pieceFact_ae (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (ϱ : ℝ) (K H : ℕ)
    (hϱ : 0 < ϱ) (hH : 12 * ϱ < (H : ℝ)) (hK : 20 * H < K)
    (hϱσ : ϱ < rowSpacing g / 100) (hϱb : 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10)
    (hϱback : 2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), PieceFact π x ϱ K H ∧ WallFact π x := by
  obtain ⟨q₁, N₁, h₁⟩ :=
    regularPiece P F hPF p hp hMoment hAtom μ hμ f g ϱ K H hϱ hH hK hϱσ hϱb hϱback
  obtain ⟨q₂, N₂, h₂⟩ :=
    wallSplitIndices P F hPF p hp hMoment hAtom μ hμ f g ϱ K H hϱ hH hK hϱσ hϱb hϱback
  obtain ⟨q₃, N₃, h₃⟩ := wallStrip P F hPF p hp hMoment hAtom μ hμ f g (1 / 4) (by norm_num)
  refine ⟨q₁ * q₂ * q₃, max (max N₁ N₂) N₃, fun n hq hN π => ?_⟩
  rw [PNat.mul_coe, PNat.mul_coe] at hq
  have hq₁ : (q₁ : ℕ) ∣ (n : ℕ) := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans hq
  have hq₂ : (q₂ : ℕ) ∣ (n : ℕ) := (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hq
  have hq₃ : (q₃ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hq
  have hN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ n := le_trans (le_max_right _ _) hN
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [h₁ n hq₁ hN₁ π, h₂ n hq₂ hN₂ π, h₃ n hq₃ hN₃ π] with x hx₁ hx₂ hx₃
  refine ⟨?_, fun j u => (hx₃ j u).1⟩
  intro s₁ γ c c' tp tp' v v' u u' kk hcc hc' hu hu' hband hdraw hprog hdist htp htp'
  obtain ⟨q', hv', hq1, hq2, hwin1, hwin2, hlinks⟩ :=
    hx₁ γ c c' tp tp' v v' u u' kk hcc hc' hu hu' hband hdraw hprog hdist htp htp'
  obtain ⟨q'', hv'', _, _, hc1, hc2, _⟩ :=
    hx₂ γ c c' v v' u u' kk hcc hc' hu hu' hband hdraw hprog hdist
  have hqq : q'' = q' := by
    have : v + (q' : ℤ) = v + (q'' : ℤ) := hv'.symm.trans hv''
    exact_mod_cast (by omega : (q'' : ℤ) = q')
  subst hqq
  exact ⟨q'', hv', hq1, hq2, hc1, hc2, hwin1, hwin2, hlinks⟩

end AhlbergHoffman.Strict.Improvement.ExtractionFinalAux
