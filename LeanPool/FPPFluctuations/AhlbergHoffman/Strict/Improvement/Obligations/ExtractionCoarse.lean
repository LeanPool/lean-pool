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
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinal

/-!
# Coarse structure of the comparison path (steps (1)–(3) of the proof of Part V, Proposition 8.3:
fine increments, cuts and cones, retained cost)

Source: Part V, Section 8.3. Almost surely in the world, on the events `E1` (the comparison path `γ
= boundedMinimizer x.1 0 z₁ (K₁ |z₁|₁)`, `z₁ = nearestVertex (n N e)`, with `|Q_n(γ)| ≤ N/n`, `|γ| ≤
C₀ n N`; `comparisonPath_long`),
`E2` (`maxMarkedCells g n R_m x.1 (A N) ≤ τ_n N/n³`; `markedCells_sparse`) and `E3`
(`maxCutExcessTail … (λ n/a_n) (A N) ≤ D_n N π.value/a_n`; `cutExcess_tailSum`), the coarse
structure of the path exists:
* the coarse `K`-exit marks `t 0 < … < t m'` (the marks `1, …, m'+1` of `exitMark g n K γ`), their
terminal arc starts `ea`, cuts `c` (`markCut`), entry walls `ℓ` (`markWall`) and cut occurrences `u`
(`markCutOccurrence`), with the geometry of Lemma 7.3
  (`marks_cuts_geometry`, with `exitMark_succ_spec`, `terminalArcStart_spec`, `markCut_spec`): cuts
  in the terminal arcs, within `H_w + 1` of the marks, arcs after the preceding marks, piece
  displacements in `[K/2, 2K]`, pieces within `3K` of their start, end fragments within `3K`;
* the fine marks of radius `ϱ` and increments `incr` (`fineIncrements`), a set `Bf` of bad fine
increments (the mass outside `U`, `extreme_modulus` with `directionNeighborhood`: `|Bf| ≤ ε_n N`,
`∑_{Bf} μ ≤ ε_n N`, `∑ μ ≤ 2N`) and the good ones directed along the road (`z ∈ 𝒢_κ`, `|y| ≤ ½ η σ
μ`, `κ ≤ 1/2`);
* the removed set `R ⊆ range m'` of `orderedPieces` (with `coneConstants` and `marksOnPath`) with
`|R| ≤ ε_n N`;
* the retained geometry (8.10) for the centers `cellOf (γ (c i))`, `i ∉ R` (the set `𝒮_N` of
`tailLoss`): the order, box and multiplicity bounds in the cone coordinates `E`;
* the retained cost (8.9): for every permitted choice of data `xBar` (in the occurrence windows),
`∑_{i ∉ R} pieceCost … ≤ ε_n N` (`pieceExcessLower`, `jointCutBound`, `retainedCost` with
`boundary_cuts`).
Quantifiers: those of `extraction_pathwise` up to the events, without `c, C_j, C_K` (they belong to
the columns); `ε₁ → 0` depends only on `τ, D` (and `g, B, δ, η`). Uniform over the initial direction
neighborhoods
(Part V, Section 8.3 and (8.11)). Uses `comparisonPath_long`, `markedCells_sparse`,
`cutExcess_tailSum` (events), `marksOnPath`, `directionNeighborhood`, `fineIncrements`,
`pieceExcessLower`, `coneConstants`, `retainedCost`, `jointCutBound`, `boundary_cuts`,
`extreme_modulus`, `orderedPieces`, `markCut_exists`, `marks_cuts_geometry`, `integrated_tails`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Steps (1)–(3): the coarse structure of the comparison path (Part V, Section 8.3). Uniform over
the initial direction neighborhoods (Part V, Section 8.3 and (8.11)).
-/
theorem extraction_coarse
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ r₀₀ : ℕ,
      ∃ r₀ S rObs K Hw m : ℕ, r₀₀ ≤ r₀ ∧ m = 24 ∧ Hw = 4 * (m + 2) ∧ 20 * (Hw + r₀ + 10) < K ∧
        rObs = 4 * K + 2 * r₀ + 10 ∧ Even S ∧ 100 * (rObs + r₀) < S ∧
      ∃ 𝓔 : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact 𝓔 ∧ (∀ E ∈ 𝓔, E.det ≠ 0) ∧
      ∃ (a Hord δ₁ η₁ : ℝ) (m₀ : ℕ), 0 < a ∧ 0 ≤ Hord ∧ 1 ≤ m₀ ∧ 0 < δ₁ ∧ 0 < η₁ ∧
      ∃ (ϱ : ℝ) (Rm : ℕ), 0 < ϱ ∧ 12 * ϱ < (Hw : ℝ) ∧ ϱ < 1 / (100 * (q_s : ℝ)) ∧
        2 * (1 + 8000 / (q_s : ℝ)) * ϱ < (8000 / (q_s : ℝ)) / 500 ∧
        2 * ((8000 / (q_s : ℝ)) / 1000) + 4 * (1 - (8000 / (q_s : ℝ)) ^ 2) * ϱ < (8000 / (q_s : ℝ))
          / 20 ∧
        ϱ + 1 ≤ (Rm : ℝ) ∧ 3 * K ≤ Rm ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∀ η : ℝ, 0 < η → η ≤ η₁ →
        ∃ δ_dir : ℝ, 0 < δ_dir ∧ δ_dir ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
          ∀ e e' : Plane, ((e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) →
          ‖frameV g - e‖ ≤ δ_dir → ‖frameW g - e'‖ ≤ δ_dir →
          ∃ E ∈ 𝓔, ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
            ∀ (K₁ : ℕ) (C₀ : ℝ), 1 ≤ K₁ → 0 ≤ C₀ →
            ∃ (A₀ : ℕ) (lam : ℝ), 0 < lam ∧
            ∀ τ D : ℕ+ → ℝ, (∀ n, 0 ≤ τ n ∧ 0 ≤ D n) → Tendsto τ atTop (𝓝 0) → Tendsto D atTop (𝓝
              0) →
              ∃ ε₁ : ℕ+ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
                ∃ N₀ q' : ℕ+, ∀ n : ℕ+, N₀ ≤ n → (q' : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
                  π.value ≤ B n →
                  ∀ A : ℕ, A₀ ≤ A → ∀ Nn : ℕ, (n : ℕ) ^ 2 ≤ Nn →
                    letI := worldMeasurableSpace π.U (Bool × ℤ)
                    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
                      ∀ γ : grid.Walk 0 (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)),
                        boundedMinimizer x.1 0 (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e))
                            (K₁ * ((nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)).1.natAbs +
                              (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)).2.natAbs)) = some γ →
                        |walkExcess f.h n x.1 γ| ≤ (Nn : ℝ) / (n : ℝ) →
                        (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (Nn : ℝ) →
                        maxMarkedCells g n Rm x.1 (A * Nn) ≤ ENNReal.ofReal (τ n * (Nn : ℝ) / (n :
                          ℝ) ^ 3) →
                        maxCutExcessTail π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ x
                            (lam * (n : ℝ) / (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) (A * Nn) ≤
                          ENNReal.ofReal (D n * (Nn : ℝ) * π.value / (π.value + (n : ℝ) ^ (9 / 10 :
                            ℝ))) →
                        ∃ (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ) (rf : ℕ) (mf : ℕ
                          → ℕ) (Bf R : Finset ℕ) (κ : ℝ)
                      (incr : ℕ → Plane),
                        (∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i)) ∧
                        exitMark g n (K : ℝ) γ (m' + 2) = none ∧
                        (∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i)) ∧
                        (∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i ∧ abDist g n (γ.support.getD (c i) 0)
                          (γ.support.getD (t i) 0) < (Hw : ℝ) + 1) ∧
                        (∀ i, i < m' → t i < ea (i + 1)) ∧
                        (∀ i, i < m' → (K : ℝ) / 2 ≤ abDist g n (γ.support.getD (c i) 0)
                          (γ.support.getD (c (i + 1)) 0) ∧
        abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤ 2 * (K : ℝ) ∧
        ∀ k, c i ≤ k → k ≤ c (i + 1) → abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤
          3 * (K : ℝ)) ∧
                        ((∀ k, k ≤ c 0 → abDist g n (γ.support.getD 0 0) (γ.support.getD k 0) ≤
                          3 * (K : ℝ)) ∧
        ∀ k, c m' ≤ k → k < γ.support.length → abDist g n (γ.support.getD (c m') 0) (γ.support.getD
          k 0) ≤ 3 * (K : ℝ)) ∧
                        (∀ i, i ≤ m' → markCut π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 :
                          ℝ)⟩ γ (t i) x = some (c i) ∧
        markWall π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ γ (t i) x = some (ℓ i) ∧
        markCutOccurrence π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ γ (t i) (c i) (ℓ
          i) x = some (u i)) ∧
                        (∀ i, i ≤ rf → exitMark g n ϱ γ i = some (mf i)) ∧
                        exitMark g n ϱ γ (rf + 1) = none ∧
                        (∀ i, incr i = (1 / (n : ℝ)) • (toPlane (if i < rf then γ.support.getD (mf
                          (i + 1)) 0 else (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e))) -
        toPlane (γ.support.getD (mf i) 0))) ∧
                        (Bf ⊆ Finset.range (rf + 1) ∧ (Bf.card : ℝ) ≤ ε₁ n * Nn ∧ ∑ i ∈ Bf,
                          μ.val (incr i) ≤ ε₁ n * Nn ∧
        ∑ i ∈ Finset.range (rf + 1), μ.val (incr i) ≤ 2 * Nn ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ∧
        ∀ i, i ≤ rf → i ∉ Bf → 0 ≤ abCoord g (incr i) 0 ∧ |abCoord g (incr i) 1| ≤ κ * abCoord g
          (incr i) 0 ∧
          |uyCoord g (incr i) 1| ≤ (1 / 2) * η * rowSpacing g * μ.val (incr i)) ∧
                        (R ⊆ Finset.range m' ∧ (R.card : ℝ) ≤ ε₁ n * Nn) ∧
                        (∃ l : List (ℤ × ℤ), l = ((List.range m').filter (fun i => i ∉ R)).map
          (fun i => cellOf g n (γ.support.getD (c i) 0)) ∧ (∀ k, l.count k ≤ m₀) ∧
        l.Pairwise (fun p₁ p₂ => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord p₂ - cellCoord p₁)) i) ∧
        ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nn + Hord ∧
          -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nn + Hord) ∧
                        (∀ xbar : ℕ → ℝ, (∀ i, i ≤ m' → xbar i ∈
          occurrenceWindow π Hw (cellOf g n (γ.support.getD (t i) 0)) (ℓ i) x) →
        ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i + 1)) x
          (u i : ℝ) (u (i + 1) : ℝ) (xbar i) (xbar (i + 1)) ≤ ε₁ n * Nn) := by
  exact ExtractionCoarseAux.extraction_coarse_aux P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
