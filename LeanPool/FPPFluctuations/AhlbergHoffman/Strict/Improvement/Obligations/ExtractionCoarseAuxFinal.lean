/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinalChoice
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinalThreshold
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinalBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFrame

/-!
# Helpers for `extraction_coarse`: the final assembly

`extraction_coarse_aux` is the statement of `extraction_coarse`. The proof chooses the constants in
the order of the
statement (the fine radius and the cone family first, then the direction radius, the cone margin,
the access
constants, the error sequence and the threshold) and, for each pair, world and comparison path,
combines `fine_part`
(fine increments), `cut_exists` (cuts and walls) and `stage2` (marks, removed set, retained geometry
and retained cost).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

private theorem extraction_coarse_aux_part1 (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (p : ℝ) (hp : (1 : ℝ) < p)
    (hMoment : ∫⁻ (t : ℝ≥0), (↑t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : (F : Set ℝ≥0 → ℝ≥0∞) {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (μ : PlaneNorm)
    (hμ : IsShapeNorm P μ) (f : FlatFace μ) (_q_s r₀₀ K : ℕ)
    (hKdef : K = (20 : ℕ) * ((104 : ℕ) + r₀₀ + (10 : ℕ)) + (1 : ℕ)) (rObs S : ℕ)
    (hK1 : (2281 : ℕ) ≤ K) (ϱ : ℝ) (hKR : (2281 : ℝ) ≤ (↑K : ℝ)) (δ : ℝ) (_hδ1 : δ ≤ (1 : ℝ))
    (η θ θ' : ℝ) (_hθ'def : θ' = θ / (2 : ℝ)) (ε : ℝ) (hθ1 : θ ≤ (1 / 2 : ℝ))
    (_hθδ : (16 : ℝ) * θ ≤ δ) (hθ'0 : (0 : ℝ) < θ') (hθθ' : θ' < θ) (_hε0 : (0 : ℝ) < ε)
    (_hεθ : ε ≤ θ' / (4 : ℝ)) (g : RoadGeometry f) (e : Plane) (hs0 : (0 : ℝ) < (↑g.s : ℝ))
    (hs1 : (↑g.s : ℝ) < (1 / 4 : ℝ)) (hs2 : (↑g.s : ℝ) ^ (2 : ℕ) ≠ (1 : ℝ))
    (hθ2 : θ ^ (2 : ℕ) ≠ (1 : ℝ)) (B : ℕ+ → ℝ) (K₁ : ℕ) (C₀ : ℝ) (hC₀ : (0 : ℝ) ≤ C₀) (cs Ck : ℝ)
    (N₀pe : ℕ+) (hcs : (0 : ℝ) < cs) (hCk : (0 : ℝ) ≤ Ck)
    (hpe : ∀ (n : ℕ+), N₀pe ≤ n → ∀ (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ),
        i < j → j < γ.support.length → (↑K : ℝ) / (2 : ℝ) ≤ abDist g n (γ.support.getD i s₀)
        (γ.support.getD j s₀) → abDist g n (γ.support.getD i s₀) (γ.support.getD j s₀) ≤ (2 : ℝ) *
        (↑K : ℝ) → (∀ (k : ℕ), i ≤ k → k ≤ j → abDist g n (γ.support.getD i s₀) (γ.support.getD k
        s₀) ≤ (3 : ℝ) * (↑K : ℝ)) → -(Ck * (↑(↑n : ℕ) : ℝ)) ≤ segmentExcess f.h n ω γ i j ∧
        (¬IsMarkedCell g n (⌈ϱ + (1 : ℝ)⌉₊ + (3 : ℕ) * K) (cellOf g n (γ.support.getD i s₀)) ω →
        -(↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ) ≤ segmentExcess f.h n ω γ i j ∧ (((1 : ℝ) / (↑(↑n : ℕ) :
        ℝ)) • (toPlane (γ.support.getD j s₀) - toPlane (γ.support.getD i s₀)) ∉ interior (coneSet
        g θ') → cs * (↑(↑n : ℕ) : ℝ) ≤ segmentExcess f.h n ω γ i j))) (Cf : ℝ)
    (hCf : (0 : ℝ) ≤ Cf)
    (hCfb : ∀ (n : ℕ+) (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ), i ≤ j →
        abDist g n (γ.support.getD i s₀) (γ.support.getD j s₀) ≤ (3 : ℝ) * (↑K : ℝ) → -(Cf * (↑(↑n
        : ℕ) : ℝ)) ≤ segmentExcess f.h n ω γ i j) (Crem : ℝ) (hCrem : (0 : ℝ) ≤ Crem)
    (hord : OrderedProp (↑g.s : ℝ) θ θ' (↑K : ℝ) ((2 : ℝ) * (↑K : ℝ) + (110 : ℝ)) Crem) (A_f : ℕ)
    (N₁ : ℕ+)
    (hN₁ : ∀ (n : ℕ+), N₁ ≤ n → ∀ (N : ℕ) (z : ℤ × ℤ), ‖toPlane z - ((↑(↑n : ℕ) : ℝ) * (↑N : ℝ)) •
        e‖ ≤ (1 : ℝ) → (↑N : ℝ) / (2 : ℝ) - (1 : ℝ) ≤ abPos g n z (0 : Fin (2 : ℕ)) ∧ (Einvm (↑g.s
        : ℝ) θ *ᵥ abPos g n z) (0 : Fin (2 : ℕ)) ≤ (3 : ℝ) * (↑N : ℝ) + (1 : ℝ) ∧ (Einvm (↑g.s :
        ℝ) θ *ᵥ abPos g n z) (1 : Fin (2 : ℕ)) ≤ δ * (↑N : ℝ) + (1 : ℝ)) (τ D : ℕ+ → ℝ)
    (hτD : ∀ (n : ℕ+), (0 : ℝ) ≤ τ n ∧ (0 : ℝ) ≤ D n) (hτ : Tendsto τ atTop (𝓝 (0 : ℝ)))
    (hD : Tendsto D atTop (𝓝 (0 : ℝ))) (ε_f : ℕ+ → ℝ) (hε_f : Tendsto ε_f atTop (𝓝 (0 : ℝ)))
    (N₀f : ℕ+)
    (hN₀f : ∀ (n : ℕ+), N₀f ≤ n → ∀ (Nn : ℕ), (↑n : ℕ) ^ (2 : ℕ) ≤ Nn → ∀ (z : ℤ × ℤ), ‖toPlane z
        - ((↑(↑n : ℕ) : ℝ) * (↑Nn : ℝ)) • e‖ ≤ (1 : ℝ) → ∀ (γ : grid.Walk (0 : ℤ × ℤ) z), γ.IsPath
        → (↑γ.length : ℝ) ≤ C₀ * (↑(↑n : ℕ) : ℝ) * (↑Nn : ℝ) → ∀ (ω : Config), walkExcess f.h n ω
        γ ≤ (↑Nn : ℝ) / (↑(↑n : ℕ) : ℝ) → ∀ (A : ℕ), A_f ≤ A → maxMarkedCells g n (⌈ϱ + (1 : ℝ)⌉₊
        + (3 : ℕ) * K) ω (A * Nn) ≤ ENNReal.ofReal (τ n * (↑Nn : ℝ) / (↑(↑n : ℕ) : ℝ) ^ (3 : ℕ)) →
        ∃ (rf : ℕ) (mf : ℕ → ℕ) (Bf : Finset ℕ) (κ : ℝ) (incr : ℕ → Plane), (∀ i ≤ rf, exitMark g
        n ϱ γ i = some (mf i)) ∧ exitMark g n ϱ γ (rf + (1 : ℕ)) = none ∧ (∀ (i : ℕ), incr i = ((1
        : ℝ) / (↑(↑n : ℕ) : ℝ)) • (toPlane (if i < rf then γ.support.getD (mf (i + (1 : ℕ))) (0 :
        ℤ × ℤ) else z) - toPlane (γ.support.getD (mf i) (0 : ℤ × ℤ)))) ∧ Bf ⊆ Finset.range (rf +
        (1 : ℕ)) ∧ (↑Bf.card : ℝ) ≤ ε_f n * (↑Nn : ℝ) ∧ ∑ i ∈ Bf, ((↑μ : Seminorm ℝ Plane) : Plane
        → ℝ) (incr i) ≤ ε_f n * (↑Nn : ℝ) ∧ ∑ i ∈ Finset.range (rf + (1 : ℕ)), ((↑μ : Seminorm ℝ
        Plane) : Plane → ℝ) (incr i) ≤ (2 : ℝ) * (↑Nn : ℝ) ∧ (0 : ℝ) ≤ κ ∧ κ ≤ (1 / 2 : ℝ) ∧ ∀ i ≤
        rf, i ∉ Bf → (0 : ℝ) ≤ abCoord g (incr i) (0 : Fin (2 : ℕ)) ∧ |abCoord g (incr i) (1 : Fin
        (2 : ℕ))| ≤ κ * abCoord g (incr i) (0 : Fin (2 : ℕ)) ∧ |uyCoord g (incr i) (1 : Fin (2 :
        ℕ))| ≤ (1 / 2 : ℝ) * η * rowSpacing g * ((↑μ : Seminorm ℝ Plane) : Plane → ℝ) (incr i)) :
    ∃ (ε₁ : ℕ+ → ℝ), Tendsto ε₁ atTop (𝓝 (0 : ℝ)) ∧ ∃ (N₀ : ℕ+) (q' : ℕ+), ∀ (n : ℕ+), N₀ ≤ n →
        (↑q' : ℕ) ∣ (↑n : ℕ) → ∀ (π : RoadPair P g n), π.value ≤ B n → ∀ (A : ℕ), max A_f ⌈(2 : ℝ)
        * (↑((2 : ℕ) * (104 : ℕ) + (6 : ℕ) * K + (4 : ℕ)) : ℝ) * (MarksOnPathAux.stepConst g / (↑K
        : ℝ) * C₀)⌉₊ ≤ A → ∀ (Nn : ℕ), (↑n : ℕ) ^ (2 : ℕ) ≤ Nn → ∀ᵐ (x : World π.U (Bool × ℤ))
        ∂worldLaw P π.U (Bool × ℤ), ∀ (γ : grid.Walk (0 : ℤ × ℤ) (nearestVertex (((↑(↑n : ℕ) : ℝ)
        * (↑Nn : ℝ)) • e))), boundedMinimizer x.1 (0 : ℤ × ℤ) (nearestVertex (((↑(↑n : ℕ) : ℝ) *
        (↑Nn : ℝ)) • e)) (K₁ * ((nearestVertex (((↑(↑n : ℕ) : ℝ) * (↑Nn : ℝ)) • e)).1.natAbs +
        (nearestVertex (((↑(↑n : ℕ) : ℝ) * (↑Nn : ℝ)) • e)).2.natAbs)) = some γ → |walkExcess f.h
        n x.1 γ| ≤ (↑Nn : ℝ) / (↑(↑n : ℕ) : ℝ) → (↑γ.length : ℝ) ≤ C₀ * (↑(↑n : ℕ) : ℝ) * (↑Nn :
        ℝ) → maxMarkedCells g n (⌈ϱ + (1 : ℝ)⌉₊ + (3 : ℕ) * K) x.1 (A * Nn) ≤ ENNReal.ofReal (τ n
        * (↑Nn : ℝ) / (↑(↑n : ℕ) : ℝ) ^ (3 : ℕ)) → maxCutExcessTail π (AccessParams.mk S rObs K
        (104 : ℕ) (24 : ℕ) (π.value + (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ))) x (cs / ((4 : ℝ) * (Crem +
        (1 : ℝ))) * (↑(↑n : ℕ) : ℝ) / (π.value + (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ))) (A * Nn) ≤
        ENNReal.ofReal (D n * (↑Nn : ℝ) * π.value / (π.value + (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ))) →
        ∃ (m' : ℕ) (t : ℕ → ℕ) (c : ℕ → ℕ) (ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ) (rf : ℕ)
        (mf : ℕ → ℕ) (Bf : Finset ℕ) (R : Finset ℕ) (κ : ℝ) (incr : ℕ → Plane), (∀ i ≤ m',
        exitMark g n (↑K : ℝ) γ (i + (1 : ℕ)) = some (t i)) ∧ exitMark g n (↑K : ℝ) γ (m' + (2 :
        ℕ)) = none ∧ (∀ i ≤ m', terminalArcStart g n (↑(104 : ℕ) : ℝ) γ (t i) = some (ea i)) ∧ (∀
        i ≤ m', ea i ≤ c i ∧ c i ≤ t i ∧ abDist g n (γ.support.getD (c i) (0 : ℤ × ℤ))
        (γ.support.getD (t i) (0 : ℤ × ℤ)) < (↑(104 : ℕ) : ℝ) + (1 : ℝ)) ∧ (∀ i < m', t i < ea (i
        + (1 : ℕ))) ∧ (∀ i < m', (↑K : ℝ) / (2 : ℝ) ≤ abDist g n (γ.support.getD (c i) (0 : ℤ ×
        ℤ)) (γ.support.getD (c (i + (1 : ℕ))) (0 : ℤ × ℤ)) ∧ abDist g n (γ.support.getD (c i) (0 :
        ℤ × ℤ)) (γ.support.getD (c (i + (1 : ℕ))) (0 : ℤ × ℤ)) ≤ (2 : ℝ) * (↑K : ℝ) ∧ ∀ (k : ℕ), c
        i ≤ k → k ≤ c (i + (1 : ℕ)) → abDist g n (γ.support.getD (c i) (0 : ℤ × ℤ))
        (γ.support.getD k (0 : ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ)) ∧ ((∀ k ≤ c (0 : ℕ), abDist g n
        (γ.support.getD (0 : ℕ) (0 : ℤ × ℤ)) (γ.support.getD k (0 : ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ))
        ∧ ∀ (k : ℕ), c m' ≤ k → k < γ.support.length → abDist g n (γ.support.getD (c m') (0 : ℤ ×
        ℤ)) (γ.support.getD k (0 : ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ)) ∧ (∀ i ≤ m', markCut π
        (AccessParams.mk S rObs K (104 : ℕ) (24 : ℕ) (π.value + (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ))) γ
        (t i) x = some (c i) ∧ markWall π (AccessParams.mk S rObs K (104 : ℕ) (24 : ℕ) (π.value +
        (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ))) γ (t i) x = some (ℓ i) ∧ markCutOccurrence π
        (AccessParams.mk S rObs K (104 : ℕ) (24 : ℕ) (π.value + (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ))) γ
        (t i) (c i) (ℓ i) x = some (u i)) ∧ (∀ i ≤ rf, exitMark g n ϱ γ i = some (mf i)) ∧
        exitMark g n ϱ γ (rf + (1 : ℕ)) = none ∧ (∀ (i : ℕ), incr i = ((1 : ℝ) / (↑(↑n : ℕ) : ℝ))
        • (toPlane (if i < rf then γ.support.getD (mf (i + (1 : ℕ))) (0 : ℤ × ℤ) else
        nearestVertex (((↑(↑n : ℕ) : ℝ) * (↑Nn : ℝ)) • e)) - toPlane (γ.support.getD (mf i) (0 : ℤ
        × ℤ)))) ∧ (Bf ⊆ Finset.range (rf + (1 : ℕ)) ∧ (↑Bf.card : ℝ) ≤ ε₁ n * (↑Nn : ℝ) ∧ ∑ i ∈
        Bf, ((↑μ : Seminorm ℝ Plane) : Plane → ℝ) (incr i) ≤ ε₁ n * (↑Nn : ℝ) ∧ ∑ i ∈ Finset.range
        (rf + (1 : ℕ)), ((↑μ : Seminorm ℝ Plane) : Plane → ℝ) (incr i) ≤ (2 : ℝ) * (↑Nn : ℝ) ∧ (0
        : ℝ) ≤ κ ∧ κ ≤ (1 / 2 : ℝ) ∧ ∀ i ≤ rf, i ∉ Bf → (0 : ℝ) ≤ abCoord g (incr i) (0 : Fin (2 :
        ℕ)) ∧ |abCoord g (incr i) (1 : Fin (2 : ℕ))| ≤ κ * abCoord g (incr i) (0 : Fin (2 : ℕ)) ∧
        |uyCoord g (incr i) (1 : Fin (2 : ℕ))| ≤ (1 / 2 : ℝ) * η * rowSpacing g * ((↑μ : Seminorm
        ℝ Plane) : Plane → ℝ) (incr i)) ∧ (R ⊆ Finset.range m' ∧ (↑R.card : ℝ) ≤ ε₁ n * (↑Nn : ℝ))
        ∧ (∃ (l : List (ℤ × ℤ)), l = List.map (fun (i : ℕ) ↦ cellOf g n (γ.support.getD (c i) (0 :
        ℤ × ℤ))) (List.filter (fun (i : ℕ) ↦ decide (i ∉ R)) (List.range m')) ∧ (∀ (k : ℤ × ℤ),
        List.count k l ≤ (11000 : ℕ)) ∧ List.Pairwise (fun (p₁ p₂ : ℤ × ℤ) ↦ ∀ (i : Fin (2 : ℕ)),
        -((42 : ℝ) * (↑K : ℝ) + (661 : ℝ)) ≤ ((Emat (↑g.s : ℝ) θ)⁻¹ *ᵥ (cellCoord p₂ - cellCoord
        p₁)) i) l ∧ ∀ k ∈ l, -((42 : ℝ) * (↑K : ℝ) + (661 : ℝ)) ≤ ((Emat (↑g.s : ℝ) θ)⁻¹ *ᵥ
        cellCoord k) (0 : Fin (2 : ℕ)) ∧ ((Emat (↑g.s : ℝ) θ)⁻¹ *ᵥ cellCoord k) (0 : Fin (2 : ℕ))
        ≤ (3 : ℝ) * (↑Nn : ℝ) + ((42 : ℝ) * (↑K : ℝ) + (661 : ℝ)) ∧ -((42 : ℝ) * (↑K : ℝ) + (661 :
        ℝ)) ≤ ((Emat (↑g.s : ℝ) θ)⁻¹ *ᵥ cellCoord k) (1 : Fin (2 : ℕ)) ∧ ((Emat (↑g.s : ℝ) θ)⁻¹ *ᵥ
        cellCoord k) (1 : Fin (2 : ℕ)) ≤ δ * (↑Nn : ℝ) + ((42 : ℝ) * (↑K : ℝ) + (661 : ℝ))) ∧ ∀
        (xbar : ℕ → ℝ), (∀ i ≤ m', xbar i ∈ occurrenceWindow π (104 : ℕ) (cellOf g n
        (γ.support.getD (t i) (0 : ℤ × ℤ))) (ℓ i) x) → ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c
        i) (c (i + (1 : ℕ))) (ℓ i) (ℓ (i + (1 : ℕ))) x (↑(u i) : ℝ) (↑(u (i + (1 : ℕ))) : ℝ) (xbar
        i) (xbar (i + (1 : ℕ))) ≤ ε₁ n * (↑Nn : ℝ) := by
  have hCm : 0 ≤ MarksOnPathAux.stepConst g / (K : ℝ) * C₀ := by
    have := MarksOnPathAux.stepConst_pos g
    positivity
  obtain ⟨Es, hEs, hEs0, hEsb⟩ := eps_package Crem cs Ck Cf (MarksOnPathAux.stepConst g / (K : ℝ) *
    C₀)
    (MarksOnPathAux.cellConst g) (cs / (4 * (Crem + 1))) ((11000 : ℕ) : ℝ) hCrem hcs hCk hCf hCm
    (MarksOnPathAux.cellConst_pos g).le (by positivity) (by positivity) τ D (fun n => (hτD n).1)
    (fun n => (hτD n).2) hτ hD
  refine ⟨fun n => |ε_f n| + Es n, ?_, ?_⟩
  · have := (hε_f.abs).add hEs
    simpa using this
  have hev : ∀ᶠ n : ℕ+ in atTop, (N₀pe ≤ n ∧ N₀f ≤ n ∧ N₁ ≤ n) ∧ MarksOnPathAux.stepConst g ≤
    (n : ℝ) ∧
      8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ) ∧
      (((n : ℝ) ^ (9 / 10 : ℝ) + 2 * (cs / (4 * (Crem + 1))) * (n : ℝ)) * Crem ≤ cs * (n : ℝ)) ∧
      (∀ Nn : ℕ, (n : ℕ) ^ 2 ≤ Nn → (K : ℝ) ≤ (Nn : ℝ) / 2 - 1) := by
    have h1 := (eventually_ge_atTop N₀pe).and ((eventually_ge_atTop N₀f).and (eventually_ge_atTop
      N₁))
    exact h1.and ((eventually_ge_real _).and ((eventually_ge_real _).and
      ((hcond_eventually cs Crem hcs hCrem).and (eventually_K_le (K : ℝ)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, 1, ?_⟩
  intro n hn _ π hπ A hA Nn hNn
  obtain ⟨⟨hNpe, hNf, hN1⟩, hstepn, hn8, hcond, hKN⟩ := hN₀ n hn
  have hβ := value_ge_one P F hPF p hp hMoment hAtom μ hμ f π
  have hapm : 4 < (apOf π S rObs K 104 24).m := by
    change 4 < 24
    norm_num
  have hapH : (apOf π S rObs K 104 24).H = 4 * ((apOf π S rObs K 104 24).m + 2) := by
    change 104 = 4 * (24 + 2)
    norm_num
  have hcut := cut_exists P F hPF p hp hMoment hAtom μ hμ f g n hn8 π (apOf π S rObs K 104 24) hapm
    hapH
  have hNnR : (n : ℝ) ^ 2 ≤ (Nn : ℝ) := by exact_mod_cast hNn
  have hNn0 : (0 : ℝ) ≤ (Nn : ℝ) := Nat.cast_nonneg _
  have hε₁ : ε_f n ≤ |ε_f n| + Es n := by linarith [le_abs_self (ε_f n), hEs0 n]
  have hε₂ : Es n ≤ |ε_f n| + Es n := by linarith [abs_nonneg (ε_f n)]
  have hε₁N : ε_f n * (Nn : ℝ) ≤ (|ε_f n| + Es n) * (Nn : ℝ) := mul_le_mul_of_nonneg_right hε₁ hNn0
  have hε₂N : Es n * (Nn : ℝ) ≤ (|ε_f n| + Es n) * (Nn : ℝ) := mul_le_mul_of_nonneg_right hε₂ hNn0
  obtain ⟨hEps1, hEps2⟩ := hEsb n (Nn : ℝ) hNnR
  filter_upwards [hcut] with x hx
  intro γ hmin hQabs hlen hmark htail
  have hzn := nearest_norm_le (((n : ℝ) * (Nn : ℝ)) • e)
  have hγpath : γ.IsPath := (firstMinimizer_eq_some_iff.mp hmin).1.1.1
  have hQ : walkExcess f.h n x.1 γ ≤ (Nn : ℝ) / (n : ℝ) := (abs_le.1 hQabs).2
  obtain ⟨hzfar, hz0, hz1⟩ := hN₁ n hN1 Nn _ hzn
  have hfineconc := hN₀f n hNf Nn hNn _ hzn γ hγpath hlen x.1 hQ A ((le_max_left _ _).trans hA)
    hmark
  obtain ⟨rf, mf, Bf, κ, incr, h9, h10, h11, hB1, hB2, hB3, hB4, hκ0, hκ1, hB5⟩ := hfineconc
  have hA' : 2 * ((2 * 104 + 6 * K + 4 : ℕ) : ℝ) * (MarksOnPathAux.stepConst g / (K : ℝ) * C₀) ≤
    (A : ℝ) := by
    have h1 := Nat.le_ceil (2 * ((2 * 104 + 6 * K + 4 : ℕ) : ℝ) * (MarksOnPathAux.stepConst g / (K
      : ℝ) * C₀))
    have h2 : ⌈2 * ((2 * 104 + 6 * K + 4 : ℕ) : ℝ) * (MarksOnPathAux.stepConst g / (K : ℝ) * C₀)⌉₊
      ≤ A :=
      (le_max_right _ _).trans hA
    exact h1.trans (by exact_mod_cast h2)
  have hpe' : PieceLowerProp g n K (⌈ϱ + 1⌉₊ + 3 * K) (coneSet g θ') cs Ck := hpe n hNpe
  have hfrag : ∀ i j : ℕ, i ≤ j → abDist g n (γ.support.getD i 0) (γ.support.getD j 0) ≤
    3 * (K : ℝ) →
      -(Cf * (n : ℝ)) ≤ segmentExcess f.h n x.1 γ i j := fun i j hij hd => hCfb n x.1 γ i j hij hd
  obtain ⟨m', t, c, ea, ℓ, u, R, d, hR, hRcard, hgeo, hcost⟩ := stage2 π hβ S rObs K 104 24 (by
    norm_num)
    (by norm_num) (by omega) x hx γ hγpath hstepn θ θ' (2 * (K : ℝ) + 110) Crem hs0.le hs1 hθ'0
      hθθ' hθ1
    (by push_cast; linarith) hord hCrem Nn δ hzfar (hKN Nn hNn) hz0 hz1 (42 * (K : ℝ) + 661) 11000
    (by linarith) (by
      have hKp : (0 : ℝ) < K := by linarith
      rw [show ((11000 : ℕ) : ℝ) = 11000 by norm_num, ← sub_nonneg]
      have : 1 + 16 * (6 * (K : ℝ) + 6 * (2 * (K : ℝ) + 110)) / (K : ℝ) = 289 + 10560 / (K : ℝ) :=
        by
        field_simp; ring
      rw [this]
      have : 10560 / (K : ℝ) ≤ 10560 / 2281 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKR
      linarith)
    (⌈ϱ + 1⌉₊ + 3 * K) (by omega) cs Ck Cf hcs hCk hCf hpe' hfrag A C₀ hC₀ hlen hA' hQ (τ n) (D n)
    (cs / (4 * (Crem + 1))) (hτD n).1 (hτD n).2 (by positivity) hmark htail hcond
    ((|ε_f n| + Es n) * (Nn : ℝ)) ((|ε_f n| + Es n) * (Nn : ℝ)) (hEps1.trans hε₂N) (hEps2.trans
      hε₂N)
  rw [Emat_inv hs2 hθ2]
  exact ⟨m', t, c, ea, ℓ, u, rf, mf, Bf, R, κ, incr, d.geom.exit, d.geom.exit_none, d.geom.arc,
    d.geom.cut_arc,
    d.geom.after, d.geom.piece, d.geom.ends, d.occ, h9, h10, h11,
    ⟨hB1, hB2.trans hε₁N, hB3.trans hε₁N, hB4, hκ0, hκ1, hB5⟩, ⟨hR, hRcard⟩, hgeo, hcost⟩

/-- The statement of `extraction_coarse`. -/
theorem extraction_coarse_aux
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
  classical
  obtain ⟨δf, hδf, hfine⟩ := fine_both μ f
  refine ⟨δf, hδf, ?_⟩
  intro q_s hq r₀₀
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = 20 * (104 + r₀₀ + 10) + 1 := ⟨_, rfl⟩
  obtain ⟨rObs, hrObs⟩ : ∃ rObs : ℕ, rObs = 4 * K + 2 * r₀₀ + 10 := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ, S = 2 * (100 * (rObs + r₀₀)) + 2 := ⟨_, rfl⟩
  have hK1 : 2281 ≤ K := by omega
  refine ⟨r₀₀, S, rObs, K, 104, 24, le_rfl, rfl, by norm_num, by omega, hrObs, ⟨100 * (rObs + r₀₀)
    + 1, by omega⟩,
    by omega, ?_⟩
  have hqpos : (0 : ℝ) < (q_s : ℝ) := by
    have : 0 < q_s := by omega
    exact_mod_cast this
  obtain ⟨𝓔, h𝓔c, h𝓔d, h𝓔m⟩ := exists_family (f := f) q_s hq
  obtain ⟨ϱ, hϱ0, hϱ1, hϱ2, hϱ3, hϱ4⟩ := exists_varrho (q_s : ℝ) hqpos
  have hKR : (2281 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  refine ⟨𝓔, h𝓔c, h𝓔d, 3, 42 * (K : ℝ) + 661, 1, 1, 11000, by norm_num, by positivity, by norm_num,
    by norm_num, by norm_num, ϱ, ⌈ϱ + 1⌉₊ + 3 * K, hϱ0, by exact_mod_cast hϱ1, hϱ2, hϱ3, hϱ4,
    by push_cast; linarith [Nat.le_ceil (ϱ + 1)], by omega, ?_⟩
  intro δ hδ hδ1 η hη hη1
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min (1 / 2) (δ / 16) := ⟨_, rfl⟩
  obtain ⟨θ', hθ'def⟩ : ∃ θ' : ℝ, θ' = θ / 2 := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (θ' / 4) (min (δ / 16) (1 / 8)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; exact lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := by rw [hθdef]; exact min_le_left _ _
  have hθδ : 16 * θ ≤ δ := by rw [hθdef]; have := min_le_right (1 / 2 : ℝ) (δ / 16); linarith
  have hθ'0 : 0 < θ' := by rw [hθ'def]; positivity
  have hθθ' : θ' < θ := by rw [hθ'def]; linarith
  have hθ'1 : θ' ≤ 1 / 4 := by rw [hθ'def]; linarith
  have hε0 : 0 < ε := by
    rw [hεdef]; exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hεθ : ε ≤ θ' / 4 := by rw [hεdef]; exact min_le_left _ _
  have hε8 : ε ≤ 1 / 8 := by rw [hεdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hεδ : 16 * ε ≤ δ := by
    rw [hεdef]; have := (min_le_right (θ' / 4) (min (δ / 16) (1 / 8))).trans (min_le_left _ _);
      linarith
  obtain ⟨δ_d, hδd0, hδd1, hδd⟩ := hfine q_s hq η hη ϱ hϱ0 (⌈ϱ + 1⌉₊ + 3 * K) (by
    push_cast
    linarith [Nat.le_ceil (ϱ + 1)])
  obtain ⟨δ_f, hδf0, hδfr⟩ := frame_both μ f ε hε0
  refine ⟨min δ_d δ_f, lt_min hδd0 hδf0, (min_le_left _ _).trans hδd1, ?_⟩
  intro g hgs e e' hee hV hW
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hs1 : (g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    simpa using h
  have hs2 : (g.s : ℝ) ^ 2 ≠ 1 := by nlinarith
  have hθ2 : θ ^ 2 ≠ 1 := by nlinarith
  have hframe := hδfr e e' hee g (hV.trans (min_le_right _ _)) (hW.trans (min_le_right _ _))
  refine ⟨Emat (g.s : ℝ) θ, h𝓔m g hgs θ hθ0.le hθ1, ?_⟩
  intro B hB K₁ C₀ hK₁ hC₀
  obtain ⟨cs, Ck, N₀pe, hcs, hCk, hpe⟩ := pieceExcessLower μ f g K (by omega) (⌈ϱ + 1⌉₊ + 3 * K)
    (by omega)
    (coneSet g θ') (contact_interior g e e' hee θ' ε hθ'0 hθ'1 hεθ hframe)
  obtain ⟨Cf, hCf, hCfb⟩ := frag_lower g K
  have hB₀ : (0 : ℝ) ≤ 2 * (K : ℝ) + 110 := by positivity
  obtain ⟨Crem, hCrem, hord⟩ := ordered_prop hs0.le hs1 hθ'0 hθθ' hθ1 (by linarith : (1 : ℝ) ≤
    K) hB₀
  obtain ⟨A_f, hAf⟩ := hδd e e' hee C₀ hC₀ g hgs (hV.trans (min_le_left _ _)) (hW.trans
    (min_le_left _ _))
  obtain ⟨N₁, hN₁⟩ := endpoint_bound g e θ ε δ hθ0 hθ1 hθδ hε8 hεδ hε0.le ⟨hframe.1, hframe.2.1⟩
  refine ⟨max A_f ⌈2 * ((2 * 104 + 6 * K + 4 : ℕ) : ℝ) * (MarksOnPathAux.stepConst g / (K : ℝ) *
    C₀)⌉₊,
    cs / (4 * (Crem + 1)), by positivity, ?_⟩
  intro τ D hτD hτ hD
  obtain ⟨ε_f, hε_f, N₀f, hN₀f⟩ := hAf τ (fun n => (hτD n).1) hτ
  exact extraction_coarse_aux_part1 P F hPF p hp hMoment hAtom μ hμ f q_s r₀₀ K hKdef rObs S hK1 ϱ
    hKR δ hδ1 η θ θ' hθ'def ε hθ1 hθδ hθ'0 hθθ' hε0 hεθ g e hs0 hs1 hs2 hθ2 B K₁ C₀ hC₀ cs Ck N₀pe
    hcs hCk hpe Cf hCf hCfb Crem hCrem hord A_f N₁ hN₁ τ D hτD hτ hD ε_f hε_f N₀f hN₀f

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
