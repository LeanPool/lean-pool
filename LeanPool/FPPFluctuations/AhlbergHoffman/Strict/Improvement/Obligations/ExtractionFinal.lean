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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.Accounting
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.JointCutBound
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionColumns
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RegularPiece
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinalAuxPoint

/-!
# Final data of the extraction (steps (5)–(6): the distinct columns, the datum rule, the comparison
with the links and the lower bound of the piece costs)

Source: Part V, Section 8.3. Almost surely in the world, for the data of `extraction_coarse` (the
retained geometry `RG`, the retained cost `RC` for every permitted datum, `R`, the marks and cuts)
and of
`extraction_irregular` (`Irr = 𝓘₀`, the rows `kr`, the band facts) the final data of `extraction`
exist:
* distinct columns: the wall indices `v_h = ⌊ξ₁(x_h) + ½⌋` of all cuts (equal to the wall index for
the regular pieces, `wallStrip`), the integer walk of the unit wall steps of the pieces outside `Irr
∪ R` (`regularPiece` gives `1 ≤ v_{i+1} - v_i ≤ q`, `q = ⌈2K⌉ + 3`) and the jumps of the pieces in
`Irr ∪ R` and of the two end fragments
  (magnitude `≤ 3K + 2`: displacement `≤ 2K`, end fragments within `3K`, `j_n = ⌊ξ₁(z/n) + ½⌋`),
  `extraction_columns` with `firstLevels` gives `Crec`, `𝓘 = (Irr ∪ Crec) ∖ R`, the increasing
  distinct columns in `𝒥_n`, `|𝓘| ≤ |Irr| + D`, the omission bound `P + q D`
  with `P + D ≤ (3K + 2)(|Irr| + |R| + 2)`, so `|𝓘|` and the omission are `≤ (C_K η + ε_n) N` with
  `C_K = ((2K+5)(3K+2)/8 + 3)`, and `|𝓛| ≥ j_n - (C_K η + ε_n) N ≥ c N` when `c + C_K η ≤ c₀/2`, `c₀
  N ≤ j_n` (`endpointColumn` supplies `c₀ = 1/4`);
  the held row function (the row of the last selected piece, `kr` of the first before it) has
  variation `≤ var(kf) ≤ (3η + ε₂ n) N` (triangle inequality on the chronological subsequence `aa`);
* the datum rule (Part V, Section 8.3): the row center `wallCenter π 0 v_i kr_i x` on the wall of
the cut if an incident piece is outside `Irr ∪ R ∪ Crec`, else the cut occurrence itself; both are
permitted data (`regularPiece`: windows; `markCutOccurrence` is a member of `wallOccurrences`, so in
the window); a cut with both incident pieces regular has one datum (equal rows);
* the comparison `∑ link ≤ β · cost` for the pieces outside `R ∪ 𝓘` (`regularPiece` applied with the
row centers = the assigned data) and `∑_{i ∉ R} cost ≤ ε_n N` (the hypothesis `RC` at the assigned
data);
* the lower bound `(cost)⁻ ≤ Y_z + c_S + 2 ∑ E_b` of every retained piece: `accounting` with the
datum, `jointCutBound` (`U_{z,W} ≤ E_b`, `|z - b|_∞ ≤ 4K`; the mark cells are within `3K` of `z_i =
cellOf (γ (c i))`).
Quantifiers: as the Section 7 statements (`δ₀`, then `q_s`, the threshold `r₀₀`, the size
constraints, then the constant `c_{S,0}` of `accounting`, valid for every `c_S ≥ c_{S,0}`), then the
cone data `E, a, H, m₀, δ` and the constants `c ≤ c₀/2 - C_K η` as parameters; `ε₁, ε₂` are the
sequences of `extraction_coarse`, `extraction_irregular`; `ε₃ → 0` is the result.
Uniform over the initial direction neighborhoods (Part V, (8.11) and Sections 7.1 and 8.3).
Uses `regularPiece`, `extraction_columns`, `firstLevels`, `endpointColumn`, `accounting`,
`jointCutBound`, `prepare_tracking`, `markCut_spec`, `exitMark_succ_spec`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Steps (5)–(6): the columns, the data and the comparison with the links (Part V, Section 8.3).
Uniform over the initial direction neighborhoods
(Part V, Section 8.3 and (8.11)). -/
theorem extraction_final
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ →
      ∀ S rObs K Hw m : ℕ, 4 < m → Hw = 4 * (m + 2) → 20 * (Hw + r₀ + 10) < K →
        rObs = 4 * K + 2 * r₀ + 10 → Even S → 100 * (rObs + r₀) < S →
      ∃ cS₀ : ℝ, ∀ cS : ℝ, cS₀ ≤ cS →
      ∀ (ϱ η cmin c₀ a Hord δ : ℝ) (m₀ : ℕ) (E : Matrix (Fin 2) (Fin 2) ℝ),
        0 < ϱ → 0 < η → 12 * ϱ < (Hw : ℝ) → 0 < c₀ → cmin + ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) /
        8 + 3) * η ≤ c₀ / 2 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ϱ < rowSpacing g / 100 → 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10 →
        2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g →
      ∀ ε₁ ε₂ : ℕ+ → ℝ, Tendsto ε₁ atTop (𝓝 0) → Tendsto ε₂ atTop (𝓝 0) →
        ∃ ε₃ : ℕ+ → ℝ, Tendsto ε₃ atTop (𝓝 0) ∧
          ∃ N₀ q' : ℕ+, ∀ n : ℕ+, N₀ ≤ n → (q' : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
            ∀ Nn : ℕ, (n : ℕ) ^ 2 ≤ Nn → ∀ jn : ℕ, c₀ * (Nn : ℝ) ≤ (jn : ℝ) →
              letI := worldMeasurableSpace π.U (Bool × ℤ)
              ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
                ∀ (ze : ℤ × ℤ) (γ : grid.Walk 0 ze), jn = ⌊abPos g n ze 0 + 1 / 2⌋₊ →
                  ∀ (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ) (rf : ℕ) (mf : ℕ → ℕ)
                    (Bf R : Finset ℕ) (κ : ℝ) (incr : ℕ → Plane) (Irr : Finset ℕ) (kf kr : ℕ → ℤ)
                    (aa : ℕ → ℕ),
              (∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i)) →
              exitMark g n (K : ℝ) γ (m' + 2) = none →
              (∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i)) →
              (∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i ∧ abDist g n (γ.support.getD (c i) 0)
              (γ.support.getD (t i) 0) < (Hw : ℝ) + 1) →
              (∀ i, i < m' → t i < ea (i + 1)) →
              (∀ i, i < m' → (K : ℝ) / 2 ≤ abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i
              + 1)) 0) ∧
        abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤ 2 * (K : ℝ) ∧
        ∀ k, c i ≤ k → k ≤ c (i + 1) → abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤ 3
        * (K : ℝ)) →
              ((∀ k, k ≤ c 0 → abDist g n (γ.support.getD 0 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
        ∀ k, c m' ≤ k → k < γ.support.length → abDist g n (γ.support.getD (c m') 0) (γ.support.getD
        k 0) ≤ 3 * (K : ℝ)) →
              (∀ i, i ≤ m' → markCut π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ γ (t i)
              x = some (c i) ∧
        markWall π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ γ (t i) x = some (ℓ i) ∧
        markCutOccurrence π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ γ (t i) (c i) (ℓ
        i) x = some (u i)) →
              (∀ i, i ≤ rf → exitMark g n ϱ γ i = some (mf i)) →
              exitMark g n ϱ γ (rf + 1) = none →
              (∀ i, incr i = (1 / (n : ℝ)) • (toPlane (if i < rf then γ.support.getD (mf (i + 1)) 0
              else ze) -
        toPlane (γ.support.getD (mf i) 0))) →
              (Bf ⊆ Finset.range (rf + 1) ∧ (Bf.card : ℝ) ≤ ε₁ n * Nn ∧ ∑ i ∈ Bf, μ.val (incr i) ≤
                  ε₁
              n * Nn ∧
        ∑ i ∈ Finset.range (rf + 1), μ.val (incr i) ≤ 2 * Nn ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ∧
        ∀ i, i ≤ rf → i ∉ Bf → 0 ≤ abCoord g (incr i) 0 ∧ |abCoord g (incr i) 1| ≤ κ * abCoord g
        (incr i) 0 ∧
          |uyCoord g (incr i) 1| ≤ (1 / 2) * η * rowSpacing g * μ.val (incr i)) →
              (R ⊆ Finset.range m' ∧ (R.card : ℝ) ≤ ε₁ n * Nn) →
              (∃ l : List (ℤ × ℤ), l = ((List.range m').filter (fun i => i ∉ R)).map
          (fun i => cellOf g n (γ.support.getD (c i) 0)) ∧ (∀ k, l.count k ≤ m₀) ∧
        l.Pairwise (fun p₁ p₂ => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord p₂ - cellCoord p₁)) i) ∧
        ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nn + Hord ∧
          -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nn + Hord) →
              (∀ xbar : ℕ → ℝ, (∀ i, i ≤ m' → xbar i ∈
          occurrenceWindow π Hw (cellOf g n (γ.support.getD (t i) 0)) (ℓ i) x) →
        ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i + 1)) x
          (u i : ℝ) (u (i + 1) : ℝ) (xbar i) (xbar (i + 1)) ≤ ε₁ n * Nn) →
              Irr ⊆ Finset.range m' →
              (Irr.card : ℝ) ≤ (η / 8 + ε₂ n) * Nn →
              (((|kf 0| + ∑ i ∈ Finset.range (rf + 1), |kf (i + 1) - kf i| : ℤ)) : ℝ) ≤ (3 * η + ε₂
              n) * Nn →
              (∀ i, i < m' → i ∉ Irr →
          markFace g n (Hw : ℝ) γ (t i) = some Face.plusXi₁ ∧ markFace g n (Hw : ℝ) γ (t (i + 1)) =
          some Face.plusXi₁ ∧
          aa i ≤ rf + 1 ∧ kr i = kf (aa i) ∧
          (∀ k, c i ≤ k → k ≤ c (i + 1) → |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0))
          1 - rowHeight g (kr i)| ≤ bandWidth g / 2) ∧
          (∀ k k', c i ≤ k → k ≤ k' → k' ≤ c (i + 1) →
            abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) ∧
          (K : ℝ) - 2 * (Hw : ℝ) ≤ abPos g n (γ.support.getD (c (i + 1)) 0) 0 - abPos g n
          (γ.support.getD (c i) 0) 0) →
              (∀ i i', i < i' → i' < m' → i ∉ Irr → i' ∉ Irr → aa i ≤ aa i') →
              (∀ i, i + 1 < m' → i ∉ Irr → i + 1 ∉ Irr → kr (i + 1) = kr i) →
              ∃ (m' : ℕ) (R I : Finset ℕ) (v qq : ℕ → ℕ) (kk rows : ℕ → ℤ) (z : ℕ → ℤ × ℤ) (cost : ℕ
              → ℝ),
            R ⊆ Finset.range m' ∧ I ⊆ Finset.range m' \ R ∧
            (∑ i ∈ Finset.range m' \ R, cost i ≤ ε₃ n * (Nn : ℝ)) ∧
            (∃ l : List (ℤ × ℤ), l = ((List.range m').filter (fun i => i ∉ R)).map z ∧
              (∀ k, l.count k ≤ m₀) ∧
              l.Pairwise (fun p₁ p₂ => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord p₂ - cellCoord p₁))
              i) ∧
              ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nn + Hord ∧
                -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nn + Hord) ∧
            ((I.card : ℝ) ≤ (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + ε₃ n) * (Nn : ℝ))
            ∧
            (∀ i ∈ Finset.range m' \ (R ∪ I), qq i ≤ ⌈2 * (K : ℝ)⌉₊ + 3 ∧
              (∑ ν ∈ Finset.range (qq i), link π 0 ((v i + ν : ℕ) : ℤ) (kk i) x) ≤ ((π.value * cost
              i : ℝ) : EReal) ∧
              ∀ ν < qq i, v i + ν < jn ∧ rows (v i + ν) = kk i) ∧
            (∀ i ∈ Finset.range m' \ (R ∪ I), ∀ i' ∈ Finset.range m' \ (R ∪ I), i < i' → v i + qq i
            ≤ v i') ∧
            (cmin * (Nn : ℝ) ≤ ((∑ i ∈ Finset.range m' \ (R ∪ I), qq i : ℕ) : ℝ)) ∧
            (((Finset.range jn \ (Finset.range m' \ (R ∪ I)).biUnion (fun i => Finset.Ico (v i) (v i
            + qq i))).card : ℝ) ≤
              (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + ε₃ n) * (Nn : ℝ)) ∧
            (((|rows 0| + ∑ i ∈ Finset.Ico 1 jn, |rows i - rows (i - 1)| : ℤ) : ℝ) ≤ (((2 * (K : ℝ)
            + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + ε₃ n) * (Nn : ℝ)) ∧
            (∀ i ∈ Finset.range m' \ R, ENNReal.ofReal (max (-cost i) 0) ≤
              ENNReal.ofReal (accessField π S rObs (z i) x) + ENNReal.ofReal cS +
                2 * ∑ b ∈ Finset.Icc ((z i).1 - 3 * (K : ℤ)) ((z i).1 + 3 * (K : ℤ)) ×ˢ
                    Finset.Icc ((z i).2 - 3 * (K : ℤ)) ((z i).2 + 3 * (K : ℤ)),
                  cutExcess π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ b x) := by
  classical
  obtain ⟨δ₀, hδ₀, hacc⟩ := accounting P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, fun q_s hqs => ?_⟩
  obtain ⟨r₀₀, hr⟩ := hacc ((8000 : ℚ) / (q_s : ℚ))
  refine ⟨r₀₀, fun r₀ hr₀ S rObs K Hw m hm hHw hK hrObs hS hSS => ?_⟩
  obtain ⟨C, hC⟩ := hr r₀ hr₀ ⟨S, rObs, K, Hw, m, 0⟩ hm hHw hK hrObs hS hSS
  refine ⟨C, fun cS hcS ϱ η cmin c₀ a Hord δ m₀ E hϱ hη hϱH hc₀ hcmin g hgs hnear hϱσ hϱb hϱback
    ε₁ ε₂ hε₁ hε₂ => ?_⟩
  have hgs' : g.s = (8000 : ℚ) / (q_s : ℚ) := by
    have h : ((g.s : ℚ) : ℝ) = (((8000 : ℚ) / (q_s : ℚ) : ℚ) : ℝ) := by
      rw [hgs]
      push_cast
      ring
    exact_mod_cast h
  have hK20 : 20 * Hw < K := by omega
  have hK1 : 1 ≤ K := by omega
  have hKH : Hw + 1 ≤ K := by omega
  obtain ⟨qa, Na, hqa⟩ := hC g hgs' hnear
  obtain ⟨qp, Np, hpiece⟩ :=
    ExtractionFinalAux.pieceFact_ae P F hPF p hp hMoment hAtom μ hμ f g ϱ K Hw hϱ hϱH hK20 hϱσ hϱb
    hϱback
  -- the error sequence
  have hn : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have h2 : Tendsto (fun n : ℕ+ => (2 : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn)
  have htend : Tendsto (fun n : ℕ+ => ExtractionFinalAux.lam K * (|ε₁ n| + |ε₂ n| + 2 / ((n : ℕ) :
  ℝ) ^ 2))
      atTop (𝓝 0) := by
    have := (((hε₁.abs).add (hε₂.abs)).add h2).const_mul (ExtractionFinalAux.lam K)
    simpa using this
  refine ⟨fun n => ExtractionFinalAux.lam K * (|ε₁ n| + |ε₂ n| + 2 / ((n : ℕ) : ℝ) ^ 2), htend, ?_⟩
  have hev : ∀ᶠ n : ℕ+ in atTop,
      ExtractionFinalAux.lam K * (|ε₁ n| + |ε₂ n| + 2 / ((n : ℕ) : ℝ) ^ 2) ≤ c₀ / 2 :=
    htend.eventually (ge_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max N₁ Na) Np, qa * qp, fun n hN hq π Nn hNn jn hjn => ?_⟩
  rw [PNat.mul_coe] at hq
  have hq₁ : (qa : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hq
  have hq₂ : (qp : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hq
  have hN₁' : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNa : Na ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNp : Np ≤ n := le_trans (le_max_right _ _) hN
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hβ : 0 < π.value := RegularPieceAux.value_pos P F hPF p hp hMoment hAtom hμ π
  have hap : 0 < (ExtractionFinalAux.apOf π S rObs K Hw m).aₙ := by
    change 0 < π.value + ((n : ℕ) : ℝ) ^ (9 / 10 : ℝ)
    have : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    positivity
  have hAccess := ae_all_iff.2 (fun z => hqa n hq₁ hNa π z)
  filter_upwards [hAccess, hpiece n hq₂ hNp π] with x hx_acc hx_piece
  have hJ : ExtractionFinalAux.JointFact π x S rObs K Hw m := fun b face =>
    (jointCutBound P F hPF p hp hMoment hAtom μ hμ f g n π (ExtractionFinalAux.apOf π S rObs K Hw m)
    hap b
      face x).2
  have hNnpos : 0 < Nn := lt_of_lt_of_le (pow_pos n.pos 2) hNn
  have hNnR : ((n : ℕ) : ℝ) ^ 2 ≤ (Nn : ℝ) := by exact_mod_cast hNn
  have hn2 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    positivity
  have hlam := (ExtractionFinalAux.lam_ge K).1
  have he₃ : ExtractionFinalAux.lam K * (|ε₁ n| + |ε₂ n|) * (Nn : ℝ) + 2 * ExtractionFinalAux.lam K
  ≤
      ExtractionFinalAux.lam K * (|ε₁ n| + |ε₂ n| + 2 / ((n : ℕ) : ℝ) ^ 2) * (Nn : ℝ) := by
    have h1 : 1 ≤ (Nn : ℝ) / ((n : ℕ) : ℝ) ^ 2 := by
      rw [le_div_iff₀ hn2]
      linarith
    have h2 : ExtractionFinalAux.lam K * (|ε₁ n| + |ε₂ n| + 2 / ((n : ℕ) : ℝ) ^ 2) * (Nn : ℝ) =
        ExtractionFinalAux.lam K * (|ε₁ n| + |ε₂ n|) * (Nn : ℝ) +
          2 * ExtractionFinalAux.lam K * ((Nn : ℝ) / ((n : ℕ) : ℝ) ^ 2) := by
      field_simp
    rw [h2]
    nlinarith
  intro ze γ hjnze m' t c ea ℓ u rf mf Bf R κ incr Irr kf kr aa
    hE1 hE2 hT hC' hTO hP hEnds hM hF1 hF2 hincr hB hR hRG hRC hIrr1 hIrr2 hkf hReg hAA hKR
  exact ExtractionFinalAux.pointwise π x K Hw m S rObs hK1 hKH ϱ η cmin c₀ a Hord δ m₀ E cS C
    (hcS) hη hc₀ hcmin (ε₁ n) (ε₂ n) _ Nn jn hNnpos hjn he₃ (hN₁ n hN₁') hx_piece.1 hx_piece.2
    hx_acc hJ γ hjnze
    m' t c ea ℓ u rf R Irr kf kr aa hE1 hT hC' hTO hP hEnds hM hR hRG hRC hIrr1 hIrr2 hkf hReg hAA
    hKR

end AhlbergHoffman.Strict.Improvement
