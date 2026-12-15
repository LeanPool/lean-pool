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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndpointColumn
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarse
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionIrregular
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionPathwiseAux

/-!
# The pathwise extraction: the deterministic assembly on the three good events (a short assembly of
`extraction_coarse`, `extraction_irregular`, `extraction_final`)

Source: Part V, Section 8.3. For almost every world `x`, on the events `E1` (the long path, Part V,
(8.14) in Section 8.3: for every `γ` with `γ = boundedMinimizer x.1 0 z₁ (K₁ |z₁|₁)`, `z₁ =
nearestVertex (n N e)`, `e` the endpoint of the face toward which `A` points,
`|Q_n(γ)| ≤ N/n` and `|γ| ≤ C₀ n N`; `comparisonPath_long`), `E2` (`maxMarkedCells g n R_m x.1 (A N)
≤ τ_n N/n³`; `markedCells_sparse`) and `E3` (`maxCutExcessTail π ap x (λ n/a_n) (A N) ≤ D_n N
π.value/a_n`, `a_n = β + n^{9/10}`;
`cutExcess_tailSum`, `τ_n, D_n → 0`), the data of `extraction` exist, with `ε_n → 0` depending only
on the sequences `τ, D` (and `B, g, δ, η`).
Quantifier order: as `extraction`, then the proof constants `K₁ ≥ 1`, `C₀` (universal: any path
event) and `A₀, λ` (`A₀` the walk-length constant of `marksOnPath`, `A ≥ A₀`: `E2, E3` at a larger
length are stronger hypotheses); the fine radius `ϱ` and the enlargement radius `R_m` are constants
before `δ, η`
(Part V, (8.15): `12ϱ < H_w`, `ϱ < σ/100`, `2(1+s)ϱ < b_band/10`, `2r + 4dϱ < b_back`).
Proof (short assembly, about 150 lines): take `c₀ = 1/4`, `C_j = 4` (`endpointColumn`: `j_n =
⌊ξ₁(z₁/n) + ½⌋`), `c = 1/16`, `C_K = (2K+5)(3K+2)/8 + 3`, `η₁ ≤ 1/(16 C_K)` (so `c + C_K η ≤ 1/8 =
c₀/2`), `c_S` the constant `c_{S,0}` of `extraction_final`, `δ₀` the minimum of the three
neighborhoods, `r₀₀` the maximum of the thresholds; (1) `extraction_coarse` (steps (1)–(3)) gives
the coarse structure and the sequence `ε₁`; (2) `extraction_irregular` (step (4a)) gives `Irr`, the
rows and the sequence `ε₂`; (3) `extraction_final` (steps (4b)–(6), through
`regularPiece`) gives the data with `ε₃`; `ε_n := ε₃ n`. The almost sure sets of the three parts are
intersected (countably many conditions, the world is fixed).
Uses `extraction_coarse`, `extraction_irregular`, `extraction_final`, `endpointColumn` (and, through
`extraction_final`, `regularPiece`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The data of the extraction exist on the three good events (Part V, Section 8.3). Uniform over
the initial direction neighborhoods (Part V, Section 8.3 and (8.11)).
-/
theorem extraction_pathwise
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
      ∃ cS : ℝ, 0 ≤ cS ∧
      ∃ 𝓔 : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact 𝓔 ∧ (∀ E ∈ 𝓔, E.det ≠ 0) ∧
      ∃ (a Hord c Cj CK δ₁ η₁ : ℝ) (m₀ : ℕ), 0 < a ∧ 0 ≤ Hord ∧ 1 ≤ m₀ ∧ 0 < c ∧ 0 < Cj ∧ 0 ≤ CK ∧
        0 < δ₁ ∧ 0 < η₁ ∧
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
              ∃ εs : ℕ+ → ℝ, Tendsto εs atTop (𝓝 0) ∧
                ∃ N₀ q' : ℕ+, ∀ n : ℕ+, N₀ ≤ n → (q' : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
                  π.value ≤ B n →
                  ∀ A : ℕ, A₀ ≤ A → ∀ Nn : ℕ, (n : ℕ) ^ 2 ≤ Nn →
                    ∃ jn : ℕ, c * (Nn : ℝ) ≤ (jn : ℝ) ∧ (jn : ℝ) ≤ Cj * (Nn : ℝ) ∧
                      letI := worldMeasurableSpace π.U (Bool × ℤ)
                      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
                        ∀ γ : grid.Walk 0 (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)),
                          boundedMinimizer x.1 0 (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e))
                              (K₁ * ((nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)).1.natAbs +
                                (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)).2.natAbs)) = some γ →
                          |walkExcess f.h n x.1 γ| ≤ (Nn : ℝ) / (n : ℝ) →
                          (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (Nn : ℝ) →
                          maxMarkedCells g n Rm x.1 (A * Nn) ≤ ENNReal.ofReal (τ n * (Nn : ℝ) / (n
                            : ℝ) ^ 3) →
                          maxCutExcessTail π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ x
                              (lam * (n : ℝ) / (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) (A * Nn) ≤
                            ENNReal.ofReal (D n * (Nn : ℝ) * π.value / (π.value + (n : ℝ) ^ (9 / 10
                              : ℝ))) →
                          ∃ (m' : ℕ) (R I : Finset ℕ) (v qq : ℕ → ℕ) (kk rows : ℕ → ℤ) (z : ℕ →
                            ℤ × ℤ) (cost : ℕ → ℝ),
                          R ⊆ Finset.range m' ∧ I ⊆ Finset.range m' \ R ∧
                          (∑ i ∈ Finset.range m' \ R, cost i ≤ εs n * (Nn : ℝ)) ∧
                          (∃ l : List (ℤ × ℤ), l = ((List.range m').filter (fun i => i ∉ R)).map z ∧
                            (∀ k, l.count k ≤ m₀) ∧
                            l.Pairwise (fun u w => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord w -
                              cellCoord u)) i) ∧
                            ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤
                              a * Nn + Hord ∧
                              -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤
                                δ * Nn + Hord) ∧
                          ((I.card : ℝ) ≤ (CK * η + εs n) * (Nn : ℝ)) ∧
                          (∀ i ∈ Finset.range m' \ (R ∪ I), qq i ≤ ⌈2 * (K : ℝ)⌉₊ + 3 ∧
                            (∑ ν ∈ Finset.range (qq i), link π 0 ((v i + ν : ℕ) : ℤ) (kk i) x) ≤
                              ((π.value * cost i : ℝ) : EReal) ∧
                            ∀ ν < qq i, v i + ν < jn ∧ rows (v i + ν) = kk i) ∧
                          (∀ i ∈ Finset.range m' \ (R ∪ I), ∀ i' ∈ Finset.range m' \ (R ∪ I),
                            i < i' → v i + qq i ≤ v i') ∧
                          (c * (Nn : ℝ) ≤ ((∑ i ∈ Finset.range m' \ (R ∪ I), qq i : ℕ) : ℝ)) ∧
                          (((Finset.range jn \ (Finset.range m' \ (R ∪ I)).biUnion (fun i =>
                            Finset.Ico (v i) (v i + qq i))).card : ℝ) ≤
                            (CK * η + εs n) * (Nn : ℝ)) ∧
                          (((|rows 0| + ∑ i ∈ Finset.Ico 1 jn, |rows i - rows (i - 1)| : ℤ) : ℝ) ≤
                            (CK * η + εs n) * (Nn : ℝ)) ∧
                          (∀ i ∈ Finset.range m' \ R, ENNReal.ofReal (max (-cost i) 0) ≤
                            ENNReal.ofReal (accessField π S rObs (z i) x) + ENNReal.ofReal cS +
                              2 * ∑ b ∈ Finset.Icc ((z i).1 - 3 * (K : ℤ)) ((z i).1 + 3 * (K : ℤ))
                                ×ˢ
                                  Finset.Icc ((z i).2 - 3 * (K : ℤ)) ((z i).2 + 3 * (K : ℤ)),
                                cutExcess π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ b
                                  x) := by
  classical
  obtain ⟨_, _, hcoarse⟩ := extraction_coarse P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δF, hδF, hfinal⟩ := extraction_final P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δE, N₁, hδE, hcol⟩ := ExtractionPathwiseAux.column_uniform μ f
  refine ⟨min δF δE, lt_min hδF hδE, fun q_s hqs r₀₀ => ?_⟩
  have hq0 : (q_s : ℝ) ≠ 0 := by
    have : q_s ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨r₀₀F, hF1⟩ := hfinal q_s hqs
  obtain ⟨r₀, S, rObs, K, Hw, m, hr₀, hm, hHw, hK, hrObs, hS, hSS, 𝓔, h𝓔c, h𝓔d, a, Hord, δ₁, η₁, m₀,
    ha, hHord, hm₀, hδ₁, hη₁, ϱ, Rm, hϱ0, hϱH, hϱσ, hϱb, hϱback, hϱR, hKR, hC2⟩ :=
    hcoarse q_s hqs (max r₀₀ r₀₀F)
  obtain ⟨cS₀, hcS₀⟩ := hF1 r₀ ((le_max_right _ _).trans hr₀) S rObs K Hw m (by omega) hHw hK hrObs
    hS hSS
  have hCK0 : (0 : ℝ) < (2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3 := by positivity
  refine ⟨r₀, S, rObs, K, Hw, m, (le_max_left _ _).trans hr₀, hm, hHw, hK, hrObs, hS, hSS,
    max cS₀ 0, le_max_right _ _, 𝓔, h𝓔c, h𝓔d, a, Hord, 1 / 16, 4,
    (2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3, δ₁,
    min η₁ (1 / (16 * ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3))), m₀, ha, hHord, hm₀,
    by norm_num, by norm_num, hCK0.le, hδ₁, lt_min hη₁ (by positivity), ϱ, Rm, hϱ0, hϱH, hϱσ, hϱb,
      hϱback,
    hϱR, hKR, ?_⟩
  intro δ hδ hδδ η hη hηη
  have hηC : η ≤ η₁ := hηη.trans (min_le_left _ _)
  have hηK : η ≤ 1 / (16 * ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3)) :=
    hηη.trans (min_le_right _ _)
  obtain ⟨δd, hδd, -, hC3⟩ := hC2 δ hδ hδδ η hη hηC
  refine ⟨min δd (min δF δE), lt_min hδd (lt_min hδF hδE), min_le_right _ _, ?_⟩
  intro g hgs e e' hee hv hw
  have hvC : ‖frameV g - e‖ ≤ δd := hv.trans (min_le_left _ _)
  have hwC : ‖frameW g - e'‖ ≤ δd := hw.trans (min_le_left _ _)
  have hvF : ‖frameV g - e‖ ≤ δF := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwF : ‖frameW g - e'‖ ≤ δF := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hvE : ‖frameV g - e‖ ≤ δE := hv.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hwE : ‖frameW g - e'‖ ≤ δE := hw.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨E, hE𝓔, hC4⟩ := hC3 g hgs e e' hee hvC hwC
  refine ⟨E, hE𝓔, fun B hB K₁ C₀ hK₁ hC₀ => ?_⟩
  obtain ⟨A₀, lam, hlam, hC5⟩ := hC4 B hB K₁ C₀ hK₁ hC₀
  refine ⟨A₀, lam, hlam, fun τ D hτD hτ hD => ?_⟩
  obtain ⟨ε₁, hε₁, N₀C, q'C, hC6⟩ := hC5 τ D hτD hτ hD
  -- the geometric parameter constraints in terms of `g`
  have hϱσ' : ϱ < rowSpacing g / 100 := by
    have : rowSpacing g / 100 = 1 / (100 * (q_s : ℝ)) := by
      unfold rowSpacing
      rw [hgs]
      field_simp
    rw [this]
    exact hϱσ
  have hϱb' : 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10 := by
    have : bandWidth g / 10 = (8000 / (q_s : ℝ)) / 500 := by
      unfold bandWidth
      rw [hgs]
      ring
    rw [this, hgs]
    exact hϱb
  have hϱback' : 2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g := by
    have : backAllowance g = (8000 / (q_s : ℝ)) / 20 := by
      unfold backAllowance
      rw [hgs]
    rw [this, hgs]
    exact hϱback
  have hnear : NearFaceEndpoints δF g :=
    ExtractionPathwiseAux.nearFaceEndpoints_of_orientation g e e' δF hee hvF hwF
  have hcmin : (1 / 16 : ℝ) + ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η ≤ (1 / 4 : ℝ) / 2
    := by
    have h1 : ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η ≤
        ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) *
          (1 / (16 * ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3))) :=
      mul_le_mul_of_nonneg_left hηK hCK0.le
    have h2 : ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) *
          (1 / (16 * ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3))) = 1 / 16 := by
      field_simp
    linarith
  -- step (4a), the irregular pieces (`extraction_irregular`)
  obtain ⟨ε₂, hε₂, N₀I, hirr⟩ :=
    extraction_irregular μ f g K Hw ϱ η hϱ0 hη hϱH (by omega) hϱσ' hϱb' hϱback' ε₁ hε₁
  -- steps (5)-(6), the final data (`extraction_final`)
  obtain ⟨ε₃, hε₃, N₀F, q'F, hfin⟩ :=
    hcS₀ (max cS₀ 0) (le_max_left _ _) ϱ η (1 / 16) (1 / 4) a Hord δ m₀ E hϱ0 hη hϱH (by norm_num)
      hcmin g hgs
      hnear hϱσ' hϱb' hϱback' ε₁ ε₂ hε₁ hε₂
  refine ⟨ε₃, hε₃, max (max N₀C N₀I) (max N₀F ⟨N₁ + 1, Nat.succ_pos _⟩), q'C * q'F, ?_⟩
  intro n hn hq π hπ A hA Nn hNn
  rw [PNat.mul_coe] at hq
  have hqC : (q'C : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hq
  have hqF : (q'F : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hq
  have hnC : N₀C ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnI : N₀I ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hnF : N₀F ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn1 : (⟨N₁ + 1, Nat.succ_pos _⟩ : ℕ+) ≤ n := ((le_max_right _ _).trans (le_max_right _
    _)).trans hn
  have hN1 : N₁ ≤ Nn := by
    have h1 : N₁ + 1 ≤ (n : ℕ) := hn1
    have h2 : (n : ℕ) ≤ (n : ℕ) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  obtain ⟨hj1, hj2⟩ := hcol g e e' hee hvE hwE n Nn hN1
  have hNn0 : (0 : ℝ) ≤ (Nn : ℝ) := Nat.cast_nonneg _
  refine ⟨⌊abPos g n (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)) 0 + 1 / 2⌋₊, by linarith, hj2, ?_⟩
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [hC6 n hnC hqC π hπ A hA Nn hNn,
    hfin n hnF hqF π Nn hNn ⌊abPos g n (nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)) 0 + 1 / 2⌋₊
      (by linarith)] with x hx1 hx2
  intro γ hγ hE1a hE1b hE2 hE3
  obtain ⟨m', t, c, ea, ℓ, u, rf, mf, Bf, R, κ, incr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13,
    h14, h15⟩ := hx1 γ hγ hE1a hE1b hE2 hE3
  obtain ⟨Irr, kf, kk, aa, hIrr1, hIrr2, hkf, hReg, hAA, hKRow⟩ :=
    hirr n hnI Nn hNn _ γ m' t c ea rf mf Bf κ incr h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12
  exact hx2 _ γ rfl m' t c ea ℓ u rf mf Bf R κ incr Irr kf kk aa h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14
    h15 hIrr1 hIrr2 hkf hReg hAA hKRow

end AhlbergHoffman.Strict.Improvement
