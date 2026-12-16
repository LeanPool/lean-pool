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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ComparisonPathLong
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessTailSum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinalBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedCellsSparse

/-!
# Uniform extraction from a bounded-length path (Part V, Proposition 8.3, in the form consumed by
Proposition 8.4)

Source: Part V, Proposition 8.3 (statement), proof Part V, Section 8.3. This is the interface
through which `oneCap` uses the extraction, stated entirely with Core objects (`link`,
`accessField`, `cutExcess`, `cellCoord`, `worldLaw`); the comparison path, its cuts and its pieces
are existentially quantified data `m', R, I, v, qq, kk, rows, z, cost`, tied to the
links only through `∑ link ≤ β · cost` and to the access field through `(cost)⁻ ≤ J_z`, which is
what the proof produces (`cost i = pieceCost …` of `Core/Marks.lean`, the normalized piece cost
`c_i^cost` of Part V, (8.7)).

Quantifiers (Part V, (8.8), (8.11), (8.12) and Sections 8.3 and 8.4): `δ₀` first (initial
neighborhoods, from the face alone), then the cycle `q_s`; for every geometric threshold `r₀₀`
demanded by
the consumers there are `r₀ ≥ r₀₀`, `m = m_* = 24`, `H_w = 4(m+2)`, `K`, `r_obs`, `S` (size
constraints of Part V, Section 7.1), the constant `c_S` of `accounting`, a compact family `𝓔` of
invertible matrices (the matrices
`E = [e₁ e₂]` of the final cones in the `(A,B)` coordinates, Part V, (8.10)), the constants `a` (the
paper's `C` in `[-H, C N + H]`), `Hord` (`H`), `m₀`, `c` (lower bound of `j_n/N` and of `|𝓛|/N`,
"after decreasing
`c` once", Part V, Proposition 8.3), `Cj`, `C_K` (`|𝓘| ≤ (C_K η + ε_n) N`) and thresholds `δ₁, η₁`;
they do not depend on `δ, η`, on the geometry or on the pair. For each thin width `δ` and row
tolerance `η` there is
`δ_dir ≤ δ₀`; for every geometry of the cycle with `NearFaceEndpoints δ_dir g` there is the final
cone `E ∈ 𝓔`, and for every initialization bound `B = o(n)` (the class `𝔑_n`, Part V, Section 8.3)
deterministic
sequences `ε_n, π_n → 0`, a threshold and a divisibility (Part V, Section 8.3). For each such `n`
and pair with `β ≤ B n` there are `N ≥ n²` (Part V, Proposition 8.3), `j_n` with `c N ≤ j_n ≤ C_j N`
and a measurable event `Ω` with `P(Ωᶜ) ≤ π_n`
on which the data satisfy: (8.9); the retained geometry (8.10) (membership in the set `𝒮_N` of
`tailLoss`); `|𝓘| ≤ (C_K η + ε_n) N`; for `i ∉ R ∪ 𝓘` the `q_i ≤ q`
links `∑ X_{v_i+ν, k_i} ≤ β c_i^cost` (8.11); the columns are increasing, at least `c N`, at most
`(C_K η + ε_n) N` of `𝒥_n` are omitted and the held row function has variation
`≤ (C_K η + ε_n) N` (8.12); and `(c_i^cost)⁻ ≤ Y_{z_i} + c_S + 2 ∑_{|b - z_i|_∞ ≤ 3K} E_b` (8.13).

Decomposition: this theorem is an assembly. Its proof is: (i) the pathwise statement
`extraction_pathwise` (itself a short assembly of `extraction_coarse`, `extraction_irregular` and
`extraction_final`, the last using `regularPiece`) holds for almost every world on the three events
of
`comparisonPath_long`, `markedCells_sparse` and `cutExcess_tailSum`, at levels `τ_n, D_n → 0` chosen
by diagonalization from the rates of `markedCells_sparse`, `cutExcess_tailSum`; (ii) `P` of the
union of the
three failure events is `≤ 1/n + τ_n + D_n =: π_n` by Markov's inequality; (iii) `Ω` is the
complement of a measurable superset of the failure set of probability `≤ π_n` (outer regularity), so
it is measurable and lies in the good
set; (iv) the case split on the orientation (`NearFaceEndpoints`). About 250 lines.
Uses `extraction_pathwise`, `comparisonPath_long`, `markedCells_sparse`, `cutExcess_tailSum` (and,
through `extraction_pathwise`, `extraction_coarse`, `extraction_irregular`, `regularPiece`,
`extraction_final` and `endpointColumn`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Uniform extraction from a bounded-length path, in the form used by Proposition 8.4 (Part V,
Proposition 8.3). Uniform over the initial direction neighborhoods
(Part V, Section 8.3 and (8.11)). -/
theorem extraction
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
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∀ η : ℝ, 0 < η → η ≤ η₁ →
        ∃ δ_dir : ℝ, 0 < δ_dir ∧ δ_dir ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
          NearFaceEndpoints δ_dir g →
          ∃ E ∈ 𝓔, ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
            ∃ εs πs : ℕ+ → ℝ, Tendsto εs atTop (𝓝 0) ∧ Tendsto πs atTop (𝓝 0) ∧
              ∃ N₀ q' : ℕ+, ∀ n : ℕ+, N₀ ≤ n → (q' : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤
              B n →
                letI := worldMeasurableSpace π.U (Bool × ℤ)
                ∃ Nn jn : ℕ, (n : ℕ) ^ 2 ≤ Nn ∧ c * (Nn : ℝ) ≤ (jn : ℝ) ∧ (jn : ℝ) ≤ Cj * (Nn : ℝ) ∧
                  ∃ Ω : Set (World π.U (Bool × ℤ)), MeasurableSet Ω ∧
                    worldLaw P π.U (Bool × ℤ) Ωᶜ ≤ ENNReal.ofReal (πs n) ∧
                    ∀ x ∈ Ω,
                      ∃ (m' : ℕ) (R I : Finset ℕ) (v qq : ℕ → ℕ) (kk rows : ℕ → ℤ) (z : ℕ → ℤ × ℤ)
                      (cost : ℕ → ℝ),
                        R ⊆ Finset.range m' ∧ I ⊆ Finset.range m' \ R ∧
                        (∑ i ∈ Finset.range m' \ R, cost i ≤ εs n * (Nn : ℝ)) ∧
                        (∃ l : List (ℤ × ℤ), l = ((List.range m').filter (fun i => i ∉ R)).map z ∧
                          (∀ k, l.count k ≤ m₀) ∧
                          l.Pairwise (fun u w => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord w -
                          cellCoord u)) i) ∧
                          ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nn
                          + Hord ∧
                            -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nn + Hord)
                            ∧
                        ((I.card : ℝ) ≤ (CK * η + εs n) * (Nn : ℝ)) ∧
                        (∀ i ∈ Finset.range m' \ (R ∪ I), qq i ≤ ⌈2 * (K : ℝ)⌉₊ + 3 ∧
                          (∑ ν ∈ Finset.range (qq i), link π 0 ((v i + ν : ℕ) : ℤ) (kk i) x) ≤
                          ((π.value * cost i : ℝ) : EReal) ∧
                          ∀ ν < qq i, v i + ν < jn ∧ rows (v i + ν) = kk i) ∧
                        (∀ i ∈ Finset.range m' \ (R ∪ I), ∀ i' ∈ Finset.range m' \ (R ∪ I), i < i' →
                        v i + qq i ≤ v i') ∧
                        (c * (Nn : ℝ) ≤ ((∑ i ∈ Finset.range m' \ (R ∪ I), qq i : ℕ) : ℝ)) ∧
                        (((Finset.range jn \ (Finset.range m' \ (R ∪ I)).biUnion (fun i =>
                        Finset.Ico (v i) (v i + qq i))).card : ℝ) ≤
                          (CK * η + εs n) * (Nn : ℝ)) ∧
                        (((|rows 0| + ∑ i ∈ Finset.Ico 1 jn, |rows i - rows (i - 1)| : ℤ) : ℝ) ≤ (CK
                        * η + εs n) * (Nn : ℝ)) ∧
                        (∀ i ∈ Finset.range m' \ R, ENNReal.ofReal (max (-cost i) 0) ≤
                          ENNReal.ofReal (accessField π S rObs (z i) x) + ENNReal.ofReal cS +
                            2 * ∑ b ∈ Finset.Icc ((z i).1 - 3 * (K : ℤ)) ((z i).1 + 3 * (K : ℤ)) ×ˢ
                                Finset.Icc ((z i).2 - 3 * (K : ℤ)) ((z i).2 + 3 * (K : ℤ)),
                              cutExcess π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ b x)
                              := by
  classical
  obtain ⟨δP, hδP, hpath⟩ := extraction_pathwise P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δT, hδT, htail⟩ := cutExcess_tailSum P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δP δT, lt_min hδP hδT, fun q_s hqs r₀₀ => ?_⟩
  obtain ⟨r₀₀T, hT1⟩ := htail q_s hqs
  obtain ⟨r₀, S, rObs, K, Hw, m, hr₀, hm, hHw, hK, hrObs, hS, hSS, cS, hcS, 𝓔, h𝓔c, h𝓔d, a, Hord, c,
    Cj, CK, δ₁, η₁, m₀, ha, hHord, hm₀, hc, hCj, hCK, hδ₁, hη₁, ϱ, Rm,
    hϱ0, hϱH, hϱσ, hϱb, hϱback, hϱR, hKR, hC2⟩ :=
    hpath q_s hqs (max r₀₀ r₀₀T)
  obtain ⟨CT, hCT, hT2⟩ :=
    hT1 r₀ ((le_max_right _ _).trans hr₀) S rObs K Hw m (by omega) hHw hK hrObs hS hSS
  refine ⟨r₀, S, rObs, K, Hw, m, (le_max_left _ _).trans hr₀, hm, hHw, hK, hrObs, hS, hSS, cS, hcS,
    𝓔, h𝓔c, h𝓔d, a, Hord, c, Cj, CK, δ₁, η₁, m₀, ha, hHord, hm₀, hc, hCj, hCK, hδ₁, hη₁, ?_⟩
  subst hm
  intro δ hδ hδδ η hη hηη
  obtain ⟨δd, hδd, hδdP, hC3⟩ := hC2 δ hδ hδδ η hη hηη
  refine ⟨min δd δT, lt_min hδd hδT, le_min ((min_le_left _ _).trans hδdP) (min_le_right _ _), ?_⟩
  intro g hgs hnear
  have hnearT : NearFaceEndpoints δT g := hnear.mono (min_le_right _ _)
  -- the orientation split (`NearFaceEndpoints`)
  obtain ⟨e, e', hee, hv, hw⟩ : ∃ e e' : Plane, ((e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) ∧
      ‖frameV g - e‖ ≤ min δd δT ∧ ‖frameW g - e'‖ ≤ min δd δT := by
    rcases hnear with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact ⟨f.a, f.b, Or.inl ⟨rfl, rfl⟩, hv, hw⟩
    · exact ⟨f.b, f.a, Or.inr ⟨rfl, rfl⟩, hv, hw⟩
  have he : e = f.a ∨ e = f.b := by
    rcases hee with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨E, hE𝓔, hC4⟩ :=
    hC3 g hgs e e' hee (hv.trans (min_le_left _ _)) (hw.trans (min_le_left _ _))
  refine ⟨E, hE𝓔, fun B hB => ?_⟩
  -- the three probability inputs: `comparisonPath_long`, `markedCells_sparse`, `cutExcess_tailSum`
  obtain ⟨K₀, hK₀, hlong⟩ := comparisonPath_long P F hPF p hp hMoment hAtom μ hμ f e he
  obtain ⟨C₀, hC₀, hlong⟩ := hlong K₀ le_rfl
  obtain ⟨A₀, lam, hlam, hC5⟩ := hC4 B hB K₀ C₀ hK₀ hC₀.le
  obtain ⟨qT, NT, hNT⟩ := hT2 g hgs hnearT
  obtain ⟨τ, hτ0, hτ, Nτ, hNτ⟩ := ExtractionAux.exists_diag
    (fun n τ => ∀ Nn : ℕ, 1 ≤ Nn →
      ∫⁻ ω, maxMarkedCells g n Rm ω (A₀ * Nn) ∂P ≤ ENNReal.ofReal (τ ^ 2 * (Nn : ℝ) / (n : ℝ) ^ 3))
    (fun ε hε => by
      obtain ⟨N₀, hN₀⟩ :=
        markedCells_sparse P F hPF p hp hMoment hAtom μ hμ f g Rm A₀ (ε ^ 2) (by positivity)
      exact ⟨N₀, fun n hn Nn hNn => hN₀ n hn Nn hNn⟩)
  obtain ⟨D, hD0, hD, ND, hND⟩ := ExtractionAux.D_package B hB CT lam A₀ hCT hlam
  obtain ⟨εs, hεs, N₀P, q'P, hC6⟩ := hC5 τ D (fun n => ⟨(hτ0 n).le, (hD0 n).le⟩) hτ hD
  have hπs : Tendsto (fun n : ℕ+ => 1 / (n : ℝ) + τ n + D n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ+ => 1 / (n : ℝ)) atTop (𝓝 0) := by
      simp only [one_div]
      exact ExtractionCoarseAux.tendsto_pnat_real.inv_tendsto_atTop
    simpa using (h1.add hτ).add hD
  refine ⟨εs, fun n => 1 / (n : ℝ) + τ n + D n, hεs, hπs, max (max N₀P Nτ) (max NT ND), q'P * qT,
    ?_⟩
  intro n hn hq π hπ
  rw [PNat.mul_coe] at hq
  have hqP : (q'P : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hq
  have hqT : (qT : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hq
  have hnP : N₀P ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnτ : Nτ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hnT : NT ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnD : ND ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨Nn, hNn, hlongn⟩ := hlong n
  have hNn1 : 1 ≤ Nn := (Nat.one_le_pow _ _ n.pos).trans hNn
  obtain ⟨jn, hj1, hj2, hae⟩ := hC6 n hnP hqP π hπ A₀ le_rfl Nn hNn
  refine ⟨Nn, jn, hNn, hj1, hj2, ?_⟩
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hβ1 : 1 ≤ π.value := ExtractionCoarseAux.value_ge_one P F hPF p hp hMoment hAtom μ hμ f π
  have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hN0 : (0 : ℝ) < Nn := by exact_mod_cast hNn1
  obtain ⟨hu1, hratio⟩ := hND n hnD π.value hβ1 hπ
  -- the three failure events
  let endpoint := nearestVertex (((n : ℝ) * (Nn : ℝ)) • e)
  have hB1 : worldLaw P π.U (Bool × ℤ) (Prod.fst ⁻¹' {ω : Config | ¬ ∃ γ : grid.Walk 0 endpoint,
      boundedMinimizer ω 0 endpoint (K₀ * (endpoint.1.natAbs + endpoint.2.natAbs)) = some γ ∧
        |walkExcess f.h n ω γ| ≤ (Nn : ℝ) / (n : ℝ) ∧ (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (Nn : ℝ)}) ≤
      ENNReal.ofReal (1 / (n : ℝ)) :=
    (ExtractionAux.worldLaw_fst_le π.U (Bool × ℤ) _).trans
      (hlongn _ (ExtractionCoarseAux.nearest_norm_le _))
  have hB2 :=
    ExtractionAux.fail2_le (P := P) g n Rm A₀ Nn (τ n) (hτ0 n) hNn1 (hNτ n hnτ Nn hNn1)
      π.U (Bool × ℤ)
  have ht3 : 0 < D n * (Nn : ℝ) * π.value / (π.value + (n : ℝ) ^ (9 / 10 : ℝ)) := by
    have := hD0 n
    have : 0 < (n : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have : 0 < π.value := by linarith
    positivity
  let access : AccessParams := ⟨S, rObs, K, Hw, 24, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩
  have hB3 := ExtractionAux.fail3_le π access
    (lam * (n : ℝ) / (π.value + (n : ℝ) ^ (9 / 10 : ℝ)))
    (D n * (Nn : ℝ) * π.value / (π.value + (n : ℝ) ^ (9 / 10 : ℝ)))
    (CT * (((A₀ * Nn : ℕ) : ℝ) + 1) * (lam * (n : ℝ) / (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) ^ (1 -
    ((24 : ℕ) : ℝ) / 2))
    (D n) (A₀ * Nn) ht3 (hNT n hqT ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) π _ hu1
    (A₀ * Nn))
    (hratio Nn hNn1)
  obtain ⟨Ω, hΩm, hΩ, hΩx⟩ :=
    ExtractionAux.exists_omega (worldLaw P π.U (Bool × ℤ)) _ hae hB1 hB2 hB3
  refine ⟨Ω, hΩm, ?_, ?_⟩
  · refine hΩ.trans (le_of_eq ?_)
    have h1 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    rw [← ENNReal.ofReal_add h1 (hτ0 n).le,
      ← ENNReal.ofReal_add (add_nonneg h1 (hτ0 n).le) (hD0 n).le]
  · intro x hx
    obtain ⟨hx1, hx2, hx3, hG⟩ := hΩx x hx
    obtain ⟨γ, hγ, hγ1, hγ2⟩ := not_not.1 hx1
    exact hG γ hγ hγ1 hγ2 (not_not.1 hx2) (not_not.1 hx3)

end AhlbergHoffman.Strict.Improvement
