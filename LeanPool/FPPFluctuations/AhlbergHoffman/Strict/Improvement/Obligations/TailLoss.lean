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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJIid
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJCollection
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.TailLossAux

/-!
# The tail loss

Source: Part V, Section 8.3. Let `𝒮_N` be the lists of integer cells satisfying the retained
geometry Part V, (8.10)
(Part V, Proposition 8.3: for a matrix `E` of a fixed compact family `𝓔`, the order `E⁻¹(z_j - z_i)
≥ -H (1, 1)` for `i < j`, the box
`E⁻¹ z_i ∈ [-H, CN + H] × [-H, δN + H]`, and at most `m₀` occurrences of each site), let
`J_z = Y_z + E'_z` (`accessField` plus `c_S + 2 ∑_{|b - z|_∞ ≤ 3K} cutExcess`, Part V, Section 8.3)
and
`H_N(T) = sup_{𝒮_N} ∑_{z ∈ list} J_z 1{J_z > T}`. Then (Part V, Section 8.3) with a fixed integer `F
≥ 1`
`sup_𝔯 E H_N(T) ≤ C N / F + C_F (N + 1)/√T + C_F`, `δ ≤ F⁻²`, uniformly in `N`, `T ≥ 1`, `δ`, `E ∈
𝓔`, the scale and the pair
(in particular for `n ≥ N₀`, `β` arbitrary: the class `𝔑_n` is not needed here), `C` independent of
`F`. (The paper's
Part V, (8.18) is the `limsup` form, obtained by choosing first `F`, then `T`, then the final cone.)
Form: lower integral in `[0, ∞]` of the supremum over lists (as in `thin_tails`); `T < J_z` is
`ofReal T < J_z`. The
numbers `a, H, m₀` and the family `𝓔` are binders (they are the preliminary constants of the
extraction, fixed before the final
cone, Part V, (8.12)), `c_S ≥ 0` is arbitrary; `H` of the paper is called `Hord` here (the access
window `Hw = 4 (m + 2)`).
Quantifier order (Part V, (8.11) and (8.12)): the direction neighborhood `δ₀` and the geometric
threshold `r₀₀` come first and depend on nothing
else (they are those of Section 7, uniform over the initial direction neighborhoods); then the
Section 7 parameters and `c_S`; then
the preliminary constants `𝓔, a, H, m₀` of the retained geometry (chosen by `extraction`, after the
Section 7 parameters; they are
universally quantified here so that there is no circularity); then `C` (independent of `F`) and, for
each integer `F`, `C_F`; all of
these are uniform in the geometry `g` with `NearFaceEndpoints δ₀ g` (the two orientations, see
`oneCap`), `N, q` are not.
Uniform over the initial direction neighborhoods (Part V, Section 8.3 and (8.11)).
Proof: partition `ℤ²` into the `S²` translates `c + S ℤ²` (the sublattices and spacings "are fixed
before the final cones are
chosen"); a list of `𝒮_N` splits into sublists, each satisfying the same order, box and multiplicity
conditions (restriction to a
subsequence), and `H_N(T) ≤ ∑_c H_N^{(c)}(T)`; apply `thin_tails` (Lemma 6.3) to each translate with
the field
`J` (iid by `accessJ_iid`; collection assumption by `accessJ_collection`) and sum: `S²` times the
bound.
Uses `thin_tails`, `accessJ_iid`, `accessJ_collection`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The expected tail loss of the retained cells is `O(N/F) + O_F((N+1)/√T)` (Part V, Section 8.3).
-/
theorem tailLoss
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs K Hw m
      : ℕ, 4 < m → Hw = 4 * (m + 2) →
      20 * (Hw + r₀ + 10) < K → rObs = 4 * K + 2 * r₀ + 10 → Even S → 100 * (rObs + r₀) < S →
      ∀ cS : ℝ, 0 ≤ cS →
      ∀ 𝓔 : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact 𝓔 → (∀ E ∈ 𝓔, E.det ≠ 0) →
      ∀ a Hord : ℝ, 0 < a → 0 ≤ Hord → ∀ m₀ : ℕ, 1 ≤ m₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ F' : ℕ, 1 ≤ F' → ∃ C_F : ℝ, 0 < C_F ∧
        ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
          NearFaceEndpoints δ₀ g →
        ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          let J : ℤ × ℤ → World π.U (Bool × ℤ) → ℝ≥0∞ := fun z x =>
            ENNReal.ofReal (accessField π S rObs z x) + ENNReal.ofReal cS +
              2 * ∑ b ∈ Finset.Icc (z.1 - 3 * (K : ℤ)) (z.1 + 3 * (K : ℤ)) ×ˢ
                  Finset.Icc (z.2 - 3 * (K : ℤ)) (z.2 + 3 * (K : ℤ)),
                cutExcess π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ b x
          ∀ E ∈ 𝓔, ∀ Nl : ℕ, 1 ≤ Nl → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / (F' : ℝ) ^ 2 → ∀ T : ℝ, 1 ≤ T →
            ∫⁻ x, ⨆ (l : List (ℤ × ℤ))
                (_ : (∀ k, l.count k ≤ m₀) ∧
                  l.Pairwise (fun u v => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord v - cellCoord u))
                    i) ∧
                  ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nl + Hord ∧
                    -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nl + Hord),
                (l.map fun z => if ENNReal.ofReal T < J z x then J z x else 0).sum
              ∂(worldLaw P π.U (Bool × ℤ)) ≤
            ENNReal.ofReal (C * Nl / F' + C_F + C_F * ((Nl : ℝ) + 1) / Real.sqrt T) := by
  classical
  obtain ⟨δ₁, hδ₁, h₁⟩ := accessJ_iid P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, h₂⟩ := accessJ_collection P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q_s hqs => ?_⟩
  obtain ⟨r₁, hr₁⟩ := h₁ q_s hqs
  obtain ⟨r₂, hr₂⟩ := h₂ q_s hqs
  refine ⟨max r₁ r₂, fun r₀ hr₀ S rObs K Hw m hm hHw hK hrObs hEven hS cS hcS 𝓔 h𝓔 hdet a Hord
    ha hH m₀ hm₀ => ?_⟩
  have hiid := hr₁ r₀ ((le_max_left _ _).trans hr₀) S rObs K Hw m hm hHw hK hrObs hEven hS cS hcS
  obtain ⟨C, hC, hcoll⟩ := hr₂ r₀ ((le_max_right _ _).trans hr₀) S rObs K Hw m hm hHw hK hrObs
    hEven hS cS hcS
  have hS0 : 0 < S := by omega
  obtain ⟨C', hC', hF⟩ := TailLossAux.tail_loss S hS0 C hC 𝓔 h𝓔 hdet a Hord ha hH m₀ hm₀
  refine ⟨C', hC', fun F' hF' => ?_⟩
  obtain ⟨C_F, hCF, hmain⟩ := hF F' hF'
  refine ⟨C_F, hCF, fun g hgs hnear => ?_⟩
  obtain ⟨q₁, N₁, hq₁⟩ := hiid g hgs (hnear.mono (min_le_left _ _))
  obtain ⟨q₂, N₂, hq₂⟩ := hcoll g hgs (hnear.mono (min_le_right _ _))
  refine ⟨q₁ * q₂, max N₁ N₂, fun n hqn hn π => ?_⟩
  have hqn₁ : (q₁ : ℕ) ∣ (n : ℕ) := dvd_trans (dvd_mul_right (q₁ : ℕ) (q₂ : ℕ)) hqn
  have hqn₂ : (q₂ : ℕ) ∣ (n : ℕ) := dvd_trans (dvd_mul_left (q₂ : ℕ) (q₁ : ℕ)) hqn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hmeas, hfin, hind, hid⟩ := hq₁ n hqn₁ hn₁ π
  have hcl := hq₂ n hqn₂ hn₂ π
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  intro J
  exact hmain (World π.U (Bool × ℤ)) (worldLaw P π.U (Bool × ℤ)) J hmeas hfin hind
    (fun c z z' h1 h2 h3 h4 => hid c z z' h1 h2 h3 h4)
    (fun c a L hL => hcl c a L hL)

end AhlbergHoffman.Strict.Improvement
