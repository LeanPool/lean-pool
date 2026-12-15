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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferDecomposition
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PhasesLocality
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferTailAux

/-!
# Tail bound for the alternative cost

Source: Part V, Section 9.3: `Ē P(U(t, u') > T) ≤ C_b / T` for the cut pair `(t, u')` and "`T` in
Proposition 8.4 and
`ζ ≤ 1`". The quantifier structure is that of `oneCap`: the face; `L ≥ L₀`, `C_b` (uniform before
`s`); the phase cycle
(`q_s ≡ 1 mod 8000`, `s = 8000/q_s < 1/10`); the threshold `T_min` of Proposition 8.4 (here the
conclusion does not involve `Q`, `J`, `ζ`:
the proof takes `ζ = 1`, `Q = Q₀`, `J = 1`); every `T ≥ T_min`; the direction tolerance `δ ≤ δ₀`;
every geometry within `δ` of the
face and every `B` with `B n / n → 0`; then `N, q` and every pair with `β ≤ B n`, every
deterministic cut pair `(m, c)`.
Conclusion: `U` is measurable at each phase `a σ` and the phase average of `P(U > T)` is at most
`C_b / T`.
Proof (Part V, Section 9.3): `offerDecomposition`, `oneCap`, `phasesLocality`, `completionWorld_law`
writes `U = ∑_{j=l}^{k-1} X_j^*/β + e` with `E|e| ≤ C_b`; the number of columns is
`p = k - l ≤ b + a₁`; if `U > T` then `|e| > T/2` or some `X_j^*/β > T/(2p)`; Markov for `e`, and
for each column the phase
average in the alternative world (law of the grid world by `completionWorld_law`) gives `Ē
min((X_j^*/β)⁺, T) ≤ C_X + 1` by `phasesLocality`
(`phasesLocality`: as `φ = a σ` runs over the cycle the row index `(offerRowIndex t j - 8000 j - a)
mod q_s` runs over all residues) and
`oneCap` (2), so `Ē P(X_j^*/β > T/(2p)) ≤ 2p (C_X + 1)/T`; union bound over `j`.
The indices are rebased by `longShift` (see `offerDecomposition`).
Constants: `L₀` before `q_s`; `C_b` after `q_s`.
Uses: `offerDecomposition`, `oneCap`, `phasesLocality`, `completionWorld_law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The phase-averaged probability that the alternative cost exceeds `T` is at most `C_b / T` (Part
V, Section 9.3). Uniform over the initial direction neighborhoods (Part V, (9.7) and Section 9.4).
-/
theorem offerTail
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ C_b : ℝ, 0 ≤ C_b ∧ ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, T_min ≤ T →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
          NearFaceEndpoints δ g →
          ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
            ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤ B n →
              ∀ (m : ℤ) (c : Fin 4),
                letI := worldMeasurableSpace π.U BlockLabel
                (∀ a : ℕ, a < q_s → Measurable (offerCost π L ((a : ℝ) * rowSpacing g) m c)) ∧
                (q_s : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q_s,
                    worldLaw P π.U BlockLabel {x | T < offerCost π L ((a : ℝ) * rowSpacing g) m c
                      x} ≤
                  ENNReal.ofReal (C_b / T) := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hdec⟩ := offerDecomposition P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, hcap⟩ := oneCap P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨S₀, hloc⟩ := phasesLocality P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, L₁, hL₁, ?_⟩
  intro L hL q_s hq hs
  have hqpos : 0 < q_s := by omega
  have hL1 : 1 ≤ L := by omega
  obtain ⟨C_e, hCe, hdecL⟩ := hdec L hL q_s hq hs
  obtain ⟨Q₀, C_X, hQ₀, hCX, hcapq⟩ := hcap q_s hq
  obtain ⟨T_min, hTmin, hcapT⟩ := hcapq Q₀ le_rfl 1 one_pos
  refine ⟨2 * C_e + 2 * (36 * (L : ℝ)) ^ 2 * (C_X + 1), by positivity, T_min, hTmin, ?_⟩
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le hTmin hT
  obtain ⟨δ₃, hδ₃, hδ₃₂, hcapg⟩ := hcapT T hT 1 le_rfl
  refine ⟨min δ₃ δ₁, lt_min hδ₃ hδ₁, le_min (min_le_right _ _) ((min_le_left _ _).trans hδ₃₂), ?_⟩
  intro g hgs hnear B hB
  obtain ⟨N₁, q₁, h₁⟩ := hdecL g hgs (hnear.mono (min_le_right _ _))
  obtain ⟨N₂, q₂, h₂⟩ := hcapg g hgs (hnear.mono (min_le_left _ _)) B hB
  obtain ⟨N₃, q₃, h₃⟩ := hloc g q_s hq hgs
  refine ⟨max (max N₁ N₂) N₃, q₁ * q₂ * q₃, ?_⟩
  intro n hN hqn π hπB m c
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans hN
  have hqn' : (q₁ : ℕ) * q₂ * q₃ ∣ (n : ℕ) := by simpa [PNat.mul_coe] using hqn
  have hqn1 : (q₁ : ℕ) ∣ (n : ℕ) := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans hqn'
  have hqn2 : (q₂ : ℕ) ∣ (n : ℕ) := (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hqn'
  have hqn3 : (q₃ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn'
  have hA := h₁ n hn1 hqn1 π
  have hB' := h₂ n hn2 hqn2 π hπB
  have hC := h₃ n hn3 hqn3 π
  exact OfferTailAux.offer_tail_fixed hPF π L hL1 q_s hqpos m c T C_e C_X hTpos hCe
    hC.1 hC.2.1 (fun h hh => (hB'.2.1 h hh).2) hB'.2.2.2 (fun a ha => hA a ha m c)

end AhlbergHoffman.Strict.Improvement
