/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.PureEq.WithLoad
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

public import LeanPool.SolaUnique.Paper.Pure.Compact.Reference
public import LeanPool.SolaUnique.Paper.Pure.Compact.Strong
public import LeanPool.SolaUnique.Paper.Pure.Compact.Truncation
import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump.Spec

/-! # Pure: Compact -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:compact`: compactness. For a Carathéodory field
`B` with (growth) and energy solutions `U_j` for `(B, λ_j, ℒ_j)`, with energy measures `λ_j` of
bounded total variation, `ℒ_j → ℒ` in `V'`, traces bounded in `T_g` (Dirichlet), respectively
`λ_j(Ω̄) + ℒ_j(1) = 0` and `∫_Ω U_j dx = 0` (Neumann):
(cp1) `{U_j}` is bounded in `W^{1,s}(Ω)` for `1 ≤ s < s*` and `{B(·, DU_j)}` in `L^q(Ω; ℝⁿ)` for
`1 ≤ q < n/(n-1)`;
(cp2) every subsequence has a further subsequence and a limit `u` (with weak gradient `Du`) such
that `U_j → u`, `DU_j → Du` a.e., `U_j → u` in `W^{1,s}(Ω)` and `B(·, DU_j) → B(·, Du)` in
`L^q(Ω; ℝⁿ)` for every such `s` and `q`;
(cp3) for every compact `K ⊂ Ω` (and `K = Ω̄` in the Neumann problem) there is `C_K` with
`∫_K |DT_k U_j|^p ≤ C_K (1 + k)` for all `j` and `k > 0`, and the same for every limit `u` as in
(cp2); if `B` is centered and `ℒ_j = 0`, the bound `C_K k` holds, and in the Neumann problem
`ν ∫_Ω |DT_k U_j|^p ≤ k ‖λ_j‖`. "The same bounds hold for every limit" is read as applying to
the centered bounds too (the proof's weak lower semicontinuity): `C_K k` for the
limits, and `ν ∫_Ω |DT_k u|^p ≤ k liminf ‖λ_{ψ(j)}‖` along the subsequence `ψ` of the limit.
A limit `u` as in (cp2) is a function with weak gradient `G` to which a subsequence `U_{ψ(j)}`
converges in all the senses of (cp2).
The truncation gradient `DT_k v` is `1_{|v| < k} Dv` (Lemma `lem:chain`); `K ∩ Ω` is `K` for
`K ⊂ Ω` and `Ω` for `K = Ω̄`. -/
theorem lem_compact {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (P : Problem)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure P Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hP : match P, lams, ℒs with
      | .dirichlet, _, _ =>
          ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
      | .neumann, lams, ℒs =>
          (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) ∧
            ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    -- the convergences of (cp2) of a sequence `V` to `u` with weak gradient `G`
    let converges (V : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ)
        (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
      (∀ᵐ x ∂μΩ, Tendsto (fun j => (V j).value x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂μΩ, Tendsto (fun j => WithLp.ofLp ((V j).grad x)) atTop (𝓝 (G x))) ∧
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        MemSobolev Ω s hs u G ∧
        Tendsto (fun j => eLpNorm (fun x => (V j).value x - u x) (ENNReal.ofReal s) μΩ +
            eLpNorm (fun x => len (WithLp.ofLp ((V j).grad x) - G x)) (ENNReal.ofReal s) μΩ)
          atTop (𝓝 0)) ∧
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        Tendsto (fun j => eLpNorm
            (fun x => len (B x (WithLp.ofLp ((V j).grad x)) - B x (G x))) (ENNReal.ofReal q) μΩ)
          atTop (𝓝 0))
    -- the truncated energy `∫_K |DT_k v|^p` of `v` with weak gradient `G`
    let energy (K : Set (Fin n → ℝ)) (k : ℝ) (v : (Fin n → ℝ) → ℝ)
        (G : (Fin n → ℝ) → (Fin n → ℝ)) : ENNReal :=
      ∫⁻ x in K ∩ (Ω : Set (Fin n → ℝ)), ENNReal.ofReal (len (if |v x| < k then G x else 0) ^ p)
    -- (cp1)
    ((∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
        (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) μΩ +
          eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) μΩ) < ⊤) ∧
      ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q) μΩ)
          < ⊤) ∧
    -- (cp2)
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        converges (fun j => U (φ (ψ j))) u G) ∧
    -- (cp3)
    (∀ K : Set (Fin n → ℝ), IsCompact K →
        (K ⊆ (Ω : Set (Fin n → ℝ)) ∨ (P = .neumann ∧ K = closure (Ω : Set (Fin n → ℝ)))) →
        ∃ C : ℝ,
          (∀ (j : ℕ) (k : ℝ), 0 < k →
            energy K k (fun x => (U j).value x) (fun x => WithLp.ofLp ((U j).grad x)) ≤
              ENNReal.ofReal (C * (1 + k))) ∧
          ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
            converges (fun j => U (ψ j)) u G →
            ∀ k : ℝ, 0 < k → energy K k u G ≤ ENNReal.ofReal (C * (1 + k))) ∧
      (IsCenteredField Ω p hp hpn B → (∀ j, ℒs j = 0) →
        (∀ K : Set (Fin n → ℝ), IsCompact K →
          (K ⊆ (Ω : Set (Fin n → ℝ)) ∨ (P = .neumann ∧ K = closure (Ω : Set (Fin n → ℝ)))) →
          ∃ C : ℝ,
            (∀ (j : ℕ) (k : ℝ), 0 < k →
              energy K k (fun x => (U j).value x) (fun x => WithLp.ofLp ((U j).grad x)) ≤
                ENNReal.ofReal (C * k)) ∧
            ∀ ψ : ℕ → ℕ, StrictMono ψ →
              ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
              converges (fun j => U (ψ j)) u G →
              ∀ k : ℝ, 0 < k → energy K k u G ≤ ENNReal.ofReal (C * k)) ∧
        (P = .neumann →
          (∀ (j : ℕ) (k : ℝ), 0 < k →
            ENNReal.ofReal ν *
                energy (closure (Ω : Set (Fin n → ℝ))) k (fun x => (U j).value x)
                  (fun x => WithLp.ofLp ((U j).grad x)) ≤
              ENNReal.ofReal k * (lams j).totalVariation Set.univ) ∧
          ∀ ψ : ℕ → ℕ, StrictMono ψ →
            ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
            converges (fun j => U (ψ j)) u G →
            ∀ k : ℝ, 0 < k →
              ENNReal.ofReal ν * energy (closure (Ω : Set (Fin n → ℝ))) k u G ≤
                ENNReal.ofReal k *
                  atTop.liminf (fun j => (lams (ψ j)).totalVariation Set.univ))) := by
  obtain ⟨η₀, hη₀⟩ := exists_isUnitBump Ω hΩc.nonempty
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hW, hFlux⟩ :=
    lem_compact.reference Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ P B hB hgrowth
      ℒ ℒs lams hlams U hU hTV hℒ hP η₀ (fun _ => hη₀)
  exact ⟨⟨hW, hFlux⟩,
    lem_compact.strong Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ P B hB hgrowth
      ℒ ℒs lams hlams U hU hTV hℒ hP hW hFlux,
    lem_compact.truncation Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ P B hB hgrowth
      ℒ ℒs lams hlams U hU hTV hℒ hP hFlux⟩

end PLaplace.Paper

end
