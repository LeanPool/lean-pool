/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.SolaUnique.Paper.Pure.BdryE.Energy
import LeanPool.SolaUnique.Paper.Pure.BdryE.Trace
import LeanPool.SolaUnique.Paper.Pure.BdryE.Equation

/-!
# Energy estimate near the boundary (`lem:bdry-E`)

Lemma `lem:bdry-E`, Subsection "Near the boundary in
the Dirichlet problem". "Let `b(·)` be a centered field in `Ω`. Let `K₀ ⊂ Ω` be a compact set and
let
`χ ∈ C^∞(ℝⁿ)` satisfy `0 ≤ χ ≤ 1`, `χ = 0` in a neighborhood of `K₀` and `χ = 1` in a neighborhood
of `∂Ω`. Let `Û_j ∈ W^{1,p}(Ω)` be energy solutions to `∫_Ω b(x, DÛ_j) · Dφ dx = ⟨α̂_j, φ⟩` for all
`φ ∈ W^{1,p}_0(Ω)`, `Tr Û_j = g_j`, where `α̂_j` are energy measures on `Ω` such that
`|α̂_j|(Ω \ K₀) = 0` and `sup_j ‖α̂_j‖ < ∞`, and `{g_j}` is bounded in `T_g`. Then (co1)
`sup_j ∫_Ω χ^p |DÛ_j|^p dx < ∞`. Assume in addition that `g_j → g` in `T_g` and that `Û_j → û`
and `DÛ_j → Dû` almost everywhere in `Ω`. Then (co2) `χ(û - G) ∈ W^{1,p}_0(Ω)` for every
`G ∈ W^{1,p}(Ω)` such that `Tr G = g`; in particular `û ∈ W^{1,p}` on the interior of the set
`{x ∈ Ω : χ(x) = 1}`; (co3) `∫_Ω b(x, Dû) · Dφ dx = 0` holds for every `φ ∈ W^{1,p}_0(Ω)` vanishing
almost everywhere outside `{χ = 1}`."

* The energy solutions are the frozen `IsEnergyDirichletSolution` with load `0`; the energy
  measures are `IsEnergyMeasure` on the Dirichlet carrier `Ω`. `|α̂_j|(Ω \ K₀)` is the total
  variation
  of the set of points of `Ω` outside `K₀`, and `sup_j ‖α̂_j‖ < ∞` is a supremum in `ℝ≥0∞`.
* `Dû` is a weak gradient `Gû` of `û` on `Ω` (`HasWeakGradient`), which is what the notation `Dû`
  presupposes; `û` and `Gû` are functions (any representatives), and the convergences are a.e. in
  `Ω`. The integrals of (co1) are lower integrals.
* (co2): the element of `W^{1,p}_0(Ω)` is a `w` in `zeroTraceSubspace Ω p` with value `χ(û - G)`
a.e.;
  "`û ∈ W^{1,p}` on the interior of `{x ∈ Ω : χ(x) = 1}`" is `MemSobolev` there, with gradient
  `Gû`.
* (co3): for `φ ∈ W^{1,p}_0(Ω)` whose value vanishes a.e. in `Ω \ {χ = 1}`, the integrand
  `b(x, Dû) · Dφ` is integrable on `Ω` and its integral is `0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

/-- `lem:bdry-E`: the energy estimate (co1) near the boundary in the
Dirichlet problem, and, under convergence of the traces and a.e. convergence, (co2) and (co3). -/
theorem lem_bdry_E {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hb : IsCenteredField Ω p hp hpn b)
    (K₀ : Set (Fin n → ℝ)) (hK₀ : IsCompact K₀) (hK₀Ω : K₀ ⊆ (Ω : Set (Fin n → ℝ)))
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχK₀ : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ K₀ ⊆ W ∧ ∀ x ∈ W, χ x = 0)
    (hχbdry : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ frontier (Ω : Set (Fin n → ℝ)) ⊆ W ∧
      ∀ x ∈ W, χ x = 1)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hα : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (α j))
    (hαK₀ : ∀ j, (α j).totalVariation {x | (x : Fin n → ℝ) ∉ K₀} = 0)
    (hαbd : (⨆ j, (α j).totalVariation Set.univ) < ⊤)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p) (hgs : Bornology.IsBounded (Set.range gs))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p b (α j) 0 (gs j) (U j)) :
    -- (co1)
    (⨆ j, ∫⁻ x in (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)) < ⊤ ∧
    ∀ g : TraceSpace Ω hΩb hΩL p, Tendsto gs atTop (𝓝 g) →
      ∀ (u : (Fin n → ℝ) → ℝ) (Gu : (Fin n → ℝ) → (Fin n → ℝ)), HasWeakGradient Ω u Gu →
        (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
          Tendsto (fun j => (U j).value x) atTop (𝓝 (u x))) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
          Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (Gu x))) →
        -- (co2)
        ((∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
            ∃ w : ↥(zeroTraceSubspace Ω p),
              (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                fun x => χ x * (u x - G.value x)) ∧
          MemSobolev ⟨interior {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ χ x = 1}, isOpen_interior⟩
            p Fact.out u Gu) ∧
        -- (co3)
        ∀ φ : ↥(zeroTraceSubspace Ω p),
          (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
            χ x ≠ 1 → (φ : SobolevSpace Ω p).value x = 0) →
          Integrable (fun x => dot (b x (Gu x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            ∫ x in (Ω : Set (Fin n → ℝ)),
              dot (b x (Gu x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = 0 := by
  obtain ⟨⟨_, _, hDN, _, A, hN⟩, _, henergy⟩ := lem_bdry_E.energy Ω hΩb hΩc hΩL p hp hpn b hb K₀
      hK₀ hK₀Ω
    χ hχ hχ01 hχK₀ hχbdry α hα hαK₀ hαbd gs hgs U hU
  have hD : ∃ A : ℝ, ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      x ∈ closure (Ω : Set (Fin n → ℝ)) ∩ tsupport (fderiv ℝ χ) → |(U j).value x| ≤ A :=
    ⟨A, fun j => (hN j).mono fun _ hx hxD => hx (hDN hxD)⟩
  refine ⟨henergy, ?_⟩
  intro g hgs_lim u Gu hGu hu hgrad
  obtain ⟨hlifts, hlocal⟩ := lem_bdry_E.trace Ω hΩb hΩc hΩL p hp hpn b hb K₀ hK₀ hK₀Ω
    χ hχ hχ01 hχK₀ hχbdry α hα hαK₀ hαbd gs hgs U hU hD henergy g hgs_lim u Gu hGu hu hgrad
  refine ⟨⟨?_, hlocal⟩, ?_⟩
  · intro G hG
    obtain ⟨_, _, _, _, _, _, w, hw⟩ := hlifts G hG
    exact ⟨w, hw⟩
  · intro φ hφ
    exact (lem_bdry_E.equation Ω hΩb hΩc hΩL p hp hpn b hb K₀ hK₀ hK₀Ω χ hχ hχ01
      hχK₀ hχbdry α hα hαK₀ hαbd gs hgs U hU henergy g hgs_lim u Gu hGu hu hgrad φ hφ).2

end PLaplace.Paper

end
