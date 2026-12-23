/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Loads.SliceMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Order.Basic
import LeanPool.SolaUnique.Paper.Loads.Slices.AdmissibleHeights
import LeanPool.SolaUnique.Paper.Loads.Slices.Density
import LeanPool.SolaUnique.Paper.Loads.Slices.Energy
import LeanPool.SolaUnique.Paper.Loads.Slices.UnitMass

/-!
# Slice measures (`lem:slices`)

Lemma `lem:slices`. "Let `ϑ₀` be a finite positive
measure on `𝓜`, and let `𝒯 ⊂ ℝ` be a dense set of numbers `t` such that `ϑ₀({x ∈ 𝓜 : x₁ = t}) = 0`
(all but countably many `t` have this property). Let `𝒮` be the linear span of the measures
`γ_{t,φ₀}` with `t ∈ 𝒯` and `φ₀ ∈ C_c^∞(Ω)`. Then: (sl1) every `γ ∈ 𝒮` is an energy measure, both in
the Dirichlet and in the Neumann sense, and `|γ|` and `ϑ₀` are mutually singular; (sl2) `𝒮` is dense
in `(W^{1,p}(Ω))'` and in `(W^{1,p}_0(Ω))'`; (sl3) `𝒮` contains a nonnegative measure `γ₀` such that
`γ₀(Ω) = 1`."

* `𝓜 = P.carrier Ω` is the carrier of the problem `P`; `x₁` is the coordinate `0 : Fin n`, and
  `γ_{t,φ₀}` is `sliceMeasure` (`eq:slice-measure`), so `[NeZero n]`, as in the proved parts
  `lem_slices.admissible_heights`, `lem_slices.energy` and `lem_slices.unit_mass`, whose forms
  are followed here.
* The parenthetical claim (all but countably many heights are admissible, so dense admissible sets
  exist) is stated first, for every finite `ϑ₀`, as in `lem_slices.admissible_heights`.
* `𝒮` is formed on the carrier of each problem `Q` ("in the Dirichlet and in the Neumann sense"):
  `𝒮_Q` is the span of the `sliceMeasure Q Ω t φ₀`. Mutual singularity is with `ϑ₀`, on the
  carrier `P` of `ϑ₀`.
* (sl2): a measure `γ ∈ 𝒮_Q` acts on `V = Q.testSubmodule Ω p` through its energy pairing
  `IsEnergyPairing` (the extension `⟨γ, ·⟩`, unique on a bounded Lipschitz domain); density in the
  dual `V'` (`W^{1,p}(Ω)'` for `Q = neumann`, `W^{1,p}_0(Ω)'` for `Q = dirichlet`) is: every
  `ℒ ∈ V'` is approximated in the dual norm by such pairings.
* (sl3): `γ₀ ∈ 𝒮_P` is nonnegative with `γ₀(Ω) = 1`, as in `lem_slices.unit_mass`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- `lem:slices`: admissible heights, and (sl1)–(sl3) for the span of the
slice measures at a dense set of admissible heights. -/
theorem lem_slices {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ϑ₀ : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ϑ₀] :
    -- all but countably many heights are admissible; admissible heights are dense
    ({t : ℝ | ϑ₀ {x | (x : Fin n → ℝ) 0 = t} ≠ 0}.Countable ∧
      Dense {t : ℝ | ϑ₀ {x | (x : Fin n → ℝ) 0 = t} = 0}) ∧
    ∀ T : Set ℝ, Dense T → (∀ t ∈ T, ϑ₀ {x | (x : Fin n → ℝ) 0 = t} = 0) →
      let S (Q : Problem) := Submodule.span ℝ {γ : SignedMeasure ↥(Q.carrier Ω) | ∃ t ∈ T,
        ∃ (φ₀ : (Fin n → ℝ) → ℝ) (hφ₀ : ContDiff ℝ ∞ φ₀) (hφ₀c : HasCompactSupport φ₀)
          (hφ₀Ω : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))), γ = sliceMeasure Q Ω t φ₀ hφ₀ hφ₀c hφ₀Ω}
      -- (sl1)
      ((∀ (Q : Problem) (γ : SignedMeasure ↥(Q.carrier Ω)), γ ∈ S Q →
          IsEnergyMeasure Q Ω hΩb p γ) ∧
        ∀ γ : SignedMeasure ↥(P.carrier Ω), γ ∈ S P →
          SignedMeasure.totalVariation γ ⟂ₘ ϑ₀) ∧
      -- (sl2)
      (∀ (Q : Problem) (ℒ : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
        ∃ γ ∈ S Q, ∃ L : ↥(Q.testSubmodule Ω p) →L[ℝ] ℝ,
          IsEnergyPairing Q Ω hΩb hΩL p γ L ∧ ‖L - ℒ‖ < ε) ∧
      -- (sl3)
      ∃ γ₀ ∈ S P, 0 ≤ γ₀ ∧ γ₀ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} = 1 := by
  refine ⟨lem_slices.admissible_heights P Ω ϑ₀, ?_⟩
  intro T hTd hT S
  refine ⟨lem_slices.energy P Ω hΩb hΩc hΩL p hp hpn ϑ₀ T hTd hT, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    intro Q
    exact (lem_slices.density P Ω hΩb hΩc hΩL p hp hpn ϑ₀ T hTd hT Q).2
  · obtain ⟨γ₀, hγ₀, hpos, hmass, _⟩ := lem_slices.unit_mass P Ω hΩc.nonempty ϑ₀ T hTd hT
    exact ⟨γ₀, hγ₀, hpos, hmass⟩

end PLaplace.Paper

end
