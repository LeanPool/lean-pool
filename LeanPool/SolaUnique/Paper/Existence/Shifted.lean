/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Lift2
public import LeanPool.SolaUnique.Paper.Prelim.DMOPStructure
public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsStrictlyConvergent
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Paper.Existence.Shifted.Dmop
public import LeanPool.SolaUnique.Paper.Existence.Shifted.Energy
public import LeanPool.SolaUnique.Paper.Existence.Shifted.Strict
public import LeanPool.SolaUnique.Paper.Existence.Shifted.FieldLimits

/-!
# The shifted field and the DMOP approximation (`lem:shifted`)

In the Dirichlet setting of Subsection
`dirichletsec`: `a` is a Carathéodory field with (growth), `g ∈ T_g`,
`ℒ ∈ W^{-1,p'}`, `μ` a finite signed measure on `Ω`, `u₀` the energy lift of (lift2) and
`a₀(x, z) = a(x, Du₀(x) + z) − a(x, Du₀(x))` the shifted field. They are arguments with the
defining properties of `lift2` (`exists_dirichletEnergyLiftShift`, `IsEnergyLiftShift`).

* "`a₀` satisfies (DMOP-structure) with `ν₀ ≡ ν`, `κ₀ := 1 + |Du₀|^{p−1} ∈ L^{p'}(Ω)` and `Λ₀`
  depending only on `p` and `Λ`": `Λ₀` is chosen after `p, Λ` and before everything else; the
  clause is `SatisfiesDMOPStructure` (`eq:DMOP-structure`), whose conjuncts include
  `κ₀ ∈ L^{p'}(Ω)`. Moreover `a₀(x, 0) = 0` for a.e. `x ∈ Ω`.
* "Consequently, (eq:shifted) has a renormalized solution in the sense of Definition `def:DMOP`."
* "Let `v` be any such solution, let `β_m^±`, `m ∈ ℕ`, be the measures of Proposition `thm:DMOP`
  (D-c)": every `v`, and every tuple `(G, ṽ, μ_d, μ_c^±, β^±)` with the properties of
  `thm:DMOP#fixed-height` (`thm_DMOP.fixed_height`): the capacitary decomposition, the truncation
  representatives (`G = Dv`, `ṽ` the quasi continuous representative with values in `EReal`) and
  the level laws of (D-c). The level measures are indexed by real heights there; `β_m^±` is the
  value at the height `m`.
* (eq:alpha-m): `α_m = 1_{|ṽ| < m} μ_d + β_m^+ − β_m^-`, `U_m = u₀ + T_m v`, `u = u₀ + v`. These are
  arguments with their defining identities; `U_m` is any element of `W^{1,p}(Ω)` with value
  `u₀ + T_m v`, for `m ≥ 1` (`T_0` is not defined). `u` enters through its formula, and its
  gradient `Du = Du₀ + Dv` through the gradient `G = Dv` of the representative tuple.
* (sh1) for every `m ≥ 1`: `α_m` is an energy measure on `Ω` and `U_m` is the energy solution for
  `(a, α_m, ℒ)` with trace `g`.
* (sh2) `α_m → μ` strictly on `Ω`, and for every `ε > 0` one compact `K_ε ⊆ Ω` gives
  `|α_m|(Ω ∖ K_ε) ≤ ε` for every `m ≥ 1`.
* (sh3) `U_m → u` in `W^{1,s}(Ω)` for every `1 ≤ s < s*`, `DU_m → Du` a.e., and
  `a(·, DU_m) → a(·, Du)` in `L^q(Ω; ℝⁿ)` for every `1 ≤ q < n/(n−1)`, in the form of the frozen
  `Selects`, with the limit gradient named.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:shifted`: the shifted field satisfies (DMOP-structure) and vanishes
at the origin; the shifted problem has a DMOP renormalized solution; and for every such solution
and every choice of the level measures of (D-c), the data `α_m` and the functions `U_m = u₀ + T_m v`
satisfy (sh1)–(sh3). -/
theorem lem_shifted (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (Λ : ℝ) :
    ∃ Λ₀ : ℝ, ∀ {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
      (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
      (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
      (hpn : p < n) (ν : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
      (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_ha : IsCaratheodory Ω a)
      (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
      (g : TraceSpace Ω hΩb hΩL p) (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
      (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (u₀ : SobolevSpace Ω p) (_hu₀g : Submodule.Quotient.mk u₀ = g)
      (_hu₀ : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
          ℒ φ)
      (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_ha₀ : IsEnergyLiftShift a u₀ a₀),
      -- (DMOP-structure) with `ν₀ = ν`, `κ₀ = 1 + |Du₀|^{p-1}`, `Λ₀ = Λ₀(p, Λ)`
      SatisfiesDMOPStructure Ω p hp hpn a₀ ν Λ₀
        (fun x => 1 + len (WithLp.ofLp (u₀.grad x)) ^ (p - 1)) ∧
      -- `a₀(x, 0) = 0`
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a₀ x 0 = 0) ∧
      -- existence for (eq:shifted)
      (∃ v : (Fin n → ℝ) → ℝ, IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v) ∧
      -- (sh1)–(sh3) for every solution and every choice of the level measures of (D-c)
      ∀ (v : (Fin n → ℝ) → ℝ), IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v →
      ∀ (G : (Fin n → ℝ) → (Fin n → ℝ)) (vt : (Fin n → ℝ) → EReal)
        (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
        (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)),
        IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm →
        DMOP.TruncationRep (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
          Ω hΩb p (by linarith) v G vt →
      ∀ βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
        DMOP.LevelLaws (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
          Ω hΩb p (by linarith) a₀ μd μp μm v G vt βp βm →
      ∀ α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω),
        (∀ m : ℕ, α m =
          μd.restrict {x | ((-(m : ℝ) : ℝ) : EReal) < vt (x : Fin n → ℝ) ∧
            vt (x : Fin n → ℝ) < ((m : ℝ) : EReal)} +
          (βp (m : ℝ) : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
          (βm (m : ℝ) : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure) →
      ∀ Us : ℕ → SobolevSpace Ω p,
        (∀ (m : ℕ) (hm : 0 < m), (Us m).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => u₀.value x + trunc (m : ℝ) (Nat.cast_pos.mpr hm) (v x)) →
        -- (sh1)
        (∀ m : ℕ, 0 < m →
          IsEnergyMeasure Problem.dirichlet Ω hΩb p (α m) ∧
          IsEnergyDirichletSolution Ω hΩb hΩL p a (α m) ℒ g (Us m)) ∧
        -- (sh2)
        (IsStrictlyConvergent Problem.dirichlet Ω hΩb α μ ∧
          ∀ ε : ℝ, 0 < ε → ∃ K : Set ↥(Problem.dirichlet.carrier Ω), IsCompact K ∧
            ∀ m : ℕ, 0 < m → (α m).totalVariation Kᶜ ≤ ENNReal.ofReal ε) ∧
        -- (sh3)
        ((∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
            MemSobolev Ω s hs (fun x => u₀.value x + v x)
              (fun x => WithLp.ofLp (u₀.grad x) + G x) ∧
            Tendsto (fun m => eLpNorm (fun x => (Us m).value x - (u₀.value x + v x))
              (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
            Tendsto (fun m => eLpNorm
              (fun x => WithLp.ofLp ((Us m).grad x) - (WithLp.ofLp (u₀.grad x) + G x))
              (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) ∧
          (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
            Tendsto (fun m => WithLp.ofLp ((Us m).grad x)) atTop
              (𝓝 (WithLp.ofLp (u₀.grad x) + G x))) ∧
          ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
            (∀ m, MemLp (fun x => a x (WithLp.ofLp ((Us m).grad x))) (ENNReal.ofReal q)
              (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
            MemLp (fun x => a x (WithLp.ofLp (u₀.grad x) + G x)) (ENNReal.ofReal q)
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            Tendsto (fun m => eLpNorm
              (fun x => a x (WithLp.ofLp ((Us m).grad x)) - a x (WithLp.ofLp (u₀.grad x) + G x))
              (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) := by
  obtain ⟨Λ₀, hdmop⟩ := lem_shifted.dmop p hp Λ
  refine ⟨Λ₀, ?_⟩
  intro n Ω hΩb hΩc hΩL hpn ν hν hνΛ a ha hgrowth g ℒ μ u₀ hu₀g hu₀ a₀ ha₀
  obtain ⟨hstructure, hzero, hexists⟩ :=
    hdmop Ω hΩb hΩc hΩL hpn ν hν hνΛ a ha hgrowth g ℒ μ u₀ hu₀g hu₀ a₀ ha₀
  refine ⟨hstructure, hzero, hexists, ?_⟩
  intro v hv G vt μd μp μm hdec hrep βp βm hlaws α hα Us hUs
  have henergy := lem_shifted.energy Ω hΩb hΩL p hp hpn a g ℒ μ u₀ hu₀g hu₀ a₀ ha₀
    v hv G vt μd μp μm hdec hrep βp βm hlaws α hα Us hUs
  obtain ⟨hstrict, htight⟩ :=
    lem_shifted.strict Ω hΩb hΩc hΩL p hp hpn a₀ μ v hv G vt μd μp μm hdec hrep βp βm hlaws α hα
  refine ⟨fun m hm => ⟨(henergy m hm).2.1, (henergy m hm).2.2.2⟩, ⟨hstrict, ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨K, hK, hKα⟩ := htight ε hε
    exact ⟨K, hK, fun m _ => hKα m⟩
  · exact lem_shifted.field_limits Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth
      a₀ μ v hv G vt hrep u₀ ha₀ Us hUs

end PLaplace.Paper

end
