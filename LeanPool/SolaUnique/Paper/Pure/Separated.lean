/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Paper.Prelim.Charts
public import LeanPool.SolaUnique.Paper.Pure.Separated.Step1
public import LeanPool.SolaUnique.Paper.Pure.Separated.Step2
public import LeanPool.SolaUnique.Paper.Pure.Separated.Step3
public import LeanPool.SolaUnique.Paper.Pure.Separated.Step4
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Uniqueness for separated data (`prop:separated`)

Proposition `prop:separated`, in the setting of
Subsection `ssec:separated` (`S1`): `b = A + E` is a centered field with
recession rate in `Ω`, and `λ̂ = λ̂¹ - λ̂² + λ̂³ - λ̂⁴` is a separated measure
(`IsSeparatedMeasure`,
with the compact carriers `Kⁱ`). "Let `{f̂_j¹}`, `{f̂_j²}` be two sequences adapted to the separated
measure `λ̂`, and let `Û_j¹, Û_j²` be the corresponding energy solutions to (eq:pure-eq), with
traces
`g_j¹, g_j²` converging in `T_g` to the same `g` in the Dirichlet problem, and with zero mean in the
Neumann problem. If `Û_j^ι → û^ι` in `W^{1,s}(Ω)` for all `1 ≤ s < s*`, `ι ∈ {1, 2}`, then
`û¹ = û²`."

* The index `ι ∈ {1, 2}` is `Fin 2`. Adapted sequences are `IsAdaptedSequence`.
* "The energy solution to (eq:pure-eq) with data `f̂ dx`" is the body of `IsPureEnergySolution`: the
  frozen equation with field `b`, datum `f̂ dx` and load `0`, together with the trace or the mean.
  The datum `f̂ dx` on `𝓜` is `(volume.comap Subtype.val).withDensityᵥ f̂`, as in the frozen
  `selects_of_sola_dirichlet`. The trace condition is the convergence `Tr Û_j^ι → g` in `T_g`, with
  `g` given (the "same `g`" for both sequences).
* "`Û_j^ι → û^ι` in `W^{1,s}(Ω)`" is stated as in the frozen `Selects`: `û^ι ∈ W^{1,s}(Ω)` with weak
  gradient `Gι`, and the `Lˢ(Ω)` norms of the differences of values and gradients tend to `0`.
* The conclusion `û¹ = û²` is equality a.e. in `Ω`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem separated_adapted_subsequence {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded Ω.1)
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    {f : ℕ → (Fin n → ℝ) → ℝ} (hf : IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep f)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (fun j => f (σ j)) := by
  refine ⟨fun j => hf.memLp (σ j), fun j => hf.compactSupport (σ j), ?_,
    fun h j => hf.zeroMean h (σ j), fun i j => hf.sign i (σ j), ?_,
    fun i φ => (hf.convergence i φ).comp hσ.tendsto_atTop⟩
  · exact lt_of_le_of_lt (iSup_le (fun j => le_iSup (fun l => eLpNorm (f l) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) (σ j))) hf.bounded
  · intro δ hδ
    obtain ⟨N, hN⟩ := hf.support δ hδ
    exact ⟨N, fun j hj => hN (σ j) (hj.trans hσ.le_apply)⟩

/-- `prop:separated`: two adapted sequences for the same separated measure,
with energy solutions having the same boundary behaviour, have the same `W^{1,s}` limit. -/
theorem prop_separated {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (f : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (f ι))
    (U : Fin 2 → ℕ → SobolevSpace Ω p)
    (hU : ∀ ι j, SatisfiesEnergyEquation P Ω hΩb hΩL p b
      ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f ι j (x : Fin n → ℝ))) 0 (U ι j))
    (g : PrescribedTrace P Ω hΩb hΩL p)
    (hbdry : match P, g with
      | .dirichlet, g => ∀ ι, Tendsto (fun j => (Submodule.Quotient.mk (U ι j) :
          TraceSpace Ω hΩb hΩL p)) atTop (𝓝 g)
      | .neumann, _ => ∀ ι j, ∫ x in (Ω : Set (Fin n → ℝ)), (U ι j).value x = 0)
    (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hconv : ∀ ι, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs (u ι) (G ι) ∧
      Tendsto (fun j => eLpNorm (fun x => (U ι j).value x - u ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U ι j).grad x) - G ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    u 0 =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u 1 := by
  cases n with
  | zero =>
    have hp0 : p < 0 := by simpa using hpn
    linarith
  | succ d =>
    obtain ⟨m, Ψ, hΨcover, hΨ⟩ := eq_charts Ω hΩb hΩc hΩL
    have hboundary : prop_separated.BoundaryBehavior P Ω hΩb hΩL p g U := by
      cases P <;> exact hbdry
    obtain ⟨cover, σ, hσ, hlimits⟩ := prop_separated.prelude P Ω hΩb hΩc hΩL Ψ
      hΨ hΨcover p hp hpn b hb K lam hsep f hf U hU g hboundary ⟨u, G, hconv⟩ 1 zero_lt_one
    obtain ⟨hae, hstrong⟩ := hlimits u G hconv
    let f' := fun ι j => f ι (σ j)
    let U' := fun ι j => U ι (σ j)
    have hf' ι := separated_adapted_subsequence P Ω hΩb p hp hpn b hb K lam hsep (hf ι) hσ
    have hU' : prop_separated.EnergyEquations P Ω hΩb hΩL p b f' U' := fun ι j => hU ι (σ j)
    have hbdry' : prop_separated.BoundaryBehavior P Ω hΩb hΩL p g U' := by
      cases P
      · exact fun ι => (hbdry ι).comp hσ.tendsto_atTop
      · exact fun ι j => hbdry ι (σ j)
    have hpatch β (k : ℝ) (hk : 0 < k) :
        IntegrableOn (fun x => cover.cutoff β x * prop_separated.bandIntegrand b u G k x)
          (Ω : Set (Fin (d + 1) → ℝ)) ∧
        IntegrableOn (prop_separated.cutoffIntegrand b u G k hk (cover.cutoff β))
          (Ω : Set (Fin (d + 1) → ℝ)) ∧
        (∫ x in (Ω : Set (Fin (d + 1) → ℝ)), cover.cutoff β x * prop_separated.bandIntegrand b u
            G k x) +
          (∫ x in (Ω : Set (Fin (d + 1) → ℝ)),
            prop_separated.cutoffIntegrand b u G k hk (cover.cutoff β) x) ≤ 0 := by
      obtain ⟨_, hη, hηc, hη0⟩ := cover.smooth β
      have ht := cover.type β
      rcases cover.geometry β with ⟨x₀, r, hr, hO, hsub, hηs⟩ |
        ⟨hP, x₀, r, hr, hx₀, hO, ⟨Φ, hΦ, hsub⟩, hηs⟩
      · rw [hO] at ht hsub
        exact prop_separated.step1 P Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep f' hf' U' hU' g hbdry'
          u G hstrong x₀ r hr hsub ht (cover.cutoff β) hη hηc hηs hη0 k hk
      · subst P
        rw [hO] at ht
        have hfold : IsFoldPatch Ω Φ ((euclidBall x₀ r : Set _) ∩ closure (Ω : Set _)) :=
          ⟨hΦ, fun _ hx => ⟨hsub (subset_closure hx.1), hx.2⟩,
            _, (euclidBall x₀ r).isOpen, rfl⟩
        obtain ⟨_, _, _, _, _, _, hcomparison⟩ := prop_separated.step2 Ω hΩb hΩc hΩL p hp hpn b hb
          K lam hsep f' hf' U' hU' hbdry' u G hstrong x₀ r hr hx₀ Φ hΦ hsub ht
          (cover.cutoff β) hη hηc hηs hη0 hfold
        obtain ⟨_, _, _, hi, hj, _, hle⟩ := hcomparison k hk
        exact ⟨hi, hj, hle⟩
    have hconclusion := prop_separated.step4 P Ω hΩb hΩc hΩL p hp hpn b hb K hsep.compact
        hsep.disjoint
      cover U' g hbdry' u G hstrong hpatch (by
        intro _η hP
        subst P
        obtain ⟨_, _, _, _, χ, hχ, _, _, _, hχc, hχs, _, _, _, _, _, z, hz, hidentity⟩ :=
          prop_separated.step3 Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep cover f' hf' U' hU' g hbdry'
            u G hstrong hae
        exact ⟨⟨χ, hχ, hχc, hχs, z, hz⟩, fun k hk => (hidentity k hk).2⟩)
    exact hconclusion.2.2.2

end PLaplace.Paper

end
