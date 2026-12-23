/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Paper.Excess.ZeroLimits.Step4
public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsStrictlyConvergent
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Limits of energy solutions (`lem:zero-limits`)

In the setting of Section `excesssec`:
no loads and no traces, energy solutions belong to `V`, and a function is
admissible if it is in `C_c^∞(Ω)` (Dirichlet) or the restriction of a `C^∞(ℝⁿ)` function
(Neumann), i.e. `P.IsSmoothTest Ω` (`eq:a0`, `ExcessSectionSetting.admissible_iff`).

* The fields `a_j`, `a` are Carathéodory and satisfy (growth) and (eq:a0) with the same `ν, Λ`;
  (eq:zl-hyp): for a.e. `x ∈ Ω`, `a_j(x, z_j) → a(x, z)` whenever `z_j → z`.
* `σ` is a finite signed measure on `𝓜`; the `σ_j` are energy measures on `𝓜` with
  `M₀ = sup_j |σ_j|(𝓜) < ∞` (an argument `M₀ ≥ 0` equal to the supremum), `σ_j → σ` vaguely on `Ω`
  (against `C_c(Ω)`), respectively weakly on `closure Ω` (against `C(closure Ω)`), with
  `σ_j(closure Ω) = 0` in the Neumann problem. `W_j ∈ V` solves the energy equation for
  `(a_j, σ_j, 0)`, with zero mean in the Neumann problem.
* The subsequence `j ↦ φ(j)` is chosen first, then `W` and its gradient `DW`.
* (zl1) `W_j → W` in `W^{1,s}(Ω)` for `1 ≤ s < s*`, `DW_j → DW` a.e., and
  `a_j(·, DW_j) → a(·, DW)` in `L^q` for `1 ≤ q < n/(n−1)` (the form of the frozen `Selects`).
* (zl2) Assumption (T) for `a` (`HasUniformTruncationFluxBound`, `eq:T-hyp`), and the bound
  (eq:T-hyp) with the constant `M₀` itself; the measure of (eq:T-mu) is `σ`: the identity
  `∫_Ω a(x, DW) · Dφ dx = ∫_𝓜 φ dσ` for all admissible `φ` (the measure of (eq:T-mu) is determined
  by it).
* (zl3) For every family `m_k`, `k > 0`, of finite signed measures on `𝓜` with the property that
  defines the measures of (T) (`∫_Ω a(x, DT_k W) · Dφ dx = ∫_𝓜 φ dm_k` for all
  admissible `φ`; this determines `m_k`): every class of `T_k W` lies in `V` and is an energy
  solution for `(a, m_k, 0)`; for every `f ∈ L¹(Ω)`, `m_k − f dx → σ − f dx` strictly on `𝓜` as
  `k → ∞` (through every sequence of positive heights tending to `∞`; `f dx` is the measure with
  density `f` on `𝓜`); and `W` is an absolute renormalized solution for `(a, σ, 0)`, with zero
  trace in the Dirichlet problem.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Paper

private theorem moving_field_on_subsequence {n : ℕ}
    {as : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
      Tendsto (fun j => as j (zs j)) atTop (𝓝 (a z)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {zs : ℕ → Fin n → ℝ} {z : Fin n → ℝ} (hz : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun j => as (φ j) (zs j)) atTop (𝓝 (a z)) := by
  classical
  let Z := fun i => if hi : i ∈ Set.range φ then zs (Classical.choose hi) else z
  have hZ : Tendsto Z atTop (𝓝 z) := by
    intro O hO
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hz hO)
    refine eventually_atTop.2 ⟨φ m, fun i hi => ?_⟩
    unfold Z
    split_ifs with h
    · exact hm _ (hφ.le_iff_le.1 (by rwa [Classical.choose_spec h]))
    · exact mem_of_mem_nhds hO
  refine ((h Z z hZ).comp hφ.tendsto_atTop).congr fun j => ?_
  have hi : φ j ∈ Set.range φ := ⟨j, rfl⟩
  have hj : Classical.choose hi = j := hφ.injective (Classical.choose_spec hi)
  simp [Z, hj]

private theorem zero_limits_subsequence {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n
    → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_has : ∀ j, IsCaratheodory Ω (as j))
    (_hasgrowth : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (_has0 : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), as j x 0 = 0)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- (eq:zl-hyp)
    (_hzl : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as j x (zs j)) atTop (𝓝 (a x z)))
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (_hσs : ∀ j, IsEnergyMeasure P Ω hΩb p (σs j))
    (M₀ : NNReal) (_hM₀ : ⨆ j, (σs j).totalVariation Set.univ = (M₀ : ENNReal))
    (Ws : ℕ → SobolevSpace Ω p)
    (_hWs : ∀ j, Ws j ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j))
    (_hWmean : match P with
      | .dirichlet => True
      | .neumann => ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (Ws j).value x = 0)
    (hTruncE : ∀ j (k : ℝ) (hk : 0 < k),
      ∃ w : ↥(P.testSubmodule Ω p), IsTruncationOf k hk (Ws j) w ∧
        ν * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(w : SobolevSpace Ω p).grad x‖ ^ p) ≤ k * M₀) :
    ∃ ks : ℕ → ℕ, StrictMono ks ∧
    ∃ (W : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      -- (zl1)
      ((∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
          MemSobolev Ω s hs W G ∧
          Tendsto (fun j => eLpNorm (fun x => (Ws (ks j)).value x - W x) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((Ws (ks j)).grad x) - G x)
            (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) ∧
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
          Tendsto (fun j => WithLp.ofLp ((Ws (ks j)).grad x)) atTop (𝓝 (G x))) ∧
        ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
          (∀ j, MemLp (fun x => as (ks j) x (WithLp.ofLp ((Ws (ks j)).grad x)))
            (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
          MemLp (fun x => a x (G x)) (ENNReal.ofReal q)
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          Tendsto (fun j => eLpNorm
            (fun x => as (ks j) x (WithLp.ofLp ((Ws (ks j)).grad x)) - a x (G x))
            (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        Tendsto (fun j => (Ws (ks j)).value x) atTop (𝓝 (W x))) ∧
      ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => trunc k hk (W x)) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  obtain ⟨hb, φ, hφ, W, G, hW, hW₁, hWae, hT⟩ :=
    lem_zero_limits.step2 P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
      as _has _hasgrowth _has0 σs _hσs M₀ _hM₀ Ws _hWs (by cases P <;> exact _hWmean) hTruncE
  have hMass (j : ℕ) : (σs j).totalVariation Set.univ ≤ (M₀ : ENNReal) := by
    rw [← _hM₀]
    exact le_iSup (fun i => (σs i).totalVariation Set.univ) j
  have hMoving {ks : ℕ → ℕ} (hks : StrictMono ks) :
      ∀ᵐ x ∂μ, ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as (ks j) x (zs j)) atTop (𝓝 (a x z)) := by
    filter_upwards [_hzl] with x hx zs z hz
    exact moving_field_on_subsequence hx hks hz
  have hTrunc (k : ℝ) (hk : 0 < k) : ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[μ] (fun x => trunc k hk (W x)) := by
    choose v hv _hE using fun j => hTruncE (φ j) k hk
    obtain ⟨w, hw, -⟩ := hT k hk v hv
    exact ⟨w, hw⟩
  obtain ⟨-, -, ψ, hψ, hval, hGae, hFlux⟩ :=
    lem_zero_limits.step3 P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
      (as ∘ φ) (fun j => _has (φ j)) (fun j => _hasgrowth (φ j))
      a ha hgrowth ha0 (hMoving hφ) (σs ∘ φ) (fun j => _hσs (φ j))
      M₀ (fun j => hMass (φ j)) (Ws ∘ φ) (fun j => _hWs (φ j))
      W G hW hW₁ (fun s hs hsS => by
        obtain ⟨C, hC⟩ := hb s hs hsS
        exact ⟨C, fun j => hC (φ j)⟩) hWae hTrunc
  let ks := φ ∘ ψ
  have hks : StrictMono ks := hφ.comp hψ
  have hWae' : ∀ᵐ x ∂μ, Tendsto (fun j => (Ws (ks j)).value x) atTop (𝓝 (W x)) :=
    hWae.mono fun _ hx => hx.comp hψ.tendsto_atTop
  exact ⟨ks, hks, W, G, ⟨hval, hGae, hFlux⟩, hWae', hTrunc⟩

private theorem zero_limits_conclusion {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n
    → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_has : ∀ j, IsCaratheodory Ω (as j))
    (_hasgrowth : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- (eq:zl-hyp)
    (_hzl : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as j x (zs j)) atTop (𝓝 (a x z)))
    (σ : SignedMeasure ↥(P.carrier Ω))
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (_hconv : match P, σs, σ with
      | .dirichlet, σs, σ => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ))
      | .neumann, σs, σ => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ)))
    (M₀ : NNReal) (Ws : ℕ → SobolevSpace Ω p)
    (hEquation : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j))
    (ks : ℕ → ℕ) (hks : StrictMono ks)
    (W : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → Fin n → ℝ)
    (hW : MemSobolev Ω 1 le_rfl W G)
    (hWae' : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (Ws (ks j)).value x) atTop (𝓝 (W x)))
    (hGae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => WithLp.ofLp ((Ws (ks j)).grad x)) atTop (𝓝 (G x)))
    (hFlux₁ :
      (∀ j, MemLp (fun x => as (ks j) x (WithLp.ofLp ((Ws (ks j)).grad x))) 1
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      MemLp (fun x => a x (G x)) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Tendsto (fun j => eLpNorm (fun x => as (ks j) x (WithLp.ofLp ((Ws (ks j)).grad x)) - a x
          (G x))
        1 (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hTrunc : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (W x)))
    (hTruncSeq : ∀ j (k : ℝ) (hk : 0 < k),
      ∃ w : ↥(P.testSubmodule Ω p), IsTruncationOf k hk (Ws (ks j)) w ∧
        ν * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(w : SobolevSpace Ω p).grad x‖ ^ p) ≤ k * M₀ ∧
        ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
          |∫ x in (Ω : Set (Fin n → ℝ)), dot (as (ks j) x (WithLp.ofLp ((w : SobolevSpace Ω
              p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
            (M₀ : ℝ) * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) :
      -- (zl2) assumption (T) with the constant `M₀`, and the measure of (eq:T-mu) is `σ`
      (HasUniformTruncationFluxBound P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 W ∧
        (∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => trunc k hk (W x)) ∧
          ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                (fun i => fderiv ℝ φ x (Pi.single i 1)))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            |∫ x in (Ω : Set (Fin n → ℝ)),
                dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                  (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
              (M₀ : ℝ) * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) ∧
        ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
          Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ) ∧
      -- (zl3)
      ∀ m : ℝ → SignedMeasure ↥(P.carrier Ω),
        (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x)) →
          ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            ∫ x in (Ω : Set (Fin n → ℝ)),
                dot (a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
              ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) →
        (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x)) →
          w ∈ P.testSubmodule Ω p ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p a (m k) 0 w) ∧
        (∀ f : (Fin n → ℝ) → ℝ, Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
          ∀ ks : ℕ → ℝ, (∀ i, 0 < ks i) → Tendsto ks atTop atTop →
            IsStrictlyConvergent P Ω hΩb
              (fun i => m (ks i) -
                (Measure.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ)) volume).withDensityᵥ
                  (fun x => f (x : Fin n → ℝ)))
              (σ - (Measure.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ)) volume).withDensityᵥ
                  (fun x => f (x : Fin n → ℝ)))) ∧
        (match P, σ with
          | .dirichlet, σ => IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a σ 0 0 W
          | .neumann, σ => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a σ 0 W) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hMoving :
      ∀ᵐ x ∂μ, ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as (ks j) x (zs j)) atTop (𝓝 (a x z)) := by
    filter_upwards [_hzl] with x hx zs z hz
    exact moving_field_on_subsequence hx hks hz
  have hmeasure : match P, σs ∘ ks, σ with
    | .dirichlet, σs, σ => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ))
    | .neumann, σs, σ => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ)) := by
    cases P
    · exact fun f => (_hconv f).comp hks.tendsto_atTop
    · exact fun f => (_hconv f).comp hks.tendsto_atTop
  have h4 :=
    lem_zero_limits.step4 P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
      (as ∘ ks) (fun j => _has (ks j)) (fun j => _hasgrowth (ks j))
      a ha hgrowth ha0 hMoving σ (σs ∘ ks) (by cases P <;> exact hmeasure) M₀
      (Ws ∘ ks) (fun j => hEquation (ks j)) W G hW hWae' hGae hFlux₁ hTruncSeq hTrunc
  refine ⟨h4.2.1, fun m hm => ?_⟩
  have h3 := h4.2.2 m hm
  refine ⟨h3.1, h3.2.1, ?_⟩
  cases P <;> exact h3.2.2

/-- `lem:zero-limits`: a subsequence of energy solutions with data of
bounded total variation converges to a function `W` satisfying (zl1)–(zl3). -/
theorem lem_zero_limits {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_has : ∀ j, IsCaratheodory Ω (as j))
    (_hasgrowth : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (_has0 : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), as j x 0 = 0)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- (eq:zl-hyp)
    (_hzl : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as j x (zs j)) atTop (𝓝 (a x z)))
    (σ : SignedMeasure ↥(P.carrier Ω))
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (_hσs : ∀ j, IsEnergyMeasure P Ω hΩb p (σs j))
    (M₀ : NNReal) (_hM₀ : ⨆ j, (σs j).totalVariation Set.univ = (M₀ : ENNReal))
    (_hconv : match P, σs, σ with
      | .dirichlet, σs, σ => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ))
      | .neumann, σs, σ => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ)))
    (_hbal : match P, σs with
      | .dirichlet, _ => True
      | .neumann, σs => ∀ j, σs j Set.univ = 0)
    (Ws : ℕ → SobolevSpace Ω p)
    (_hWs : ∀ j, Ws j ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j))
    (_hWmean : match P with
      | .dirichlet => True
      | .neumann => ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (Ws j).value x = 0) :
    ∃ φs : ℕ → ℕ, StrictMono φs ∧
    ∃ (W : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      -- (zl1)
      ((∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
          MemSobolev Ω s hs W G ∧
          Tendsto (fun j => eLpNorm (fun x => (Ws (φs j)).value x - W x) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((Ws (φs j)).grad x) - G x)
            (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) ∧
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
          Tendsto (fun j => WithLp.ofLp ((Ws (φs j)).grad x)) atTop (𝓝 (G x))) ∧
        ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
          (∀ j, MemLp (fun x => as (φs j) x (WithLp.ofLp ((Ws (φs j)).grad x)))
            (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
          MemLp (fun x => a x (G x)) (ENNReal.ofReal q)
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          Tendsto (fun j => eLpNorm
            (fun x => as (φs j) x (WithLp.ofLp ((Ws (φs j)).grad x)) - a x (G x))
            (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) ∧
      -- (zl2) assumption (T) with the constant `M₀`, and the measure of (eq:T-mu) is `σ`
      (HasUniformTruncationFluxBound P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 W ∧
        (∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => trunc k hk (W x)) ∧
          ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                (fun i => fderiv ℝ φ x (Pi.single i 1)))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            |∫ x in (Ω : Set (Fin n → ℝ)),
                dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                  (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
              (M₀ : ℝ) * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) ∧
        ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
          Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ) ∧
      -- (zl3)
      ∀ m : ℝ → SignedMeasure ↥(P.carrier Ω),
        (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x)) →
          ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            ∫ x in (Ω : Set (Fin n → ℝ)),
                dot (a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
              ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) →
        (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x)) →
          w ∈ P.testSubmodule Ω p ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p a (m k) 0 w) ∧
        (∀ f : (Fin n → ℝ) → ℝ, Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
          ∀ ks : ℕ → ℝ, (∀ i, 0 < ks i) → Tendsto ks atTop atTop →
            IsStrictlyConvergent P Ω hΩb
              (fun i => m (ks i) -
                (Measure.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ)) volume).withDensityᵥ
                  (fun x => f (x : Fin n → ℝ)))
              (σ - (Measure.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ)) volume).withDensityᵥ
                  (fun x => f (x : Fin n → ℝ)))) ∧
        (match P, σ with
          | .dirichlet, σ => IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a σ 0 0 W
          | .neumann, σ => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a σ 0 W) := by
  have hStep1 := lem_zero_limits.step1 P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
    as _has _hasgrowth _has0 σs _hσs M₀ _hM₀ Ws _hWs
  obtain ⟨ks, hks, W, G, ⟨hval, hGae, hFlux⟩, hWae', hTrunc⟩ :=
    zero_limits_subsequence P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
      as _has _hasgrowth _has0 a ha hgrowth ha0 _hzl σs _hσs M₀ _hM₀ Ws _hWs
      (by cases P <;> exact _hWmean) (fun j k hk => by
        obtain ⟨w, hw, _, hE, -⟩ := hStep1 j k hk
        exact ⟨w, hw, hE⟩)
  refine ⟨ks, hks, W, G, ⟨hval, hGae, hFlux⟩, ?_⟩
  have hs₁ : 1 < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    have := (sStar_spec n p hp hpn).1
    change p - 1 < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) at this
    linarith
  have hq₁ : 1 < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hFlux₁ := hFlux 1 le_rfl hq₁
  simp only [ENNReal.ofReal_one] at hFlux₁
  have hfinal := zero_limits_conclusion P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
    as _has _hasgrowth a ha hgrowth ha0 _hzl σ σs (by cases P <;> exact _hconv)
    M₀ Ws (fun j => (_hWs j).2) ks hks W G (hval 1 le_rfl hs₁).1 hWae' hGae hFlux₁ hTrunc
    (fun j k hk => by
      obtain ⟨w, hw, _, hE, hB⟩ := hStep1 (ks j) k hk
      exact ⟨w, hw, hE, fun f hf => (hB f hf).2⟩)
  refine ⟨hfinal.1, fun m hm => ?_⟩
  have h3 := hfinal.2 m hm
  refine ⟨h3.1, h3.2.1, ?_⟩
  cases P <;> exact h3.2.2

end PLaplace.Paper

end
