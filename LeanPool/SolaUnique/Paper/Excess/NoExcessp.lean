/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.LimitClosure
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.Step2
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.NeumannInterior
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.NeumannFoldedChart
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.Step3
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Measure.IsStrictlyConvergent
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# No excess mass (`no-excessp`)

Proposition `no-excessp`, in the setting of Section 7
under Assumption (T).

The data fixed before the proposition are arguments, in the form of `lem_trunc`: (T) with its
constant `M₀`; the measures `m_k`; the real Borel representative `ū̃`;
`Dū` (a field `G` with `DT_k ū = 1_{|ū| < k} G`); `m_*`
(`m_k ⌞ {|ū̃| < k} = m_* ⌞ {|ū̃| < k}`, (ts2)); and `μ`, the measure of `(eq:T-mu)`
(`∫_Ω a(x, Dū)·Dφ = ∫_𝓜 φ dμ` for admissible `φ`; this determines `μ`).
`β_k^+ = m_k ⌞ {ū̃ ≥ k}` and `β_k^- = -m_k ⌞ {ū̃ ≤ -k}` (ts3).

The conclusion, in the manuscript's order:
* `μ_d = m_*`, for the capacitary decomposition `μ = μ_d + μ_c⁺ - μ_c⁻` (`decdec`; unique, and
  stated for every decomposition);
* `m_k → μ` strictly on `𝓜` as the real `k → ∞`: along every sequence of heights tending to
  `∞`, in the sense of the frozen `IsStrictlyConvergent`;
* `β_k^± → μ_c^±` narrowly on `𝓜` (against bounded continuous functions) as the real `k → ∞`;
* `(eq:ne-f)`: for every `f ∈ L¹(Ω)`, `m_k - f dx → μ - f dx` strictly on `𝓜`; `f dx` is the
  signed measure with density `f` on `𝓜`, in the form used by the frozen theorems;
* at the integer heights `k = j + 1`, `j ∈ ℕ`, the measures `m_k` with `T_k ū` (Dirichlet), resp.
  `T_k ū - (T_k ū)_Ω` (Neumann), form a strict energy approximation of `(μ, 0)` with zero loads
  and zero traces (Definition `strictdef`). The Sobolev classes are any with these values a.e.
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace PLaplace.Paper

/-- `no-excessp`: no excess mass under Assumption (T). -/
theorem no_excessp {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    -- `ū̃`
    (ut : (Fin n → ℝ) → ℝ) (_hutm : Measurable ut)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(P.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k})
    -- `μ`, the measure of (eq:T-mu)
    (μ : SignedMeasure ↥(P.carrier Ω))
    (_hμ : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) :
    -- `μ_d = m_*`
    (∀ (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)),
      IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm → μd = mstar) ∧
    -- `m_k → μ` strictly on `𝓜`
    (∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      IsStrictlyConvergent P Ω hΩb (fun i => m (ks i)) μ) ∧
    -- `β_k^± → μ_c^±` narrowly on `𝓜`
    (∀ (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)),
      IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm →
      (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
        Tendsto (fun k : ℝ => ∫ᵛ x, φ x ∂<•((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}))
          atTop (𝓝 (∫ y, φ y ∂(μp : Measure ↥(P.carrier Ω))))) ∧
      (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
        Tendsto (fun k : ℝ => ∫ᵛ x, φ x ∂<•(-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}))
          atTop (𝓝 (∫ y, φ y ∂(μm : Measure ↥(P.carrier Ω)))))) ∧
    -- (eq:ne-f)
    (∀ f : (Fin n → ℝ) → ℝ, Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
        IsStrictlyConvergent P Ω hΩb
          (fun i => m (ks i) -
            (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f x))
          (μ - (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f x))) ∧
    -- the strict energy approximation of `(μ, 0)` at the heights `k = j + 1`
    (match P, m, μ with
      | .dirichlet, m, μ =>
          ∀ U : ℕ → SobolevSpace Ω p,
            (∀ j : ℕ, (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => trunc ((j : ℝ) + 1) (by positivity) (u x)) →
            IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ 0 0
              (fun j => m ((j : ℝ) + 1)) (fun _ => 0) (fun _ => 0) U
      | .neumann, m, μ =>
          ∀ U : ℕ → SobolevSpace Ω p,
            (∀ j : ℕ, (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => trunc ((j : ℝ) + 1) (by positivity) (u x) -
                ⨍ y in (Ω : Set (Fin n → ℝ)), trunc ((j : ℝ) + 1) (by positivity) (u y)) →
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ 0
              (fun j => m ((j : ℝ) + 1)) (fun _ => 0) U) := by
  have H := no_excessp.limit_closure P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth
    _ha0 u _hu M₀ _hT m _hm ut _hutm _hut G _hG mstar _hmstar μ _hμ
  refine (fun h => ?_) (H ?_)
  · obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ := h
    refine ⟨h₁, h₂, h₃, h₄, ?_⟩
    cases P <;> exact h₅
  · intro ks hks B C hB hC
    cases P with
    | dirichlet =>
      obtain ⟨hc, hs, -⟩ := no_excessp.step2 Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth
        _ha0 u _hu M₀ _hT m _hm ut _hutm _hut G _hG mstar _hmstar ks hks B C hB hC
      exact ⟨hc, hs⟩
    | neumann =>
      cases n with
      | zero => simp only [Nat.cast_zero] at hpn; linarith
      | succ k =>
        obtain ⟨⟨N, hN, hpN, hb, hc⟩, hs⟩ :=
          no_excessp.step3 Ω hΩb _hΩc hΩL p hp hpn B C
            (no_excessp.neumann_interior Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth
              _ha0 u _hu M₀ _hT m _hm ut _hutm _hut G _hG mstar _hmstar ks hks B C hB hC)
            (no_excessp.neumann_folded_chart Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth
              _ha0 u _hu M₀ _hT m _hm ut _hutm _hut G _hG mstar _hmstar ks hks B C hB hC)
        refine ⟨⟨N, hN, hpN, measure_mono_null ?_ hb, measure_mono_null ?_ hc⟩, hs⟩ <;>
          exact fun x hx h => hx ⟨x, h, rfl⟩

end PLaplace.Paper

end
