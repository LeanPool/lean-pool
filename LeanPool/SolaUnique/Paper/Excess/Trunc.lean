/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import LeanPool.SolaUnique.Paper.Excess.Trunc.Sobolev
public import LeanPool.SolaUnique.Paper.Excess.Trunc.SublevelGluing
public import LeanPool.SolaUnique.Paper.Excess.Trunc.SourceSupport
public import LeanPool.SolaUnique.Paper.Excess.Trunc.LimitingData
public import LeanPool.SolaUnique.Paper.Excess.Trunc.Reflection

/-!
# Structure of the truncations (`lem:trunc`)

Lemma `lem:trunc`, in the setting of Section 7:
`Ω` a bounded Lipschitz domain, `2 < p < n`, `a` Carathéodory with `(growth)` and `a(x, 0) = 0`.

The data fixed before the lemma are arguments.

* Assumption (T) with its constant `M₀`: `ū ∈ L¹(Ω)`, and for every `k > 0`
  some `w ∈ V` with value `T_k ū` a.e. satisfies `|∫ a(x, Dw)·Dφ| ≤ M₀ sup_Ω |φ|` for all
  admissible `φ` (the integrand integrable). This is the body of `HasUniformTruncationFluxBound`
  with `M₀` named, since the lemma refers to it.
* The measures `m_k`: finite signed measures on `𝓜` with
  `∫_Ω a(x, DT_k ū)·Dφ = ∫_𝓜 φ dm_k` for all admissible `φ`; by density of the admissible
  functions they are unique. Admissible tests are `P.IsSmoothTest Ω`. Only
  `k > 0` matters.

`DT_k ū` is the gradient of any Sobolev class with value `T_k ū` a.e. (they all agree); each
statement about it is quantified over such classes, as in `(R2)` of the frozen definitions.

The function `ū̃` of Lemma `lem:finite` is real valued in the project, as in
`(R2)`: a function `ut` such that `T_k ut` is the quasi continuous representative of `T_k ū` on
`𝓜` for every `k > 0`. It is taken Borel, as the manuscript does: the sets
`{ū̃ ≥ k}` restrict measures. That such a real function exists is exactly that `ū̃` is finite
q.e. on `𝓜`, the last assertion of (ts1). The other clauses hold for every such `ut`; they
differ on polar sets only, which the measures involved do not charge.

Clauses, in the manuscript's order:
* (ts1) `ν ∫ |DT_k ū|ᵖ ≤ k M₀`; the gradient `G = Dū` with `ū ∈ W^{1,s}(Ω)` for `1 ≤ s < s*`,
  `ū ∈ W₀^{1,s}(Ω)` in the Dirichlet problem, `DT_k ū = 1_{|ū| < k} Dū`,
  `a(·, Dū) ∈ L^q` for `1 ≤ q < n/(n-1)`; a real Borel `ū̃`.
* (ts2) `m_*` with `|m_*|(𝓜) ≤ M₀`, not charging polar sets, `m_k ⌞ {|ū̃| < k} = m_* ⌞ {|ū̃| < k}`.
* (ts3) `β_k^+ = m_k ⌞ {ū̃ ≥ k}`, `β_k^- = -m_k ⌞ {ū̃ ≤ -k}` are nonnegative, do not charge polar
  sets, are carried by `{ū̃ = k}`, `{ū̃ = -k}`, and `(eq:mk-dec)` holds.
* (ts4) `μ` with `|μ|(𝓜) ≤ M₀`, `(eq:T-mu)` (integrands stated integrable), `m_k → μ` as real
  `k → ∞` against `C_c(𝓜)` (vaguely on `Ω`; on the compact `closure Ω` these are all continuous
  functions, i.e. weak convergence), and `μ(closure Ω) = 0` in the Neumann problem.
* (ts5) `(a⁻, -ū)` satisfies (T) with `M₀`, its measures are `-m_k`, its representative is
  `-ū̃`, and `-m_*`, `-μ`, `β_k^∓` play the roles of `m_*`, `μ`, `β_k^±`.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- `lem:trunc`: clauses (ts1)–(ts5) under Assumption (T). -/
theorem lem_trunc {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) :
    -- (ts1), first sentence
    (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      ν * ∫ x in (Ω : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p ≤ k * M₀) ∧
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      -- (ts1): `ū ∈ W^{1,s}(Ω)` with gradient `G`, `1 ≤ s < s*`
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G) ∧
      -- (ts1): `ū ∈ W₀^{1,s}(Ω)` in the Dirichlet problem
      (P = Problem.dirichlet → ∀ (s : ℝ) [Fact (1 ≤ s)], s < sStar n p hp hpn →
        ∃ v ∈ zeroTraceSubspace Ω s,
          v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      -- (ts1): `DT_k ū = 1_{|ū| < k} Dū`
      (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => if |u x| < k then G x else 0) ∧
      -- (ts1): `a(·, Dū) ∈ L^q`, `1 ≤ q < n/(n-1)`
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        MemLp (fun x => a x (G x)) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      -- (ts1): `ū̃` is finite q.e. on `𝓜`
      (∃ ut : (Fin n → ℝ) → ℝ, Measurable ut ∧
        ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) ∧
      -- (ts2)
      ∃ mstar : SignedMeasure ↥(P.carrier Ω),
        mstar.totalVariation Set.univ ≤ ENNReal.ofReal M₀ ∧
        (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
          mstar.totalVariation E = 0) ∧
        (∀ ut : (Fin n → ℝ) → ℝ, Measurable ut →
          (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
            w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
            IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
          -- (ts2)
          (∀ k : ℝ, 0 < k →
            (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
              mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}) ∧
          -- (ts3)
          (∀ k : ℝ, 0 < k →
            -- `β_k^± ≥ 0`
            (∀ E : Set ↥(P.carrier Ω), MeasurableSet E →
              0 ≤ (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} E ∧
              0 ≤ (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}) E) ∧
            -- `β_k^±` do not charge polar sets
            (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
              SignedMeasure.totalVariation
                ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}) E = 0 ∧
              SignedMeasure.totalVariation
                (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}) E = 0) ∧
            -- `β_k^+` is carried by `{ū̃ = k}`, `β_k^-` by `{ū̃ = -k}`
            SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})
                {x | ut (x : Fin n → ℝ) ≠ k} = 0 ∧
            SignedMeasure.totalVariation (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k})
                {x | ut (x : Fin n → ℝ) ≠ -k} = 0 ∧
            -- (eq:mk-dec)
            m k = mstar.restrict {x | |ut (x : Fin n → ℝ)| < k} +
                (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} -
                (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}) ∧
            (m k).totalVariation Set.univ =
              mstar.totalVariation {x | |ut (x : Fin n → ℝ)| < k} +
                SignedMeasure.totalVariation
                  ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}) Set.univ +
                SignedMeasure.totalVariation
                  (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}) Set.univ)) ∧
        -- (ts4)
        ∃ μ : SignedMeasure ↥(P.carrier Ω),
          μ.totalVariation Set.univ ≤ ENNReal.ofReal M₀ ∧
          -- (eq:T-mu)
          (∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
            ∫ x in (Ω : Set (Fin n → ℝ)),
                dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
              ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) ∧
          -- `m_k → μ` vaguely on `Ω`, respectively weakly on `closure Ω`
          (∀ φ : C_c(↥(P.carrier Ω), ℝ),
            Tendsto (fun k : ℝ => ∫ᵛ x, φ x ∂<•(m k)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))) ∧
          (P = Problem.neumann → μ Set.univ = 0) ∧
          -- (ts5): `(a⁻, -ū)` satisfies (T) with the same `M₀`
          (Integrable (fun x => -u x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
              (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                (fun x => trunc k hk (-u x)) ∧
              ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
                Integrable (fun x => dot
                    (conjugateField a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                    (fun i => fderiv ℝ φ x (Pi.single i 1)))
                  (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
                |∫ x in (Ω : Set (Fin n → ℝ)), dot
                    (conjugateField a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                    (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
                  M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) ∧
          -- (ts5): its measures are `-m_k`
          (∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
            (-(m k)).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
            ∀ w : SobolevSpace Ω p,
              w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (-u x)) →
              ∫ x in (Ω : Set (Fin n → ℝ)), dot (conjugateField a x (WithLp.ofLp (w.grad x)))
                  (fun i => fderiv ℝ φ x (Pi.single i 1)) =
                ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(-(m k))) ∧
          -- (ts5): `-μ` in `(eq:T-mu)` for the pair
          (∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            ∫ x in (Ω : Set (Fin n → ℝ)),
                dot (conjugateField a x (-G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
              ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(-μ)) ∧
          -- (ts5): the representative `-ū̃`, `-m_*` and `β_k^∓`
          (∀ ut : (Fin n → ℝ) → ℝ, Measurable ut →
            (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
              w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
              IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
            (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
              w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (-u x)) →
              IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (-ut x))) ∧
            ∀ k : ℝ, 0 < k →
              (-(m k)).restrict {x | |-ut (x : Fin n → ℝ)| < k} =
                (-mstar).restrict {x | |-ut (x : Fin n → ℝ)| < k} ∧
              (-(m k)).restrict {x | k ≤ -ut (x : Fin n → ℝ)} =
                -(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k} ∧
              -(-(m k)).restrict {x | -ut (x : Fin n → ℝ) ≤ -k} =
                (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}) := by
  obtain ⟨henergy, G, hSob, hZero, hGrad, hFlux, ⟨ut₀, hut₀, hrep₀⟩⟩ :=
    lem_trunc.sobolev P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT m _hm
  obtain ⟨mstar, hstarBound, hstarDiffuse, hstar⟩ :=
    lem_trunc.sublevel_gluing P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT m _hm ut₀ hut₀ hrep₀
  have hn : (2 : ℝ) < n := hp.trans hpn
  have hq : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
    linarith
  have hFlux₁ : Integrable (fun x => a x (G x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_one_iff_integrable.1 (by simpa only [ENNReal.ofReal_one] using hFlux 1 le_rfl hq)
  obtain ⟨μ, hμBound, hμ, hlim, hbalance⟩ :=
    lem_trunc.limiting_data P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT m _hm G hGrad hFlux₁
  obtain ⟨_, _, _, hTneg, hmneg, hμneg, hneg⟩ :=
    lem_trunc.reflection P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT m _hm
  refine ⟨henergy, G, hSob, hZero, hGrad, hFlux, ⟨ut₀, hut₀, hrep₀⟩,
    mstar, hstarBound, hstarDiffuse, ?_, μ, hμBound, hμ, hlim, hbalance, hTneg, hmneg,
    (fun φ hφ => (hμneg G μ hμ φ hφ).2.2), ?_⟩
  · intro ut hut hrep
    exact ⟨hstar ut hut hrep,
      lem_trunc.source_support P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
        u _hu M₀ _hT m _hm mstar ut hut hrep (hstar ut hut hrep)⟩
  · intro ut hut hrep
    exact ⟨(hneg ut hut hrep).1, (hneg ut hut hrep).2 mstar (hstar ut hut hrep)⟩

end PLaplace.Paper

end
