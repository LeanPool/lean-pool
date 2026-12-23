/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Definitions of the DMOP solution predicates

Measures live on
`X = ↥(Problem.dirichlet.carrier Ω)`, the measure triple `(μd, μp, μm)` is an argument, and every
predicate takes the standing parameters `hn Ω hΩ p hp`.

* `TruncationRep`: compatible truncation representatives `G`, `U` of `u`.
* `IsTail`: the tail formulation of DMOP Definition 2.13.
* `LevelLaws`: the level laws of DMOP Definition 2.29 for two level families `βp βm`, with `U`
  Borel on the carrier first.
* `IsLevel`: the level formulation of DMOP Definition 2.29.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

/-- `G` and `U` are compatible truncation representatives of `u` on the bounded open `Ω`
(spec `TruncationRep`): `u` a.e.-measurable, `G` a.e.-strongly measurable, `U : ℝⁿ → EReal` Borel
with `U = u` a.e. on `Ω`, and for every `k > 0` some `v ∈ W^{1,p}_0(Ω)` has value `T_k u` and
gradient `1_{|u| < k} G` a.e. on `Ω`, and every quasi continuous version of `v` on `Ω` equals
`T_k U` quasi everywhere on `Ω`. -/
def TruncationRep {n : ℕ} (_hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (_hp : 1 < p)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal) : Prop :=
  AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))) ∧ Measurable U ∧
    U =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => (u x : EReal)) ∧
    ∀ (k : ℝ) (hk : 0 < k), ∃ v ∈ zeroTraceSubspace Ω p,
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G ∧
      ∀ vt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) vt →
        vt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value →
        QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
          (fun x => vt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal)

/-- `(u, G, U)` is a renormalized solution of `-div a(x, Du) = μd + μp - μm`, `u = 0` on `∂Ω`, in
the tail formulation of DMOP Definition 2.13 (spec `IsTail`): compatible truncation
representatives, `|G|^{p-1} ∈ L^q(Ω)` for every `1 ≤ q < n/(n-1)`, and for every bounded
`w ∈ W^{1,p}_0(Ω)`, every `k > 0`, `r > n` and every pair of bounded continuous `W^{1,r}(Ω)` tail
partners `wp, wm` agreeing with `w` a.e. on `{u > k}` and `{u < -k}`, and every quasi continuous
version `wt` of `w` on `Ω`, the four integrands are integrable and
`∫_Ω a(x, G) · Dw = ∫ wt dμd + ∫ wp dμp - ∫ wm dμm`. -/
def IsTail {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal) : Prop :=
  TruncationRep hn Ω hΩ p hp u G U ∧
    (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ (k r : ℝ) (wp wm : (Fin n → ℝ) → ℝ), 0 < k → ∀ hr : (n : ℝ) < r,
        (∃ Gp, MemSobolev Ω r
          (by have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
              linarith) wp Gp) →
        (∃ Gm, MemSobolev Ω r
          (by have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
              linarith) wm Gm) →
        MemLp wp ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        MemLp wm ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ContinuousOn wp (Ω : Set (Fin n → ℝ)) → ContinuousOn wm (Ω : Set (Fin n → ℝ)) →
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), k < u x → w.value x = wp x) →
        (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), u x < -k → w.value x = wm x) →
        ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
          wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
          Integrable (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x)))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            μd.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
            Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wp x)
              (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
            Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wm x)
              (μm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (WithLp.ofLp (w.grad x)) =
              (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd) +
                (∫ x, wp (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
                ∫ x, wm (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))

/-- The level laws of DMOP Definition 2.29 for the families `βp βm` (spec `LevelLaws`): at every
height `k > 0` the finite positive measures `βp k`, `βm k` charge no Borel set with polar image and
are carried by `{U = k}` and `{U = -k}`; `βp k → μp` and `βm k → μm` narrowly as `k → ∞`; and for
every `k > 0`, every bounded `w ∈ W^{1,p}_0(Ω)` and every quasi continuous version `wt` of `w` on
`Ω`, with integrable terms,
`∫_{|u| < k} a(x, G) · Dw = ∫ wt d(μd ⌊ {-k < U < k}) + ∫ wt dβp k - ∫ wt dβm k`. `U` is required
first to be Borel on the carrier, so these sublevel restrictions of `μd` are genuine. -/
def LevelLaws {n : ℕ} (_hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (_hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal)
    (βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) : Prop :=
  Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) => U x) ∧
  (∀ k : ℝ, 0 < k →
    (∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) →
        (βp k : Measure ↥(Problem.dirichlet.carrier Ω)) E = 0 ∧
        (βm k : Measure ↥(Problem.dirichlet.carrier Ω)) E = 0) ∧
    (βp k : Measure ↥(Problem.dirichlet.carrier Ω))
      {x | U (x : Fin n → ℝ) ≠ (k : EReal)} = 0 ∧
    (βm k : Measure ↥(Problem.dirichlet.carrier Ω))
      {x | U (x : Fin n → ℝ) ≠ ((-k : ℝ) : EReal)} = 0) ∧
  Tendsto βp atTop (𝓝 μp) ∧ Tendsto βm atTop (𝓝 μm) ∧
  ∀ k : ℝ, 0 < k → ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
    MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
    ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
      wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
      Integrable ({x | |u x| < k}.indicator
          (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (μd.restrict {x | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
          U (x : Fin n → ℝ) < (k : EReal)}).Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
          (βp k : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
        Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
          (βm k : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < k}.indicator
            (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))) x =
          (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•(μd.restrict {x | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
              U (x : Fin n → ℝ) < (k : EReal)})) +
            (∫ x, wt (x : Fin n → ℝ) ∂(βp k : Measure ↥(Problem.dirichlet.carrier Ω))) -
            ∫ x, wt (x : Fin n → ℝ) ∂(βm k : Measure ↥(Problem.dirichlet.carrier Ω))

/-- `(u, G, U)` is a renormalized solution in the level formulation of DMOP Definition 2.29
(spec `IsLevel`): compatible truncation representatives, the gradient moments, and one pair of
level families obeying the level laws. -/
def IsLevel {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal) : Prop :=
  TruncationRep hn Ω hΩ p hp u G U ∧
    (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    ∃ βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
      LevelLaws hn Ω hΩ p hp a μd μp μm u G U βp βm

end PLaplace.DMOP

end
