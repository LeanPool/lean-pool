/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatWordComp
public import LeanPool.MandelbrotLocalConnectivity.Primitive

/-! # The final theorem in its current form

`Literature`: the ACCEPTED global facts, without the fiber criterion, which is proved in
`MLC/Fibers.lean`. `mlc₁` is `MLC.mlc` with that hypothesis removed;
it is still CONDITIONAL on the NEW hypotheses of `MLC.mlc`. `mlc₂` also removes the two hypotheses
about primitive copies. -/

@[expose] public section

open Set Filter Topology Metric

namespace MLC

/--
Textbook facts used for primitive copies: quasiconformal maps, conformal maps, plane topology. ALL
FIELDS ARE PROVED where used (`PlaneFacts.textbook`).
-/
structure Textbook (Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop) : Prop where
  qc : Funnel.QCFacts Q
  covers : Pseudo.CoverFact Q
  conf : Primitive.CoverConf
  riemann : Ident.RiemannMapping
  disk : Pseudo.DiskChart
  collapse : Pseudo.CollapseFact
  jordan : Prim.JordanFact
  arc : Prim.ArcFact

/--
**[Jas26b, Proposition 3.1(b)]**, NEW, PROVED where used (`exists_copyMult`): over the satellite
copy with word `w ++ [i]` the cycle that is attracting in `T.main w` continues holomorphically to
a neighborhood `U w i`; `μ w i` is its
multiplier, which is `e(rot i)` at the root. -/
structure CopyMult (T : TuningData) (rot : T.P → ℝ) (μ : List T.P → T.P → ℂ → ℂ)
    (U : List T.P → T.P → Set ℂ) : Prop where
  isOpen : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → IsOpen (U w i)
  sub :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) → T.satellite i → Subtype.val '' T.copy (w ++ [i]) ⊆ U w i
  diff :
    ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → DifferentiableOn ℂ (μ w i) (U w i)
  root :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) → T.satellite i → μ w i (T.root (w ++ [i])) = Chart.e (rot i)
  att :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) →
        T.satellite i →
          ∀ᶠ c in 𝓝 (T.root (w ++ [i])),
            c ∈ T.main w →
              ‖μ w i c‖ < 1 ∧ ∃ z, FinOrb.IsCycle c (T.wordPeriod w) z (μ w i c)

theorem CopyMult.satCharts {T : TuningData} {rot : T.P → ℝ} {μ : List T.P → T.P → ℂ → ℂ}
    {U : List T.P → T.P → Set ℂ} (h : CopyMult T rot μ U) (F : SizeFacts T) {κ : ℝ}
    {ψ : List T.P → ℂ → ℂ}
    (hW : ∀ w, (∀ i ∈ w, T.satellite i) → SatFam.WordChart T κ w (ψ w))
    (hR :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → T.root (w ++ [i]) = ψ w (Chart.e (rot i)))
    (hM : IsPreconnected M) : SatCharts T rot κ ψ μ U :=
  by
  refine
    SatFam.satCharts F hW hR
      (fun w i hw hi =>
        ⟨h.isOpen w i hw hi, h.sub w i hw hi, h.diff w i hw hi, h.root w i hw hi, ?_⟩)
      hM
  filter_upwards [h.att w i hw hi] with c hc hcm
  obtain ⟨h1, z, hz⟩ := hc hcm
  rw [← (hW w hw).image] at hcm
  obtain ⟨l, hl, rfl⟩ := hcm
  obtain ⟨z', hz'⟩ := (hW w hw).comp.att l (mem_ball_zero_iff.1 hl)
  rw [(SatRoot.attracting_cyc hz hz' h1 (mem_ball_zero_iff.1 hl)).2]

/--
Textbook facts and Douady-Hubbard's charts, used for satellite components. ALL FIELDS ARE PROVED
(`BaseFacts.sat`).
-/
structure SatTextbook : Prop where
  unif : Cusp.Uniformization
  unif' : FinOrb.CuspUniformization
  gaussBonnet : FinOrb.GaussBonnet
  schottky : Near.Schottky
  leauFatou : SatRoot.LeauFatou
  charts : Quad.Charts

end MLC
