/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Chart
public import LeanPool.MandelbrotLocalConnectivity.Koebe

/-! # `FirstStep` from the multiplier charts

Combines `Chart.firstStep_chart` ([Jas26b, Lemmas 2.2, 2.7]) with the exponent bound of [Jas26b,
Sections 3-13].
-/

@[expose] public section

open Set Filter Topology Metric

namespace MLC

theorem koebe : Chart.Koebe := fun _ hf hi _ hz =>
  ⟨Koebe.growth hf hi hz, Koebe.distortion hf hi hz⟩

/--
The multiplier charts of the components with satellite words. `ψ w` is the inverse of the
multiplier of `T.main w`,
`μ w i` the multiplier near the copy with word `w ++ [i]`. -/
structure SatCharts (T : TuningData) (rot : T.P → ℝ) (κ : ℝ) (ψ : List T.P → ℂ → ℂ)
    (μ : List T.P → T.P → ℂ → ℂ) (U : List T.P → T.P → Set ℂ) : Prop where
  /-- [Jas26b, Theorem 2.1]. NEW -/
  chart : ∀ w, (∀ i ∈ w, T.satellite i) → Chart.IsChart' κ (ψ w)
  /-- ACCEPTED [Mil00b, Theorem 6.5] -/
  image : ∀ w, (∀ i ∈ w, T.satellite i) → ψ w '' ball 0 1 = T.main w
  center : ∀ w, (∀ i ∈ w, T.satellite i) → ψ w 0 = T.center w
  /-- definition of the rotation number of a satellite copy; ACCEPTED -/
  root :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) → T.satellite i → T.root (w ++ [i]) = ψ w (Chart.e (rot i))
  /--
  see the fields of `Chart.SatCopy`; the extension to a neighborhood of the copy is [Jas26b, Prop
  3.1(b)], NEW
  -/
  sat :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) →
        T.satellite i →
          Chart.SatCopy (ψ w) (rot i) (Subtype.val '' T.copy (w ++ [i])) (μ w i) (U w i)

end MLC
