/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePriceHaar

/-! # Native Price Regular -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace C201.AppendixB
open _root_.C201.AppendixB.Path Path.Bridge
universe u

namespace Selector.Common.Restart.Actual
open _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

variable {m K : ℝ} {T : Plane}

theorem divergence (x : State 3) :
    (∑ i,
        deriv
          (fun t : ℝ =>
            let z := x + t • (Pi.single i 1 : State 3)
            (fields R).ρ z * (fields R).v z i)
          0) =
      0 := by
  apply Finset.sum_eq_zero
  intro i _
  have k (t : ℝ) : unpack (x + t • (Pi.single i 1 : State 3)) = unpack x + t • basis (ix i) :=
    by rw [← vu x, ← axis, uv, uv]
  have e (t : ℝ) :
    let z := x + t • (Pi.single i 1 : State 3)
    (fields R).ρ z * (fields R).v z i = (fields R).ρ x * (fields R).v x i := by
    change
      (R.S.density (unpack _) • R.S.current (unpack _)) (ix i) =
        (R.S.density (unpack x) • R.S.current (unpack x)) (ix i)
    rw [k, SelectorData.density_mul_current, SelectorData.density_mul_current]
    cases ix i <;> simp [basis, selectorFlux]
  exact (congrArg (fun g : ℝ → ℝ => deriv g 0) (funext e)).trans (deriv_const _ _)

theorem regular (a : Realizes R m K T) : (model R a).Regular := by
  refine
    ⟨a.regular.1.comp us, fun i j => (a.regular.2.2 (ix i) (ix j)).comp us, fun i =>
      ((contDiff_apply ℝ (fun _ : Axis => ℝ) (ix i)).comp a.regular.2.1).comp us,
      divergence R, η, density R, ηprob, ηhaar, dcρ R, density_fields R, ?_, marginal R a⟩
  simpa using
    (integrate R (fun _ => 1) measurable_const).trans (by simpa using a.normalization)

/-- The same smooth connected torus delivers all the requested quantities.
Its two signed generator laws refer to the same actual path experiment. -/
theorem chosen (a : Realizes R m K T) :
    (model R a).Regular ∧
      (model R a).m = m ∧ (model R a).C 1 = T.1 ∧ (model R a).C 2 = T.2 ∧ (model R a).σ ≤ K :=
  ⟨regular R a, sample_m R a, (sample_C R a 1).trans a.first, (sample_C R a 2).trans a.second,
    (sample_σ R a).trans_le a.entropy⟩

end Selector.Common.Restart.Actual

end C201.AppendixB
