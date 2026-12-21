/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import LeanPool.KPZDirectedLandscape.FieldProbability.Indep.Weak

/-!
# Independence along pointwise limits

Two generic facts used for touching-interval independence (A-K4 node U1):

* independence of a family of functions under a pushforward law is independence of the
  composed family under the original law;
* if finitely many random variables are, eventually, independent along a sequence, and the
  sequence converges almost surely, then the limits are independent.

The second fact goes through convergence in distribution of the joint vector and the host lemma
`iIndepFun_eval_of_probabilityMeasure_tendsto` (independence passes to joint weak limits).
-/

public section

namespace KPZIdentification.Independence

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- Independence under a pushforward law equals independence of the composed functions. -/
theorem indep_iIndepFun_map_iff {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Finite ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {F : Ω → Ω'} (hF : Measurable F) {f : ∀ i, Ω' → β i}
    (hf : ∀ i, Measurable (f i)) :
    iIndepFun f (μ.map F) ↔ iIndepFun (fun i ω => f i (F ω)) μ := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => f i (F ω))
      (fun i => ((hf i).comp hF).aemeasurable),
    Measure.map_map (Measurable.of_eval hf) hF]
  simp_rw [Measure.map_map (hf _) hF]
  rfl

/-- Finitely many random variables that are eventually independent along a sequence stay
independent in an almost-sure limit, for values in second-countable metrizable Borel spaces. -/
theorem indep_iIndepFun_of_ae_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Finite ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, TopologicalSpace.MetrizableSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Y : ℕ → ∀ i, Ω → X i} {Z : ∀ i, Ω → X i}
    (hY : ∀ n i, Measurable (Y n i)) (hZ : ∀ i, Measurable (Z i))
    (hlim : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => Y n i ω) atTop (𝓝 (Z i ω)))
    (hind : ∀ᶠ n in atTop, iIndepFun (Y n) μ) :
    iIndepFun Z μ := by
  have hYv (n : ℕ) : Measurable (fun ω i => Y n i ω) := Measurable.of_eval (hY n)
  have hZv : Measurable (fun ω i => Z i ω) := Measurable.of_eval hZ
  have hdist := tendstoInDistribution_of_ae_tendsto (μ' := μ) (l := atTop)
    (X := fun n ω i => Y n i ω) (Z := fun ω i => Z i ω)
    (fun n => (hYv n).aemeasurable) hZv.aemeasurable
    (hlim.mono fun ω hω => tendsto_pi_nhds.mpr hω)
  have hEval : ∀ i, Measurable (fun x : ∀ i, X i => x i) := fun i => measurable_pi_apply i
  have hlimit := KPZDirectedLandscape.FieldProbability.iIndepFun_eval_of_probabilityMeasure_tendsto
    hdist.tendsto (hind.mono fun n hn => (indep_iIndepFun_map_iff (hYv n) hEval).mpr hn)
  exact (indep_iIndepFun_map_iff hZv hEval).mp hlimit

end KPZIdentification.Independence

end
