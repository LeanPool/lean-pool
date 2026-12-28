/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import Mathlib.MeasureTheory.Group.Prod

/-! # Generic measure-preserving two-layer shear -/

@[expose] public section

namespace Liouville

open MeasureTheory

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]

/-- The two-layer position-Verlet map for an arbitrary force. -/
def pairStep (h : ℝ) [SMul ℝ G] (force : G → G) (z : G × G) : G × G :=
  (z.2, 2 • z.2 - z.1 + h ^ 2 • force z.2)

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
/-- The native two-layer map is reversible even for a nonlinear force. -/
theorem pairStep_reverse [SMul ℝ G] (h : ℝ) (force : G → G) (p q : G) :
    pairStep h force ((pairStep h force (p, q)).2, q) = (q, p) := by
  simp [pairStep]
  abel

/-- A kick changes the staggered momentum at fixed configuration. -/
def momentumKick (k : G → G) (z : G × G) : G × G :=
  (z.1, z.2 + k z.1)

omit [MeasurableNeg G] in
theorem momentumKick_measurePreserving (μ : Measure G) [SFinite μ]
    [Measure.IsAddLeftInvariant μ] (k : G → G) (hk : Measurable k) :
    MeasurePreserving (momentumKick k) (μ.prod μ) (μ.prod μ) := by
  have hfiber (q : G) : MeasurePreserving (fun p : G => p + k q) μ μ := by
    convert measurePreserving_add_left μ (k q) using 1
    funext p
    exact add_comm _ _
  convert
    (MeasurePreserving.id μ).skew_product
      (measurable_snd.add (hk.comp measurable_fst))
      (Filter.Eventually.of_forall fun q => (hfiber q).map_eq) using 1
  rfl

/-- Any measurable force kick gives a volume-preserving two-layer map.
This theorem needs no derivative, Hessian, or linearization. -/
theorem pairStepK_measurePreserving (μ : Measure G) [SFinite μ]
    [Measure.IsAddLeftInvariant μ] [Measure.IsNegInvariant μ]
    (kick : G → G) (hk : Measurable kick) :
    MeasurePreserving (fun z : G × G => (z.2, -z.1 + kick z.2))
      (μ.prod μ) (μ.prod μ) := by
  have negateSecond : MeasurePreserving (Prod.map id Neg.neg)
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ)
  convert (momentumKick_measurePreserving μ kick hk).comp
    (negateSecond.comp (Measure.measurePreserving_swap :
      MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ))) using 1
  rfl

end Liouville
