/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Reversal
public import LeanPool.C19Core.C19Geometry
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
theorem pairStep_reverse [Module ℝ G] (h : ℝ) (force : G → G) (p q : G) :
    pairStep h force ((pairStep h force (p, q)).2, q) = (q, p) := by
  simp [pairStep]
  abel

/-- Any measurable force kick gives a volume-preserving two-layer map.
This theorem needs no derivative, Hessian, or linearization. -/
theorem pairStepK_measurePreserving (μ : Measure G) [SFinite μ]
    [Measure.IsAddLeftInvariant μ] [Measure.IsNegInvariant μ]
    (kick : G → G) (hk : Measurable kick) :
    MeasurePreserving (fun z : G × G => (z.2, -z.1 + kick z.2))
      (μ.prod μ) (μ.prod μ) := by
  have hfiber (q : G) : MeasurePreserving (fun p : G => -p + kick q) μ μ := by
    have hf := (measurePreserving_add_left μ (kick q)).comp
      (Measure.measurePreserving_neg μ)
    convert hf using 1
    funext p
    simp [add_comm]
  have hs : MeasurePreserving (fun z : G × G => (z.1, -z.2 + kick z.1))
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product
      (measurable_snd.neg.add (hk.comp measurable_fst))
      (Filter.Eventually.of_forall fun q => (hfiber q).map_eq)
  simpa [Function.comp_def] using
    hs.comp (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ))

end Liouville
