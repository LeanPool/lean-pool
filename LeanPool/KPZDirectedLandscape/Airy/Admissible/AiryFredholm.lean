/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Gram.Kernel
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# The Airy Fredholm determinant

The global Airy kernel bound certifies the absolute Fredholm series on each
open half-line. The determinant uses the unit-scale gap convention of
Tracy–Widom, §I.B and §I.D–E, and the series of MQR, Appendix A, (A.1).
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- The Airy Gram kernel has an absolutely convergent Fredholm series on every half-line. -/
theorem isAdmissible_airyGramKernel (s : ℝ) :
    Fredholm.IsAdmissible (volume.restrict (Ioi s)) airyGramKernel := by
  obtain ⟨C, hC, hbound⟩ := norm_airyGramKernel_le_exp
  refine Fredholm.isAdmissible_of_bound
    (a := fun x => C * Real.exp (-x)) (b := fun x => Real.exp (-x))
    continuous_airyGramKernel.stronglyMeasurable
    (fun x => mul_nonneg hC.le (Real.exp_pos (-x)).le)
    (fun x => (Real.exp_pos (-x)).le) ?_ hbound
  have hexp : IntegrableOn (fun x : ℝ => C * Real.exp (-2 * x)) (Ioi s) :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul C
  have hweight (x : ℝ) :
      C * Real.exp (-x) * Real.exp (-x) = C * Real.exp (-2 * x) := by
    rw [mul_assoc, ← Real.exp_add, show -x + -x = -2 * x by ring]
  simpa only [hweight, IntegrableOn] using hexp

/-- The Airy Gram kernel certified for the strict upper half-line at `s`. -/
@[expose] noncomputable def airyFredholmKernel (s : ℝ) :
    Fredholm.Kernel ℝ (volume.restrict (Ioi s)) :=
  ⟨airyGramKernel, isAdmissible_airyGramKernel s⟩

/-- The Tracy–Widom GUE function as the half-line Airy Fredholm determinant. -/
@[expose] noncomputable def tracyWidomGUE (s : ℝ) : ℝ :=
  Fredholm.detOneSub (airyFredholmKernel s)

end KPZDirectedLandscape.Airy
