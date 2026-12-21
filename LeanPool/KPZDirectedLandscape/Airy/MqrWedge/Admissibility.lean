/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.MqrWedge.ZeroWedgeKernel
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMeasure
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
The scaled Gram kernel has a separated exponential bound. The paired weights
are integrable on the tagged threshold half-line of the frozen Fredholm measure.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem zeroWedge_fredholmMeasure_eq_prod (b : ℝ) :
    fredholmMeasure (fun _ : Fin 1 => b) =
      (Measure.count : Measure (Fin 1)).prod (volume.restrict (Ioi b)) := by
  have hdomain : {p : Fin 1 × ℝ | b < p.2} = (univ : Set (Fin 1)) ×ˢ Ioi b := by
    ext p
    simp
  rw [fredholmMeasure, hdomain, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem zeroWedge_integrable_exp (a : ℝ) (ha : 0 < a) (b A : ℝ) :
    Integrable (fun p : Fin 1 × ℝ => A * Real.exp (-2 * a * p.2))
      (fredholmMeasure (fun _ : Fin 1 => b)) := by
  have hexp : IntegrableOn (fun x : ℝ => A * Real.exp (-2 * a * x)) (Ioi b) :=
    (integrableOn_exp_mul_Ioi (a := -2 * a) (by linarith) b).const_mul A
  rw [zeroWedge_fredholmMeasure_eq_prod]
  exact hexp.comp_snd Measure.count

/-- The zero-wedge kernel certifies the absolute Fredholm series at every threshold. -/
theorem isAdmissible_mqrExtendedKernel_zeroWedge_of_inputs
    (h_freeAiry_zeroSpace_eq : ∀ (r : Ioi (0 : ℝ)) (z v : ℝ),
      airyKernel r 0 z v = r.val ^ (-(1 / 3) : ℝ) *
        airyAi (r.val ^ (-(1 / 3) : ℝ) * (v - z)))
    (r : Ioi (0 : ℝ)) (b : ℝ) :
    letI : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
      Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
    Fredholm.IsAdmissible (fredholmMeasure (fun _ : Fin 1 => b))
      (fun v w => mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
        strictMono_zeroObservation v w) := by
  let : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
    Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
  let a := r.val ^ (-(1 / 3) : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos r.property _
  have hkernel (v w : Fin 1 × ℝ) :
      mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0) strictMono_zeroObservation v w =
        a * airyGramKernel (a * v.2) (a * w.2) := by
    rcases v with ⟨i, v⟩
    rcases w with ⟨j, w⟩
    rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
    exact mqrExtendedKernel_zeroWedge_of_inputs h_freeAiry_zeroSpace_eq r v w
  have hcontinuous : Continuous (fun p : (Fin 1 × ℝ) × (Fin 1 × ℝ) =>
      a * airyGramKernel (a * p.1.2) (a * p.2.2)) :=
    (continuous_airyGramKernel.comp
      ((continuous_const.mul (continuous_snd.comp continuous_fst)).prodMk
        (continuous_const.mul (continuous_snd.comp continuous_snd)))).const_mul a
  obtain ⟨C, hC, hbound⟩ := norm_airyGramKernel_le_exp
  refine Fredholm.isAdmissible_of_bound
    (a := fun v : Fin 1 × ℝ => a * C * Real.exp (-(a * v.2)))
    (b := fun v : Fin 1 × ℝ => Real.exp (-(a * v.2))) ?_ (fun _ => by positivity)
    (fun _ => by positivity) ?_ ?_
  · change StronglyMeasurable (fun p : (Fin 1 × ℝ) × (Fin 1 × ℝ) =>
      mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0) strictMono_zeroObservation p.1 p.2)
    simpa only [hkernel] using hcontinuous.stronglyMeasurable
  · have hweight (v : Fin 1 × ℝ) :
        a * C * Real.exp (-(a * v.2)) * Real.exp (-(a * v.2)) =
          a * C * Real.exp (-2 * a * v.2) := by
      rw [mul_assoc, ← Real.exp_add, show -(a * v.2) + -(a * v.2) = -2 * a * v.2 by ring]
    simpa only [hweight] using zeroWedge_integrable_exp a ha b (a * C)
  · intro v w
    rw [hkernel, norm_mul, Real.norm_eq_abs a, abs_of_pos ha]
    calc
      _ ≤ a * (C * Real.exp (-(a * v.2)) * Real.exp (-(a * w.2))) :=
        mul_le_mul_of_nonneg_left (hbound (a * v.2) (a * w.2)) ha.le
      _ = _ := by ring

end KPZDirectedLandscape.Airy

end
