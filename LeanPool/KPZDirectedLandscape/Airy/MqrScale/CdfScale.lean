/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.MqrScale.TermScale
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf
import LeanPool.KPZDirectedLandscape.Defs.FredholmLemmas

/-!
The certified zero-wedge Fredholm series in equations (4.7) and (A.1) of the
Acta edition of MQR equals the
Airy Fredholm series at the threshold in unit-time coordinates.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The zero-wedge MQR CDF in the narrow-wedge units of equation (4.14) of the Acta edition. -/
theorem mqrCdf_zeroWedge_eq_tracyWidomGUE_of_inputs
    (h_mqrExtendedKernel_zeroWedge : ∀ (r : Ioi (0 : ℝ)) (v w : ℝ),
      mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
          strictMono_zeroObservation (0, v) (0, w) =
        r.val ^ (-(1 / 3) : ℝ) *
          airyGramKernel (r.val ^ (-(1 / 3) : ℝ) * v) (r.val ^ (-(1 / 3) : ℝ) * w))
    (h_isAdmissible_mqrExtendedKernel_zeroWedge : ∀ (r : Ioi (0 : ℝ)) (b : ℝ),
      letI : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
        Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
      Fredholm.IsAdmissible (fredholmMeasure (fun _ : Fin 1 => b))
        (fun v w => mqrExtendedKernel zeroWedge r (fun _ : Fin 1 => 0)
          strictMono_zeroObservation v w))
    (r : Ioi (0 : ℝ)) (b : ℝ) :
    mqrCdf zeroWedge r (fun _ : Fin 1 => 0)
        strictMono_zeroObservation (fun _ => b) =
      tracyWidomGUE (b * r.val ^ (-(1 / 3) : ℝ)) := by
  let : SigmaFinite (fredholmMeasure (fun _ : Fin 1 => b)) :=
    Fredholm.sigmaFinite_fredholmMeasure (fun _ : Fin 1 => b)
  rw [mqrCdf_eq_tsum_fredholmTerm zeroWedge r (fun _ => 0) strictMono_zeroObservation
    (fun _ => b) (h_isAdmissible_mqrExtendedKernel_zeroWedge r b).integrable_minor]
  unfold tracyWidomGUE Fredholm.detOneSub
  exact tsum_congr fun n => fredholmTerm_zeroWedge_eq_airyTerm_of_inputs
    h_mqrExtendedKernel_zeroWedge h_isAdmissible_mqrExtendedKernel_zeroWedge r b n

end KPZDirectedLandscape.Airy

end
