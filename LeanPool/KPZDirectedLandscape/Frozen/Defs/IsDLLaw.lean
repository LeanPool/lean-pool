/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.PNat.Basic
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.Field
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IncrementIndependent
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MetricComposition
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape

/-- The directed-landscape law in the finite-wedge KPZ characterization
(landscape.tex lines 221–229, 668–672, and 736–742). The marginal clause uses
equation (4.7) of the Acta edition of MQR, as in the input to Dauvergne–Zhang Theorem 1.3. -/
def IsDLLaw (μ : FieldLaw) : Prop :=
  incrementIndependent μ ∧ metricComposition μ ∧
  ∀ (s t : ℝ) (hst : s < t) (h : FiniteWedge) (m : ℕ+)
    (ξ : Fin (m : ℕ) → ℝ) (hξ : StrictMono ξ) (b : Fin (m : ℕ) → ℝ),
    (μ : Measure Field).real {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
      mqrCdf h ⟨t - s, sub_pos.mpr hst⟩ ξ hξ b

end KPZDirectedLandscape

end
