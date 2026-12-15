/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model

/-!
# Vertical segments and cell deviations

Source: `paper/growth.tex` §3 (l.201–232): vertical segments `I` of length `ℓ` centred at `(t, y₀)`
and the deviation
`Z(I, J) = sup_{v ∈ I, w ∈ J} |T(v, w) − |v − w||`.
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory

namespace FPPFluctuations.Cells

universe u

/-- The vertical segment `{t} × [y₀ − ℓ/2, y₀ + ℓ/2]`. -/
def vseg (t y₀ ℓ : ℝ) : Set (Pt 1) := {x | Pt.lon x = t ∧ |Strip.trv x - y₀| ≤ ℓ / 2}

/-- The deviation `Z(I, J) = sup_{v ∈ I, w ∈ J} |T(v, w) − |v − w||`. -/
def cellDev (X : Setting.{u} 1) (I J : Set (Pt 1)) (ω : X.Ω) : ℝ :=
  ⨆ (v : I) (w : J), |X.passTime ω v w - dist (v : Pt 1) w|

end FPPFluctuations.Cells
