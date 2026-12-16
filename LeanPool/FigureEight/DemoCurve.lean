/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The figure-eight as drawn by the n-body choreography demo

The figure-eight choreography in Dan Gries' interactive demo
(https://dangries.com/rectangleworld/demos/nBody/, data file `orbit_data_min.js`, orbit
"D′(3,2) - The figure-8", from J. Montaldi and K. Steckles' choreography catalogue) is drawn as a
truncated Fourier series in the angle `θ ∈ [0, 2π)`:
`x(θ) = Σ aₙ sin(nθ)` over odd `n ∈ {1,5,7,11,13}` and `y(θ) = Σ bₙ sin(nθ)` over even
`n ∈ {2,4,8,10,14,16}`, with the coefficients copied verbatim from the data file.
-/

@[expose] public section

namespace Figure8

/-- horizontal coordinate of the demo's figure-eight -/
noncomputable def demoX (θ : ℝ) : ℝ :=
  1.095877906 * Real.sin θ - 0.02527732956 * Real.sin (5 * θ) - 0.005849442954 * Real.sin (7 * θ) +
    0.000420998914 * Real.sin (11 * θ) + 0.0001222406676 * Real.sin (13 * θ)

/-- vertical coordinate of the demo's figure-eight -/
noncomputable def demoY (θ : ℝ) : ℝ :=
  0.3372830118 * Real.sin (2 * θ) + 0.05571189024 * Real.sin (4 * θ) -
    0.002990961071 * Real.sin (8 * θ) - 0.0008024248082 * Real.sin (10 * θ) +
    0.00006775455765 * Real.sin (14 * θ) + 0.00002070102699 * Real.sin (16 * θ)

/-- the demo's figure-eight curve, `θ ∈ [0, 2π)` is one period -/
noncomputable def demoCurve (θ : ℝ) : ℂ := ⟨demoX θ, demoY θ⟩

end Figure8
