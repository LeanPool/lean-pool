/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The de Bruijn–Newman family

Basic definitions, in the normalization of Polymath 15 and of Rodgers–Tao:

    Φ(u)   = Σ_{n≥1} (2π²n⁴e^{9u} − 3πn²e^{5u}) e^{−πn²e^{4u}},
    H_t(z) = ∫₀^∞ e^{tu²} Φ(u) cos(zu) du,
    Λ      = inf { t : H_t has only real zeros }.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DBN

/-- The kernel `Φ(u) = Σ_{n≥1} (2π²n⁴e^{9u} − 3πn²e^{5u}) e^{−πn²e^{4u}}`. -/
def Φ (u : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u))
    * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

/-- The de Bruijn–Newman family: `H t z = ∫₀^∞ e^{t u²} Φ(u) cos(z u) du`. -/
def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)

/-- `f` has only real zeros. -/
def OnlyRealZeros (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, f z = 0 → z.im = 0

/-- The de Bruijn–Newman constant. Note that in Lean the `sInf` of a set that is empty or not
bounded below is `0` by convention; for this reason the main theorem is stated as
`OnlyRealZeros (H t) ↔ 0 ≤ t`, which does not depend on that convention. -/
def deBruijnNewmanConstant : ℝ :=
  sInf {t : ℝ | OnlyRealZeros (H t)}

/-- The Riemann ξ function, `ξ(s) = s(s−1)/2 · Λ(s)`, written as an entire function by means of
Mathlib's `Λ₀` (`Λ = Λ₀ − 1/s − 1/(1−s)`). -/
def riemannXi (s : ℂ) : ℂ :=
  s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2

end DBN
