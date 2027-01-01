/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Ramps and even cut-offs (`eq:ramps`)

Subsection `ssec:notation`:
`B_{κ,ℓ}(s) := min{1, (s-κ)_+/ℓ}`, `χ_{k,h}(s) := 1 - B_{k,h}(s) - B_{k,h}(-s)`, `χ_N := χ_{N,N}`
for `κ ∈ ℝ`, `ℓ > 0`, `k, h > 0`, `N > 0`, `s ∈ ℝ`; `Lip_c(ℝ)` is the space of compactly supported
Lipschitz functions `ℝ → ℝ`.

The paper defines four objects in one display; each gets its own definition, all tagged with the
label. The positivity of `ℓ`, `k`, `h`, `N` restricts the definitions to the source carrier, as the
height of the frozen `PLaplace.trunc`, and does not enter the formulas. The properties that the
manuscript lists after the display ("Thus, …") are stated in the two
characterization theorems `ramp_spec` and `evenCutoff_spec` (`PLaplace.Paper.Prelim.Ramps.Spec`),
which belong to the same display.
-/

@[expose] public section

namespace PLaplace.Paper

/-- `eq:ramps`: the ramp `B_{κ,ℓ}(s) = min{1, (s-κ)_+/ℓ}`, `ℓ > 0`. -/
noncomputable def ramp (κ ℓ : ℝ) (_hℓ : 0 < ℓ) (s : ℝ) : ℝ :=
  min 1 (max (s - κ) 0 / ℓ)

/-- `eq:ramps`: the even cut-off `χ_{k,h}(s) = 1 - B_{k,h}(s) - B_{k,h}(-s)`,
`k, h > 0`. -/
noncomputable def evenCutoff (k h : ℝ) (_hk : 0 < k) (hh : 0 < h) (s : ℝ) : ℝ :=
  1 - ramp k h hh s - ramp k h hh (-s)

/-- `eq:ramps`: `χ_N = χ_{N,N}`, `N > 0`. -/
noncomputable def evenCutoffN (N : ℝ) (hN : 0 < N) (s : ℝ) : ℝ :=
  evenCutoff N N hN hN s

/-- `eq:ramps`: `f ∈ Lip_c(ℝ)`, i.e. `f : ℝ → ℝ` is Lipschitz and has
compact support. -/
def IsLipc (f : ℝ → ℝ) : Prop :=
  (∃ K : NNReal, LipschitzWith K f) ∧ HasCompactSupport f

end PLaplace.Paper

end
