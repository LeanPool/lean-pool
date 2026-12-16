/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
The strip is `Σ_N = [0, N] × ℤ` with vertical face edges omitted, sources `s_i = (0, i)`,
and terminal vertices `z_j = (N, j)`. A family of starts is a finite set `I` of ordinates with
real offers `G`. The second family carries the lag `c`. Infima and costs are in `EReal`,
including both infinities.

The lattice two-source case has `I₁ = {i}, I₂ = {j}`, `G₁ i = ζ₂ i`, `G₂ j = ζ₂ j`, and
`F j = −ζ·(n, j)` (lattice.tex eq. `stripflat`). Aperture's ordered-family case has
`I₁ = I₂ = I` and `G₁ − G₂` strictly increasing (aperture.tex eq. `lips`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

/-- The arrival time of a family: `A(x) = min_{i ∈ I} (G i + d(s_i, x))` (lattice.tex eq. `two`;
aperture.tex l.213–215). -/
noncomputable def famArrival (N : ℤ) (ω : Config 1) (I : Finset ℤ) (G : ℤ → ℝ) (x : Vertex 1) :
    EReal :=
  ⨅ i ∈ I, ((G i : EReal) + ((stripTime 0 N ω (vtx 0 i) x : ℝ≥0∞) : EReal))

/-- The terminal cost `V(x) = inf_j (d(x, z_j) + F j)` (lattice.tex eq. `V`; aperture.tex l.180). -/
noncomputable def termCost (N : ℤ) (ω : Config 1) (F : ℤ → ℝ) (x : Vertex 1) : EReal :=
  ⨅ j : ℤ, (((stripTime 0 N ω x (vtx N j) : ℝ≥0∞) : EReal) + (F j : EReal))

/-- The separate minimum of one family, `min_{i ∈ I, j} (G i + d(s_i, z_j) + F j)` (lattice.tex
eq. `stripflat` with `G i = ζ₂ i`, `F j = −ζ·(n, j)`; aperture.tex eq. `min` for one family). -/
noncomputable def famMin (N : ℤ) (ω : Config 1) (I : Finset ℤ) (G F : ℤ → ℝ) : EReal :=
  ⨅ i ∈ I, ⨅ j : ℤ, ((G i : EReal) + ((stripTime 0 N ω (vtx 0 i) (vtx N j) : ℝ≥0∞) : EReal) +
    (F j : EReal))

/-- The data of a two-family competition in `Σ_N`: start sets and offers of the two families and
the terminal cost; the lag `c` is added to the second family's offers. -/
structure StripCompetition where
  /-- Width of the strip in the longitudinal coordinate. -/
  N : ℤ
  /-- Permitted source heights of the first population. -/
  I₁ : Finset ℤ
  /-- Permitted source heights of the second population. -/
  I₂ : Finset ℤ
  /-- Starting price of each height in the first population. -/
  G₁ : ℤ → ℝ
  /-- Starting price of each height in the second population. -/
  G₂ : ℤ → ℝ
  /-- Shared terminal price as a function of exit height. -/
  F : ℤ → ℝ

namespace StripCompetition

variable (K : StripCompetition)

/-- `A₁(x)`. -/
noncomputable def A₁ (ω : Config 1) (x : Vertex 1) : EReal := famArrival K.N ω K.I₁ K.G₁ x

/-- `A₂(x)` with lag `c`. -/
noncomputable def A₂ (ω : Config 1) (c : ℝ) (x : Vertex 1) : EReal :=
  famArrival K.N ω K.I₂ (fun i => K.G₂ i + c) x

/-- `D(x) = min(A₁(x), A₂(x))`. -/
noncomputable def D (ω : Config 1) (c : ℝ) (x : Vertex 1) : EReal := min (K.A₁ ω x) (K.A₂ ω c x)

/-- `V(x)`. -/
noncomputable def V (ω : Config 1) (x : Vertex 1) : EReal := termCost K.N ω K.F x

/-- `U = min(famMin₁, famMin₂ + c)` (lattice.tex eq. `two`; aperture.tex eq. `min`). -/
noncomputable def U (ω : Config 1) (c : ℝ) : EReal :=
  min (famMin K.N ω K.I₁ K.G₁ K.F) (famMin K.N ω K.I₂ (fun i => K.G₂ i + c) K.F)

/-- **A contact** at `p` with allowance `h` (lattice.tex eq. `event` l.234–238; aperture.tex
eq. `meet` l.219–222): `D(p) + V(p) ≤ U + h`, and the closed `d`-ball of radius `h` about `p`
contains a vertex of strict type `1` and a vertex of strict type `2`. -/
def IsContact (ω : Config 1) (c h : ℝ) (p : Vertex 1) : Prop :=
  K.D ω c p + K.V ω p ≤ K.U ω c + (h : EReal) ∧
    (∃ x, stripTime 0 K.N ω p x ≤ ENNReal.ofReal h ∧ K.A₁ ω x < K.A₂ ω c x) ∧
    (∃ x, stripTime 0 K.N ω p x ≤ ENNReal.ofReal h ∧ K.A₂ ω c x < K.A₁ ω x)

/-- **The contact mass** `J(h) = ∫ E Σ_p 1{E_p(h, c)} dc` (lattice.tex eq. `J` l.240–241;
aperture.tex
l.224). -/
noncomputable def contactMass (P : Measure (Config 1)) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | K.IsContact ω c h p}

end StripCompetition

end FPPLattice
