/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: NliOx, NliLp, Nli
module

public import LeanPool.Kepler.LP.StaticBridge.IdLists
public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Assembly.NliRest
public import LeanPool.Kepler.Nli.Assembly.NliTskCell3
public import LeanPool.Kepler.Nli.Certs.Backport3.Backport3PolyClose
public import LeanPool.Kepler.Nli.Certs.Backport3.W0Flat56Close
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CloseW2
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CloseW3
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.CloseAll230
public import LeanPool.Kepler.Nli.Certs.Slim.C549Close
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.IntervalClose
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.LpWhalesClose
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.W5bClose
public import LeanPool.Kepler.Text.Capstone
public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly
public import LeanPool.Kepler.Text.Packing.CountSpheres.Assembly
public import LeanPool.Kepler.Text.Packing.Ox3q1h.RealModel
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

/-! ### Section: `NliOx` -/

@[expose] public section

section
open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

theorem nliOx3q1h_n0_i0 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.060416) + 0.01764 + 0.045166 + 0.021777) * y1 +
  2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.113134) + (-0.198777) + (-0.306092)
  + (-0.259166)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i0
theorem nliOx3q1h_n1_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.060416) * y1 + 0.002372 * (y2
  + y3 + y5 + y6) + (-0.113134) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i0
theorem nliOx3q1h_n2_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + 0.01764 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.198777) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i0
theorem nliOx3q1h_n3_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + 0.045166 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.306092) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i0
theorem nliOx3q1h_n4_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.021777 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) +
  (-0.259166) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i0
theorem nliOx3q1h_n0_i1 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129699 + ((-0.060316) + 0.019214 + 0.021887 + 0.019214) * y1
  + 2 * (0.002264 + (-0.002264)) * y12 + 2 * ((-0.002264) + 0.002264) * y23 + 2 * (0.002264 +
  (-0.002264)) * y34 + 2 * ((-0.002264) + 0.002264) * y41 + ((-0.112116) + (-0.203309) + (-0.29619)
  + (-0.203309)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i1
theorem nliOx3q1h_n1_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.129699 * dihY y1 y2 y3 y4 y5 y6 + (-0.060316) * y1 + 0.002264 * (y2
  + y3 + y5 + y6) + (-0.112116) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i1
theorem nliOx3q1h_n2_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY
  y1 y2 y3 y4 y5 y6 + 0.019214 * y1 + (-0.002264) * (y2 + y3 + y5 + y6) + (-0.203309) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i1
theorem nliOx3q1h_n3_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.129699 * dihY y1 y2 y3 y4 y5 y6 + 0.021887 * y1 + 0.002264 * (y2 + y3 + y5 + y6) + (-0.29619) >
  0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i1
theorem nliOx3q1h_n4_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY
  y1 y2 y3 y4 y5 y6 + 0.019214 * y1 + (-0.002264) * (y2 + y3 + y5 + y6) + (-0.203309) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i1
theorem nliOx3q1h_n0_i2 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.060416) + 0.021777 + 0.045166 + 0.01764) * y1 +
  2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.113134) + (-0.259166) + (-0.306092)
  + (-0.198777)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i2
theorem nliOx3q1h_n1_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.060416) * y1 + 0.002372 * (y2
  + y3 + y5 + y6) + (-0.113134) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i2
theorem nliOx3q1h_n2_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.021777 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) +
  (-0.259166) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i2
theorem nliOx3q1h_n3_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + 0.045166 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.306092) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i2
theorem nliOx3q1h_n4_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + 0.01764 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.198777) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i2
theorem nliOx3q1h_n0_i3 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.114872) + (0.133539 + 0.148605 + 0.08743 + 0.148605) * y1 +
  2 * ((-0.080919) + 0.080919) * y12 + 2 * (0.080919 + (-0.080919)) * y23 + 2 * ((-0.080919) +
  0.080919) * y34 + 2 * (0.080919 + (-0.080919)) * y41 + (0.532524 + (-0.855148) + 0.593722 +
  (-0.855148)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i3
theorem nliOx3q1h_n1_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.133539 * y1 + (-0.080919) *
  (y2 + y3 + y5 + y6) + 0.532524 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i3
theorem nliOx3q1h_n2_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.855148) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i3
theorem nliOx3q1h_n3_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.593722 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i3
theorem nliOx3q1h_n4_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.855148) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i3
theorem nliOx3q1h_n0_i4 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.008732) + 0.072591 + 0.042651 + 0.055356) * y1
  + 2 * ((-0.024884) + 0.024884) * y12 + 2 * (0.024884 + (-0.024884)) * y23 + 2 * ((-0.024884) +
  0.024884) * y34 + 2 * (0.024884 + (-0.024884)) * y41 + (0.097156 + (-0.464803) + 0.008797 +
  (-0.458108)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i4
theorem nliOx3q1h_n1_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.008732) * y1 + (-0.024884) *
  (y2 + y3 + y5 + y6) + 0.097156 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i4
theorem nliOx3q1h_n2_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.024884 * (y2 + y3 + y5 + y6) + (-0.464803) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i4
theorem nliOx3q1h_n3_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.042651 * y1 + (-0.024884) * (y2 + y3 + y5 + y6) + 0.008797 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i4
theorem nliOx3q1h_n4_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + 0.024884 * (y2 + y3 + y5 + y6) + (-0.458108) >
  0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i4
theorem nliOx3q1h_n0_i5 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.029778) + 0.072591 + 0.055356 + 0.072591) * y1
  + 2 * ((-0.027449) + 0.027449) * y12 + 2 * (0.027449 + (-0.027449)) * y23 + 2 * ((-0.027449) +
  0.027449) * y34 + 2 * (0.027449 + (-0.027449)) * y41 + (0.170713 + (-0.485323) + (-0.039438) +
  (-0.485323)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i5
theorem nliOx3q1h_n1_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.029778) * y1 + (-0.027449) *
  (y2 + y3 + y5 + y6) + 0.170713 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i5
theorem nliOx3q1h_n2_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.027449 * (y2 + y3 + y5 + y6) + (-0.485323) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i5
theorem nliOx3q1h_n3_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + (-0.027449) * (y2 + y3 + y5 + y6) +
  (-0.039438) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i5
theorem nliOx3q1h_n4_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.027449 * (y2 + y3 + y5 + y6) + (-0.485323) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i5
theorem nliOx3q1h_n0_i6 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.008732) + 0.055356 + 0.072591 + 0.037947) * y1
  + 2 * (0.025458 + (-0.025458)) * y12 + 2 * ((-0.025458) + 0.025458) * y23 + 2 * (0.025458 +
  (-0.025458)) * y34 + 2 * ((-0.025458) + 0.025458) * y41 + ((-0.30558) + (-0.055371) + (-0.469389)
  + 0.025236) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i6
theorem nliOx3q1h_n1_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.008732) * y1 + 0.025458 * (y2
  + y3 + y5 + y6) + (-0.30558) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i6
theorem nliOx3q1h_n2_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + (-0.025458) * (y2 + y3 + y5 + y6) +
  (-0.055371) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i6
theorem nliOx3q1h_n3_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.025458 * (y2 + y3 + y5 + y6) + (-0.469389) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i6
theorem nliOx3q1h_n4_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.037947 * y1 + (-0.025458) * (y2 + y3 + y5 + y6) + 0.025236 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i6
theorem nliOx3q1h_n0_i7 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.114872) + (0.116669 + 0.08743 + 0.148605 + 0.08743) * y1 +
  2 * (0.080919 + (-0.080919)) * y12 + 2 * ((-0.080919) + 0.080919) * y23 + 2 * (0.080919 +
  (-0.080919)) * y34 + 2 * ((-0.080919) + 0.080919) * y41 + ((-0.7251449999999999) + 0.595546 +
  (-0.853324) + 0.595546) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i7
theorem nliOx3q1h_n1_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.116669 * y1 + 0.080919 * (y2
  + y3 + y5 + y6) + (-0.7251449999999999) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i7
theorem nliOx3q1h_n2_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.595546 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i7
theorem nliOx3q1h_n3_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.853324) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i7
theorem nliOx3q1h_n4_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) *
  dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.595546 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i7
theorem nliOx3q1h_n0_i8 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.09152) + 0.347659 + (-0.105208) + (-0.150931))
  * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.034749) + (-1.030425) + 0.072849 +
  0.176057) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i8
theorem nliOx3q1h_n1_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 /
  2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.09152) * y1 + 0.002372 * (y2 + y3 +
  y5 + y6) + (-0.034749) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i8
theorem nliOx3q1h_n2_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2
  * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1
  y2 y3 y4 y5 y6 + 0.347659 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-1.030425) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i8
theorem nliOx3q1h_n3_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2
  * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1
  y2 y3 y4 y5 y6 + (-0.105208) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.072849 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i8
theorem nliOx3q1h_n4_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.150931) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.176057 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i8
theorem nliOx3q1h_n0_i9 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + (0.340765 + (-0.094917) + (-0.150931) + (-0.094917))
  * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-1.124108) + 0.084866 + 0.138108 +
  0.084866) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i9
theorem nliOx3q1h_n1_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 /
  2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.340765 * y1 + 0.002372 * (y2 + y3 + y5
  + y6) + (-1.124108) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i9
theorem nliOx3q1h_n2_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2
  * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1
  y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i9
theorem nliOx3q1h_n3_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.150931) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.138108 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i9
theorem nliOx3q1h_n4_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2
  ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2
  * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1
  y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i9
theorem nliOx3q1h_n0_i10 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.09152) + 0.291645 + (-0.105208) + (-0.094917))
  * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 +
  (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.034749) + (-0.939234) + 0.072849 +
  0.084866) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i10
theorem nliOx3q1h_n1_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.09152) * y1 + 0.002372 * (y2 +
  y3 + y5 + y6) + (-0.034749) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i10
theorem nliOx3q1h_n2_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.291645 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) +
  (-0.939234) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i10
theorem nliOx3q1h_n3_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.105208) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.072849 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i10
theorem nliOx3q1h_n4_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i10
theorem nliOx3q1h_n0_i11 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + (0.290371 + (-0.070878) + (-0.097658) +
  (-0.121835)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 *
  (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-1.026581) + 0.033394 +
  0.050047 + 0.13571) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i11
theorem nliOx3q1h_n1_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.290371 * y1 + 0.003287 * (y2 +
  y3 + y5 + y6) + (-1.026581) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i11
theorem nliOx3q1h_n2_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i11
theorem nliOx3q1h_n3_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.097658) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.050047 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i11
theorem nliOx3q1h_n4_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.121835) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) +
  0.13571 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i11
theorem nliOx3q1h_n0_i12 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + (0.263591 + (-0.070878) + (-0.121835) +
  (-0.070878)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 *
  (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-0.957343) + 0.033394 +
  0.083125 + 0.033394) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i12
theorem nliOx3q1h_n1_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.263591 * y1 + 0.003287 * (y2 +
  y3 + y5 + y6) + (-0.957343) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i12
theorem nliOx3q1h_n2_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i12
theorem nliOx3q1h_n3_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.121835) * y1 + 0.003287 * (y2 + y3 + y5 + y6) +
  0.083125 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i12
theorem nliOx3q1h_n4_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) +
  0.033394 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i12
theorem nliOx3q1h_n0_i13 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + ((-0.066254) + 0.234791 + (-0.097658) +
  (-0.070878)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 *
  (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-0.104563) + (-0.786309) +
  0.050047 + 0.033394) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i13
theorem nliOx3q1h_n1_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.066254) * y1 + 0.003287 * (y2
  + y3 + y5 + y6) + (-0.104563) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i13
theorem nliOx3q1h_n2_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.234791 * y1 + (-0.003287) * (y2 + y3 + y5 + y6) +
  (-0.786309) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i13
theorem nliOx3q1h_n3_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.097658) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.050047 >
  0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i13
theorem nliOx3q1h_n4_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) +
  0.033394 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i13
theorem nliOx3q1h_n0_i14 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.127166 + ((-0.07331) + 0.23984 + (-0.096981) +
  (-0.069548)) * y1 + 2 * (0.003788 + (-0.003788)) * y12 + 2 * ((-0.003788) + 0.003788) * y23 + 2 *
  (0.003788 + (-0.003788)) * y34 + 2 * ((-0.003788) + 0.003788) * y41 + ((-0.105909) + (-0.767737) +
  0.04248 + 0.032155) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i14
theorem nliOx3q1h_n1_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
  (bump (y1 / 2) - bump (y4 / 2)) + 0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.07331) * y1 + 0.003788 *
  (y2 + y3 + y5 + y6) + (-0.105909) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i14
theorem nliOx3q1h_n2_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.127166 * dihY y1 y2 y3 y4 y5 y6 + 0.23984 * y1 + (-0.003788) * (y2 + y3 + y5 + y6) + (-0.767737)
  > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i14
theorem nliOx3q1h_n3_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.096981) * y1 + 0.003788 * (y2 + y3 + y5 + y6) + 0.04248 >
  0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i14
theorem nliOx3q1h_n4_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.069548) * y1 + (-0.003788) * (y2 + y3 + y5 + y6) +
  0.032155 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i14
theorem nliOx3q1h_n0_i15 : (∀ y1 y12 y23 y34 y41 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.126777 + ((-0.053069) + 0.196466 +
  (-0.093532) + (-0.049865)) * y1 + 2 * (0.003525 + (-0.003525)) * y12 + 2 * ((-0.003525) +
  0.003525) * y23 + 2 * (0.003525 + (-0.003525)) * y34 + 2 * ((-0.003525) + 0.003525) * y41 +
  ((-0.142652) + (-0.667227) + 0.035622 + (-0.022307)) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i15
theorem nliOx3q1h_n1_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 +
  hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.053069) *
  y1 + 0.003525 * (y2 + y3 + y5 + y6) + (-0.142652) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i15
theorem nliOx3q1h_n2_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + 0.196466 * y1 + (-0.003525) * (y2 + y3 + y5 +
  y6) + (-0.667227) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i15
theorem nliOx3q1h_n3_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.093532) * y1 + 0.003525 * (y2 + y3 + y5 +
  y6) + 0.035622 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i15
theorem nliOx3q1h_n4_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.049865) * y1 + (-0.003525) * (y2 + y3 +
  y5 + y6) + (-0.022307) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i15
theorem nliOx3q1h_n0_i16 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413)
  + (-0.014413) + (-0.02241)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) +
  0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 +
  ((-0.530637) + 0.594377 + (-0.377571) + 0.608509) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i16
theorem nliOx3q1h_n1_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤
  (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 +
  0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i16
theorem nliOx3q1h_n2_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i16
theorem nliOx3q1h_n3_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3
  + y5 + y6) + (-0.377571) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i16
theorem nliOx3q1h_n4_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i16
theorem nliOx3q1h_n0_i17 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413)
  + (-0.02241) + (-0.014413)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) +
  0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 +
  ((-0.530636) + 0.594377 + (-0.36344) + 0.594377) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i17
theorem nliOx3q1h_n1_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤
  (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 +
  0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530636) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i17
theorem nliOx3q1h_n2_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i17
theorem nliOx3q1h_n3_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.36344) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i17
theorem nliOx3q1h_n4_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i17
theorem nliOx3q1h_n0_i18 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.02241) +
  (-0.014413) + (-0.014413)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) +
  0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 +
  ((-0.530637) + 0.608509 + (-0.377571) + 0.594377) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i18
theorem nliOx3q1h_n1_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤
  (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 +
  0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i18
theorem nliOx3q1h_n2_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i18
theorem nliOx3q1h_n3_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3
  + y5 + y6) + (-0.377571) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i18
theorem nliOx3q1h_n4_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i18
theorem nliOx3q1h_n0_i19 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤
  y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.036939) + (0.050064
  + (-0.016688) + (-0.016688) + (-0.016688)) * y1 + 2 * ((-0.057593) + 0.057593) * y12 + 2 *
  (0.057593 + (-0.057593)) * y23 + 2 * ((-0.057593) + (-0.057593)) * y34 + 2 * ((-0.057593) +
  (-0.057593)) * y41 + (0.397884 + (-0.362427) + 0.559062 + 0.559062) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i19
theorem nliOx3q1h_n1_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤
  y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy
  y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.036939) * dihY y1 y2 y3 y4 y5
  y6 + 0.050064 * y1 + (-0.057593) * (y2 + y3 + y5 + y6) + 0.397884 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i19
theorem nliOx3q1h_n2_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  0.057593 * (y2 + y3 + y5 + y6) + (-0.362427) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i19
theorem nliOx3q1h_n3_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i19
theorem nliOx3q1h_n4_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i19
theorem nliOx3q1h_n0_i20 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.049823) + (0.047052 +
  (-0.015684) + (-0.015684) + (-0.015684)) * y1 + 2 * ((-0.061687) + 0.061687) * y12 + 2 * (0.061687
  + (-0.061687)) * y23 + 2 * ((-0.061687) + 0.061687) * y34 + 2 * (0.061687 + (-0.061687)) * y41 +
  (0.463622 + (-0.379191) + 0.607807 + (-0.379191)) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i20
theorem nliOx3q1h_n1_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (3 * h0 / 2 + 1 * hplus
  / 2) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.049823) * dihY y1
  y2 y3 y4 y5 y6 + 0.047052 * y1 + (-0.061687) * (y2 + y3 + y5 + y6) + 0.463622 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i20
theorem nliOx3q1h_n2_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + 0.061687 * (y2 +
  y3 + y5 + y6) + (-0.379191) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i20
theorem nliOx3q1h_n3_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + (-0.061687) * (y2
  + y3 + y5 + y6) + 0.607807 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i20
theorem nliOx3q1h_n4_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + 0.061687 * (y2 +
  y3 + y5 + y6) + (-0.379191) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i20
theorem nliOx3q1h_n0_i21 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.053582) + (0.049452 +
  (-0.013853) + (-0.020791) + (-0.013853)) * y1 + 2 * ((-0.06302) + 0.06302) * y12 + 2 * (0.06302 +
  (-0.06302)) * y23 + 2 * ((-0.06302) + (-0.062897)) * y34 + 2 * ((-0.062897) + (-0.06302)) * y41 +
  (0.475514 + (-0.389234) + 0.637132 + 0.618101) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i21
theorem nliOx3q1h_n1_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (3
  * h0 / 2 + 1 * hplus / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.053582) * dihY y1
  y2 y3 y4 y5 y6 + 0.049452 * y1 + (-0.06302) * (y2 + y3 + y5 + y6) + 0.475514 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i21
theorem nliOx3q1h_n2_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.013853) * y1 + 0.06302 * (y2 +
  y3 + y5 + y6) + (-0.389234) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i21
theorem nliOx3q1h_n3_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.020791) * y1 + (-0.06302) * (y2
  + y3 + y5 + y6) + 0.637132 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i21
theorem nliOx3q1h_n4_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.013853) * y1 + (-0.062897) * (y2
  + y3 + y5 + y6) + 0.618101 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i21
theorem nliOx3q1h_n0_i22 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.079693 + (-0.021495) + (-0.021495) +
  (-0.036704)) * y1 + 2 * (0.066241 + (-0.066241)) * y12 + 2 * ((-0.066241) + 0.066241) * y23 + 2 *
  (0.066241 + (-0.066241)) * y34 + 2 * ((-0.066241) + 0.066241) * y41 + ((-0.605497) + 0.685308 +
  (-0.374549) + 0.715304) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i22
theorem nliOx3q1h_n1_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.079693 * y1 + 0.066241 * (y2
  + y3 + y5 + y6) + (-0.605497) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i22
theorem nliOx3q1h_n2_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i22
theorem nliOx3q1h_n3_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.374549) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i22
theorem nliOx3q1h_n4_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus +
  1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.036704) * y1 + (-0.066241) * (y2 + y3 + y5 +
  y6) + 0.715304 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i22
theorem nliOx3q1h_n0_i23 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.028887 + (-0.021495) + 0.014102 +
  (-0.021495)) * y1 + 2 * (0.066241 + (-0.066241)) * y12 + 2 * ((-0.066241) + 0.066241) * y23 + 2 *
  (0.066241 + (-0.066241)) * y34 + 2 * ((-0.066241) + 0.066241) * y41 + ((-0.477466) + 0.685308 +
  (-0.472584) + 0.685308) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i23
theorem nliOx3q1h_n1_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.028887 * y1 + 0.066241 * (y2
  + y3 + y5 + y6) + (-0.477466) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i23
theorem nliOx3q1h_n2_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i23
theorem nliOx3q1h_n3_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus +
  1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.014102 * y1 + 0.066241 * (y2 + y3 + y5 + y6) +
  (-0.472584) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i23
theorem nliOx3q1h_n4_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) +
  0.685308 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i23
theorem nliOx3q1h_n0_i24 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.028887 + 0.014102 + (-0.021495) +
  (-0.021495)) * y1 + 2 * ((-0.066241) + 0.066241) * y12 + 2 * (0.066241 + (-0.066241)) * y23 + 2 *
  ((-0.066241) + 0.066241) * y34 + 2 * (0.066241 + (-0.066241)) * y41 + (0.582391 + (-0.472584) +
  0.685308 + (-0.374549)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i24
theorem nliOx3q1h_n1_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.028887 * y1 + (-0.066241) *
  (y2 + y3 + y5 + y6) + 0.582391 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i24
theorem nliOx3q1h_n2_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus +
  1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.014102 * y1 + 0.066241 * (y2 + y3 + y5 + y6) +
  (-0.472584) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i24
theorem nliOx3q1h_n3_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) +
  0.685308 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i24
theorem nliOx3q1h_n4_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + 0.066241 * (y2 + y3 + y5 + y6) +
  (-0.374549) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i24
theorem nliOx3q1h_n0_i25 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.070081) + (0.043025 + (-0.014342) +
  (-0.014342) + (-0.014342)) * y1 + 2 * (0.06775 + (-0.06775)) * y12 + 2 * ((-0.06775) + 0.06775) *
  y23 + 2 * (0.06775 + (-0.06775)) * y34 + 2 * ((-0.06775) + 0.06775) * y41 + ((-0.520998) +
  0.681778 + (-0.402228) + 0.681778) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i25
theorem nliOx3q1h_n1_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2
  * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + 0.043025 *
  y1 + 0.06775 * (y2 + y3 + y5 + y6) + (-0.520998) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i25
theorem nliOx3q1h_n2_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + (-0.06775) * (y2 + y3 +
  y5 + y6) + 0.681778 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i25
theorem nliOx3q1h_n3_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + 0.06775 * (y2 + y3 + y5
  + y6) + (-0.402228) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i25
theorem nliOx3q1h_n4_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 +
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + (-0.06775) * (y2 + y3 +
  y5 + y6) + 0.681778 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i25
theorem nliOx3q1h_n0_i26 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.079355 + (-0.023711) +
  (-0.023711) + (-0.031932)) * y1 + 2 * (0.068595 + (-0.068595)) * y12 + 2 * ((-0.068595) +
  0.068595) * y23 + 2 * (0.068595 + (-0.068595)) * y34 + 2 * ((-0.068595) + 0.068595) * y41 +
  ((-0.608613) + 0.719631 + (-0.37789) + 0.735738) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i26
theorem nliOx3q1h_n1_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 *
  hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.079355 *
  y1 + 0.068595 * (y2 + y3 + y5 + y6) + (-0.608613) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i26
theorem nliOx3q1h_n2_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2
  + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + (-0.068595) * (y2 + y3 + y5 +
  y6) + 0.719631 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i26
theorem nliOx3q1h_n3_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2
  + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + 0.068595 * (y2 + y3 + y5 +
  y6) + (-0.37789) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i26
theorem nliOx3q1h_n4_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 →
  y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 +
  (-0.068595) * (y2 + y3 + y5 + y6) + 0.735738 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i26
theorem nliOx3q1h_n0_i27 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.019702 + (-0.023711) +
  (-0.031932) + 0.035942) * y1 + 2 * ((-0.081204) + 0.081204) * y12 + 2 * (0.081204 + (-0.081204)) *
  y23 + 2 * ((-0.081204) + 0.081204) * y34 + 2 * (0.081204 + (-0.081204)) * y41 + (0.740105 +
  (-0.47876) + 0.836608 + (-0.629086)) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i27
theorem nliOx3q1h_n1_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 *
  hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.019702 *
  y1 + (-0.081204) * (y2 + y3 + y5 + y6) + 0.740105 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i27
theorem nliOx3q1h_n2_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2
  + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + 0.081204 * (y2 + y3 + y5 +
  y6) + (-0.47876) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i27
theorem nliOx3q1h_n3_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 →
  y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 +
  (-0.081204) * (y2 + y3 + y5 + y6) + 0.836608 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i27
theorem nliOx3q1h_n4_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.035942 * y1 + 0.081204 * (y2 + y3 + y5 + y6) +
  (-0.629086) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i27
theorem nliOx3q1h_n0_i28 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.019702 + (-0.031932) +
  (-0.023711) + 0.035942) * y1 + 2 * ((-0.068595) + 0.068595) * y12 + 2 * (0.068595 + (-0.068595)) *
  y23 + 2 * ((-0.068595) + 0.068595) * y34 + 2 * (0.068595 + (-0.068595)) * y41 + (0.639237 +
  (-0.361784) + 0.719631 + (-0.528217)) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i28
theorem nliOx3q1h_n1_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 *
  hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.019702 *
  y1 + (-0.068595) * (y2 + y3 + y5 + y6) + 0.639237 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i28
theorem nliOx3q1h_n2_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 →
  y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 +
  0.068595 * (y2 + y3 + y5 + y6) + (-0.361784) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i28
theorem nliOx3q1h_n3_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + (-0.068595) * (y2 + y3 + y5 +
  y6) + 0.719631 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i28
theorem nliOx3q1h_n4_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.035942 * y1 + 0.068595 * (y2 + y3 + y5 + y6) +
  (-0.528217) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i28
theorem nliOx3q1h_n0_i29 : (∀ y1 y12 y23 y34 y41 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤
  y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.090009) + (0.04151 +
  (-0.013837) + (-0.013837) + (-0.013837)) * y1 + 2 * (0.073665 + (-0.073665)) * y12 + 2 *
  ((-0.073665) + 0.073665) * y23 + 2 * (0.073665 + (-0.073665)) * y34 + 2 * ((-0.073665) + 0.073665)
  * y41 + ((-0.523458) + 0.755879 + (-0.422755) + 0.755879) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i29
theorem nliOx3q1h_n1_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 /
  2 + 3 * hplus / 2) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.090009) *
  dihY y1 y2 y3 y4 y5 y6 + 0.04151 * y1 + 0.073665 * (y2 + y3 + y5 + y6) + (-0.523458) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i29
theorem nliOx3q1h_n2_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 +
  (-0.073665) * (y2 + y3 + y5 + y6) + 0.755879 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i29
theorem nliOx3q1h_n3_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 +
  0.073665 * (y2 + y3 + y5 + y6) + (-0.422755) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i29
theorem nliOx3q1h_n4_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 *
  h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 +
  (-0.073665) * (y2 + y3 + y5 + y6) + 0.755879 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i29
theorem nliOx3q1h_n0_i30 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.17025) + (0.094709 + (-0.021455) +
  0.009749 + (-0.021455)) * y1 + 2 * (0.098535 + (-0.098535)) * y12 + 2 * ((-0.098535) + 0.098535) *
  y23 + 2 * (0.098535 + (-0.098535)) * y34 + 2 * ((-0.098535) + 0.098535) * y41 + ((-0.692034) +
  1.087114 + (-0.568591) + 1.087114) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i30
theorem nliOx3q1h_n1_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 / 2 + 3 * hplus / 2) ≤
  y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy
  y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.17025) * dihY y1 y2 y3 y4 y5
  y6 + 0.094709 * y1 + 0.098535 * (y2 + y3 + y5 + y6) + (-0.692034) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i30
theorem nliOx3q1h_n2_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + (-0.021455) * y1 + (-0.098535) * (y2 + y3 + y5 +
  y6) + 1.087114 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i30
theorem nliOx3q1h_n3_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.009749 * y1 + 0.098535 * (y2 + y3 + y5 + y6) +
  (-0.568591) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i30
theorem nliOx3q1h_n4_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus /
  4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + (-0.021455) * y1 + (-0.098535) * (y2 + y3 + y5 +
  y6) + 1.087114 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i30
theorem nliOx3q1h_n0_i31 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.172166) + (0.09973 + 0.014169 +
  (-0.017353) + 0.014169) * y1 + 2 * ((-0.099785) + 0.099785) * y12 + 2 * (0.099785 + (-0.099785)) *
  y23 + 2 * ((-0.099785) + 0.099785) * y34 + 2 * (0.099785 + (-0.099785)) * y41 + (0.882284 +
  (-0.586728) + 1.0903 + (-0.586728)) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i31
theorem nliOx3q1h_n1_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy
  y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.172166) * dihY y1 y2 y3 y4 y5
  y6 + 0.09973 * y1 + (-0.099785) * (y2 + y3 + y5 + y6) + 0.882284 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i31
theorem nliOx3q1h_n2_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.014169 * y1 + 0.099785 * (y2 + y3 + y5 + y6) +
  (-0.586728) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i31
theorem nliOx3q1h_n3_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + (-0.017353) * y1 + (-0.099785) * (y2 + y3 + y5 +
  y6) + 1.0903 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i31
theorem nliOx3q1h_n4_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus /
  2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4
  + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
  y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.014169 * y1 + 0.099785 * (y2 + y3 + y5 + y6) +
  (-0.586728) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i31
theorem nliOx3q1h_n0_i32 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.084789) + (0.039845 + (-0.013282) + (-0.013282) +
  (-0.013282)) * y1 + 2 * ((-0.071708) + (-0.071708)) * y12 + 2 * ((-0.071708) + (-0.071708)) * y23
  + 2 * ((-0.071708) + 0.071708) * y34 + 2 * (0.071708 + (-0.071708)) * y41 + (0.632521 + 0.731624 +
  0.731624 + (-0.415701)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i32
theorem nliOx3q1h_n1_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + 0.039845 * y1 + (-0.071708) *
  (y2 + y3 + y5 + y6) + 0.632521 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i32
theorem nliOx3q1h_n2_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + (-0.071708) * (y2 + y3 + y5 + y6) +
  0.731624 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i32
theorem nliOx3q1h_n3_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + (-0.071708) * (y2 + y3 + y5 + y6) +
  0.731624 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i32
theorem nliOx3q1h_n4_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2)
  ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + 0.071708 * (y2 + y3 + y5 + y6) +
  (-0.415701) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i32
theorem nliOx3q1h_n0_i33 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + 0.23854 + (-0.073933) + (-0.11227)) *
  y1 + 2 * ((-0.02292) + 0.02292) * y12 + 2 * (0.02292 + (-0.02292)) * y23 + 2 * ((-0.02292) +
  0.02292) * y34 + 2 * (0.02292 + (-0.02292)) * y41 + (0.191326 + (-0.867278) + 0.286871 +
  (-0.019974)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i33
theorem nliOx3q1h_n1_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + (-0.02292) *
  (y2 + y3 + y5 + y6) + 0.191326 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i33
theorem nliOx3q1h_n2_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.867278) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i33
theorem nliOx3q1h_n3_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i33
theorem nliOx3q1h_n4_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.019974)
  > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i33
theorem nliOx3q1h_n0_i34 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + 0.23854 + (-0.11227) + (-0.073933)) *
  y1 + 2 * (0.02292 + (-0.02292)) * y12 + 2 * ((-0.02292) + 0.02292) * y23 + 2 * (0.02292 +
  (-0.02292)) * y34 + 2 * ((-0.02292) + 0.02292) * y41 + ((-0.17539) + (-0.500562) + (-0.019974) +
  0.286871) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i34
theorem nliOx3q1h_n1_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + 0.02292 * (y2 +
  y3 + y5 + y6) + (-0.17539) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i34
theorem nliOx3q1h_n2_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + (-0.500562) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i34
theorem nliOx3q1h_n3_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.019974)
  > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i34
theorem nliOx3q1h_n4_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i34
theorem nliOx3q1h_n0_i35 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 →
  y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
  y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + (-0.11227) + 0.23854 + (-0.073933)) *
  y1 + 2 * (0.02292 + (-0.02292)) * y12 + 2 * ((-0.02292) + 0.02292) * y23 + 2 * (0.02292 +
  (-0.02292)) * y34 + 2 * ((-0.02292) + 0.02292) * y41 + ((-0.175391) + 0.346743 + (-0.867278) +
  0.286871) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i35
theorem nliOx3q1h_n1_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + 0.02292 * (y2 +
  y3 + y5 + y6) + (-0.175391) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i35
theorem nliOx3q1h_n2_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤
  y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.346743
  > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i35
theorem nliOx3q1h_n3_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.867278) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i35
theorem nliOx3q1h_n4_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY
  y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i35
theorem nliOx3q1h_n0_i36 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + (-0.06441) + 0.176245 +
  (-0.084906)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 *
  (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + 0.273568 +
  (-0.72849) + 0.3039) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i36
theorem nliOx3q1h_n1_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5
  → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
  (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742
  * (y2 + y3 + y5 + y6) + (-0.242815) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i36
theorem nliOx3q1h_n2_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
  dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i36
theorem nliOx3q1h_n3_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
  dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.72849) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i36
theorem nliOx3q1h_n4_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) +
  0.3039 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i36
theorem nliOx3q1h_n0_i37 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + 0.176245 + (-0.084906) +
  (-0.06441)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 *
  (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + (-0.348621) +
  (-0.075969) + 0.273568) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i37
theorem nliOx3q1h_n1_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5
  → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
  (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742
  * (y2 + y3 + y5 + y6) + (-0.242815) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i37
theorem nliOx3q1h_n2_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
  ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
  dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + (-0.348621) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i37
theorem nliOx3q1h_n3_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + 0.023742 * (y2 + y3 + y5 + y6) +
  (-0.075969) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i37
theorem nliOx3q1h_n4_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568
  > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i37
theorem nliOx3q1h_n0_i38 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤
  y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤
  y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + (-0.084906) + 0.176245 +
  (-0.06441)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 *
  (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + 0.3039 +
  (-0.72849) + 0.273568) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i38
theorem nliOx3q1h_n1_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5
  → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
  (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742
  * (y2 + y3 + y5 + y6) + (-0.242815) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i38
theorem nliOx3q1h_n2_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus
  + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) +
  0.3039 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i38
theorem nliOx3q1h_n3_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.062681 * dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.72849) >
  0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i38
theorem nliOx3q1h_n4_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2
  → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) →
  (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
  0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568
  > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i38
theorem nliOx3q1h_n0_i39 : (∀ y1 y12 y23 y34 y41 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 *
  hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.061714 + ((-0.014502) + 0.134266 +
  (-0.059882) + (-0.059882)) * y1 + 2 * ((-0.02407) + 0.02407) * y12 + 2 * (0.02407 + (-0.02407)) *
  y23 + 2 * ((-0.02407) + (-0.02407)) * y34 + 2 * ((-0.02407) + (-0.02407)) * y41 + (0.104941 +
  (-0.631477) + 0.261947 + 0.261947) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i39
theorem nliOx3q1h_n1_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2
  * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
  lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.014502) * y1
  + (-0.02407) * (y2 + y3 + y5 + y6) + 0.104941 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i39
theorem nliOx3q1h_n2_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + 0.134266 * y1 + 0.02407 * (y2 + y3 + y5 + y6)
  + (-0.631477) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i39
theorem nliOx3q1h_n3_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.059882) * y1 + (-0.02407) * (y2 + y3 + y5
  + y6) + 0.261947 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i39
theorem nliOx3q1h_n4_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 *
  hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus
  / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
  y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.059882) * y1 + (-0.02407) * (y2 + y3 + y5
  + y6) + 0.261947 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i39
theorem nliOx3q1h_n0_i40 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413)
  + (-0.014413) + (-0.02241)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) +
  0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 +
  ((-0.530637) + 0.594377 + (-0.377571) + 0.608509) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i40
theorem nliOx3q1h_n1_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4
  ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4
  y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237
  * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i40
theorem nliOx3q1h_n2_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i40
theorem nliOx3q1h_n3_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3
  + y5 + y6) + (-0.377571) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i40
theorem nliOx3q1h_n4_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i40
theorem nliOx3q1h_n0_i41 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413)
  + (-0.02241) + (-0.014413)) * y1 + 2 * ((-0.073427) + 0.073427) * y12 + 2 * (0.073427 +
  (-0.073427)) * y23 + 2 * ((-0.073427) + 0.073427) * y34 + 2 * (0.073427 + (-0.073427)) * y41 +
  (0.542756 + (-0.479016) + 0.709954 + (-0.479016)) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i41
theorem nliOx3q1h_n1_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4
  ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4
  y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237
  * y1 + (-0.073427) * (y2 + y3 + y5 + y6) + 0.542756 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i41
theorem nliOx3q1h_n2_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.073427 * (y2 + y3
  + y5 + y6) + (-0.479016) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i41
theorem nliOx3q1h_n3_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + (-0.073427) * (y2 + y3 + y5 + y6) + 0.709954 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i41
theorem nliOx3q1h_n4_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.073427 * (y2 + y3
  + y5 + y6) + (-0.479016) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i41
theorem nliOx3q1h_n0_i42 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.02241) +
  (-0.014413) + (-0.014413)) * y1 + 2 * ((-0.060747) + 0.060747) * y12 + 2 * (0.060747 +
  (-0.060747)) * y23 + 2 * ((-0.060747) + 0.060747) * y34 + 2 * (0.060747 + (-0.060747)) * y41 +
  (0.44131200000000004 + (-0.36344) + 0.594377 + (-0.377571)) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i42
theorem nliOx3q1h_n1_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4
  ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4
  y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237
  * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.44131200000000004 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i42
theorem nliOx3q1h_n2_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 /
  4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 *
  hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) *
  y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.36344) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i42
theorem nliOx3q1h_n3_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 +
  y3 + y5 + y6) + 0.594377 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i42
theorem nliOx3q1h_n4_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 *
  hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3
  + y5 + y6) + (-0.377571) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i42
theorem nliOx3q1h_n0_i43 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤
  y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.036939) + (0.050064
  + (-0.016688) + (-0.016688) + (-0.016688)) * y1 + 2 * (0.057593 + (-0.057593)) * y12 + 2 *
  ((-0.057593) + 0.057593) * y23 + 2 * (0.057593 + (-0.057593)) * y34 + 2 * ((-0.057593) + 0.057593)
  * y41 + ((-0.523604) + 0.559062 + (-0.362427) + 0.559062) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i43
theorem nliOx3q1h_n1_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 *
  hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.036939) * dihY y1
  y2 y3 y4 y5 y6 + 0.050064 * y1 + 0.057593 * (y2 + y3 + y5 + y6) + (-0.523604) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i43
theorem nliOx3q1h_n2_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i43
theorem nliOx3q1h_n3_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  0.057593 * (y2 + y3 + y5 + y6) + (-0.362427) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i43
theorem nliOx3q1h_n4_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 *
  h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 →
  y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) →
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 +
  (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i43
theorem nliOx3q1h_n0_i44 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤
  (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.177145) + (0.151334 + 0.041584 +
  0.00995 + 0.041584) * y1 + 2 * ((-0.103308) + 0.103308) * y12 + 2 * (0.103308 + (-0.103308)) * y23
  + 2 * ((-0.103308) + 0.103308) * y34 + 2 * (0.103308 + (-0.103308)) * y41 + (0.774954 +
  (-0.677721) + 1.057518 + (-0.677721)) < 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i44
theorem nliOx3q1h_n1_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4
  ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4
  y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 +
  0.151334 * y1 + (-0.103308) * (y2 + y3 + y5 + y6) + 0.774954 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i44
theorem nliOx3q1h_n2_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.041584 * y1 + 0.103308 * (y2 + y3
  + y5 + y6) + (-0.677721) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i44
theorem nliOx3q1h_n3_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.00995 * y1 + (-0.103308) * (y2 +
  y3 + y5 + y6) + 1.057518 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i44
theorem nliOx3q1h_n4_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 *
  hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 *
  hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
  y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.041584 * y1 + 0.103308 * (y2 + y3
  + y5 + y6) + (-0.677721) > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i44
theorem nliOx3q1h_n0_i45 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12
  → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41
  → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.121189) + (0.06473 + (-0.016252) + (-0.022099) +
  (-0.016252)) * y1 + 2 * ((-0.084657) + 0.084657) * y12 + 2 * (0.084657 + (-0.084657)) * y23 + 2 *
  ((-0.084657) + 0.084657) * y34 + 2 * (0.084657 + (-0.084657)) * y41 + (0.741383 + (-0.45858) +
  0.911046 + (-0.45858)) < 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n0_i45
theorem nliOx3q1h_n1_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 →
  y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
  (y1 / 2) - bump (y4 / 2)) + (-0.121189) * dihY y1 y2 y3 y4 y5 y6 + 0.06473 * y1 + (-0.084657) *
  (y2 + y3 + y5 + y6) + 0.741383 > 0) := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n1_i45
theorem nliOx3q1h_n2_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.016252) * y1 + 0.084657 * (y2 + y3 + y5 + y6) + (-0.45858) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n2_i45
theorem nliOx3q1h_n3_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.022099) * y1 + (-0.084657) * (y2 + y3 + y5 + y6) + 0.911046 > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n3_i45
theorem nliOx3q1h_n4_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 →
  y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤
  (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) *
  dihY y1 y2 y3 y4 y5 y6 + (-0.016252) * y1 + 0.084657 * (y2 + y3 + y5 + y6) + (-0.45858) > 0) :=
  Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h_n4_i45

theorem nliOx3q1h : ox3q1hP25 := Kepler.Nli.OxCompact.Masters.CloseAll230.nliOx3q1h

end Kepler.Assembly
end

/-! ### Section: `NliLp` -/
section
open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-! #### Component 4/6 `LpIneqs` (127 entries; `the_main_statement.hl:29-45`) -/

/-! Per-ID decomposition of Component 4/6 `nliLpIneqs` (127 inequalities).
Each entry proves `CertifiedIneqHolds "<id>"` (= `lpIneqProp`, matching the 127-key
`lpIneqTable` in `LpIneqProps.lean`; `lpIneqs_domain_covered` guarantees the fallback
branch is unreachable on the LP domain). Entries follow the order of `lpIneqsIds`
(`IdLists.lean`), including the 28 IDs shared with `kcblrqc`. -/
/--
lpIneqTable key "`id'" (lpIneqsIDs [0]).
-/
theorem nliLp_6184614449 : CertifiedIneqHolds "6184614449" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "6184614449" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_6184614449_proved y1 y2 y3 y4 y5 y6 h1.1
    h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/--
lpIneqTable key "`id'" (lpIneqsIDs [5]).
-/
theorem nliLp_3137600529 : CertifiedIneqHolds "3137600529" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3137600529

/--
lpIneqTable key "`id'" (lpIneqsIDs [6]).
-/
theorem nliLp_6284721194 : CertifiedIneqHolds "6284721194" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6284721194

/--
lpIneqTable key "`id'" (lpIneqsIDs [8]).
-/
theorem nliLp_6725783616 : CertifiedIneqHolds "6725783616" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6725783616

/--
lpIneqTable key "`id'" (lpIneqsIDs [11]).
-/
theorem nliLp_5943578801 : CertifiedIneqHolds "5943578801" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_5943578801

/--
lpIneqTable key "`id'" (lpIneqsIDs [13]).
-/
theorem nliLp_4306175952 : CertifiedIneqHolds "4306175952" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_4306175952

/--
lpIneqTable key "`id'" (lpIneqsIDs [15]).
-/
theorem nliLp_6410081357 : CertifiedIneqHolds "6410081357" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_6410081357

/--
lpIneqTable key "`id'" (lpIneqsIDs [16]).
-/
theorem nliLp_7316455966 : CertifiedIneqHolds "7316455966" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7316455966

/--
lpIneqTable key "`id'" (lpIneqsIDs [18]).
-/
theorem nliLp_5756588587 : CertifiedIneqHolds "5756588587" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_5756588587

/--
lpIneqTable key "`id'" (lpIneqsIDs [20]).
-/
theorem nliLp_9641946727 : CertifiedIneqHolds "9641946727" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9641946727

/--
lpIneqTable key "`id'" (lpIneqsIDs [21]).
-/
theorem nliLp_2390583444 : CertifiedIneqHolds "2390583444" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_2390583444

/--
lpIneqTable key "`id'" (lpIneqsIDs [22]).
-/
theorem nliLp_7291663656 : CertifiedIneqHolds "7291663656" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_7291663656

/--
lpIneqTable key "`id'" (lpIneqsIDs [23]).
-/
theorem nliLp_6987934000 : CertifiedIneqHolds "6987934000" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_6987934000

/--
lpIneqTable key "`id'" (lpIneqsIDs [26]).
-/
theorem nliLp_4750199435 : CertifiedIneqHolds "4750199435" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_4750199435

/--
lpIneqTable key "`id'" (lpIneqsIDs [27]).
-/
theorem nliLp_1894886027 : CertifiedIneqHolds "1894886027" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_1894886027

/--
lpIneqTable key "`id'" (lpIneqsIDs [28]).
-/
theorem nliLp_5835568093 : CertifiedIneqHolds "5835568093" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_5835568093

/--
lpIneqTable key "`id'" (lpIneqsIDs[30]).
-/
theorem nliLp_7409690040 : CertifiedIneqHolds "7409690040" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7409690040

/--
lpIneqTable key "`id'" (lpIneqsIDs [34]).
-/
theorem nliLp_3872614111 : CertifiedIneqHolds "3872614111" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3872614111

/--
lpIneqTable key "`id'" (lpIneqsIDs [36]).
-/
theorem nliLp_1284543870 : CertifiedIneqHolds "1284543870" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_1284543870

/--
lpIneqTable key "`id'" (lpIneqsIDs [41]).
-/
theorem nliLp_3636849632 : CertifiedIneqHolds "3636849632" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_3636849632

/--
lpIneqTable key "`id'" (lpIneqsIDs [42]).
-/
theorem nliLp_6836427086 : CertifiedIneqHolds "6836427086" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6836427086

/--
lpIneqTable key "`id'" (lpIneqsIDs [46]).
-/
theorem nliLp_181212899_3 : CertifiedIneqHolds "181212899 3" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "181212899 3" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.lpW0Flat56_181212899_3

/--
lpIneqTable key "`id'" (lpIneqsIDs [47]).
-/
theorem nliLp_181212899_2 : CertifiedIneqHolds "181212899 2" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "181212899 2" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h := nliLp_181212899_3 y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5
  simpa [Kepler.Text.dihY_sym23P25] using h

/--
lpIneqTable key "`id'" (lpIneqsIDs [48]).
-/
theorem nliLp_181212899_1 : CertifiedIneqHolds "181212899 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "181212899 1" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.lpW0Flat56_181212899_1

/--
lpIneqTable key "`id'" (lpIneqsIDs [49]).
-/
theorem nliLp_181212899_0 : CertifiedIneqHolds "181212899 0" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "181212899 0" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h := nliLp_181212899_1 y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5
  simpa [Kepler.Text.dihY_sym23P25] using h

/--
lpIneqTable key "`id'" (lpIneqsIDs [52]).
-/
theorem nliLp_4491491732 : CertifiedIneqHolds "4491491732" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_4491491732

/--
lpIneqTable key "`id'" (lpIneqsIDs [53]).
-/
theorem nliLp_1550635295 : CertifiedIneqHolds "1550635295" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_1550635295

/--
lpIneqTable key "`id'" (lpIneqsIDs [54]).
-/
theorem nliLp_9229542852 : CertifiedIneqHolds "9229542852" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_9229542852

/--
lpIneqTable key "`id'" (lpIneqsIDs [55]).
-/
theorem nliLp_1085358243 : CertifiedIneqHolds "1085358243" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_1085358243

/--
lpIneqTable key "`id'" (lpIneqsIDs [58]).
-/
theorem nliLp_7863247282 : CertifiedIneqHolds "7863247282" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7863247282

/--
lpIneqTable key "`id'" (lpIneqsIDs [59]).
-/
theorem nliLp_1642527039 : CertifiedIneqHolds "1642527039" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_1642527039

/--
lpIneqTable key "`id'" (lpIneqsIDs [68]).
-/
theorem nliLp_5760733457 : CertifiedIneqHolds "5760733457" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_5760733457

/--
lpIneqTable key "`id'" (lpIneqsIDs [69]).
-/
theorem nliLp_8082208587 : CertifiedIneqHolds "8082208587" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_8082208587

/--
lpIneqTable key "`id'" (lpIneqsIDs [71]).
-/
theorem nliLp_9251360200 : CertifiedIneqHolds "9251360200" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_9251360200

/--
lpIneqTable key "`id'" (lpIneqsIDs [72]).
-/
theorem nliLp_5000076558 : CertifiedIneqHolds "5000076558" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_5000076558

/--
lpIneqTable key "`id'" (lpIneqsIDs [73]).
-/
theorem nliLp_9922699028 : CertifiedIneqHolds "9922699028" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_9922699028

/--
lpIneqTable key "`id'" (lpIneqsIDs [74]).
-/
theorem nliLp_3318775219 : CertifiedIneqHolds "3318775219" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_3318775219

/--
lpIneqTable key "`id'" (lpIneqsIDs [75]).
-/
theorem nliLp_8248508703 : CertifiedIneqHolds "8248508703" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_8248508703

/--
lpIneqTable key "`id'" (lpIneqsIDs [76]).
-/
theorem nliLp_6988401556 : CertifiedIneqHolds "6988401556" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_6988401556

/--
lpIneqTable key "`id'" (lpIneqsIDs [77]).
-/
theorem nliLp_9995621667 : CertifiedIneqHolds "9995621667" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_9995621667

/--
lpIneqTable key "`id'" (lpIneqsIDs [78]).
-/
theorem nliLp_9414951439 : CertifiedIneqHolds "9414951439" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9414951439

/--
lpIneqTable key "`id'" (lpIneqsIDs [79]).
-/
theorem nliLp_3020140039 : CertifiedIneqHolds "3020140039" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_3020140039

/--
lpIneqTable key "`id'" (lpIneqsIDs [80]).
-/
theorem nliLp_5957966880 : CertifiedIneqHolds "5957966880" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_5957966880

/--
lpIneqTable key "`id'" (lpIneqsIDs [81]).
-/
theorem nliLp_3526497018 : CertifiedIneqHolds "3526497018" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3526497018

/--
lpIneqTable key "`id'" (lpIneqsIDs [82]).
-/
theorem nliLp_4047599236 : CertifiedIneqHolds "4047599236" :=
  Kepler.Nli.LpCompact.W3.CloseW3.nliLp_4047599236

/--
lpIneqTable key "`id'" (lpIneqsIDs [84]).
-/
theorem nliLp_7394240696 : CertifiedIneqHolds "7394240696" :=
  Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7394240696

/--
lpIneqTable key "`id'" (lpIneqsIDs [85]).
-/
theorem nliLp_1395142356 : CertifiedIneqHolds "1395142356" :=
  Kepler.Nli.LpCompact.CloseW1.nliLp_1395142356

/--
lpIneqTable key "`id'" (lpIneqsIDs [86]).
-/
theorem nliLp_4667071578 : CertifiedIneqHolds "4667071578" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "4667071578" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.lpW0Flat56_4667071578

/--
lpIneqTable key "`id'" (lpIneqsIDs [87]).
-/
theorem nliLp_8519146937 : CertifiedIneqHolds "8519146937" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "8519146937" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP8519146937_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [88]).
-/
theorem nliLp_3296257235 : CertifiedIneqHolds "3296257235" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "3296257235" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP3296257235_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [89]).
-/
theorem nliLp_5490182221 : CertifiedIneqHolds "5490182221" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "5490182221" ∈ lpIneqIds)]
  exact Kepler.Nli.Slim.C549Bridge.c549_bank_bridge_089
    Kepler.Nli.Slim.C549Close.hleaf549

/--
lpIneqTable key "`id'" (lpIneqsIDs [90]).
-/
theorem nliLp_5735387903 : CertifiedIneqHolds "5735387903" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "5735387903" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.Backport3PolyClose.lpStmt_5735387903

/--
lpIneqTable key "`id'" (lpIneqsIDs [98]).
-/
theorem nliLp_3862621143_side : CertifiedIneqHolds "3862621143 side" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "3862621143 side" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.lpW0Flat56_3862621143_side

/--
lpIneqTable key "`id'" (lpIneqsIDs [99]).
-/
theorem nliLp_8293089898 : CertifiedIneqHolds "8293089898" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_8293089898

/--
lpIneqTable key "`id'" (lpIneqsIDs [100]).
-/
theorem nliLp_2513405547 : CertifiedIneqHolds "2513405547" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_2513405547

/--
lpIneqTable key "`id'" (lpIneqsIDs [101]).
-/
theorem nliLp_6404645741 : CertifiedIneqHolds "6404645741" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_6404645741

/--
lpIneqTable key "`id'" (lpIneqsIDs [102]).
-/
theorem nliLp_1968758929 : CertifiedIneqHolds "1968758929" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_1968758929

/--
lpIneqTable key "`id'" (lpIneqsIDs [103]).
-/
theorem nliLp_6723997360 : CertifiedIneqHolds "6723997360" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_6723997360

/--
lpIneqTable key "`id'" (lpIneqsIDs [104]).
-/
theorem nliLp_3253650737 : CertifiedIneqHolds "3253650737" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "3253650737" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP3253650737_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [105]).
-/
theorem nliLp_8425800388 : CertifiedIneqHolds "8425800388" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "8425800388" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP8425800388_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [108]).
-/
theorem nliLp_2608321088x : CertifiedIneqHolds "2608321088x" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_2608321088x

/--
lpIneqTable key "`id'" (lpIneqsIDs [109]).
-/
theorem nliLp_1611600345x : CertifiedIneqHolds "1611600345x" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "1611600345x" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP1611600345x_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [111]).
-/
theorem nliLp_3508342905 : CertifiedIneqHolds "3508342905" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_3508342905

/--
lpIneqTable key "`id'" (lpIneqsIDs [112]).
-/
theorem nliLp_5429228381 : CertifiedIneqHolds "5429228381" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "5429228381" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP5429228381_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [113]).
-/
theorem nliLp_9893763499 : CertifiedIneqHolds "9893763499" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "9893763499" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP9893763499_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [114]).
-/
theorem nliLp_8384429938 : CertifiedIneqHolds "8384429938" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "8384429938" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP8384429938_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [115]).
-/
theorem nliLp_6078657299 : CertifiedIneqHolds "6078657299" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "6078657299" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP6078657299_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [122]).
-/
theorem nliLp_3287695934 : CertifiedIneqHolds "3287695934" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "3287695934" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP3287695934_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [123]).
-/
theorem nliLp_2570626711 : CertifiedIneqHolds "2570626711" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "2570626711" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP2570626711_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [124]).
-/
theorem nliLp_4652969746_2 : CertifiedIneqHolds "4652969746 2" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "4652969746 2" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP4652969746_2_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [125]).
-/
theorem nliLp_4652969746_1 : CertifiedIneqHolds "4652969746 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "4652969746 1" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP4652969746_1_proved

/--
lpIneqTable key "`id'" (lpIneqsIDs [126]).
-/
theorem nliLp_JNTEFVP_1 : CertifiedIneqHolds "JNTEFVP 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [ite_eq_left (by decide : "JNTEFVP 1" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.IntervalClose.nliLp_JNTEFVP_1_proved

/--
Form of registration of the mass of the HOL `lp_ineqs` interface 4:`AllCertified idsLpIneqs`
(`idsLpIneqs = lpIneqsIds`, 127; `LpIneqProps.lpIneqTable` id
Expands to ineq.hl. Asset status: ** real but not confirmed** - 127 are all G4
Certificate-level obligations (which are neither empty quantification nor `else True` return).
Degraded line: ** Should not ** be closed by any down branch; this place may be occupied only by
Article 127 Article by Article
Flyspeck references: `False`, `lpIneqs_domain_covered`.
- NEDS: 127 Article by Article G4 Certificate (`nliLpIneqsIds` remains the side of the list of the
same obligation).
-/
theorem nliLpIneqs : LpIneqs := by
  intro id hid
  unfold idsLpIneqs lpIneqsIds at hid
  simp only [List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact nliLp_6184614449
  rcases hid with rfl | hid
  · exact nliLp_3137600529
  rcases hid with rfl | hid
  · exact nliLp_6284721194
  rcases hid with rfl | hid
  · exact nliLp_6725783616
  rcases hid with rfl | hid
  · exact nliLp_5943578801
  rcases hid with rfl | hid
  · exact nliLp_4306175952
  rcases hid with rfl | hid
  · exact nliLp_6410081357
  rcases hid with rfl | hid
  · exact nliLp_7316455966
  rcases hid with rfl | hid
  · exact nliLp_5756588587
  rcases hid with rfl | hid
  · exact nliLp_9641946727
  rcases hid with rfl | hid
  · exact nliLp_2390583444
  rcases hid with rfl | hid
  · exact nliLp_7291663656
  rcases hid with rfl | hid
  · exact nliLp_6987934000
  rcases hid with rfl | hid
  · exact nliLp_4750199435
  rcases hid with rfl | hid
  · exact nliLp_1894886027
  rcases hid with rfl | hid
  · exact nliLp_5835568093
  rcases hid with rfl | hid
  · exact nliLp_7409690040
  rcases hid with rfl | hid
  · exact nliLp_3872614111
  rcases hid with rfl | hid
  · exact nliLp_1284543870
  rcases hid with rfl | hid
  · exact nliLp_3636849632
  rcases hid with rfl | hid
  · exact nliLp_6836427086
  rcases hid with rfl | hid
  · exact nliLp_181212899_3
  rcases hid with rfl | hid
  · exact nliLp_181212899_2
  rcases hid with rfl | hid
  · exact nliLp_181212899_1
  rcases hid with rfl | hid
  · exact nliLp_181212899_0
  rcases hid with rfl | hid
  · exact nliLp_4491491732
  rcases hid with rfl | hid
  · exact nliLp_1550635295
  rcases hid with rfl | hid
  · exact nliLp_9229542852
  rcases hid with rfl | hid
  · exact nliLp_1085358243
  rcases hid with rfl | hid
  · exact nliLp_7863247282
  rcases hid with rfl | hid
  · exact nliLp_1642527039
  rcases hid with rfl | hid
  · exact nliLp_5760733457
  rcases hid with rfl | hid
  · exact nliLp_8082208587
  rcases hid with rfl | hid
  · exact nliLp_9251360200
  rcases hid with rfl | hid
  · exact nliLp_5000076558
  rcases hid with rfl | hid
  · exact nliLp_9922699028
  rcases hid with rfl | hid
  · exact nliLp_3318775219
  rcases hid with rfl | hid
  · exact nliLp_8248508703
  rcases hid with rfl | hid
  · exact nliLp_6988401556
  rcases hid with rfl | hid
  · exact nliLp_9995621667
  rcases hid with rfl | hid
  · exact nliLp_9414951439
  rcases hid with rfl | hid
  · exact nliLp_3020140039
  rcases hid with rfl | hid
  · exact nliLp_5957966880
  rcases hid with rfl | hid
  · exact nliLp_3526497018
  rcases hid with rfl | hid
  · exact nliLp_4047599236
  rcases hid with rfl | hid
  · exact nliLp_7394240696
  rcases hid with rfl | hid
  · exact nliLp_1395142356
  rcases hid with rfl | hid
  · exact nliLp_4667071578
  rcases hid with rfl | hid
  · exact nliLp_8519146937
  rcases hid with rfl | hid
  · exact nliLp_3296257235
  rcases hid with rfl | hid
  · exact nliLp_5490182221
  rcases hid with rfl | hid
  · exact nliLp_5735387903
  rcases hid with rfl | hid
  · exact nliLp_3862621143_side
  rcases hid with rfl | hid
  · exact nliLp_8293089898
  rcases hid with rfl | hid
  · exact nliLp_2513405547
  rcases hid with rfl | hid
  · exact nliLp_6404645741
  rcases hid with rfl | hid
  · exact nliLp_1968758929
  rcases hid with rfl | hid
  · exact nliLp_6723997360
  rcases hid with rfl | hid
  · exact nliLp_3253650737
  rcases hid with rfl | hid
  · exact nliLp_8425800388
  rcases hid with rfl | hid
  · exact nliLp_2608321088x
  rcases hid with rfl | hid
  · exact nliLp_1611600345x
  rcases hid with rfl | hid
  · exact nliLp_3508342905
  rcases hid with rfl | hid
  · exact nliLp_5429228381
  rcases hid with rfl | hid
  · exact nliLp_9893763499
  rcases hid with rfl | hid
  · exact nliLp_8384429938
  rcases hid with rfl | hid
  · exact nliLp_6078657299
  rcases hid with rfl | hid
  · exact nliLp_3287695934
  rcases hid with rfl | hid
  · exact nliLp_2570626711
  rcases hid with rfl | hid
  · exact nliLp_4652969746_2
  rcases hid with rfl | hid
  · exact nliLp_4652969746_1
  rcases hid with rfl | hid
  · exact nliLp_JNTEFVP_1
  cases hid

/--
**LP Defined Field Overwrite (`certLookupDomain` LP Snippet)**: Each id of `idsLpIneqs`
Both hit the check-up of the `CertifiedIneqHolds`'s `False` return to an inconvenient amount.
Truth card (dependent on `LpIneqProps.lpIneqLookup_isSome_of_mem_lpIneqsIds`,
`#print axioms` = Standard 3 Justice.
-/
theorem lpIneqs_domain_covered {id : String} (h : id ∈ idsLpIneqs) :
    (lpIneqLookup id).isSome :=
  lpIneqLookup_isSome_of_mem_lpIneqsIds h

/--
The semantic form that is covered: the `CertifiedIneqHolds` on the LP list is the letter of the
registration form.
-/
theorem certifiedIneqHolds_eq_table_of_mem {id : String} (h : id ∈ idsLpIneqs) :
    ∃ q ∈ lpIneqTable, q.1 = id ∧ CertifiedIneqHolds id = q.2 :=
  lpIneqProp_eq_of_mem h

/--
Flyspeck references: `"6170936724"`.
Exceptionally, removed quads, 127, IdLists.lean: 484-611).
Asset status: Mixed - in the library G4 certificate `3253650737` / `2570626711` / `5490182221`;
The pilot case `3397113841`'s **-points were reconciled (2026-11-06 lp-registry drive)**:
Flyspeck references: `ineq.hl:2055`, `skip { … }`, `add`.
`!Ineq.ineqs` and not the `lp_ineqs` - its Lp_aux/Tablelp label is therefore not valid;
`lpIneqProp` only keeps it as a historical pilot key (`certifiedIneqHoldsPilotCase`) outside the LP
list.
-- NEDS: 127 line-by-line + certificates; 337713841 to be reconciled; most entries in the list to be
-- reconciled
92 prep family repainting.
-/
theorem nliLpIneqsIds : AllCertified lpIneqsIds := nliLpIneqs

end Kepler.Assembly
end

/-! ### Section: `Nli` -/
section
open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/--
Centrifugal skeleton 1: Hol `pack_nonlinear_non_ox3q1h` (merge_ineq.hl:118-122) Quantification
matrix.
-/
theorem nliPackNonlinearNonOx3q1h : pack_nonlinear_non_ox3q1h :=
  ⟨nliCell3Bank, nliTskBank, nliGrkBank, nliPackNonlinearRest⟩

/-! #### Component 5/5 `PackIneqDefA` (5 entries; `YSSKQOY.hl:24-28`) -/

/--
Centrifugal skeletons 5: Hol `pack_ineq_def_a` interface mass (all three components are in the
library authentication, pure connection).
-/
theorem nliPackIneqDefA : PackIneqDefA :=
  ⟨⟨nliRest6096597438b, nliRest6096597438a⟩,
    Kepler.Nli.Tier1Diet.IntervalClose.packIneqAWAZLDCD_proved,
    ⟨nliRest1965189142a, nliRest1965189142x34⟩⟩

/--
The registration form side of the `kcblrqcIneqDefIds ⊆ idsLpIneqs` projection.
-/
theorem nliKcblrqcIneqDefIds : AllCertified kcblrqcIneqDefIds := fun id hid =>
  nliLpIneqs id (by
    have hsub : ∀ s ∈ kcblrqcIneqDefIds, s ∈ idsLpIneqs := by decide
    exact hsub id hid)

end Kepler.Assembly
end
