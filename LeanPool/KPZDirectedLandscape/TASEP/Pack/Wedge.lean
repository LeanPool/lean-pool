/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.Notation

/-!
# Reflected wedge peaks

The rightmost peak is at the origin. The spatial floor uses the mesh
of Matetski–Quastel–Remenik (3.1), and the height floor matches the parity
at each rounded peak.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- A nonempty one-sided wedge, indexed in increasing order of reflection time. -/
structure PackedWedge (k : ℕ) where
  /-- The ordered observation times indexing the packed wedge. -/
  time : Fin (k + 1) → ℝ
  time_nonneg : ∀ i, 0 ≤ time i
  time_strictMono : StrictMono time
  /-- The height of the wedge at each of its specified times. -/
  height : Fin (k + 1) → ℝ

open Classical in
/-- The subtype of strictly positive real parameters. -/
abbrev Positive := Set.Ioi (0 : ℝ)

open Classical in
/-- The rounded location of a reflected peak, relative to the rightmost peak. -/
noncomputable def latticePeak {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (i : Fin (k + 1)) : ℤ :=
  ⌊2 * (h.time 0 - h.time i) / ε.val⌋

open Classical in
/-- Round the unscaled height down to an integer of the peak's spatial parity. -/
noncomputable def latticePeakHeight {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (i : Fin (k + 1)) : ℤ :=
  let c := latticePeak h ε i
  2 * ⌊(h.height i / Real.sqrt ε.val - c) / 2⌋ + c

open Classical in
theorem latticePeak_zero {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    latticePeak h ε 0 = 0 := by
  simp only [latticePeak, sub_self, mul_zero, zero_div, Int.floor_zero]

open Classical in
theorem latticePeak_antitone {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    Antitone (latticePeak h ε) := by
  intro i j hij
  have hε : 0 < ε.val := ε.property
  unfold latticePeak
  exact Int.floor_mono <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (h.time_strictMono.monotone hij) _) (by norm_num))
    hε.le

open Classical in
theorem latticePeak_last_le {k : ℕ} (h : PackedWedge k) (ε : Positive) (i : Fin (k + 1)) :
    latticePeak h ε (Fin.last k) ≤ latticePeak h ε i :=
  latticePeak_antitone h ε (Fin.le_last i)

open Classical in
theorem latticePeak_nonpos {k : ℕ} (h : PackedWedge k) (ε : Positive) (i : Fin (k + 1)) :
    latticePeak h ε i ≤ 0 :=
  (latticePeak_antitone h ε (Fin.zero_le i)).trans_eq (latticePeak_zero h ε)

end KPZDirectedLandscape.TASEP
