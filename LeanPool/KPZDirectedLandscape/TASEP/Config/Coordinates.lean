/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Int.Init
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Probability.ConditionalProbability

/-!
# Finite TASEP coordinates

Following Matetski–Quastel–Remenik §2, labels increase from right to left.
A prefix reads the coordinates in that same order, including its last label.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- A configuration of `N` particles with strictly decreasing integer positions. -/
abbrev Config (N : ℕ) := {x : Fin N → ℤ // StrictAnti x}

open Classical in
/-- The coordinates from the rightmost particle through label `n`, inclusive. -/
def particlePrefix {N : ℕ} (y : Config N) (n : Fin N) : List ℤ :=
  List.ofFn (fun k : Fin (n.val + 1) => y.val ⟨k.val, by omega⟩)

open Classical in
theorem particlePrefix_get {N : ℕ} (y : Config N) (n : Fin N) (j : ℕ)
    (hj : j ≤ n.val) :
    (particlePrefix y n)[j]? = some (y.val ⟨j, by omega⟩) := by
  have hlen : j < (particlePrefix y n).length := by
    simpa only [particlePrefix, List.length_ofFn] using Nat.lt_succ_of_le hj
  rw [List.getElem?_eq_getElem hlen]
  simp only [particlePrefix, List.getElem_ofFn]

end KPZDirectedLandscape.TASEP
