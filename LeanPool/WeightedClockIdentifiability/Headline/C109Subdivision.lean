/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact forward and backward elimination for a marked subdivision in
C109 Appendix B.2. The forward and reverse rates `a, b` here already include
the retained control multiplier. -/

@[expose] public section

namespace C109Subdivision

/-- The transient mass (or forced solve component when the source is nonzero). -/
noncomputable def middle (ε a b u v source : ℝ) : ℝ :=
  (ε * u + ε ^ 2 * b * v + ε ^ 2 * source) / (1 + ε * a)

/-- The transient backward coordinate in Appendix B.2. -/
noncomputable def backward (ε a u v : ℝ) : ℝ :=
  (u + ε * a * v + ε ^ 2) / (1 + ε * a)

/-- The displayed transient row equation follows from its solved component. -/
theorem middle_equation (ε a b u v source : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0) :
    (ε⁻¹ ^ 2 + a / ε) * middle ε a b u v source = u / ε + b * v + source := by
  unfold middle
  field_simp

/-- Both physical edge currents agree on a stationary solve, and the eliminated
edge has the two effective rates in (B6). -/
theorem stationary_subdivision (ε a b u v : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0) :
    u / ε - ε⁻¹ ^ 2 * middle ε a b u v 0 = (a * u - b * v) / (1 + ε * a) ∧
    (a / ε) * middle ε a b u v 0 - b * v = (a * u - b * v) / (1 + ε * a) := by
  have hd' : 1 + a * ε ≠ 0 := by simpa only [mul_comm a ε] using hd
  unfold middle
  constructor <;> field_simp [hε, hd, hd'] <;> ring

/-- The right-hand side passed to the two original coordinates after the
transient coordinate is eliminated. With `source = -1`, the marked incidence
column gets the prefactor `(1 + ε*a)⁻¹` in (B7). -/
theorem source_to_endpoints (ε a source : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0) :
    ε⁻¹ ^ 2 * middle ε a 0 0 0 source = source / (1 + ε * a) ∧
    (a / ε) * middle ε a 0 0 0 source = ε * a * source / (1 + ε * a) := by
  unfold middle
  constructor <;> field_simp <;> ring

/-- The new marked rate row equals the effective rate row plus the transient
forcing correction. The marked column has source `-1` and gains the diagonal
term of (B7). -/
theorem marked_row_elimination (ε a b u v source : ℝ) (hε : ε ≠ 0)
    (hd : 1 + ε * a ≠ 0) :
    -(a / ε) * middle ε a b u v source + b * v =
      (-a * u + b * v - ε * a * source) / (1 + ε * a) := by
  have hd' : 1 + a * ε ≠ 0 := by simpa only [mul_comm a ε] using hd
  unfold middle
  field_simp [hε, hd, hd']
  ring

/-- Both backward endpoint substitutions, including the two vanishing changes
to the all-one right-hand side. -/
theorem backward_endpoints (ε a b u v : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0) :
    (u - backward ε a u v) / ε = (a * (u - v) - ε) / (1 + ε * a) ∧
    b * (v - backward ε a u v) = (b * (v - u) - b * ε ^ 2) / (1 + ε * a) := by
  unfold backward
  constructor <;> field_simp <;> ring

/-- The scalar part of the oriented transfer limit is continuous at zero.
This applies directly to the marked column and diagonal formulas in (B7). -/
theorem marked_transfer_continuous (a : ℝ) {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    ContinuousAt (fun ε : ℝ ↦ (f ε + ε * a) / (1 + ε * a)) 0 := by
  have hc : ContinuousAt (fun ε : ℝ ↦ ε * a) 0 := continuousAt_id.mul continuousAt_const
  exact (hf.add hc).div ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) 0).add hc)
    (by norm_num)

end C109Subdivision

end
