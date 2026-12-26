/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.LiminfLimsup

/-!
# Weak lower semicontinuity of `‖A ·‖ₑ`

For a continuous linear map `A: X →L[ℝ] Y` and a sequence `z j` converging weakly to `x`
(against every `ℓ: StrongDual ℝ X`), the extended norm satisfies
`‖A x‖ₑ ≤ liminf ‖A (z j)‖ₑ`. The proof norms `A x` by a Hahn–Banach functional `g` of norm
at most one and passes to the limit along the functional `g ∘ A` on `X`.
-/

public section

open Filter Topology

namespace PLaplace

/-- Weak lower semicontinuity of `‖A ·‖ₑ` along a weakly convergent sequence. -/
theorem enorm_map_le_liminf_of_weakLim {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : ℕ → X} {x : X} (A : X →L[ℝ] Y)
    (hz : ∀ ℓ : StrongDual ℝ X, Tendsto (fun j => ℓ (z j)) atTop (𝓝 (ℓ x))) :
    ‖A x‖ₑ ≤ liminf (fun j => ‖A (z j)‖ₑ) atTop := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (A x)
  have hlim : Tendsto (fun j => g (A (z j))) atTop (𝓝 ‖A x‖) := by
    simpa [hgx] using hz (g.comp A)
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hb_top : b ≠ ⊤ := ne_top_of_lt hb
  rw [← ofReal_norm, ENNReal.lt_ofReal_iff_toReal_lt hb_top] at hb
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hlim.eventually_const_lt hb] with j hj
  have hgj : g (A (z j)) ≤ ‖A (z j)‖ := by
    calc g (A (z j)) ≤ ‖g (A (z j))‖ := Real.le_norm_self _
      _ ≤ 1 * ‖A (z j)‖ := g.le_of_opNorm_le hg _
      _ = ‖A (z j)‖ := one_mul _
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hb_top]
  exact ENNReal.ofReal_le_ofReal (hj.le.trans hgj)

end PLaplace

end
