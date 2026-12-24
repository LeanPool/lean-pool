/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.ExteriorArea

/-! The directed action flux shared by the matter phase and material-current readouts. -/

@[expose] public section
namespace LeanDirac
noncomputable section

/-- Outward flux of one directed native exterior-area action term. The reverse
bond is counted separately. -/
def directedActionFlux {Site : Type} (state : State Site) (edge : Bond Site) : ℝ :=
  -(edge.weight / 19^2) * ∑ i,
    (star (wedge (state.chi edge.source) (state.psi edge.source) i) *
      wedge (state.chi edge.target) (state.psi edge.target) i).im

/-- The same flux written using the native Hermitian pairing, with the
native vacuum normalization made explicit. -/
theorem directedActionFlux_eq_inner {Site : Type} (state : State Site) (edge : Bond Site) :
    directedActionFlux state edge =
      -(edge.weight / chi0 ^ 2) *
        (inner (wedge (state.chi edge.source) (state.psi edge.source))
          (wedge (state.chi edge.target) (state.psi edge.target))).im := by
  simp only [directedActionFlux, inner, chi0, Complex.im_sum]

end
end LeanDirac
