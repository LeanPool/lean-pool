/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.Word
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Open-boundary matrix product states

The translation-invariant tensors of `TNLean.MPS.Defs` close a chain into a ring
by tracing the ordered matrix product.  Some states only admit a non-periodic
representation: the matrix product is closed not by a trace but by a left and a
right boundary vector.

This file adds the minimal infrastructure for that contraction.  For a tensor
`A : MPTensor α (Fin D)` over a physical alphabet `α`, a left boundary `vL : Fin D → ℂ`, a
right boundary `vR : Fin D → ℂ`, and a configuration `σ : Fin N → α`, the open-boundary amplitude
is
\[
    \langle v_L \mid A^{\sigma_1} A^{\sigma_2} \cdots A^{\sigma_N} \mid v_R\rangle
    = v_L^{\mathsf T}\,
      \bigl(A^{\sigma_1} \cdots A^{\sigma_N}\bigr)\,
      v_R,
\]
and the open-boundary state assembles these amplitudes into a vector indexed by
configurations.

The boundary is written with `vecMul`/`mulVec` rather than a conjugate transpose:
the source uses the bilinear pairing `(l| M |r)` and the W-state example below has
real boundary vectors, so the bilinear and sesquilinear pairings agree there.

## Main definitions

* `openCoeff vL vR A w` — the boundary contraction `vL ⬝ (Kraus.evalWord A w) ⬝ vR` of a
  word `w`.
* `openState vL vR A N` — the open-boundary state on `N` sites as a function on
  configurations, sending `σ` to `openCoeff vL vR A (List.ofFn σ)`.

## References

* Cirac--Pérez-García--Schuch--Verstraete 2021, arXiv:2011.12127, lines
  2348--2362 (the open-boundary contraction `(l| A^{i_1} … A^{i_N} |r)`).
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- The open-boundary contraction of a word `w` against a left boundary covector
`vL` and a right boundary vector `vR`:
\(v_L^{\mathsf T}\,(\mathrm{Kraus.evalWord}\,A\,w)\,v_R\).

This is the bilinear pairing `(l| A^{w} |r)` of arXiv:2011.12127, lines
2358--2362. -/
noncomputable def openCoeff (vL vR : Fin D → ℂ) (A : MPTensor α (Fin D))
    (w : List α) : ℂ :=
  vL ⬝ᵥ (Kraus.evalWord A w).mulVec vR

@[simp] lemma openCoeff_def (vL vR : Fin D → ℂ) (A : MPTensor α (Fin D)) (w : List α) :
    openCoeff vL vR A w = vL ⬝ᵥ (Kraus.evalWord A w).mulVec vR := rfl

/-- The empty-word contraction is the boundary overlap `vL ⬝ vR`. -/
lemma openCoeff_nil (vL vR : Fin D → ℂ) (A : MPTensor α (Fin D)) :
    openCoeff vL vR A [] = vL ⬝ᵥ vR := by
  simp [openCoeff]

/-- The open-boundary state on `N` sites: the configuration amplitudes
`σ ↦ (l| A^{σ_1} ⋯ A^{σ_N} |r)`, assembled as a function on configurations.

This is the W-state-style state vector of arXiv:2011.12127, line 2361. -/
noncomputable def openState (vL vR : Fin D → ℂ) (A : MPTensor α (Fin D)) (N : ℕ) :
    (Fin N → α) → ℂ :=
  fun σ : Fin N → α => openCoeff vL vR A (List.ofFn σ)

@[simp] lemma openState_apply (vL vR : Fin D → ℂ) (A : MPTensor α (Fin D))
    (N : ℕ) (σ : (Fin N → α)) :
    openState vL vR A N σ = openCoeff vL vR A (List.ofFn σ) := rfl

end MPSTensor
