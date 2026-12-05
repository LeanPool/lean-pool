/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Rn.Coordinates
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.ThreeTorus

/-!
# Hexagonal: Frame
-/

namespace ExoticFourSphere

@[expose] public noncomputable section
namespace Yamabe.TorusCap.Hexagonal
open Manifolds

/-- The frame l linear equivalence `(ℝ × (Fin 3 → ℝ)) ≃L[ℝ] E4`. -/
def frameL : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] E4 :=
  let pairs := ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) hex
  let join : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] (Fin 4 → ℝ) :=
    (Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearEquiv
  pairs.trans (join.trans E4.equiv.symm)

lemma frameL_apply (v) : frameL v = E4.ofFun (Fin.cons v.1 (hex v.2)) := rfl

lemma frameL_symm_apply (w) :
    frameL.symm w = (w 0, hex.symm (fun i => w i.succ)) := rfl

lemma frameL_col (i) : frameL (col i) = E4.basis i := by
  ext j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [frameL_apply, col_zero, col_succ, hex_e, Pi.single_apply]
  simp [eq_comm]

/-- Constant collar coframe. -/
def frame (_ : ℝ × Tor3) : (ℝ × (Fin 3 → ℝ)) →L[ℝ] E4 := frameL

lemma frame_apply (v w) : frame v w = frameL w := rfl

lemma frame_inverse (v) : (frame v).inverse = frameL.symm := by simp [frame]

end Yamabe.TorusCap.Hexagonal

end

end ExoticFourSphere
