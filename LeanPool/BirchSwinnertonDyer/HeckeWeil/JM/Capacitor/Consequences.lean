/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Interp.Cut
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.JM.Layer
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Height
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.JM.Capacitor
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ScoreProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.JM.Bank

/-! # Consequences of `Capacitor` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.JM

open AR Interp

variable {K : Type} [Field K] [NumberField K]

theorem cut_property (A : Geo K) :
    CutProperty A := by
  intro s z T hT hz t _ p
  let x := cut p t
  refine ⟨x, ?_⟩
  have eqn := ((bank A).supports s (ponWt K) (fun v => (ponWt_pos K v).le) le_rfl z 0).equal t
  change aug _ _ _ _ _ _ (ind x) = ↑(-value x p : ℝ) at eqn
  rw [aug_zero_ref, Finset.sum_congr rfl (fun v hv =>
    congrArg (ponWt K v * ·) ((bank A).charge_eq v x _ hT (hz v hv)))] at eqn
  apply (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp
  refine eqn.le.trans ?_
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  exact le_of_eq (by linear_combination -pair_at_cut p t)

end OAI.NumberTheory.HeckeWeil.JM
