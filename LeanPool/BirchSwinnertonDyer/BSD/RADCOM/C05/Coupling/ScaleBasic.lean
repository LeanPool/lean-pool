/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Scales
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Padded
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.MapDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Domain
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.DetBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Map

/-!
# Obtaining scale objects
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open C05

variable {C C' : Sheet} [C.Length] [C'.Length]

theorem C05.Scales.map (F : C.Map C')
    [F.Total] [F.PP] [F.LengthPreserving] (h : Scales C) :
    Scales C' := by
  intro r hr
  obtain ⟨X, rfl⟩ := h r hr
  exact ⟨_, F.rk_ob (F.dom_all X)⟩

theorem C05.Scales.small (h : Scales C) : ∃ X : C.Ob, 0 < X.rk ∧ X.rk < 1 := by
  obtain ⟨X, hX⟩ := h (1/2) (by norm_num)
  refine ⟨X, ?_⟩
  rw [hX]
  norm_num

theorem WallRep.IsStd.scales {i : ℕ} {J} {W : WallRep C J}
    (h : W.IsStd {i} true 1) : Scales C := by
  intro r hr
  refine ⟨W.X (r • HMat.diagId {i}), ?_⟩
  rw [h.rk, HMat.smul_restr, HMat.restr_diagId, HMat.detP_smul hr]
  · simp
  · exact (WallDom.valid_diagId ..).smul (by trivial)

theorem TensorWalls.IsStd.scales [C.Tensor] {Y : TensorWalls C} {pool}
    (h : Y.IsStd pool true) (hne : pool.Nonempty) :
    Scales C := by
  obtain ⟨i, hi⟩ := hne
  exact (h.std (s := {i}) (by simpa)).scales

end OAI.NumberTheory.BSD.RADCOM
