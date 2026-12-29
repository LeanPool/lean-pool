/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.EnergySpec
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Transfer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.IsoSat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.CoreProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.EnergySlope

/-!
# Completing core mixed systems

Energy via pure frames, Transfer via iso saturation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

/-- Transfer via iso saturation. -/
class TransferAPI : Prop where
  transfer {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] {a : ℕ}
      (M : Mix T W a) [M.Core] [M.Energy] :
    W.IsoSat W.place → M.Transfer

section

variable {a : ℕ} {b : Frame a} {Q : HMat ℕ}

lemma Frame.axes_eq_mark (h : b.slots = ∅) : b.axes = b.mark := by
  simp [Frame.axes, Frame.aux, h]

lemma Frame.OK.markerPD (hb : b.OK Q) (h : b.slots = ∅) : Q.PD b.mark :=
  ⟨(Frame.axes_eq_mark h ▸ hb.width : Q.Width b.mark), hb.pd⟩
end

variable {T : Tower} {W : Coh} [W.Coords] {a : ℕ}

lemma markerEnergy [T.CoreBridge] (M : Mix T W a) [M.Core] : M.MarkerEnergy where
  rank h he := by rw [M.obj_marker h.valid he]; exact W.r_horiz _ (h.markerPD he)
  neutral h he := by
    rw [M.obj_marker h.valid he]
    exact W.neutral_horiz _ (h.markerPD he)

lemma energy_of_aux [T.Laws] [T.CoreBridge] (M : Mix T W a) [M.Core] :
    M.AuxEnergy → M.Energy :=
  EnergyService.build M M.markerEnergy

end OAI.NumberTheory.BSD.RADCOM.Mix
