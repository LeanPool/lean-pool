/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.PacketAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.HJet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Diag.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Marker
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.MarkerProof

/-! # Consequences of `MarkerAPI` -/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

lemma bpacket_axis {T : Tower} [T.Laws] [T.CoreBridge] {W : Coh} [W.Coords]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] {i} {q : ℚ}
    (hi : color i = .E) (hq : 0 < q) (P r) :
    M.bpacket ⟨{i},∅⟩ (q • HMat.diagId {i}) i P r =
      (W.η.ob (W.unary i q)).perp (W.jet T.E i q P r) := by
  change (_ : Sheet.Ob _).perp (M.hpacket _ _ _ _ _) = _
  rw [M.hpacket_axis hi hq, M.obj_axis hi hq]

end OAI.NumberTheory.BSD.RADCOM.Mix
