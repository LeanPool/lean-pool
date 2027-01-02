/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.PacketAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.HJet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Diag.Defs

/-!
# Agreement on pure marker frames

On diagonals, mixed-system packets agree with horizontal dyadic-jet packets.
Unary host including tag agrees with the usual unary host.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

/-- Horizontal packet agreement. -/
class MarkerAPI : Prop where
  hpacket_marker {T : Tower} [T.Laws] [T.CoreBridge] {W : Coh} [W.Coords]
      {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
      {b Q i} :
    Frame.Valid b → b.slots = ∅ → HMat.DP Q b.mark → i ∈ b.mark →
    M.hpacket b Q i = W.hdy T.E .E Q i
  obj_axis {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
      {a : ℕ} (M : Mix T W a) [M.Core] {i} {q : ℚ} :
    color i = .E → 0 < q → M.obj ⟨{i},∅⟩ (q • HMat.diagId {i}) = W.unary i q

  hpacket_axis {T : Tower} [T.Laws] [T.CoreBridge] {W : Coh} [W.Coords]
      {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] {i} {q : ℚ} :
    color i = .E → 0 < q → ∀ P r,
      M.hpacket ⟨{i},∅⟩ (q • HMat.diagId {i}) i P r = W.jet T.E i q P r

export MarkerAPI (hpacket_marker obj_axis hpacket_axis)

end OAI.NumberTheory.BSD.RADCOM.Mix
