/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Tasks
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Mul
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Frame
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.PEC
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Workbench
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.PaintField
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TotalTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Display
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Display
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.PEC.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Carry
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.FrameProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences

/-! # Consequences of `FusionLaw` -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}

namespace Active
variable (h : k.Active L D)
include h

section Local
variable {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
include hp hd

local notation "v" => W.place p

end Local
end Active

variable (k L D)

variable {k L D}

namespace Active
variable (h : k.Active L D)
include h

theorem flag (f) : k.view L D (flagExpr L.B D f) = k.engine.flag L D f := by
  cases f with
  | clock b =>
    rw [flagExpr, view, Palette.read_var, showColors, Palette.fire_inl, h.base_colors, Stone.event,
      Engine.flag]
    split
    · exact (k.clock L D b).symm
    · rename_i hb
      rw [Kit.Active.clock_off hb, k.ghost_full]
      rfl
  | win a i s =>
    rw [flagExpr, Engine.flag]
    by_cases ha : a.Live L.B D
    · rw [ite_eq_left ha, ite_eq_left ha.mem, h.win ha, (FusionLaw.get k).hit h ha.mem]
    · rw [ite_eq_right ha, view, Palette.read_bot, h.full]
      split
      · rename_i hd
        rw [(FusionLaw.get k).hit h hd, k.fire_dead L D ha]
      · rfl

theorem read_view (e : PosExpr Flag) :
    k.view L D (e.bind (flagExpr L.B D)) = k.engine.read L D e := by
  rw [view, Palette.read_apply, PosExpr.kern_bind, Engine.read]
  congr 1
  · exact h.full
  · funext f
    rw [← Palette.read_apply]
    exact h.flag f

theorem panel : k.engine.Panel L D where
  flag_le f := by
    rw [← h.flag]
    change _ ≤ (k.ghost L D).full
    rw [← h.full]
    exact (h.show_laws.flat _).le (h.gpaid (Finset.Subset.refl _))
  imp he := by
    rw [← h.read_view, ← h.read_view]
    exact h.show_laws.imp (Palette.imp_bind he _) _ (h.gpaid (Finset.Subset.refl _))
  spec {p d} hp hd e := by
    dsimp only
    rw [← h.read_view]
    change (W.place p).spec d (k.host L D) _ = _
    rw [h.view_spec hp hd, viewAt, Palette.read_apply, PosExpr.kern_bind]
    congr 1
    · exact congrArg (fun x => ((W.place p).red d x).full) h.rig_obj
    · funext f
      rw [← Palette.read_apply, ← h.flag]
      exact (h.view_spec hp hd _).symm

end Active

theorem display (k : Kit T W P) : k.Display where
  panel _ _ h := h.panel
  spec := Active.spec

public instance displayLaw : DisplayLaw where
  get := display

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
