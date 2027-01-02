/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Rig
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Paint
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TotalTensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.TensR
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.FrameProof

/-!
# Bench product and spin stability

Used both in positive-law and length-rule arguments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}

section
variable (k L D)

/-- The generic turn of the kit for the probe `p`. -/
abbrev gturn (p : Probe) := (k.turn L D p).gen

/-- The turn of the kit for the probe `p` specialized at `v` with duration `d`. -/
abbrev rturn (v : W.Place) (d : ℝ) (p : Probe) := (k.turn L D p).red v d

/-- The generic image of the spin spectator object of `D`. -/
abbrev _root_.OAI.NumberTheory.BSD.RADCOM.Trials.gspin (W : Coh) [W.Coords] (D : Finset Draw) :=
  W.η.ob (spin W D)

omit [T.Laws] [T.Levels] [W.Scaled] [W.TorComplete] in
theorem gen_rig :
    (k.rig L D).gen = (k.bench L D).gen.tensR (gspin W D) :=
  gen_tensR _ _

omit [T.Laws] [T.Levels] [W.Scaled] [W.TorComplete] in
theorem red_rig (v : W.Place) (d : ℝ) :
    (k.rig L D).red v d = ((k.bench L D).red v d).tensR (spin W D) :=
  Palette.red_right _ _ _ _

end

namespace Active
variable (h : k.Active L D)
include h

theorem workbench :
    Palette.Workbench (L.fieldPen D) (k.testPen D) (k.bench L D) where
  input := h.frame.field.sound (field_bun L D)
  test := (k.test_fine h.compat).sound (fun _ _ => (k.test_neutral _ _).bundle)
  output := h.frame.bench.sound (k.bench_bun L D)
  product := h.frame.product

variable {p : Probe}

theorem gturns : Turns (k.rig L D).gen (probes D) (k.gturn L D) :=
  h.turns.push W.η

theorem gpaid {J} (s : J ⊆ probes D) :
    L.anchor D ∈ paid (k.rig L D).gen J (k.gturn L D) :=
  h.paid_mem s

omit [T.Laws] [T.Levels] [W.TorComplete] in
theorem gstable (hp : p ∈ probes D) {X} (hx : (k.bench L D).gen.Stable X) :
    (k.gturn L D p).Stable (k.rig L D).gen (fun u => X u * (gspin W D).full) := by
  intro u hu
  have e : (k.gturn L D p).g u =
      ((spinGear W D p).push W.η).before ((k.bench L D).gen.obj u) := by
    ext1; funext i j
    change W.η.arr (Ob.id _ * _) = _
    rw [W.η.arr_mulT, W.η.arr_idT]; rfl
  rw [e]
  exact ((h.spinGear_on hp).push W.η).stable_before (hx.le hu)

omit [T.Laws] [T.Levels] [W.TorComplete] in
theorem rstable (hp : p ∈ probes D) {v : W.Place} {d X}
    (hx : ((k.bench L D).red v d).Stable X) :
    (k.rturn L D v d p).Stable ((k.rig L D).red v d) (fun u => X u * (spin W D).full) := by
  intro u hu
  have e : (k.rturn L D v d p).g u =
      (spinGear W D p).before (((k.bench L D).red v d).obj u) := by
    ext1; funext i j
    change Ob.id _ * (Ob.id _ * _) = _
    rw [← mul_assoc, ← Ob.id_mul]; rfl
  rw [e]
  exact (h.spinGear_on hp).stable_before (hx.le hu)

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
