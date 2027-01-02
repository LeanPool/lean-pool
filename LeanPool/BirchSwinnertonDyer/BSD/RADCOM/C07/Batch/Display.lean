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
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Workbench
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.PaintField
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TotalTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.PEC.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.FrameProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Carry

/-!
# Positive lattice in a batch

Apply the palette extension lemmas, then substitute to obtain
clock + win kernels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}

section
variable (k L D) (p : Nat.Primes) (d : ℝ)

/-- The generic bench: the field and test pens with the field colors passed through. -/
abbrev gbench :=
  (fieldColors L D).passive (L.fieldPen D).gen (k.testPen D).gen (k.bench L D).gen

/-- The generic bench palette with the generic spin spectators attached. -/
abbrev colors :=
  (k.gbench L D).right (gspin W D)

/-- The colors after firing all probe turns of the rig. -/
abbrev showColors :=
  (k.colors L D).fire (k.rig L D).gen (probes D) (k.gturn L D)

/-- The bench palette specialized at the place `p` with duration `d`. -/
abbrev rbench :=
  (fieldColorsAt L D p d).passive ((L.fieldPen D).red (W.place p) d)
    (k.testPen D) ((k.bench L D).red (W.place p) d)

/-- The specialized bench palette with the spin spectators attached. -/
abbrev colorsAt :=
  (k.rbench L D p d).right (spin W D)

/-- The specialized colors after firing all probe turns. -/
abbrev showColorsAt :=
  (k.colorsAt L D p d).fire ((k.rig L D).red (W.place p) d)
    (probes D) (k.rturn L D (W.place p) d)

end

namespace Active
variable (h : k.Active L D)
include h

theorem gbench_laws : (k.gbench L D).Laws (k.bench L D).gen :=
  h.field_laws.passive h.workbench.gen

theorem colors_laws : (k.colors L D).Laws (k.rig L D).gen := by
  rw [gen_rig]
  exact h.gbench_laws.right (Ob.flat _)

theorem colors_ready :
    (k.colors L D).Ready (k.rig L D).gen (probes D) (k.gturn L D) :=
  fun _ hp s => h.gstable hp (h.gbench_laws.flat (.var s)).toStable

theorem show_laws :
    (k.showColors L D).Laws ((k.rig L D).gen.over
      (paid (k.rig L D).gen (probes D) (k.gturn L D))) :=
  h.colors_laws.fire h.gen_ex h.gturns h.colors_ready

theorem base_colors (s) :
    (k.colors L D).atVar s (L.anchor D) =
      (L.net D).event L.B (batchPair D) (s.event L.B D) * (W.η.ob (k.passive D)).full := by
  change (k.gbench L D).read (k.bench L D).gen (.var s) (L.fieldPt D + pinBase D) * _ = _
  rw [gbench, h.field_laws.passive_read h.workbench.gen h.field_mem h.pin_mem,
    Palette.read_var, h.field_var, mul_assoc, Kit.passive, W.η.ob_mulT, Ob.full_mul]
  rfl

section Local
variable {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
include hp hd

local notation "v" => W.place p

theorem show_spec :
    (k.showColors L D).Spec (k.showColorsAt L D p d)
      ((k.rig L D).over (paid (k.rig L D) (probes D) (k.turn L D))) v d := by
  have hv := W.extended p
  have f := h.field_lawsAt hp hd
  have b : (k.rbench L D p d).Laws ((k.bench L D).red v d) :=
    f.passive (h.workbench.red v d)
  have r : (k.colorsAt L D p d).Laws ((k.rig L D).red v d) := by
    rw [red_rig]; exact b.right h.spin_bundle.flat
  have ready : (k.colorsAt L D p d).Ready ((k.rig L D).red v d)
      (probes D) (k.rturn L D v d) :=
    fun _ hj s => h.rstable hj (b.flat (.var s)).toStable
  have x := (h.field_spec hp hd).passive h.field_laws f h.workbench hv hd
  have y : (k.colors L D).Spec (k.colorsAt L D p d) (k.rig L D) v d :=
    x.right h.gbench_laws b (k.bench_bun L D) hv hd h.spin_bundle
  exact y.fire h.rig_bun hv hd h.rig_ex h.gen_ex (h.red_ex ..) h.turns
    h.colors_laws r h.colors_ready ready

theorem base_colorsAt (s) :
    (k.colorsAt L D p d).atVar s (L.anchor D) =
      ((L.desk D).locNet L.B L.w p d).event L.B (batchPair D) (s.event L.B D) *
        (k.passive D).full := by
  change (k.rbench L D p d).read ((k.bench L D).red v d) (.var s)
    (L.fieldPt D + pinBase D) * _ = _
  rw [rbench, (h.field_lawsAt hp hd).passive_read (h.workbench.red v d) h.field_mem h.pin_mem,
    Palette.read_var, h.field_varAt hp hd, mul_assoc, Kit.passive, Ob.full_mul]

end Local
end Active

/-- The meet of the cone variable and the two probe variables of `a` at `i`. -/
def winExpr (a : Ask) (i : Fin 4) (s : Bool) : PosExpr (Stone ⊕ Probe) :=
  .inf (.inf (.var (.inl (.cone a))) (.var (.inr (a.t.yProbe i s))))
    (.var (.inr (a.t.zProbe i)))

open Classical in
/-- The positive expression of a flag: a clock variable, or the win expression for a live ask and
`⊥` otherwise. -/
def flagExpr (B : Box) (D : Finset Draw) : Flag → PosExpr (Stone ⊕ Probe)
  | .clock b => .var (.inl (.clock b))
  | .win a i s => if a.Live B D then winExpr a i s else .bot

variable (k L D)

/-- The reading of the expression `e` by the fired palette on the anchor of `D`. -/
abbrev view (e) :=
  (k.showColors L D).read (k.rig L D).gen e (L.anchor D)

/-- The reading of the expression `e` by the specialized fired palette on the anchor of `D`. -/
abbrev viewAt (p d e) :=
  (k.showColorsAt L D p d).read ((k.rig L D).red (W.place p) d) e (L.anchor D)

variable {k L D}

namespace Active
variable (h : k.Active L D)
include h

theorem view_spec {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (e) :
    (W.place p).spec d (k.host L D) (k.view L D e) = k.viewAt L D p d e := by
  rw [← h.rig_obj]
  exact h.show_spec hp hd e _ (h.paid_mem (Finset.Subset.refl _))

theorem win {a} (ha : Ask.Live a L.B D) (i s) :
    k.view L D (winExpr a i s) = k.fire L D a i s := by
  simp only [k.fire_live L D ha, view, winExpr, showColors, Palette.read_inf, Pi.sup_apply,
    Palette.read_var, Palette.fire_inl, h.base_colors, Stone.event, ha, ↓reduceIte]
  rw [Palette.fire_inr _ _ (Draw.yProbe_mem ha.mem i s),
    Palette.fire_inr _ _ (Draw.zProbe_mem ha.mem i)]
  rfl

theorem plus_at {p : Nat.Primes} {d : ℝ} {r} (hr : r ∈ probes D) :
    (k.rturn L D (W.place p) d r).plus ((k.rig L D).red (W.place p) d) (L.anchor D) =
      k.plusAt L D p d r :=
  congrArg Arr.ker ((h.turn_valid hr).red_row h.rig_mem)

theorem spec {a} (ha : Ask.Live a L.B D)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (i s) :
    (W.place p).spec d (k.host L D) (k.fire L D a i s) =
      k.coneAt L D p d a ⊔ k.plusAt L D p d (a.t.yProbe i s) ⊔ k.plusAt L D p d (a.t.zProbe i) := by
  rw [← h.win ha, h.view_spec hp hd]
  simp only [viewAt, winExpr, showColorsAt, Palette.read_inf, Pi.sup_apply, Palette.read_var,
    Palette.fire_inl, h.base_colorsAt hp hd, Stone.event, ha, ↓reduceIte]
  have y := Draw.yProbe_mem ha.mem i s
  have z := Draw.zProbe_mem ha.mem i
  rw [Palette.fire_inr _ _ y, Palette.fire_inr _ _ z, h.plus_at y, h.plus_at z]
  rfl

omit [T.Laws] [T.Levels] [W.Scaled] [W.TorComplete] h in
theorem clock_off {b} (hb : ¬ b ≤ L.B) :
    k.engine.clock L D b = (k.ghost L D).full := by
  change (W.η.arr (L.res b)).ker * _ = (W.η.ob (L.slot * k.ext D)).full
  rw [Arena.res, L.rf.res_zero hb, W.η.arr_zeroT, Ob.ker_zero, W.η.ob_mulT, Ob.full_mul]
  rfl

theorem full : (k.rig L D).gen.full (L.anchor D) = (k.ghost L D).full :=
  congrArg (fun x => (W.η.ob x).full) h.rig_obj

end Active

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
