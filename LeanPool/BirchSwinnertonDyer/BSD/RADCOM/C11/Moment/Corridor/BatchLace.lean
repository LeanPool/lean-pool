/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Moment.Corridor.Run
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Moment.Corridor.BraceLimit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.FreeBox
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Lace relations of a scheduled batch

Use the links to take limits of the graded relations. These cuts in
the joint chart satisfy incidence and degree inequalities; they also
have collar estimates along schedules with convergent inverse radius.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
open Sheet Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {u : Ultrafilter ℕ}
  {C D : Sheet} [C.Length] [C.Complete] {F : (UP u (fun _ => C)).Map D}
  {r : Corridor F v} [D.Length] [D.Complete] [F.PP]
  {α : Type} [MeasurableSpace α] {T : Trial v α}

namespace Joint
variable (a Y : r.Joint) (U : ℕ → C.Cut)

/-- The graded relation at stage `i` of `U` along the two filtrations. -/
abbrev grade (i) := Lace.grade (a.A i).f (Y.A i).f (U i)

/-- The cut of the graded relation under the sum of the two links. -/
def lace := (a.m.plus Y.m).cut (a.grade Y U)

omit [D.Length] [D.Complete] in
theorem lace_link :
    (a.m.plus Y.m).Cut (a.grade Y U) (a.lace Y U) := by
  refine ⟨?_, rfl⟩
  filter_upwards [(a.ends.plus Y.ends).src] with i hi
  rw [hi]
  exact Fil.cut_le ..

end Joint

namespace Run
variable (z : Run r T) (X : r.Joint)

/-- The limit lace relation at the positive node `j`. -/
abbrev RP (j) := (z.P j).lace X (fun i => (z.p.stage i).positive j)

/-- The limit lace relation at the negative node `j`. -/
abbrev RN (j) := (z.N j).lace X (fun i => (z.p.stage i).negative j)

theorem colLinkP (j) : (z.P j).m.Cut
    (fun i => ((z.P j).A i).f.cut ((z.p.stage i).a j).im) (z.p.lim.a j).im :=
  z.hp.linkP j

theorem colLinkN (j) : (z.N j).m.Cut
    (fun i => ((z.N j).A i).f.cut ((z.p.stage i).b j).ker) (z.p.lim.b j).ker :=
  z.hp.linkN j

namespace Batch
variable {z X} {k} (h : z.Batch k X)
include h

theorem link (j n) :
    Lace.Link X.obj (z.p.lim.c j n) (z.RP X j) (z.RN X n) := by
  obtain ⟨c,hc,harr⟩ := z.hp.linkC j n
  have ha : (z.P j).m.Arr (z.N n).m c _ := harr
  exact Lace.link_UL X.ends ha ((z.P j).lace_link X _) ((z.N n).lace_link X _)
    (.of_forall fun i => (z.strict i).link (P := (z.P j).A i) (N := (z.N n).A i)
      (h i).col (hc i))

variable [F.LengthPreserving]

theorem pos (j) : Lace.Pos (z.P j).obj X.obj (z.p.lim.a j).im (z.RP X j) :=
  Lace.pos_UL (z.P j).ends X.ends (z.colLinkP j) ((z.P j).lace_link X _)
    (.of_forall fun i => (z.strict i).pos (z.colP i j) (h i).col)

theorem neg (j) : Lace.Neg (z.N j).obj X.obj (z.p.lim.b j).ker (z.RN X j) :=
  Lace.neg_UL (z.N j).ends X.ends (z.colLinkN j) ((z.N j).lace_link X _)
    (.of_forall fun i => (z.strict i).neg (z.colN i j) (h i).col)

variable [D.Ab]

theorem litP (j) : Lit (z.w.c.free.D ((z.P j).frame.plus X.frame)) (z.RP X j) :=
  z.w.lit_plus (z.P j) X ((z.P j).lace_link X _)
    (fun i => (z.strict i).litP (z.colP i j) (h i).col)

theorem litN (j) : Lit (z.w.c.free.D ((z.N j).frame.plus X.frame)) (z.RN X j) :=
  z.w.lit_plus (z.N j) X ((z.N j).lace_link X _)
    (fun i => (z.strict i).litN (z.colN i j) (h i).col)

theorem collar [FreeUl u] {c} (hc : Tendsto (fun i => (Trial.K (k i))⁻¹) u (𝓝 c)) :
    Collar (z.P false).obj X.obj (z.RP X false) c ((z.w.d X).test T.a) :=
  Brace.collar (z.P false).ends X.ends ((z.P false).lace_link X _)
    (fun i => K_pos (k i)) hc δlim (z.w.relax_d X z.ht.pd) z.tight.1 (fun i => (h i).brace)

end Batch
end Run
end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
