/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PreRaw.Unary
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Host
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Sliced
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Envelope.ChartTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Interface between presentations and cells
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet
variable {C : Sheet} [C.Length] {d : Deg C.Cut ℝ} {X : C.Ob}

theorem FullOn.full_lat (h : d.FullOn X.full) :
    (d.comap (Subtype.val : X.Lat → _)).Full :=
  ⟨h.toGood.comap_Iic _, h.top, fun _ => le_top⟩

theorem P_lat (h : ∀ ⦃y⦄, d.Reg y → y ≤ X.full)
    {I : Type} [Fintype I] (p : Pens I X.Lat) (t : ℝ) :
    (d.comap Subtype.val).P p t = d.P (p.map Subtype.val) t :=
  congrFun (H_comap_Iic (d := d.penalize (p.map Subtype.val)) h (fun _ => rfl)) _

end OAI.NumberTheory.BSD.RADCOM.Deg

namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
open scoped RealInnerProductSpace

variable (A : (L.W I).Col)

theorem cell_full (x) : ((L.display.cell A).h x).Full :=
  (L.full_hor A x).full_lat

section
variable {n : Type} [Fintype n] (p : Pens n A.total.Lat)

omit [DecidableEq I] [Nonempty I] in
theorem horizontal_P (m) (t) :
    (L.realize.horizontalLat A m).P p t =
      (L.realize.horizontal A m).P (p.map Subtype.val) t := by
  classical
  exact Deg.P_lat (fun _ => (L.full_horizontal A m).le) p t

theorem cell_P_h (x) (t) :
    ((L.display.cell A).h x).P p t = (L.hor A x).P (p.map Subtype.val) t :=
  L.horizontal_P ..

theorem cell_P_test (Y) (t) :
    ((L.display.cell A).test Y).P p t = (L.testD A Y).P (p.map Subtype.val) t :=
  Deg.P_lat (d := L.testD A Y) (fun _ => L.le) p t

theorem cell_slope_penalize (x) :
    (((L.display.cell A).h x).penalize p).slope =
      ((L.hor A x).penalize (p.map Subtype.val)).slope :=
  Deg.slope_comap_Iic (d := (L.hor A x).penalize (p.map Subtype.val))
    (fun _ => (L.full_hor A x).le) (fun _ => rfl)
end

namespace Frame
variable {L A} {p : L.P I} (h : L.Frame p A)
include h

omit [DecidableEq I] in
theorem test (Y) : (L.testD A Y).Same (E.test p (L.tile I) (L.center I) Y) := by
  classical
  exact h.vertical.map _

omit [DecidableEq I] in
theorem test_slice (Y) :
    (((E.S.read (L.tile I) p.y).v Y).shift (-⟪L.center I,Y⟫)).Sliced p.s (L.testD A Y) := by
  classical
  exact let k := h.live.test_slice (L.center I) Y
    let eq := h.test Y
    ⟨k.valid,k.lo,k.hi,fun u => (eq.iff u).trans (k.reg u),
      fun hu => (eq.eq hu).trans (k.deg ((eq.iff _).mp hu))⟩

omit [DecidableEq I] in
theorem sliced_h (x) :
    (((E.S.read (L.tile I) p.y).h x).shift (-(L.center I).quad x)).Sliced p.s (L.hor A x) := by
  classical
  rw [h.hor]
  exact h.live.sliced_h ..

end Frame
end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
