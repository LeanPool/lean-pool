/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Moment.Corridor.Geometric
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.ColOver
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.EndpointCone
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Passing incidence in rank ultraproducts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Lace
open Filter
variable {ι : Type*} {u : Ultrafilter ι} [Small.{1} ι]
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {F : (UP u C).Map D} [F.PP] {l m n : F.UPLink}
variable {p x : ∀ i, (C i).Ob} {P X : D.Ob} (hp : l.Endpoints p P) (hx : m.Endpoints x X)
variable {j w : ∀ i, (C i).Cut} {J U : D.Cut}
include hp hx

theorem ker_UL (hw : (l.plus m).Cut w U) :
    m.Cut (fun i => ker (p i) (x i) (w i)) (ker P X U) :=
  (hp.inr hx).comap hw

theorem ran_UL (hw : (l.plus m).Cut w U) :
    m.Cut (fun i => ran (p i) (x i) (w i)) (ran P X U) :=
  (hp.snd hx).map hw

omit hp in
theorem link_UL {f : ∀ i, (C i).Arr} {g : D.Arr}
    (hf : l.Arr n f g)
    (hw : (l.plus m).Cut w U) (hj : (n.plus m).Cut j J)
    (h : ∀ᶠ i in u, Link (x i) (f i) (w i) (j i)) :
    Link X g U J :=
  ((hf.plus hx.id).map hw).mono hj h

variable [D.Length] [F.LengthPreserving]

theorem pos_UL (hj : l.Cut j J) (hw : (l.plus m).Cut w U)
    (h : ∀ᶠ i in u, Pos (p i) (x i) (j i) (w i)) : Pos P X J U where
  host := (hp.plus hx).le_full hw
  map := ((hp.fst hx).map hw).mono hj (h.mono fun _ hi => hi.map)
  len := tendsto_nhds_unique (hw.len.congr' (h.mono fun _ hi => hi.len)) hj.len

theorem neg_UL (hj : l.Cut j J) (hw : (l.plus m).Cut w U)
    (h : ∀ᶠ i in u, Neg (p i) (x i) (j i) (w i)) : Neg P X J U where
  host := (hp.plus hx).le_full hw
  map := ((hp.inl hx).map hj).mono hw (h.mono fun _ hi => hi.map)
  len := tendsto_nhds_unique (hw.len.congr' (h.mono fun _ hi => hi.len)) (hx.full.len.add hj.len)

end Lace
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
