/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Action
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Room
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Cat.Transport

/-!
# Regularity and cuts on carriers

At any level of evaluation above base axes, a carrier gives a grid.
It inherits regularity and cuts, on the fresh-face domain and even
on the larger domain with extra room.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t u : Finset ℕ} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}

variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW
variable [T.BasicLaws] [C.Compatible KB] [C.Biexact]

namespace Lane.Valid

variable {l : Lane C} (hl : l.Valid W s)
include hl

open scoped Classical in
theorem regular_room (ht : W.Above s t) :
    (l.grid W t).Regular (W.room s t) := by
  rw [grid_eq]
  exact ((W.regular ht.has).freeze (hl.point.freeze_room ht.sub)).tensorLeft
    (W.room_closed ..) l.coeff

open scoped Classical in
omit [T.BasicLaws] [C.Compatible KB] in
theorem cuts_room (ht : W.Above s t) : (l.grid W t).Cuts (W.room s t) := by
  rw [grid_eq]
  exact ((W.cuts ht.has).freeze (hl.point.freeze_room ht.sub)
    (fun _ g => g.disjoint hl.face)).tensorLeft l.coeff

open scoped Classical in
theorem regular (ht : W.Above s t) : (l.grid W t).Regular (W.fresh s t) :=
  (hl.regular_room ht).restrict (W.fresh_le_room ht.sub)

open scoped Classical in
omit [T.BasicLaws] [C.Compatible KB] in
theorem cuts (ht : W.Above s t) : (l.grid W t).Cuts (W.fresh s t) :=
  (hl.cuts_room ht).restrict (W.fresh_le_room ht.sub)

end Lane.Valid

namespace Carrier.Valid

variable {c : Carrier C} (hc : c.Valid W s)
include hc

open scoped Classical in
theorem stacked_room (ht : W.Above s t) :
    (c.grid W t).Stacked (W.room s t) (fun i => (c.lane i).grid W t) (c.stack W t) :=
  Grid.stack_stacked c.shape fun i => ((hc.lane i).regular_room ht).typed

open scoped Classical in
theorem regular_room (ht : W.Above s t) :
    (c.grid W t).Regular (W.room s t) :=
  (hc.stacked_room ht).regular (W.room_closed ..) fun i => (hc.lane i).regular_room ht

open scoped Classical in
theorem cuts_room (ht : W.Above s t) :
    (c.grid W t).Cuts (W.room s t) :=
  (hc.stacked_room ht).cuts (W.room_closed ..) fun i => (hc.lane i).cuts_room ht

open scoped Classical in
theorem regular (ht : W.Above s t) : (c.grid W t).Regular (W.fresh s t) :=
  (hc.regular_room ht).restrict (W.fresh_le_room ht.sub)

open scoped Classical in
theorem cuts (ht : W.Above s t) : (c.grid W t).Cuts (W.fresh s t) :=
  (hc.cuts_room ht).restrict (W.fresh_le_room ht.sub)

section
omit [T.BasicLaws] [C.Compatible KB] [C.Biexact]

open scoped Classical in
theorem stacked (ht : W.Above s t) :
    (c.grid W t).Stacked (W.fresh s t) (fun i => (c.lane i).grid W t) (c.stack W t) :=
  Grid.stack_stacked c.shape fun i => (hc.lane i).typed ht

open scoped Classical in
theorem d_on (h : W.Test s t F A) {p : Wall ℤ} (hp : W.Step t p) :
    (c.grid W t).d F p A :ₒ c.X W t F A ⟶ c.X W t F (A + p.wt) :=
  hc.arrow_on (h.wall hp)

open scoped Classical in
theorem mark_on (h : W.Test s t F A) (hb : W.k.Allows t B) {z} (hz : z ∈ T.H B) :
    (c.grid W t).mark F B A z :ₒ c.X W t F A ⟶ c.X W t F (A + B) :=
  hc.arrow_on (h.mark hb hz)

open scoped Classical in
theorem res_on (h : W.Test s t F A)
    (hg : W.IsFace (t \ s) G) (hr : G.Refines F) :
    (c.grid W t).res F G A :ₒ c.X W t F A ⟶ c.X W t G A :=
  hc.arrow_on (h.res hg hr)

end

open scoped Classical in
/-- Monicity with extra room. -/
theorem mono_d (h : W.Test s t F A) {p : Wall ℤ} (hp : W.Step t p)
    (g : W.Room s t (insert p F)) (hn : p ∉ F) :
    ((c.grid W t).d F p A).Mono := by
  simpa using ((hc.cuts_room h.above) h.room g (h.valid.add_wt hp) hp hn).1

open scoped Classical in
/-- Monicity for a fresh insert. -/
theorem mono_fresh (h : W.Test s t F A) {p : Wall ℤ}
    (g : W.IsFace (t \ s) (insert p F)) (hn : p ∉ F) :
    ((c.grid W t).d F p A).Mono :=
  hc.mono_d h ((g.kmono Finset.sdiff_subset).step (Finset.mem_insert_self ..))
    (.of_fresh h.above.sub g) hn

end Carrier.Valid
end OAI.NumberTheory.BSD.RADCOM.C05.Post
