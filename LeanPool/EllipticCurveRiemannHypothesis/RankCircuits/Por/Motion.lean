/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Por.Vanes
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Por.ConcertLens
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor

/-! # Cold and hot tables of a take -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)

variable
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

lemma Bridge.passes {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj} {P : Board G}
    {a : Body P X} {b : Body P Y} {u : X ⟶ₕ Y} {ha : a.Ready} {hb : b.Ready}
    (g : Bridge a b u) : (a.car ha).Passes (b.car hb) u :=
  ⟨g.epi,fun h => g.seen h⟩

namespace Take
variable (t : Take F ξ ε) (S : Stage F ξ ε r)
    {a : Slot} {i : ℤ} {h : ℝˢ}

/-- The cold side of the table: cars, laws and motion estimates obtained from a take. -/
def winter (t : Take F ξ ε) :
    Cold (F.ret y₀) (fun s w => F.move s w y₀) ξ ε t.mod where
  car p := t.base p
  law := t.law
  center := t.center
  res p q i l := (t.cold_res p q i l).passes
  motion {s} p w x k := by
    have m := t.runs p k 0
    rw [t.wave_eq,angle,div_mul_cancel₀ _ (by trop [t.e])] at m
    have e : lin (x,0) = fun v => x*v.1 := by ext; simp [lin]
    exact e ▸ m

/-- The hot side of the table over the cold side for a grove `r`, built from a stage. -/
def summer (t : Take F ξ ε) (S : Stage F ξ ε r) : Hot t.winter r where
  vane := ⟨S.hall.law,t.projects S⟩
  sector := S.sector
  bar := t.flute S
  bar_law := t.flute_law S
  specialize := t.relabel S
  bar_res p q H l := (S.bar_res p q l H).passes
  bar_cut p H K l := (S.bar_cut p H K l).passes

  lens p q l := (S.lens p q l).car (Stage.Concert.lens (t.concert S) p q l)
  lens_law p q l := ((S.lens p q l).law_eq _).symm.trans
    (Stage.Concert.lens_law (t.concert S) t.narrow p q l)
  lo p q l H f e := (S.lo p q l H f e).passes
  hi p q l H f e := (S.hi p q l H f e).passes
  focus p q l p' q' x y := (S.focus p q l p' q' x y).passes

  chamber W H := (S.rect W H).car (t.concert S W H)
  chamber_law W H := ((S.rect W H).law_eq _).symm.trans
    (Stage.Concert.rect_law (t.concert S) W H)
  panel W H := (S.rect W H).base_seen _
  shutter p D W H fit u e := (S.bar_shutter W H p fit D u e).passes
  trim W H X Y x y := (S.trim W H X Y x y).passes

/-- The table of a take, combining the cold side with the hot sides of all good groves. -/
def table : Table (F.ret y₀) (fun s w => F.move s w y₀) ξ ε t.mod where
  cold := t.winter
  hot _ good well := t.summer (t.stage good well)

end Take

open Filter

/-- All angles simultaneously at sufficiently slow sector width and then
sufficiently slow tangent scale. -/
theorem motion
    (bright : Bright z) (lit : F.Lit) (pulse : F.Pulse) :
    ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, ∃ m,
      Nonempty (Table (F.ret y₀) (fun s w => F.move s w y₀) ξ ε m) :=
  (Oath.take ⟨bright,pulse,lit⟩).mono fun _ h => h.mono fun _ t => ⟨_,⟨t.table⟩⟩

end OAI.NumberTheory.RankCircuits.Por
