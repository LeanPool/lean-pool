/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.Trace

/-! # Bulbs, screens and scores of a prism -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

namespace Spot

open scoped Classical in
/-- The spot with the same region and parameters as `x` and tag `f x.tag`. -/
def tagMap {X Y : Type} (f : X → Y) (x : Spot ι X) : Spot ι Y :=
  ⟨x.D, f x.tag, x.s, x.t⟩

open scoped Classical in
lemma Good.tagMap {X Y : Type} {x : Spot ι X} (f : X → Y) (h : x.Good) :
    (x.tagMap f).Good := ⟨h.compact,h.cell,h.cs,h.ct⟩

end Spot

namespace Prism
open Laser
variable (P : Prism A)

open scoped Classical in
/-- Clone each facet for every bin. -/
def fleet : Fleet where
  I := P.T.Bin × P.K
  finite := Fintype.ofFinite _
  c k := (P.F k.2).c

open scoped Classical in
/-- Spot of a slot in original coordinates. -/
def bulb (s : P.fleet.Slot) : Spot ι P.G.Port :=
  Sum.elim
    (fun x => ((P.F s.1.2).x x.1 x.2).tagMap Sum.inl)
    (fun y => ((P.F s.1.2).y y.1 y.2).tagMap Sum.inr)
    s.2

open scoped Classical in
/-- The screen `(P.F j.1.2).z j.2.1 j.2.2` of the entry `j`. -/
def screen (j : P.fleet.Entry) := (P.F j.1.2).z j.2.1 j.2.2

open scoped Classical in
/-- The weight of a slot: `P.T.w` on left slots and `1` on right slots. -/
def weight (s : P.fleet.Slot) : ℝ :=
  Sum.elim (fun _ => P.T.w) (fun _ => 1) s.2

open scoped Classical in
/-- The zone of the bulb of the slot `s` at the bin `s.1.1`. -/
def D (s : P.fleet.Slot) := zone s.1.1 (P.bulb s)
open scoped Classical in
/-- The zone of the screen of the entry `j` at the bin `j.1.1`. -/
def Z (j : P.fleet.Entry) := zone j.1.1 (P.screen j)

open scoped Classical in
/-- The score of the bulb of the slot `s`, with weight `P.weight s` and the facet function `(P.F
s.1.2).χ`. -/
def slotScore (s : P.fleet.Slot) :=
  score s.1.1 (P.weight s) (P.F s.1.2).χ (P.bulb s)

open scoped Classical in
/-- The score of the screen of the entry `j`, with weight `P.T.w + 1`. -/
def outScore (j : P.fleet.Entry) :=
  score j.1.1 (P.T.w + 1) (P.F j.1.2).χ (P.screen j)

open scoped Classical in
/-- Probe threshold, scaling with bin factor; rates scale inversely. -/
def h (k : P.fleet.I) := P.T.c k.1 * (1-2*P.T.q) * beat

open scoped Classical in
/-- The rate `(P.F s.1.2).r s.2 / P.T.c s.1.1` of the slot `s`. -/
def rate (s : P.fleet.Slot) := (P.F s.1.2).r s.2 / P.T.c s.1.1

namespace Valid

variable {P} {r : ℝ} (g : P.Valid r)
include g

open scoped Classical in
lemma bulb_good (s) : (P.bulb s).Good := by
  rcases s with ⟨k,x|y⟩
  · exact ((g.facet k.2).gx ..).toGood.tagMap _
  · exact ((g.facet k.2).gy ..).toGood.tagMap _

open scoped Classical in
lemma bulb_money (s) : (P.bulb s).Offers ((P.F s.1.2).r s.2) := by
  rcases s with ⟨k,x|y⟩
  · exact ((g.facet k.2).gx ..).money
  · exact ((g.facet k.2).gy ..).money

open scoped Classical in
lemma gz (j) : Facet.GoodZ P.G P.T (P.screen j) :=
  (g.facet j.1.2).gz j.2.1 j.2.2

open scoped Classical in
lemma cover (s) (p) (hp : p ∈ closure (P.D s)) :
    ∃ i, (P.bulb s).tag = P.G.mark i ∧
      mom ι p ∈ (A.color i).cone ∧ p.fst ∈ Ioo (P.T.minima i) (2*P.T.minima i) := by
  have hx : u s.1.1 p ∈ (P.bulb s).D := home _ (g.bulb_good s) hp
  rw [← c_u s.1.1 p, ← fst_u s.1.1 p]
  rcases s with ⟨k,x|y⟩
  · have f := (g.facet k.2).gx x.1 x.2
    obtain ⟨i,e,v⟩ := f.cover _ hx
    refine ⟨.inl i, congrArg Sum.inl e.symm, Sector.smul (P.T.c_pos _).le v,?_⟩
    simpa [Tint.minima] using g.tint.in_x k.1 (f.shell _ hx)
  · have f := (g.facet k.2).gy y.1 y.2
    obtain ⟨i,e,v⟩ := f.cover _ hx
    exact ⟨.inr i, congrArg Sum.inr e.symm, Sector.smul (P.T.c_pos _).le v,
      g.tint.in_y k.1 (f.shell _ hx)⟩

open scoped Classical in
lemma z_ext (j) (p) (hp : p ∈ closure (P.Z j)) :
    p.fst ∈ Ioo (1+10*P.T.q) (2-10*P.T.q) := by
  rw [← fst_u j.1.1 p]
  exact g.tint.middle _ ((g.gz j).shell _ (home _ (g.gz j).toGood hp))

variable (a)

open scoped Classical in
/-- Stencil on binned facets. Windows scaled and taken open. -/
def stencil : Stencil (frame a) P.fleet P.G.Port where
  D := P.D
  Z := P.Z
  slot s := by
    refine ⟨zone_cell _ (g.bulb_good s),⟨P.T.δ,2,g.tint.δ_pos,
      by cash [g.tint.tiny]⟩,fun p hp => ?_⟩
    obtain ⟨i,_,_,w⟩ := g.cover s p (subset_closure hp)
    change p.fst ∈ Ioo P.T.δ 2
    rw [mem_Ioo]
    cases i
    · change _ ∈ Ioo (1:ℝ) (2*1) at w
      exact ⟨lt_trans (by cash [g.tint.tiny]) w.1, w.2.trans_le (by norm_num)⟩
    · change _ ∈ Ioo P.T.δ (2*P.T.δ) at w
      exact ⟨w.1, lt_trans w.2 (by cash [g.tint.tiny])⟩
  out j := by
    refine ⟨zone_cell _ (g.gz j).toGood,⟨1,2,zero_lt_one,by norm_num⟩,fun p hp => ?_⟩
    obtain ⟨x,y⟩ := g.z_ext j p (subset_closure hp)
    change 1 < p.fst ∧ p.fst < 2
    exact ⟨lt_trans (by cash [g.tint.tiny]) x, lt_trans y (by cash [g.tint.tiny])⟩
  tag s := (P.bulb s).tag
  edge j := P.G.parses (P.screen j).tag
  h := P.h
  R := P.rate
  q := P.T.q

end Valid
end Prism
end OAI.NumberTheory.EllipticRank.Apex
