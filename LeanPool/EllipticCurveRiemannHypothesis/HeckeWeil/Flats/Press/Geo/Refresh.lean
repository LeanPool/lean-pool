/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Geo.Bundle

/-! # Refresh stencil -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable (a : Batch)

open scoped Classical in
/-- Copies of connector direction (only first used); and mesh directions. -/
abbrev Dir := Fin 6 ⊕ Fin a.d

open scoped Classical in
/-- Edges of the mesh, as pairs of a direction and a vertex. -/
abbrev Edge := Fin a.d × Fin a.M

open scoped Classical in
/-- The endpoint of the edge `e`: the vertex reached by stepping if `t`, and its starting vertex
otherwise. -/
def ends (e : Edge a) (t : Bool) := if t then a.mesh.step e.1 e.2 else e.2

open scoped Classical in
/-- The market whose sites are the mesh vertices and whose edges are the mesh edges, with unit
costs. -/
@[implicit_reducible]
def market : Market where
  S := alphabet (Fin a.M)
  A := alphabet (Edge a)
  endpt := ends a
  cost _ := 1
  pos _ := zero_lt_one
  size := (Fintype.card_fin _).symm ▸ a.large
  connected x _ h step := a.mesh.walk x h (fun i y => step (i, y))
  ε := epsilon
  εpos := epsPos

open scoped Classical in
/-- Location within base/remaining lane: subpack head and mesh port. -/
abbrev Site (k : ℕ) := Vec k × Fin a.M

open scoped Classical in
/-- One cell per box-site pair (market sites are the mesh ports). -/
@[implicit_reducible]
def shape (D : Type) [Fintype D] (k : ℕ) : Shape where
  market := market a
  R := alphabet (Vec k)
  L := alphabet (Site a k)
  C := alphabet Unit
  T := alphabet ((D × Vec k) ⊕ Edge a)

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

open scoped Classical in
/-- This exit pin is assigned here. -/
def wired (s : Sizes D) (x : Site a k) (pin : Port D × Vec k) : Prop :=
  spot a s (some pin.1) pin.2 = x

open scoped Classical in
/--
Connector via arbitrary representative: if assigned a bundle for
a signed exit, follow it to counterpart at neighbor. Else self-link.
-/
def link (S : Role D → Sizes D) (off : Port D → Vec k)
    (x : Site a k) : Role D × Site a k :=
  if h : ∃ pin, wired a (S none) x pin then
    let p := h.choose
    (some p.1, spot a (S (some p.1)) (some (rev p.1)) (off p.1 + p.2))
  else (none, x)

open scoped Classical in
/-- New direction step: specify walk and target location there. -/
def step (S : Role D → Sizes D) (off : Port D → Vec k)
    (x : Site a k) : Dir a → Role D × Site a k
  | .inl _ => link a S off x
  | .inr j => (none, x.1, a.mesh.step j x.2)

open scoped Classical in
/-- The layout of a box with the single active slot `top s.t i` and mesh spots as body and exit
sites. -/
def layout (s : Sizes D) (l : Vec k) : Layout (shape a D k) k D where
  active i := decide (l = top s.t i)
  body i := (spot a s none i).2
  exit i d := (spot a s (some d) i).2

open scoped Classical in
/--
Old cables use connector; supplies use mesh. Tags remember
original direction and outgoing slot, or supply edge.
-/
def route (off : Port D → Vec k) : Routes (shape a D k) k D (Dir a) where
  old i d := (some (.inl 0), Sum.inl (d.1, if d.2 then off d + i else i))
  supply e := (some (.inr e.1), Sum.inr e)

open scoped Classical in
/-- The history that first applies the role `r` and then stays put. -/
def request (r : Role D) : H D (k + 2) := (r, here (k + 1))

open scoped Classical in
/-- The local refresh rule built from role sizes and port offsets, using mesh routes. -/
def build (S : Role D → Sizes D) (off : Port D → Vec k) :
    Local (shape a D k) k D (Dir a) (H D (k + 2)) where
  layout := layout a (S none)
  owner := top (S none).t
  dart _ x d :=
    let dest := step a S off x d.1
    (request dest.1, dest.2)
  pull _ x _ := (request none, x)
  routes _ _ := route a off

open scoped Classical in
/-- See enough to compute schedules here and at neighbors. -/
def stencil : Stencil (shape a D k) k D (Dir a) where
  H := H D (k + 2)
  path := path
  rule w := build a (fun r => localSizes a (child w r)) (w.shift (here (k + 2)))

variable (f : Fabric D B (Y × Vec k))

open scoped Classical in
/-- The offset component of the dart of the fabric at base `b` along port `d`. -/
def off b (d : Port D) := (f.graph.dart b d).2.2

open scoped Classical in
/-- The schedule at the base reached from `b` through the role `r`. -/
def near b r := schedule a f (nb f b r)

open scoped Classical in
/-- Pattern expressed via actual schedules. -/
def pattern := (stencil a).assemble ((stencil a).loc f.graph)
  (fun b => build a (near a f b) (off f b))

open scoped Classical in
lemma real_pattern : (stencil a).pattern f = pattern a f := by
  unfold Stencil.pattern pattern
  congr 1
  funext b
  change build a (fun r => localSizes a (child (win f _ b) r))
    ((win f _ b).shift (here (k + 2))) = _
  simp only [child_win, local_win]
  simp only [win, path_here]
  rfl

open scoped Classical in
lemma slots_eq b (l : Vec k) :
    slots (pattern a f) (b, l) = packet (span f b) l := by
  ext i
  simp only [slots, mem_filter, mem_univ, true_and, mem_packet]
  change decide (l = top (span f b) i) = true ↔ _
  simp [eq_comm]

open scoped Classical in
/-- The group offset for role `r` at base `b`, zero for the role `none`. -/
def offset (b : B) (r : Role D) : Y :=
  r.elim 0 (fun p => (f.graph.dart b p).2.1)

open scoped Classical in
omit [Fintype B] [Fintype Y] in
lemma loc b r : (stencil a).loc f.graph b (request r) = (nb f b r, offset f b r) := by
  unfold Stencil.loc
  have h : (stencil (D := D) (k := k) a).path (request r) = r.toList := by
    change _ ++ path (here (k + 1)) = _
    rw [path_here, List.append_nil]
  rw [h]
  cases r
  · rfl
  · simp [Frame.walk, Frame.send, nb, offset]

open scoped Classical in
local notation "pat" => pattern a f

open scoped Classical in
lemma active_iff b (l : Vec k) i :
    ((pat).layout (b, l)).active i ↔ l = (pat).owner b i :=
  decide_eq_true_iff

open scoped Classical in
lemma pull m b (x : Site a k) y :
    ((pat).plan m).pullNode (((b, x), y), ()) = (((b, x.1), y), x.2) := by
  let z := (stencil a).loc f.graph b (request none)
  change (((z.1, x.1), z.2 + y), x.2) = _
  unfold z
  rw [loc]
  change (((b, x.1), (0 : Y) + y), x.2) = _
  rw [zero_add]

open scoped Classical in
/-- The mesh step at base `b` computed from the neighbouring schedules and port offsets. -/
def direction b := step a (near a f b) (off f b)

open scoped Classical in
lemma sent m j t b x y :
    ((pat).plan m).graph.send (j, t) ((b, x), y) =
      let dest := direction a f b x j
      ((nb f b dest.1, dest.2), offset f b dest.1 + y) := by
  let d := direction a f b x j
  let z := (stencil a).loc f.graph b (request d.1)
  change ((z.1, d.2), z.2 + y) = ((nb f b d.1, d.2), offset f b d.1 + y)
  unfold z
  rw [loc]

open scoped Classical in
lemma send_mesh m j t b (x : Site a k) y :
    ((pat).plan m).graph.send (.inr j, t) ((b, x), y) = ((b, x.1, a.mesh.step j x.2), y) := by
  rw [sent]
  simp [direction, step, nb, offset]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Refresh
