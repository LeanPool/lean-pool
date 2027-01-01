/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Hinge.Triad

/-! # Behaviour of the turn maps on tracks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Theater.Frame
variable {F : t.Frame r}

open scoped Classical in
lemma Track.pm_map (j : Bool) (x : F.Track a) (e : a.Hom b) :
    (pm j x).map e = pm j (x.map e) := by
  cases j
  · exact Track.ext fun _ _ => _root_.map_neg e _
  · rfl

namespace Gear
variable (g : F.Gear) (j : Bool)

open scoped Classical in
/-- Signed translation. -/
abbrev turn (x : F.Track a) := pm j (g.go x)

open scoped Classical in
lemma turn_map (x : F.Track a) (e : a.Hom b) :
    Agree (g.turn j (x.map e)).sig ((g.turn j x).map e).sig := by
  unfold turn
  rw [Track.pm_map]
  cases j
  · exact (g.go_map x e).neg
  · exact g.go_map x e

open scoped Classical in
lemma turn_pair (x : F.Track a) (y : F.Track b) :
    g.turn j (x.pair y) = (g.turn j x).pair (g.turn j y) := by
  unfold turn
  rw [go_pair]
  cases j <;> rfl

open scoped Classical in
lemma turn_flip (x : F.Track a) :
    g.turn (!j) x = -g.turn j x :=
  pm_flip ..

open scoped Classical in
lemma turn_listen (x : F.Track a) : (g.turn j x).Listen (t.s^8*a.vol) x := by
  cases j
  · exact (g.listen x).by_eq fun _ _ => congrArg (- ·)
  · exact g.listen x

variable {c : Shape (t.g r)}

open scoped Classical in
/-- Fee to read two assays with second wire increment. -/
lemma bend (x z : F.Track a) (e : a.Hom c) :
    ((x.map e).pair ((z + g.turn j x).map e)).H ≤
      (x.map e).H + (z.map e).H + t.s^8*c.vol := by
  let l := Track.Listen.self (x := (x.map e).pair (z.map e))
  have k := (l.fst.chain (g.turn_listen j (x.map e))).change (g.turn_map j x e)
  have m := (l.fst.pair (l.snd.add k)).entropy
  rw [Track.add_map]
  exact m.trans (add_le_add ((x.map e).pair_cap _) (by simp))

open scoped Classical in
/-- Transfer the bend from second test's input to its noise,
with listening fee. -/
lemma bend_pair (x z : F.Track a) (u v : F.Track b)
    (e : (a.prod b).Hom c) :
    (((x.pair u).map e).pair (((z+g.turn j x).pair v).map e)).H ≤
      ((x.pair u).map e).H + ((z.pair (v + g.turn (!j) u)).map e).H + t.s^8*c.vol := by
  have k := g.bend j (x.pair u) (z.pair (v + g.turn (!j) u)) e
  rw [turn_pair] at k
  have d : z.pair (v + g.turn (!j) u) + (g.turn j x).pair (g.turn j u)
      = (z + g.turn j x).pair (v + g.turn (!j) u + g.turn j u) := rfl
  rw [d,show v + g.turn (!j) u + g.turn j u = v by simp [turn_flip]] at k
  exact k

end Gear

open scoped Classical in
/-- The gear of `t.clean r s` given by the motor `f` whose root belongs to `s`. -/
abbrev gears {s} (f : t.Motor r) (m : f.root ∈ s) : (t.clean r s).Gear :=
  ⟨f,L₀_mem _ m⟩

end Theater.Frame

open scoped Classical in
lemma Pile.Steady.rate {p : Pile t r a} {δ} (h : p.Steady δ)
    {s} (x y : p.Seat) (f : t.Motor r)
    (l : x.root ∈ s) (k : y.root ∈ s) (m : f.root ∈ s)
    (xy : x.root ≠ y.root) (xf : x.root ≠ f.root) (yf : y.root ≠ f.root) (j : Bool) :
    (y.sing k + (gears f m).turn j (x.sing l)).H ≤ p.e + δ := by
  let v : Hinge p := ⟨x,y,f,xy,xf,yf,j⟩
  have e : v.roots ⊆ s := Finset.union_subset
    (Finset.union_subset (Finset.singleton_subset_iff.mpr l)
      (Finset.singleton_subset_iff.mpr k)) (Finset.singleton_subset_iff.mpr m)
  have a : (y.sing k + (gears f m).turn j (x.sing l)).sig = v.z.sig := by
    cases j <;> rfl
  change H₀ s _ ≤ _
  rw [a,H₀_subset e v.z.live]
  exact sub_le_iff_le_add'.mp (h v)

end OAI.NumberTheory.EllipticRank.Gate
