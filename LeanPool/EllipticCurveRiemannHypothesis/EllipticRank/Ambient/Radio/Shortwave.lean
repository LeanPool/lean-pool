/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Radio.Bridgehead
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Radio.Reception
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Tide.Floodgate
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Specimens, cells and pigments -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape sceneOf

namespace Run
open Filter
variable (z : Run)
    {R U : z.feed.sig.Wire} {p : HPrime} {x : z.Pool R} {r : z.Horn R}

/-- The atomic proposition `P.Trial A x F.Seats` for the prime `p` and pool `x`, the type of
specimens. -/
@[internal] def specimen (p : HPrime) (x : z.Pool R) :=
  ℙᵃ(P.Trial A x F.Seats)

/-- The cell `D.c` of the specimen `D`. -/
@[internal] def cell (D : z.specimen p x) : z.cfg.Cell p := ★(D.c)

/-- The proposition `D.Sees t` that the specimen `D` sees the call `t`. -/
@[internal] def Sees (D : z.specimen p x) (t : z.Call r) := ★(D.Sees t)

lemma sees_add (D : z.specimen p x) (a b : z.Call r) :
    z.Sees D (a+b) ↔ z.Sees D a ∧ z.Sees D b := by
  standardize; exact D.sees_add ..

variable {I : NSA.Obj.{0}} {s : z.Horn U}

/-- The vector over `I` of the specimen cell given by `D.val` of the audible tapes along `g` and
`f`. -/
@[internal] def pigment (D : z.specimen p x) (g : z.Via R U)
    (f : z.Lineup I s) : z.cfg.vec (z.cell D) I :=
  ℙᵃ(D.val (P.audibleTapes x g f))

section
variable [z.toPlayhouse.OffBook] [fin : HFinite I] (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (h : z.cfg.sea ≤ X)
    {a : z.Call r} {f : z.Lineup I s} {g : z.Via R U}
    (e : z.Relay g a (z.siren f X))
include hp h e

lemma relay_sees (D : z.specimen p x) (saw : z.Sees D a) :
    z.pigment D g f ∈ₗ X := by
  have q := z.score
  dstd with fin hp h e saw q
  let := @Fintype.ofFinite _ fin
  let := q.laws
  exact e.sees hp h D saw

lemma relay_free (b : z.Call r)
    (read : ∀ D : z.specimen p x, z.Sees D b → z.pigment D g f ∈ₗ X) :
    z.Bonus p x b a := by
  have q := z.score
  dstd with fin hp h e read q
  let := @Fintype.ofFinite _ fin
  let := q.laws
  exact e.free hp h b read

end

variable {z} {o : Obs z.G}

namespace Session
variable (b : z.Session p o)

/-- Trials through silent calls. No need to assume non-bottom. -/
def filter : Filter (z.specimen p b.load) where
  sets := {U | ∃ a, z.Valid a ∧ b.Silent a ∧
    ∀ D, z.Sees D a → D ∈ U}
  univ_sets := ⟨0,FQ.Input.valid_zero,b.silent_zero,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨a,v,s,h⟩ l
    exact ⟨a,v,s,fun D hd => l (h D hd)⟩
  inter_sets := by
    rintro _ _ ⟨a,v,s,h⟩ ⟨u,w,t,k⟩
    refine ⟨a+u,v.add w,(b.silent_add v w).mpr ⟨s,t⟩, fun D hd => ?_⟩
    rw [sees_add] at hd
    exact ⟨h D hd.1,k D hd.2⟩

lemma sees_silent {a} (v : z.Valid a) (s : b.Silent a) :
    ∀ᶠ D in b.filter, z.Sees D a :=
  ⟨a,v,s,fun _ => id⟩

variable {b} [z.toPlayhouse.OffBook]

lemma Access.truth [HFinite I] (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (h : z.cfg.sea ≤ X)
    {d : z.Session p o} {g} (k : b.Access d g)
    (f : z.Lineup I d.horn) :
    d.pin ∈ₕ z.lock d.load f X ↔
      ∀ᶠ D in b.filter, z.pigment D g f ∈ₗ X := by
  obtain ⟨a,v,e,s⟩ := k.listen (z.valid_siren f X)
  change d.Silent _ ↔ _
  rw [← s]
  refine ⟨fun quiet => (b.sees_silent v quiet).mono (z.relay_sees hp h e),?_⟩
  rintro ⟨u,w,t,read⟩
  exact z.bonus hp b.cued w v (z.relay_free hp h e u read) t

end Session
end Run

end OAI.NumberTheory.EllipticRank.Casting
