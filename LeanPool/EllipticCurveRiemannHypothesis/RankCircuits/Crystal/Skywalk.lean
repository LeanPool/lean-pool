/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Patrol
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Overpass
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lantern.Weld
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Badges and stickers on casts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX

variable (z : Archive) [z.Ukulele]

open Arena Tunnel
variable {s : Slot} {l : Low s}
variable {z} [z.Printer] [z.Weld]
variable {a : (z.Pool s).Aut} {f : z.k.Iris → HPerm (Actor z.E)} {g : z.k.Iris → ActorMat z.E}

omit [z.Printer] [z.Weld] in
/-- The condition that the entry `A i j` is nonzero. -/
@[internal] def Treads (z : Archive) (A : ActorMat z.E) (i j) := A i j ≠ 0

theorem Badge.cast {x y : z.Cast}
    (h : z.Badge a g)
    (ex : z.Exposed l (z.enact x)) (ey : z.Exposed l (z.enact y))
    (thin : ∀ i : z.k.Iris, z.Stop s i.p → Sleek (g i))
    (sends : ∀ i : z.k.Iris, z.Stop s i.p → ∀ r c, z.Treads (g i) r c → y r = x c) :
    a (z.onto l (z.enact x)) = z.onto l (z.enact y) := by
  obtain ⟨_,u,hu,rfl,e⟩ := h
  refine overpass_eq ex ey hu fun p hp => ?_
  obtain ⟨A,cover,h⟩ := sleek_lift (z.pool_test l hp) (hu p hp)
    (by rintro i rfl; rw [e i hp]; exact thin i hp)
  have aud : NF.Audition A :=
    ⟨h.1.2.1,by trop [h.1.1.price,NF.price_nonneg A]⟩
  refine ⟨A,1,h,?_⟩
  rw [driveActor_one, Arena.Obj.Iso.one_apply]
  refine z.driveActor_enact aud fun r c ne => ?_
  obtain ⟨i,rfl,ne⟩ := cover r c ne
  refine sends i hp r c ?_
  rw [← e i hp]
  exact ne
theorem Sticker.cast {x y : z.Cast}
    (h : z.Sticker a f)
    (ex : z.Exposed l (z.enact x)) (ey : z.Exposed l (z.enact y))
    (sends : ∀ i : z.k.Iris, z.Stop s i.p → ∀ j, y (f i j) = x j) :
    a (z.onto l (z.enact x)) = z.onto l (z.enact y) :=
  h.badge.cast ex ey (fun _ _ => sleek_pm _) fun i hp r c ne => by
    classical
    rw [Treads,NF.pm_apply,ite_ne_right_iff] at ne
    rw [ne.1]
    exact sends i hp c

end OAI.NumberTheory.RankCircuits.Archive
