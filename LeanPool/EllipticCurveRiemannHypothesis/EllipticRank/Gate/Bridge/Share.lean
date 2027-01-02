/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Bridge.Display
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Cash

/-! # Sharing rates and ranks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
variable {E : Env}

open scoped Classical in
attribute [local instance] Kit.flow_laws

variable {A : Type}

open scoped Classical in
/-- A packet cashing a signal. -/
def Share (τ : E.Trace) (X : Exact E.Ω) (f : E.Ω → A) (p : Packet E.flow A) : Prop :=
  ∃ z, τ.Coin X z (Kit.st p.desk.2) ∧ f = p.signal ∘ z

variable {τ : E.Trace} {X : Exact E.Ω} {f : E.Ω → A}
  {p : Packet E.flow A}

namespace Share
variable (h : Share τ X f p)
include h

open scoped Classical in
lemma ht (s : Finset E.Place) :
    E.ht (Kit.st p.desk.2) + wt E.K * (∑ v ∈ s, τ.earned v) ≤ ∑ r ∈ τ.roots, r.ht :=
  h.choose_spec.1.height s

open scoped Classical in
lemma rate : E.rate (Kit.st p.desk.2) = τ.H X f := by
  rcases h with ⟨_,c,rfl⟩
  refine c.rate.trans (le_antisymm ?_ ?_)
  · exact c.frame.H_mono (c.live.map p.signal) fun _ _ e => p.inj e
  · exact c.frame.H_mono c.live fun _ _ => congrArg p.signal

open scoped Classical in
lemma rank (T : Exact A) :
    p.deck.rank none (T.dil E.D) / E.Z ≤ τ.p (X.stamp 0 + T.pull f) := by
  rcases h with ⟨_,c,rfl⟩
  rw [Packet.deck,Deck.rank_mk]
  have l := c.Q_le (T.pull p.signal)
  rw [Test.pull_dil,Test.pull_pull] at l
  exact l

open scoped Classical in
lemma joint {s} {B F : Type} {g : E.Ω → B} {b : Deck E.flow B}
    (x : Display s g b) (d : Disjoint τ.roots s) (k : A × B → F) :
    ((p.deck.prod b).push k).ent * (E.D / E.Z) ≤
      Hw τ X s (fun u => k (f u,g u)) := by
  rcases h with ⟨z,c,rfl⟩
  rcases x with ⟨_,r,q,rfl,rfl,rfl⟩
  simp only [Function.comp_apply]
  rw [Hw_vec r c.frame d ((left_Lw c.live).map₂ (right_Lw (L₀_vec r))
    (fun u v => k (p.signal u,q v)))]
  rw [Packet.deck,Deck.prod_mk,Deck.push_mk,Deck.ent_mk]
  exact c.H_ctx r d (fun z => k (p.signal z.1,q z.2))

end Share

open scoped Classical in
/-- The packet built from the bundle of the station `x` on the range of `f`. -/
abbrev rangePacket (x : Station E.C (Set.range f)) : Packet E.flow A :=
  ⟨E.bundle x,Subtype.val,Subtype.val_injective⟩

open scoped Classical in
lemma rangePacket_share (x : Station E.C (Set.range f))
    (c : τ.Coin X (wrap f) x) :
    Share τ X f (rangePacket x) := ⟨_,c,rfl⟩

end OAI.NumberTheory.EllipticRank.Gate
