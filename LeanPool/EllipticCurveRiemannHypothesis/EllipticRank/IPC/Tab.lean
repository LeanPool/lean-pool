/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Slide

/-! # Tab bounds and their closure properties -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

open scoped Classical in
/-- Bid with viability from reference test. Convenient for repeated extensions. -/
structure Tab (τ : E.Trace) (G X : Exact E.Ω) (x : ℝ) : Prop where
  good : τ.Good G
  bid : τ.Bid none X x
  known : τ.Knows X G

namespace Tab

variable {τ : E.Trace} {G X Y Z : Exact E.Ω} {x y : ℝ} {F : Type} {f : E.Ω → F}

open scoped Classical in
lemma mono (h : Tab τ G X x) (l : x ≤ y) : Tab τ G X y :=
  ⟨h.good,h.bid.mono l,h.known⟩

open scoped Classical in
lemma down (h : Tab τ G X x) (l : Y ≤ X) : Tab τ G Y x :=
  ⟨h.good,h.bid.down l,h.known.down l⟩

open scoped Classical in
lemma append (h : Tab τ G X x) (m : τ.May Y Z y) (l : Z ≤ X)
    (k : τ.Knows Y G) : Tab τ G (X + Y) (x+y) :=
  ⟨h.good,h.bid.use m l,h.known.add k⟩

open scoped Classical in
lemma extendOne (h : Tab τ G X x) (k : τ.Live G f) (l : tap f ≤ X) :
    Tab τ G (X + tap f 1) (x + τ.H G f) :=
  ⟨h.good,h.bid.extendOne (by simpa using h.known) h.good k l,h.known.add (Live.tap k 1)⟩

open scoped Classical in
/-- Stitch something onto this bid. -/
lemma grow (h : Tab τ G X x) (b : τ.Bid none Y y) (m : G.stamp 0 ≤ Y)
    (s : X.Stitch Y Z) (k : τ.Knows Z G) : Tab τ G (X+Z) (x+y) :=
  ⟨h.good,h.bid.preserve b m (by simpa using h.known) s,h.known.add k⟩

end Tab
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
