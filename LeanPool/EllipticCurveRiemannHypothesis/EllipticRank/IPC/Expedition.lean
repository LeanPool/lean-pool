/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Machine
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Contract

/-! # Expedition data, tests, labels and quotes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)

open _root_.OAI.NumberTheory.EllipticRank.Inv

open scoped Classical in
/-- Expedition data. -/
structure Expedition (E : Env) (P : Palette) where
  /-- The translator machine of the expedition over the grid `P.g`. -/
  machine : Machine E P.g
  /-- The embedding of the places of the clock into those of the environment. -/
  place : P.K.V ↪ E.Place
  ports_eq (v) : P.K.hot v = E.port (some (place v))

  /-- Shared root; always held at zero. -/
  y : E.Root
  /-- The real `leak` parameter of the expedition. -/
  leak : ℝ
  /-- The base type of the raw station for each catalog slot. -/
  Base : P.C.Slot → Type
  /-- The raw station over `E.C` for each catalog slot. -/
  raw (s : P.C.Slot) : Station E.C (Base s)
  /-- The symbol signal on `E.Ω` issued by each seat of a raw station. -/
  issue (s) (x : E.Seat (raw s)) : E.Ω → P.C.Sym s

namespace Expedition

variable {E : Env} {P : Palette} (D : Expedition E P)

open scoped Classical in
/-- The map on optional clock places induced by `D.place`. -/
def mode : Option P.K.V → E.Mode := Option.map D.place

open scoped Classical in
lemma ports (v) : P.K.ports v = E.port (D.mode v) := by
  cases v
  · rfl
  · exact D.ports_eq _

open scoped Classical in
/-- A test on the clock ports transported to the expedition's ports. -/
def test {Ω : Type} (v : Option P.K.V) (T : Test (P.K.ports v) Ω) :
    Test (E.port (D.mode v)) Ω :=
  cast (congrArg (Test · Ω) (D.ports v)) T

open scoped Classical in
/-- Remaining height budget on this trace. -/
def spent (τ : E.Trace) : ℝ :=
  (∑ r ∈ τ.roots, r.ht) - ∑ v, P.K.wt v * τ.earned (D.place v)

open scoped Classical in
/-- Seats for a lot of fresh occurrences. -/
abbrev Fresh (l : SlotList P.C.Slot) := E.Batch fun i => D.raw (l.slot i)

open scoped Classical in
/-- The context sample whose symbols are the issued values of the fresh draw. -/
def label (c : Ctx P.C.Sym) (x : D.Fresh c.toSlotList) : E.Ω → c.Ω :=
  fun w => c.symbols.symm (fun i => D.issue _ (x.seat i) w)

open scoped BigOperators

open scoped Classical in
/-- Cash redemption against a final frame on a trace. -/
def Pay (τ : E.Trace) (G : Exact E.Ω) (d : Coupon P.C P.roll) (fee : ℝ) : Prop :=
  ∀ x, D.machine.Typed d.src x → τ.Live G x →
    ∀ z : D.Fresh d.noise.slots, Disjoint τ.roots z.roots →
      P.s.L * τ.H G x -
      2 * P.s.L * (𝔼 t, (τ.enlarge z.roots).H
        (G + tap z.sym)
        (fun w r => d.test t (x w r, D.label d.noise.ctx z w r))) -
      d.S - fee ≤ D.spent τ

open scoped Classical in
/-- IPC hypotheses. -/
structure Ready : Prop where
  weights (v) : P.K.wt v = DeskTheory.wt E.K
  works : D.machine.Works
  forward (α : Shape P.g) (h : α.vol ≤ P.s.H) :
    D.machine.Forward α P.s.dust
  active (α : Shape P.g) (h : α.vol ≤ P.s.H) :
    D.machine.Active α (P.s.fee α.vol)

  y_ht : D.y.ht = 0
  leak_nn : 0 ≤ D.leak
  cost (s) : E.ht (D.raw s) ≤ P.cost s
  rate (s) : E.rate (D.raw s) = P.rate s
  issue_typed (k x) :
    D.machine.Typed (P.C.shape k) (D.issue (.key k) x)
  issue_perm (π : E.Perm) (h : π.root D.y = D.y) (s x) :
    D.issue s (x.perm π) = D.issue s x ∘ π.act
  issue_raw (s x) : ∃ r, x.sym = r ∘ D.issue s x
  issue_live (s x) (τ : E.Trace) :
    τ.Live (tap x.sym + tap D.y.sym) (D.issue s x)
  issue_price (s x) (t : ℝ) (τ : E.Trace) :
    τ.May (tap (D.issue s x) t) (tap x.sym t + tap D.y.sym) (|t| * P.s.dust)
  issue_leak (s x) (τ : E.Trace) :
    τ.May (tap (D.issue s x)) (tap x.sym + tap D.y.sym (-1)) D.leak
  absorb (k : P.C.Key) (x z : E.Seat (D.raw (.key k))) (f : E.Seat D.machine.fuel)
      (h : [D.y, x.root, z.root, f.root].Nodup) :
    (Trace.start {D.y, x.root, z.root, f.root}).H
      (tap D.y.sym + tap x.sym + tap z.sym + tap f.sym)
      (D.issue (.key k) x - D.machine.T f _ (D.issue (.key k) z))
      ≤ P.rate (.key k) + P.s.dust

  cash (l : SlotList (Coupon P.C P.roll)) (h : l.All P.accept) (len : (l.size : ℝ) ≤ P.s.H)
      (τ : E.Trace) (earned : ∀ v, 0 ≤ τ.earned v)
      (y : D.y ∈ τ.roots)
      (side : Exact E.Ω) (g : τ.Good (tap D.y.sym + side)) :
    D.Pay τ (tap D.y.sym + side) (Coupon.pi l.slot) (l.total fun d => P.s.fee d.src.vol)

open scoped Classical in
/-- Price reading at one context on a trace with side test, given a base price. -/
def Reads (τ : E.Trace)
    (p : P.Table) (v : Option P.K.V) (side : Test (E.port (D.mode v)) E.Ω) (base : ℝ)
    (c : Ctx P.C.tokens.Sym) (x : E.Ω → c.Ω) : Prop :=
  ∀ s t,
    let T := widen (tap D.y.sym) + side + (D.test v (c.reveals s + t)).pull x
    τ.Valid (D.mode v) T ∧ p ⟨c, v, s, t⟩ = τ.q (D.mode v) T - base

open scoped Classical in
/-- The typing condition on a signal at a token slot: machine typing for keys and none for
auxiliaries. -/
def type : (s : P.C.tokens.Slot) → (E.Ω → P.C.tokens.Sym s) → Prop
  | .key k => D.machine.Typed k.shape
  | .aux _ => fun _ => True

open scoped Classical in
/-- The conditions that make a price table `p` valid for the menu `m`. -/
structure Quote (m : P.Menu) (p : P.Table) : Prop where
  fresh (v : Option P.K.V) :
    ∃ (τ : E.Trace) (side : Test (E.port (D.mode v)) E.Ω),
      D.y ∈ τ.roots ∧
      τ.Valid (D.mode v) (widen (tap D.y.sym) + side) ∧
      (v = none → ∃ G : Exact E.Ω, side = widen G ∧ G.stamp 0 = G ∧
        τ.Good (tap D.y.sym + G) ∧
        τ.p (tap D.y.sym (-1) + G) ≤ -D.y.e + P.s.H * D.leak) ∧
      ∀ (c : Ctx P.C.Sym), m.fits (P.C.offer.ctx c).toSlotList →
        ∀ (z : D.Fresh c.toSlotList), Disjoint τ.roots z.roots →
          D.Reads (τ.enlarge z.roots) p v side (τ.q _ (widen (tap D.y.sym) + side))
            (P.C.offer.ctx c) (D.label c z)
  realization (v : Option P.K.V) (c : Ctx P.C.tokens.Sym) (h : m.fits c.toSlotList) :
    ∃ (τ : E.Trace) (side : Test (E.port (D.mode v)) E.Ω) (base : ℝ) (x : E.Ω → c.Ω),
      D.y ∈ τ.roots ∧
      (∀ i, D.type _ (c.sym i ∘ x)) ∧
      D.Reads τ p v side base c x ∧
      ∀ (b : Ctx P.C.Sym), m.fits ((P.C.offer.ctx b).prod c).toSlotList →
        ∀ (z : D.Fresh b.toSlotList), Disjoint τ.roots z.roots →
          D.Reads (τ.enlarge z.roots) p v side base
            ((P.C.offer.ctx b).prod c) (fun w => (D.label b z w, x w))

open scoped Classical in
/-- For each menu, the set of price tables satisfying `Quote`. -/
def extra : P.Extra := fun m => {p | D.Quote m p}

/- IPC target (proved in Bank): (D : Expedition E P) → D.Ready → Nonempty (P.Bank D.extra). -/

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
