/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Contract

/-! # Wallets, ports, bills and moves -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable (P)

open scoped Classical in
/-- Port annotation: rate with error allowance; optional key indicating toll;
hero flag (for ports holding execution results); id for freshness. -/
structure Stamp where
  /-- The natural number identifier of the port annotation, used for freshness. -/
  id : ℕ
  /-- The optional catalog key indicating the toll attached to the port. -/
  source : Option P.C.Key
  /-- The Boolean flag marking ports that hold execution results. -/
  hero : Bool
  /-- The real rate annotated on the port. -/
  rate : ℝ
  /-- The nonnegative error allowance accompanying the rate. -/
  err : ℝ
  nn : 0 ≤ err

open scoped Classical in
/-- A wallet port. -/
structure Port where
  /-- The shape of the signal carried by the wallet port. -/
  shape : Shape P.g
  /-- The annotation of the port, recording its identifier, rate, error and flags. -/
  stamp : P.Stamp

open scoped Classical in
/-- Wallet catalog. -/
abbrev W : Catalog P.g where
  Key := P.Port
  shape := Port.shape
  Aux := P.C.Aux
  auxSym := P.C.auxSym

open scoped Classical in
/-- Slot list in the wallet catalog. -/
abbrev Lot := SlotList P.W.Slot

open scoped Classical in
/-- Fresh port stamp associated to a key. -/
def tag (k : P.C.Key) : P.Stamp where
  id := 0
  source := some k
  hero := false
  rate := P.rate (.key k)
  err := P.s.dust
  nn := by
    unfold Scale.dust Scale.H
    exact inv_nonneg_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)

open scoped Classical in
/-- The port of a key, carrying its shape and tag. -/
abbrev supplier (k : P.C.Key) : P.Port :=
  ⟨P.C.shape k, P.tag k⟩

open scoped Classical in
/-- The renaming from supply symbols to wallet symbols, sending keys to their supplier ports. -/
def supply : Rename P.C.Sym P.W.Sym where
  slot
    | .key k => .key (P.supplier k)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

variable {P} {α K I : Shape P.g}

open scoped Classical in
/-- Supplier port tagged by a primitive key (unlimited). -/
def Port.Native (t : P.Port) : Prop := ∃ k, t = P.supplier k

open scoped Classical in
/-- The rate of a slot: the stamp rate for a key, and the auxiliary rate otherwise. -/
def wrate : P.W.Slot → ℝ
  | .key k => k.stamp.rate
  | .aux a => P.rate (.aux a)

open scoped Classical in
/-- The error of a slot: the stamp error for a key, and the dust for an auxiliary slot. -/
def werr : P.W.Slot → ℝ
  | .key k => k.stamp.err
  | .aux _ => P.s.dust

open scoped Classical in
/-- Cost charged for using this slot in a move. -/
def toll : P.W.Slot → ℝ
  | .key k => k.stamp.source.elim 0 fun b => P.cost (.key b)
  | .aux a => P.cost (.aux a)

open scoped Classical in
/-- The total toll of a lot. -/
def Lot.bill (l : P.Lot) : ℝ := l.total toll

open scoped Classical in
/-- Summed fixed rate. -/
def wr (x : Bundle P.W α) : ℝ := x.slots.total wrate

open scoped Classical in
/-- Summed error allowance on rate. -/
def we (x : Bundle P.W α) : ℝ := x.slots.total werr

open scoped Classical in
/-- The one-key bundle associated to a stamp. -/
@[implicit_reducible] def Stamp.one (s : P.Stamp) (α : Shape P.g) : Bundle P.W α :=
  Bundle.single P.W ⟨α,s⟩

open scoped Classical in
variable (P) in
/-- Assign a wallet port for each token; for seeds use the supplier port. -/
structure Mask where
  /-- The stamp assigned to each token, equal to the supplier stamp on seed tokens. -/
  tag : P.C.Tok → P.Stamp
  seed (k) : tag (.seed k) = P.tag k

open scoped Classical in
/-- The port of a token under a mask, carrying its shape and tag. -/
abbrev Mask.port (m : P.Mask) (t : P.C.Tok) : P.Port := ⟨t.shape, m.tag t⟩

open scoped Classical in
/-- The renaming from token symbols to wallet symbols determined by the mask. -/
def Mask.play (m : P.Mask) : Rename P.C.tokens.Sym P.W.Sym where
  slot
    | .key t => .key (m.port t)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

open scoped Classical in
/-- The bundle over ports obtained by applying the mask's port map to a token bundle. -/
@[implicit_reducible] def Mask.portfolio (m : P.Mask) (x : Bundle P.C.tokens α) : Bundle P.W α :=
  ⟨x.l.map m.port, x.coords⟩

open scoped Classical in
variable (P) in
/-- Wallet state. Shelf counts, ink and net spend for accounting;
`q` price table; `wire` auxiliary price used in comparisons. -/
structure Wallet where
  /-- The number of copies of each port held in the wallet. -/
  shelf : P.Port → ℕ
  /-- The real amount of ink recorded for accounting in the wallet. -/
  ink : ℝ
  /-- The real net spend recorded by the wallet. -/
  spent : ℝ
  /-- The price table `q` of the wallet. -/
  q : Db P.W.Sym P.K
  /-- The auxiliary real price of a bundle on `K.prod I` with an image bundle, used in comparisons.
  -/
  wire {K I : Shape P.g} (b : Bundle P.W (K.prod I)) (i : Bundle P.W I) : ℝ

open scoped Classical in
/-- Requested cash redemption on a target portfolio. List of approved coupons,
applied *jointly* on components of the wired portfolio; see bank laws for conditions. -/
structure Bill (P : Palette) where
  /-- The list of approved coupons, applied jointly to components of the wired portfolio. -/
  coupons : SlotList (Coupon P.C P.roll)
  accept : coupons.All P.accept
  /-- The target portfolio bundle on the product of the source shapes of the coupons. -/
  target : Bundle P.W (Coupon.pi coupons.slot).src

open scoped Classical in
/-- The product coupon of all the coupons of a bill. -/
abbrev Bill.ticket (b : P.Bill) := Coupon.pi b.coupons.slot

open scoped Classical in
/-- The total of the fees of the source volumes of the coupons of a bill. -/
def Bill.fee (b : P.Bill) := b.coupons.total fun d => P.s.fee d.src.vol

namespace Wallet

open scoped Classical in
/-- Number of copies needed. -/
def needs (l : P.Lot) (k : P.Port) : ℕ :=
  l.total fun s => if s = .key k then 1 else 0

open scoped Classical in
/-- A list can be drawn, counting occurrences of each port not supplied fresh. -/
def Has (w : P.Wallet) (l : P.Lot) : Prop :=
  ∀ k : P.Port, ¬ k.Native → needs l k ≤ w.shelf k

open scoped Classical in
/-- A cold query. -/
abbrev Cold (P : Palette) := Block P.W.Sym Clock.dry

open scoped Classical in
/-- The cost of the block `A` with no mode in the wallet's price data. -/
def cold (w : P.Wallet) (A : Cold P) := w.q.cost none A

open scoped Classical in
/-- The inequalities bounding shelves, ink, spending, cold costs and wires after consuming a lot. -/
structure Move (w : P.Wallet) (l : P.Lot) (w' : P.Wallet) : Prop where

  shelf (k) : w.shelf k ≤ w'.shelf k + needs l k
  ink : w'.ink ≤ w.ink + l.size
  spent : w'.spent ≤ w.spent + l.bill
  cold (A : Cold P) (h : w.Has (l.prod A.slots)) : w'.cold A ≤ w.cold A
  wire {K I : Shape P.g} (b : Bundle P.W (K.prod I)) (i : Bundle P.W I)
      (h : w.Has (l.prod (b.slots.prod i.slots))) : w'.wire b i ≤ w.wire b i

open scoped Classical in
/-- Mint copies on a previously unstocked port with no toll. -/
structure Mint (w w' : P.Wallet) (t : P.Port) (hero : Bool) (n : ℕ) : Prop where
  source : t.stamp.source = none
  hero : t.stamp.hero = hero
  fresh : w.shelf t = 0
  copies : n ≤ w'.shelf t

open scoped Classical in
/-- Warm-up block per hot place. -/
abbrev Warm (P : Palette) := ∀ v : P.K.V, Block P.W.Sym (P.K.ports (some v))

open scoped Classical in
/-- The background block at an optional clock place: empty for `none`, the warm block otherwise. -/
@[implicit_reducible] def back (ws : Warm P) : (v : Option P.K.V) → Block P.W.Sym (P.K.ports v)
  | none => .nil
  | some v => ws v

open scoped Classical in
/-- Block price after masking, as marginal in presence of warm-up. -/
def quotes (w : P.Wallet) (ws : Warm P) (m : P.Mask) (v : Option P.K.V)
    (A : Block P.C.tokens.Sym (P.K.ports v)) : ℝ :=
  w.q.cost v ((back ws v).prod (A.map m.play)) - w.q.cost v (back ws v)

end Wallet

end OAI.NumberTheory.EllipticRank.Inv.Palette
