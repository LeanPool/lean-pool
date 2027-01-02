/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Deliver.Trial
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Flight.Ticket

/-!
# Compilations

Invariant built up over any mixed list. Before marking, a
finite-trim quote has the form of a card and a base earnings
subtraction, called a `Sheet`. An arithmetic compilation for it
gives a play over letters (with an auxiliary finite alphabet added):

* trades at the requested budget;
* after lifting finite trims to Flights, agrees in ledger costs.
  More precisely, the card's ledger (plus thermal coins offsetting
  the base earnings) expands to the play.

The compilation is common for all samples of all places, and
both sides of the comparison.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Bose Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.CT.Deliver
open Dusk
open Fan Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
         {c : Camp F M A}
         {τ : Type} {D : Decor τ}

open Session Layout OAI.NumberTheory.HeckeWeil.T

variable {L L' : Layout τ}

open scoped Classical in
/-- Local finite-trim data. -/
structure Sheet (D : Decor τ) (v : Tape.Local F A) where
  /-- The card, with its index type, used at each coordinate. -/
  card : Coord → Sigma (Card (K v) D)
  /-- The real base earnings subtracted at each coordinate, given a site price. -/
  base : Coord → ∀ {C : Tariff (K v)}, Price Site C → ℝ

namespace Sheet

variable {v : Tape.Local F A}

open scoped Classical in
/-- The product of two cards, packaged with its layout. -/
def cardProd (s t : Sigma (Card (K v) D)) : Sigma (Card (K v) D) :=
  ⟨_,D.prod s.2 t.2⟩

open scoped Classical in
/-- The product of two sheets: cards are multiplied and base earnings added. -/
def prod (s t : Sheet D v) : Sheet D v where
  card p := cardProd (s.card p) (t.card p)
  base p _ P := s.base p P + t.base p P

open scoped Classical in
/-- The sheet of a single ticket. -/
abbrev one (x : Ticket D (K v) Coord) : Sheet D v where
  card p := ⟨_,x.card p⟩
  base p := x.base p

open scoped Classical in
/-- The sheet of a list of tickets: the product of their cards and the sum of their bases. -/
abbrev many (xs : List (Ticket D (K v) Coord)) : Sheet D v where
  card p := ⟨Ticket.layout xs, D.prodList Ticket.L (fun x => x.card p) xs⟩
  base p _ P := (xs.map (fun x => x.base p P)).sum

open scoped Classical in
lemma many_cons (x : Ticket D (K v) Coord) (xs) :
    many (x :: xs) = (one x).prod (many xs) := rfl

open scoped Classical in
/-- Local base earnings in physical units. -/
def earned (s : Sheet D v) (R : Trial M) (l : Bool) (p : Session c v) : ℝ :=
  s.base (p.coord R.n) (p.price (R.room l) R.n) * R.meterUnit l

open scoped Classical in
lemma earned_prod (s t : Sheet D v) (R : Trial M) (l : Bool) (p : Session c v) :
    (s.prod t).earned R l p = s.earned R l p + t.earned R l p :=
  add_mul ..

end Sheet

open scoped Classical in
/-- All places, both sides. -/
abbrev Sheets (F : NF) (A : Finset Nat.Primes) (D : Decor τ) :=
  Bool → ∀ v : Tape.Local F A, Sheet D v

variable {P Q : Type} [Finite P] [Finite Q]

open scoped Classical in
/-- Flight lift and ledger expansion. -/
structure Tapeout (R : Trial M) (l : Bool) (v : Tape.Local F A) (s : Sheet D v)
    (x : Ledger c.deck.S v.val.1 (D.Let L × P)) where
  /-- The flight on the layout `L` at each positive time index. -/
  air : ℕ+ → D.Air Plane (K v) L
  /-- The real offset at each positive time index. -/
  offset : ℕ+ → ℝ
  model (p : Session c v) :
    (⟨L, (air p.t).gene p.k⟩ : Sigma (Card (K v) D)) = s.card (p.coord R.n)

  norm (d : c.Sample v) :
    Tendsto (fun p => s.earned R l p + offset p.t) (both d).toFilter (𝓝 0)
  expands : Expands (R.drop c l v air + coin offset) x

open scoped Classical in
/-- Letters splitting maps. -/
def left (D : Decor τ) (L L' : Layout τ) (x : D.Let (L ++ₗ L')) : D.Let L :=
  ((Layout.pack L L' D.alpha).symm x).1

open scoped Classical in
/-- The second component of an element of `D.Let (L ++ₗ L')` under the pack equivalence. -/
def right (D : Decor τ) (L L' : Layout τ) (x : D.Let (L ++ₗ L')) : D.Let L' :=
  ((Layout.pack L L' D.alpha).symm x).2

namespace Tapeout

variable {R : Trial M} {l : Bool} {v : Tape.Local F A}
variable {s t : Sheet D v} {x : Ledger c.deck.S v.val.1 (D.Let L × P)}
  {y : Ledger c.deck.S v.val.1 (D.Let L' × Q)}

open scoped Classical in
lemma drop_prod (a : ℕ+ → D.Air Plane (K v) L) (b : ℕ+ → D.Air Plane (K v) L') :
    R.drop c l v (fun j => D.airProd (a j) (b j)) =
      pre (left D L L') (R.drop c l v a) + pre (right D L L') (R.drop c l v b) := by
  simp only [Trial.drop_drops, Decor.airProd, Flight.drops_rows, Flight.drops_tensor,
    map_add, pre_pre]
  rfl

open scoped Classical in
lemma prod (h : Tapeout R l v s x) (k : Tapeout R l v t y) :
    Nonempty (Tapeout R l v (s.prod t) (P := P × Q)
      (pre (Prod.map (left D L L') Prod.fst) x + pre (Prod.map (right D L L') Prod.snd) y)) := by
  refine ⟨⟨fun j => D.airProd (h.air j) (k.air j), h.offset + k.offset, ?_, ?_, ?_⟩⟩
  · exact fun p => congr (congrArg Sheet.cardProd (h.model p)) (k.model p)
  · intro d
    rw [← add_zero (0:ℝ)]
    refine ((h.norm d).add (k.norm d)).congr fun p => ?_
    rw [Sheet.earned_prod, Pi.add_apply, add_add_add_comm]
  · have he := (h.expands.pull (left D L L')).add (k.expands.pull (right D L L'))
    simp only [map_add, pre_coin, pre_pre] at he
    rw [drop_prod, map_add, add_add_add_comm]
    exact he

open scoped Classical in
lemma nil : Nonempty (Tapeout (c := c) R l v (D := D) (.many [])
    (P := Unit) (L := empty) 0) := by
  refine ⟨⟨fun _ => .wire _ _ 0, 0, fun _ => rfl, fun d => ?_, ?_⟩⟩
  · simp only [Sheet.earned, List.map_nil, List.sum_nil, zero_mul,
      Pi.zero_apply, add_zero]
    exact tendsto_const_nhds
  · rw [map_zero, add_zero, Trial.drop_drops, Flight.drops_wire,
      stamp_congr (g := fun _ => ()), stamp_const]
    · exact expands_zero
    · simp

end Tapeout

variable [Fintype (Tape.Local F A)]

open scoped Classical in
/-- Compilation at the given budget, requiring separation of the
auxiliary alphabet. Fee here is in nominal units of price. -/
inductive Compiles (G : Gala c) (R : Trial M) (s : Sheets F A D) (fee : ℝ) : Prop
  | mk {L : Layout τ} {P : Type} [Finite P] [Nonempty P]
      (x : Play c (D.Let L × P))
      (trade : Trade G R.scale R.u x (fun a b => a.2 = b.2) (R.nominal * fee))
      (view : ∀ l v, Nonempty (Tapeout R l v (s l v) (Play.get l v x)))

variable {G : Gala c} {R : Trial M}

open scoped Classical in
lemma Compiles.nil : Compiles G R (D := D) (fun _ _ => .many []) 0 := by
  refine .mk (P := Unit) (L := empty) 0 ?_ ?_
  · exact (Trade.zero ..).mono (fun _ _ _ => rfl) (mul_zero _).symm.le
  · intro l v
    rw [map_zero]
    exact Tapeout.nil

open scoped Classical in
lemma Compiles.prod {s t : Sheets F A D} {a b}
    (h : Compiles G R s a) (k : Compiles G R t b) :
    Compiles G R (fun l v => (s l v).prod (t l v)) (a+b) := by
  obtain @⟨L,P,_,_,x,h,hx⟩ := h
  obtain @⟨L',Q,_,_,y,k,hy⟩ := k
  refine .mk (P := P × Q) (Play.pull (Prod.map (left D L L') Prod.fst) x +
    Play.pull (Prod.map (right D L L') Prod.snd) y) ?_ ?_
  · exact ((h.pull _).add (k.pull _)).mono (fun _ _ e => Prod.ext e.1 e.2) (mul_add ..).symm.le
  · intro l v
    rw [map_add, Play.get_pull, Play.get_pull]
    exact (hx l v).some.prod (hy l v).some

open scoped Classical in
/-- One ticket for each side and each local place. -/
abbrev Slots (F : NF) (A : Finset Nat.Primes) (D : Decor τ) :=
  Bool → ∀ v : Tape.Local F A, Ticket D (K v) Coord

open scoped Classical in
/-- A list of tickets for each side and each local place. -/
abbrev Run (F : NF) (A : Finset Nat.Primes) (D : Decor τ) :=
  Bool → ∀ v : Tape.Local F A, List (Ticket D (K v) Coord)

open scoped Classical in
/-- The sheets of single tickets. -/
abbrev Slots.one (s : Slots F A D) : Sheets F A D := fun l v => .one (s l v)
open scoped Classical in
/-- The sheets of ticket lists. -/
abbrev Run.many (x : Run F A D) : Sheets F A D := fun l v => .many (x l v)

open scoped Classical in
/-- The sheets `s` are compiled, funded at fee `fee`, along the grids `g` at index `i`. -/
abbrev Fund (G : Gala c) (g : ℕ → Grid) (i : ℕ) (s : Sheets F A D) (fee : ℝ) :=
  Funded g fee fun n u ι => Compiles G ⟨i,n,u,ι⟩ s

open scoped Classical in
lemma fund_list {g : ℕ → Grid} {i : ℕ} {Z : Type*} (s : Z → Slots F A D)
    (a : Z → ℝ) (h : ∀ z, Fund G g i (s z).one (a z)) (xs : List Z) :
    Fund G g i (Run.many fun l v => xs.map (fun z => s z l v)) (xs.map a).sum := by
  induction xs with
  | nil => exact Funded.const fun _ _ _ => Compiles.nil
  | cons z xs ih => exact (h z).add ih (fun _ _ _ _ _ p q => p.prod q)

end OAI.NumberTheory.BSD.RADCOM.CT.Deliver
