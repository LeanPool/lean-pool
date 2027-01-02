/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Wind

/-! # Acts and their validity in comparisons -/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

/-- Submission without separation condition. -/
structure Sketch (F : NF) (α ξ : Type) where
  /-- The index type of the hits in the submission. -/
  I : Type
  /-- The index type of the notes in the submission. -/
  J : Type
  [manyI : Fintype I]
  [manyJ : Fintype J]
  /-- The hit attached to each index in `I`. -/
  hit : I → Hit F ξ
  /-- The note on `α × ξ` attached to each index in `J`. -/
  note : J → Note (α × ξ)

attribute [instance] Sketch.manyI Sketch.manyJ

namespace Sketch

variable (q : Sketch F α ξ)

/-- The notes of `q` at `a` and `b` are not apart for any index `j`. -/
def Blurs (a b : ξ) : Prop :=
  ∀ j, ¬ (q.note j).Apart a b

/-- The sum of the card budgets over all hits of `q`. -/
def charge : ℝ :=
  ∑ i, (q.hit i).card.budget

/-- The pouch at place `v` obtained by punching the card of the hit `z`, with its column and row
weights scaled by `s`. -/
def strike (P : Package D F α) (v : FinPlace F) (s : ℝ) (z : Hit F ξ) :
    Pouch D v.1 (P.Ω × ξ) :=
  punch D v z.card (z.sym ∘ Prod.snd) (s • z.col) (s • z.row) s s

/-- The pouch at place `v` recording the note `z`, with weights scaled by `s` and readings composed
with `P.read`. -/
def record (P : Package D F α) (v : FinPlace F) (s : ℝ) (z : Note (α × ξ)) :
    Pouch D v.1 (P.Ω × ξ) :=
  badge D v.1 (s • z.p) (z.read ∘ Prod.map P.read id)

/-- Ledger to submit. -/
def submit (P : Package D F α) (v : FinPlace F) (s : ℝ) :
    Pouch D v.1 (P.Ω × ξ) :=
  (∑ i, strike P v s (q.hit i)) + ∑ j, record P v s (q.note j)

end Sketch

/-- Package state. -/
def crate (P : Package D F α) (v : FinPlace F) (j : Clock) : Pouch D v.1 P.Ω :=
  stash (P.state v j)

/-- Package state with fresh alphabet. -/
def stage (P : Package D F α) (v : FinPlace F) (j : Clock) :
    Pouch D v.1 (P.Ω × ξ) :=
  grab Prod.fst (crate P v j)

/-- The quantity `P.h / W - 2 * r * P.e`. -/
def packageFee (P : Package D F α) (W r : ℝ) : ℝ :=
  P.h / W - 2 * r * P.e

/-- A protocol. -/
structure Act (F : NF) (α Ω ξ : Type) where
  /-- The sketch submitted by the act. -/
  q : Sketch F α ξ
  /-- The wind of gusts over `Ω` and `ξ` used by the act. -/
  w : Wind Ω ξ
  /-- The real parameter `short` of the act. -/
  short : ℝ
  /-- The real parameter `long` of the act. -/
  long : ℝ
  /-- The real parameter `back` of the act. -/
  back : ℝ
  /-- The real parameter `fwd` of the act. -/
  fwd : ℝ

namespace Act

/-- The total fee of an act: `short + long + back + 2 * fwd` plus the card charge divided by `W`. -/
def fee (a : Act F α Ω ξ) (W : ℝ) : ℝ :=
  a.short + a.long + a.back + 2 * a.fwd + a.q.charge / W

/-- Local deals at a place v.
S,L are the actual short and long scenarios there; S' is a short proxy. -/
structure Deals [Finite ξ] (P : Package c.deck F α) (G : Gala c)
    (s r : ℝ) (v : Tape.Local F A) (a : Act F α P.Ω ξ)
    (S L S' : Pouch c.deck v.val.1 ξ) : Prop where
  discount (j) : Discount (G.day v j) S' S
  hold : L + a.w.xs c.deck v.val.1 0 ≤ L
  short : Deal (stage P v.val)
    (a.q.submit P v.val 1) (grab Prod.snd S') a.short
  long : Deal (stage P v.val)
    (grab Prod.snd L + a.w.mixes c.deck v.val.1 1) (a.q.submit P v.val s) (s*a.long)
  back : Deal (crate P v.val)
    (a.w.ys c.deck v.val.1 (-1)) 0 (s*a.back)
  fwd : Deal (crate P v.val)
    (a.w.launch c.deck v.val.1 (s*r)) (a.w.ys c.deck v.val.1 0) (s*a.fwd)

end Act

variable [Fintype (Tape.Local F A)]

/-- Validity of an act: blurred pairs satisfy `R`, matched pairs satisfy `Q`, the fee is at most
`b`, and it deals at every place. -/
structure Act.Valid [Finite ξ] (P : Package c.deck F α) (G : Gala c)
    (s r : ℝ) (x : Play c ξ)
    (R : ξ → ξ → Prop) (Q : P.Ω → P.Ω → Prop) (b : ℝ)
    (a : Act F α P.Ω ξ) : Prop where
  separate {i j} : a.q.Blurs i j → R i j
  cover {i j} : a.w.Matches i j → Q i j
  fee : a.fee c.rhythm.mass ≤ b
  deals (v) : ∃ z, a.Deals P G s r v (Play.glance false v x) (Play.glance true v x) z

/-- Partial win: a valid act. -/
def Wins [Finite ξ] (P : Package c.deck F α) (G : Gala c)
    (s r : ℝ) (x : Play c ξ)
    (R : ξ → ξ → Prop) (Q : P.Ω → P.Ω → Prop) (b : ℝ) : Prop :=
  ∃ a, Act.Valid P G s r x R Q b a

/-- Win at a legal package with full separation and coverage. -/
inductive Victory [Finite ξ] (G : Gala c) (s r : ℝ) (x : Play c ξ) (b : ℝ) : Prop
  | mk {α : Type} [Finite α] [Nonempty α] (P : Package c.deck F α)
    (ok : G.prizes.ok P)
    (wins : Wins P G s r x Eq (fun i j => P.read i = P.read j)
      (b - packageFee P c.rhythm.mass r))

/-- Interface for the estimate that turns a victory and bounded, priced sample functions into a
comparison bound. -/
class EconomicsAPI : Prop where
  close {F : NF} {M A} [Fintype (Tape.Local F A)] (_hA : A.Nonempty)
    {c : Camp F M A} {G : Gala c}
    {α : Type} [Finite α] [Nonempty α]
    {s r k b : ℝ} (hs : 0 < s) (hr : 0 < r) (hk : 0 < k)
    {x : Play c α} (win : Victory G s r x (k*b))
    (z : Bool → ∀ v, c.Sample v → ℝ)
    (_bounded : ∀ l v, Mean.Bounded (z l v))
    (_price : ∀ l v d, tab (G.day v d) (Play.glance l v x) = ↑(k * (factor s l * z l v d)))
    (v : Tape.Local F A) :
      (c.table.mean (.fin v.val)).avg (fun d => (z true v d - (c.pool (z false) + b))⁺) ≤ 0

/-- Interface asserting that a trade can be repeated finitely many times to yield a victory. -/
class ProduceAPI : Prop where
  repeat_victory {F : NF} {M A} [Fintype (Tape.Local F A)] {c : Camp F M A} {G : Gala c}
    {α : Type} [Finite α] [Nonempty α]
    {s u b : ℝ} (hs : 0 < s)
    {x : Play c α} (trade : Trade G s u x Eq b) :
      ∃ k : ℕ, 0 < k ∧ Victory G s (runup u)
        (∑ i : Fin k, Play.pull (fun f : Fin k → α => f i) x) (k*b)

end OAI.NumberTheory.BSD.RADCOM.CT
