/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rows
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Hand

/-! # Tickets and their adjusted prices -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

open scoped Topology

namespace OAI.NumberTheory.HeckeWeil.T.Gen

open scoped Classical in
/-- Quote exposing row at zero. -/
def exposed {K : Type} [Field K] {C : Tariff K} (P : Price Site C)
    (dir : Plane) (J : ℝ) {R : Type} [Finite R] (x : Gen K R) : WithBot ℝ :=
  P.score (((View.atom 0 R).prod (x.view.map (· - J • dir))).map (cloud 1))
    (x.s ∘ Prod.snd) x.tensor

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

open scoped Classical in
/-- One contraction in an arithmetic list. -/
structure Ticket (D : Decor τ) (K : Type) (I : Type 1) where
  /-- The layout of the contraction. -/
  L : Layout τ
  /-- The rows of the contraction. -/
  R : Rows I
  /-- The real number `H` of the ticket. -/
  H : ℝ
  /-- The left generator at each index. -/
  x : ∀ i, Gen K (R i)
  /-- The right generator at each index, over rows paired with layout letters. -/
  y : ∀ i, Gen K (R i × D.Let L)

namespace Ticket

variable (t : Ticket D K I)

open scoped Classical in
/-- The joint contraction of the ticket's `x` and `y` at separation `t.H`. -/
def card : I → Card K D t.L :=
  D.joint t.H t.x t.y

open scoped Classical in
/-- Ordinary subtraction. -/
def base (i : I) {C : Tariff K} (P : Price Site C) : ℝ :=
  ((t.x i).exposed P D.dir t.H).unbotD 0

open scoped Classical in
/-- The money class of the ticket's base tariff. -/
def baseCash (s : Spec S) : Money s.u :=
  Money.mk s.u (fun q => t.base q.1 q.2)

open scoped Classical in
/-- The ticket has positive separation, caged and live `x`, and `y` close to the origin within `b`.
-/
structure Valid (S : Setup K I) (b : ℝ) : Prop where
  pos : 0 < t.H
  caged : Caged S.u t.x
  live : Live S.u t.x
  close : SeqClose S t.y (origin K _) b

open scoped Classical in
/-- The marked price of this contraction less its base earnings and layout tax.
For valid tickets this exists uniquely and is uniformly bounded. -/
def adjusted (h : Hand s D) : ℝ :=
  Function.invFun (Money.cast s.u) <|
    h.cash t.card - t.baseCash s - h.tax t.L

section Mixed

variable (a : ℝ) (l : List (Ticket D K I))

open scoped Classical in
/-- The join of the layouts of the tickets in the list. -/
def layout : Layout τ := Layout.fold Ticket.L l

open scoped Classical in
/-- The quote of the marked product of ticket cards, minus the rent and the bases. -/
def mixed (i : I) {C : Tariff K} (P : Price Site C) : ℝ :=
  (D.quote P (D.mark a (D.prodList Ticket.L (fun t => t.card i) l))).unbotD 0
    - rent a (layout l)
    - (l.map fun t => t.base i P).sum

open scoped Classical in
/-- Raw comparison cost on a mixed list. -/
def phi (s : Spec S) : ℝ := limUnder (s.u : Filter S.Pair) (fun q => mixed a l q.1 q.2)

end Mixed

end Ticket

open scoped Classical in
/-- Moving an aligned left tensor along a ray. -/
structure Ride (D : Decor τ) (K : Type) (I : Type 1) where
  /-- The layout of the ride. -/
  L : Layout τ
  /-- The rows of the ride. -/
  R : Rows I
  /-- The left generators, moving with the ray parameter. -/
  x : ℝ → ∀ i, Gen K (R i)
  /-- The right generators at each index. -/
  y : ∀ i, Gen K (R i × D.Let L)

namespace Ride

open scoped Classical in
/-- The ticket of the ride at separation `T * J`. -/
def ticket (r : Ride D K I) (J T : ℝ) : Ticket D K I :=
  ⟨r.L, r.R, T * J, r.x T, r.y⟩

open scoped Classical in
/-- The ride's `x t` are caged and live for positive `t`, and its `y` is close to the origin within
`b`. -/
structure Valid (r : Ride D K I) (S : Setup K I) (b : ℝ) : Prop where
  caged {t} : 0 < t → Caged S.u (r.x t)
  live {t} : 0 < t → Live S.u (r.x t)
  close : SeqClose S r.y (origin K _) b

end Ride

open scoped Classical in
/-- The min-max clock.
`J j` is inverse temperature in the Busemann argument.
`T t` is the short horizon and `L t j` the long horizon.
Long horizons are used at scale/beat `i+1`, short horizons at scale/beat `i`.
Crucially the short horizon is held *fixed* while sending `j` to infinity.
-/
structure Clock where
  /-- The positive horizon `J` at each index. -/
  J : ℕ → ℝ
  /-- The positive horizon `T` at each index. -/
  T : ℕ → ℝ
  /-- The real value `L` indexed by two natural numbers. -/
  L : ℕ → ℕ → ℝ
  j_pos : ∀ j, 0 < J j
  t_pos : ∀ t, 0 < T t
  l_pos : ∀ t j, 0 < L t j
  tendsto_j : Tendsto J atTop atTop
  tendsto_t : Tendsto T atTop atTop
  tendsto_l : ∀ t, Tendsto (L t) atTop atTop

open scoped Classical in
/-- `long` selects horizon. -/
def Clock.horizon (c : Clock) (long : Bool) (t j : ℕ) : ℝ :=
  if long then c.L t j else c.T t

open scoped Classical in
/-- The product of the ticket cards of the list, marked at `a`. -/
def Ticket.marked (a : ℝ) (l : List (Ticket D K I)) (i : I) :
    Card K D (Ticket.layout l) :=
  D.mark a (D.prodList Ticket.L (fun t => t.card i) l)

open scoped Classical in
/-- Every ticket in the list is valid for some bound. -/
def Ticket.GoodList (S : Setup K I) (l : List (Ticket D K I)) : Prop :=
  ∀ t ∈ l, ∃ b, t.Valid S b

open scoped Classical in
/-- Regularity properties used by the arithmetic side.
`bounded` is uniform across prices P, not just money bounds individually
on each spectrum. -/
structure Ticket.Regular (S : Setup K I) (a : ℝ) (l : List (Ticket D K I)) : Prop where
  live : Live S.u (Ticket.marked a l)
  bounded : ∃ b : ℝ, ∀ᶠ i in S.u, ∀ P : Price Site (S.C i), |Ticket.mixed a l i P| ≤ b
  tendsto (s : Spec S) :
    Tendsto (fun q => Ticket.mixed a l q.1 q.2) (s.u : Filter S.Pair) (𝓝 (Ticket.phi a l s))

open scoped Classical in
/-- Auxiliary goal. -/
def TicketRegularity : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
    {τ : Type} {D : Decor τ} {a : ℝ} {l : List (Ticket D K I)},
    0 < a → Ticket.GoodList S l → Ticket.Regular S a l

end OAI.NumberTheory.BSD.RADCOM.Stamp
