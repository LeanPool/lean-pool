/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Cell

/-! Routed charges: conservation law.

Global update after transaction branches are chosen. First show that as cells locally build
gates (`Cell`), width schedules match on opposite ends of a bundle (`table_move`). Then
files `Routes` and `Transfer` track the network value.
-/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

open scoped Classical in
/-- Row with pattern and proposed sheets; conditions here don't speak about node values. -/
structure Exchange (g : Shape) (k : ℕ) (D D' B Y J : Type) [AddCommGroup Y] where
  /-- The packed row of the exchange. -/
  row : Packed k D B Y J
  /-- The network pattern of the exchange, required to be valid on the graph of `row`. -/
  net : Pattern g k D D' B Y
  /-- The proposed sheet as a function of the box `Box g B Y`. -/
  sheet : Box g B Y → Sheet g k D J
  good : row.web.Good
  valid : net.Valid row.graph

namespace Exchange

variable [AddCommGroup Y]
  (x : Exchange g k D D' B Y J)

open scoped Classical in
/-- Transaction fee per box. -/
def fee (b) := (x.sheet b).fee

variable [Fintype D] [Fintype B] [Fintype Y]

open scoped Classical in
/-- Cheaper mode. -/
def mode := x.net.best x.row.web x.fee

open scoped Classical in
/-- Chosen plan. -/
def plan := x.net.plan x.mode

open scoped Classical in
/-- Data for a node. -/
def node (b : Box g B Y) (a : g.S) : Node g k D D' J :=
  ⟨x.net.tile x.row b, x.sheet b, x.plan.routes b.1, a⟩

open scoped Classical in
/-- Pull data to cell. -/
def batch (z : Cell g B Y) : Batch g k D D' J :=
  ⟨fun c => let t := x.plan.pullNode (z, c); x.node t.1 t.2⟩

open scoped Classical in
/-- Resulting row (not yet restoring ternary entries). -/
def raw : Row D' (CellBase g B) Y (More g k J) where
  graph := x.plan.graph
  gate z := (x.batch z).gate

open scoped Classical in
/-- Node placement. -/
def host := (x.valid.hosted x.mode).choose

open scoped Classical in
lemma hosted : x.net.Hosted x.mode x.host x.row.graph := (x.valid.hosted x.mode).choose_spec

open scoped Classical in
/-- Routing address for old pins. -/
def oldAt := x.net.oldAt x.mode x.host

open scoped Classical in
/-- Routing address for supply pins. -/
def saleAt := x.net.supplyAt x.mode x.host

open scoped Classical in
/-- Global width schedule: widths as a function of side and cable address (cell,
direction-or-internal, tag). -/
def table (t : Bool) (v : At g D' B Y) := (x.batch v.1).table t v.2

open scoped Classical in
lemma bill_box (t : Bool) (f : At g D' B Y → ℕ) (b : Box g B Y) :
    (∑ a, (x.node b a).bill t (fun r => f (x.host b a, r))) =
      (∑ i, ∑ d, (x.net.tile x.row b).req i (d, t) * f (x.oldAt (coord b i) (d, t))) +
      ∑ a, (x.fee b).width a * f (x.saleAt b a t) := by
  simp only [node, Node.bill, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    refine (sum_eq_single_of_mem _ (mem_univ _) fun _ _ h => ite_eq_right fun e => h e.symm).trans
        ?_
    rw [ite_eq_left rfl]
    by_cases h : (x.net.layout b.1).active i
    · rw [oldAt, Pattern.oldAt, x.net.box_coord x.valid _ _ h]; rfl
    · simp [Pattern.tile, Tile.req, h]
  · rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    refine (sum_eq_single_of_mem _ (mem_univ _) fun _ _ h => ite_eq_right fun e => h e.symm).trans
        ?_
    rw [ite_eq_left rfl]; rfl

variable [Fintype D']

open scoped Classical in
lemma spread (t : Bool) (f : At g D' B Y → ℕ) :
    ∑ v, x.table t v * f v = ∑ b, ∑ a, (x.node b a).bill t (fun r => f (x.host b a, r)) := by
  let F := fun z c => ((x.batch z).node c).bill t (fun r => f (z, r))
  let G := fun b a => (x.node b a).bill t (fun r => f (x.host b a, r))
  rw [Fintype.sum_prod_type]
  refine (show _ = ∑ z, ∑ c, F z c from
    sum_congr rfl fun z _ => (x.batch z).pay t (fun r => f (z, r))).trans ?_
  have e : ∑ u : Cell g B Y × g.C, F u.1 u.2 = ∑ u : Box g B Y × g.S, G u.1 u.2 := by
    refine Fintype.sum_equiv (Equiv.ofBijective x.plan.pullNode (x.valid.bij x.mode)) _ _
      fun u => ?_
    change F _ _ = G (x.plan.pullNode u).1 (x.plan.pullNode u).2
    have h : x.host (x.plan.pullNode u).1 (x.plan.pullNode u).2 = u.1 := x.hosted.place u
    dsimp only [G]; rw [h]; rfl
  conv at e => rhs; rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type] at e; exact e

open scoped Classical in
/-- Width by address really counts widths of old cables and supplies there; test against
`f`. -/
lemma bill (t : Bool) (f : At g D' B Y → ℕ) :
    ∑ v, x.table t v * f v =
      (∑ z, ∑ d, x.row.web.w z (d, t) * f (x.oldAt z (d, t))) +
      ∑ b, ∑ a, (x.fee b).width a * f (x.saleAt b a t) := by
  rw [spread]
  simp_rw [bill_box]; rw [sum_add_distrib]
  congr 1
  let F i := ∑ d, x.row.web.w i (d, t) * f (x.oldAt i (d, t))
  refine Eq.trans ?_ (x.net.sum_active x.valid (fun b i => F (coord b i)))
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  by_cases hi : (x.net.layout b.1).active i <;>
    simp [Tile.req, Pattern.tile, hi, F, Row.web]

open scoped Classical in
omit [Fintype D'] in
lemma shift_inv (t : Bool) (v) :
    shift x.raw.graph (!t) (shift x.raw.graph t v) = v := by
  rcases v with ⟨z, _ | d, r⟩
  · rfl
  · exact Prod.ext (x.valid.graph x.mode (d, t) z) rfl

open scoped Classical in
omit [Fintype D'] in
lemma incoming_old (z d) :
    x.oldAt z (d, true) =
      shift x.raw.graph false (x.oldAt (x.row.graph.send (d, true) z) (d, false)) := by
  have hz : x.row.graph.send (d, false) (x.row.graph.send (d, true) z) = z :=
    x.good.1 (d, true) z
  exact (congrArg (fun y => x.oldAt y (d, true)) hz.symm).trans (x.hosted.old _ d)

open scoped Classical in
/-- Thus shift sends outgoing widths to incoming. -/
lemma conserved (f : At g D' B Y → ℕ) :
    ∑ v, x.table false v * f (shift x.raw.graph false v) = ∑ v, x.table true v * f v := by
  rw [bill, bill]
  congr 1
  · conv => rhs; rw [sum_comm]
    conv => lhs; rw [sum_comm]
    refine sum_congr rfl fun d _ =>
      Fintype.sum_equiv (x.good.1.perm (d, false)) _ _ fun z =>
        congrArg₂ _ (x.good.2 z (d, false)) (congrArg f (x.hosted.old _ _).symm)
  · exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
      congrArg (_ * ·) (congrArg f (x.hosted.supply _ _).symm)

omit [Fintype D'] in
open scoped Classical in
lemma table_move [Finite D'] (t) (v) : x.table t v = x.table (!t) (shift x.raw.graph t v) := by
  cases nonempty_fintype D'
  have aux z : x.table false z = x.table true (shift x.raw.graph false z) := by
    have hinj : Function.Injective (shift x.raw.graph false) :=
      Function.LeftInverse.injective (x.shift_inv false)
    simpa [hinj.eq_iff] using x.conserved
      (fun w => if w = shift x.raw.graph false z then 1 else 0)
  cases t
  · exact aux _
  · have h : shift x.raw.graph false (shift x.raw.graph true v) = v := x.shift_inv true v
    exact (congrArg (x.table true) h.symm).trans (aux _).symm

omit [Fintype D'] in
open scoped Classical in
lemma raw_good [Finite D'] : x.raw.web.Good := by
  cases nonempty_fintype D'
  exact ⟨x.valid.graph _, fun z p => sum_congr rfl fun tag _ => x.table_move p.2 (z, some p.1, tag)⟩

open scoped Classical in
lemma W_eq : x.raw.web.W = x.net.kept x.row.web x.fee x.mode := by
  let f : At g D' B Y → ℕ := fun v => if v.2.1.isSome then 1 else 0
  have key : (∑ v, x.table false v * f v) = x.raw.web.W := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp [f]
    rfl
  rw [← key, spread]
  refine sum_congr rfl fun b _ => ?_
  simp only [Node.bill, node, sum_add_distrib, Routes.kept]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    refine (sum_eq_single_of_mem _ (mem_univ _) fun _ _ h => ite_eq_right fun e => h e.symm).trans
        ?_
    rw [ite_eq_left rfl]
    simp [f]
    rfl
  · rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    refine (sum_eq_single_of_mem _ (mem_univ _) fun _ _ h => ite_eq_right fun e => h e.symm).trans
        ?_
    rw [ite_eq_left rfl]
    simp [f]
    rfl

open scoped Classical in
/-- Width and load bounds for geometry. -/
lemma outcome : x.net.Outcome x.row.web x.fee x.raw.web where
  load z := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (x.batch z).width_bound
  W m := by
    rw [W_eq, mode, Pattern.best]
    cases m <;> by_cases h : x.net.kept x.row.web x.fee true < x.net.kept x.row.web x.fee false <;>
      simp [h] <;> omega

end OAI.NumberTheory.HeckeWeil.Flats.Press.Exchange
