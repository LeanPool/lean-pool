/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Tile

/-! # Cell networks, tables and their bills -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {g : Shape} {k : ℕ} {D D' J : Type}

open scoped Classical in
/-- All box data at one node. -/
structure Node (g : Shape) (k : ℕ) (D D' J : Type) where
  /-- The tile of the node. -/
  tile : Tile g k D J
  /-- The sheet of the node. -/
  sheet : Sheet g k D J
  /-- The routes of the node between the types `D` and `D'`. -/
  route : Routes g k D D'
  /-- The site of the shape `g` at which the node sits. -/
  site : g.S

namespace Node

variable (n : Node g k D D' J)

open scoped Classical in
/-- Integral node evaluator with queries relocated to bundle labels. -/
def sign (e : PackExt k J) (feed : Bool → Trace g D' → ℕ) : ℤ :=
  n.sheet.node n.site e
    (fun i p => feed p.2 (n.route.old i p))
    (fun p => feed p.2 (n.route.supply p.1))

variable [Fintype D]

open scoped Classical in
/-- Pile of all pin widths in box. -/
def pile : ℕ := mass n.tile.req + 2 * ∑ a, n.sheet.fee.width a

open scoped Classical in
/-- Sum width-weighted charges `f` on pins here on side `t` (`false`: outgoing). -/
def bill (t : Bool) (f : Trace g D' → ℕ) : ℕ :=
  (∑ i, ∑ d, if n.tile.layout.exit i (d, t) = n.site
    then n.tile.req i (d, t) * f (n.route.old i (d, t)) else 0) +
  ∑ a, if g.market.endpt a t = n.site then n.sheet.fee.width a * f (n.route.supply a) else 0

open scoped Classical in
lemma bill_bound : n.bill false (fun _ => 1) + n.bill true (fun _ => 1) ≤ n.pile := by
  have aux t : n.bill t (fun _ => 1) ≤
      (∑ i, ∑ d, n.tile.req i (d, t)) + ∑ a, n.sheet.fee.width a := by
    unfold bill
    simp only [mul_one]
    gcongr <;> split <;> simp
  apply (add_le_add (aux _) (aux _)).trans
  simp only [pile, mass, sum_port, sum_add_distrib]
  omega

open scoped Classical in
/-- Widths here on one side, by label. -/
def table (t : Bool) (r : Trace g D') := n.bill t (fun r' => if r' = r then 1 else 0)

open scoped Classical in
lemma pay [Fintype D'] (t) (f) : ∑ r, n.table t r * f r = n.bill t f := by
  have key (p : Prop) (w : ℕ) (v : Trace g D') :
      ∑ r, (if p then w * (if v = r then 1 else 0) else 0) * f r =
        if p then w * f v else 0 := by
    by_cases p <;> simp [*]
  unfold table bill
  simp only [add_mul, sum_mul, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun d _ => key _ _ _
  · rw [sum_comm]
    exact sum_congr rfl fun a _ => key _ _ _

end Node

open scoped Classical in
/-- Data for a cell. -/
structure Batch (g : Shape) (k : ℕ) (D D' J : Type) where
  /-- The assignment of box data to each cell of the shape. -/
  node : g.C → Node g k D D' J

open scoped Classical in
/-- New socket names. -/
@[oom_inline] abbrev More (g : Shape) (k : ℕ) (J : Type) := g.C.ty × Vec k × J

namespace Batch

variable [Fintype D]
    (b : Batch g k D D' J)

open scoped Classical in
/-- Total pin widths at cell by side and label. -/
def table (t : Bool) (r : Trace g D') := ∑ c, (b.node c).table t r

open scoped Classical in
/-- Widths after bundling by direction (`none`: internal bundle). -/
def width (t : Bool) (d : Option D') := ∑ tag, b.table t (d, tag)

open scoped Classical in
/-- Unpack bundle data to pin data according to width schedule by tag. -/
def unpack (ins : Port D' → ℕ) (loop : ℕ) (t : Bool) (r : Trace g D') :=
  read (fun tag => b.table t (r.1, tag))
    (r.1.elim loop (fun d => ins (d, t))) r.2

open scoped Classical in
/-- Product of pulled node values. -/
def product (e : More g k J → ℕ) (ins : Port D' → ℕ) (loop : ℕ) :=
  ∏ c, (b.node c).sign (fun i j => e (c, i, j)) (b.unpack ins loop)

open scoped Classical in
/-- New gate: takes new socket data and incident bundles; multiply node signs and sum over
internal bundle. -/
def gate : Gate D' (More g k J) where
  w p := b.width p.2 p.1
  sign e ins := ∑ loop ∈ range (2 ^ b.width false none), b.product e ins loop

open scoped Classical in
/-- Piles from pulled boxes with multiplicity. -/
def pile : ℕ := ∑ c, (b.node c).pile

variable [Fintype D']

open scoped Classical in
lemma pay (t) (f) : ∑ r, b.table t r * f r = ∑ c, (b.node c).bill t f := by
  simp only [table, sum_mul]; rw [sum_comm]; simp_rw [Node.pay]

open scoped Classical in
lemma sum_width (t) : ∑ d, b.width t d = ∑ c, (b.node c).bill t (fun _ => 1) := by
  simpa only [width, mul_one, Fintype.sum_prod_type] using b.pay t (fun _ => 1)

open scoped Classical in
lemma width_bound : (∑ p, b.gate.w p) + b.width false none + b.width true none ≤ b.pile := calc
  _ = (∑ d, b.width false d) + ∑ d, b.width true d := by
    rw [sum_port, Fintype.sum_option, Fintype.sum_option]; simp only [gate]; omega
  _ ≤ _ := by
    rw [sum_width, sum_width, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => Node.bill_bound _

omit [Fintype D'] in
open scoped Classical in
/-- Magnitude bound, using pile to account both for product of node bounds and number of
internal bundle assignments. -/
lemma gate_bound [Finite D'] (ok : ∀ c, Sheet.OK (b.node c).tile (b.node c).sheet) (e ins) :
    |b.gate.sign e ins| ≤ 2 ^ (b.pile + b.pile) := by
  cases nonempty_fintype D'
  exact (abs_sum_le_sum_abs _ _).trans (calc
    ∑ loop ∈ range (2 ^ b.width false none), |b.product e ins loop|
      ≤ ∑ _ ∈ range (2 ^ b.width false none), ∏ c, (2 : ℤ) ^ (b.node c).pile := by
        refine sum_le_sum fun loop _ => ?_
        rw [product, abs_prod]
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ => ?_
        exact ((ok c).bound ..).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum, sum_const, card_range, nsmul_eq_mul, pow_add]
      push_cast
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (by have := b.width_bound; omega)) (by positivity))

end OAI.NumberTheory.HeckeWeil.Flats.Press.Batch
