/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Scale
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.CheckSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Near
public import Mathlib.Data.ZMod.Basic

/-!
# Specification of a feedback graph

Sizes of pages and fills, worker costs, and the prepared graph with its properties.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Scale

variable (c : Scale)

open scoped Classical in
/-- The number of pages, `2 * k * (P / q / T)`. -/
@[oom_hint] def pageCount := 2 * c.k * (c.P / c.q / c.T)
open scoped Classical in
/-- The number of exterior fill positions per page, `T ^ 2 - T ^ 2 / r ^ 1000`. -/
@[oom_hint] def extFill := c.T ^ 2 - c.T ^ 2 / c.r ^ ⌜1000⌝
open scoped Classical in
/-- The number of inner fill positions per page, `T ^ 2 / r ^ 2000`. -/
@[oom_hint] def innerFill := c.T ^ 2 / c.r ^ ⌜2000⌝

open scoped Classical in
/-- Page indices, `Fin c.pageCount`. -/
@[oom_inline] abbrev Page := Fin c.pageCount
open scoped Classical in
/-- Indices of exterior cells: a page together with a position below `extFill`. -/
@[oom_inline] abbrev Outer := c.Page × Fin c.extFill
open scoped Classical in
/-- Indices of inner cells: a page together with a position below `innerFill`. -/
@[oom_inline] abbrev Inner := c.Page × Fin c.innerFill
open scoped Classical in
/-- Addresses within a page, covering both the exterior and the inner positions. -/
@[oom_inline] abbrev Addr := Fin (c.extFill + c.innerFill)
open scoped Classical in
/-- Slots, each a page together with an index in `Fin c.T`. -/
@[oom_inline] abbrev Slot := c.Page × Fin c.T
open scoped Classical in
/-- Assignments of a `q`-bit word to every exterior cell. -/
@[oom_inline] abbrev Exterior := c.Outer → Bits c.q
open scoped Classical in
/-- Assignments of a `q`-bit word to every inner cell. -/
@[oom_inline] abbrev Scratch := c.Inner → Bits c.q

open scoped Classical in
/-- The bit length of a setting, `P / J ^ 8`. -/
@[oom_hint] def settingLen := c.P / c.J ^ 8
open scoped Classical in
/-- Bit strings of length `settingLen`. -/
@[oom_inline] abbrev Setting := Bits c.settingLen
open scoped Classical in
/-- Assignments of a `q`-bit word to every slot. -/
@[oom_inline] abbrev Socket := c.Slot → Bits c.q
open scoped Classical in
/-- Rational-valued functions of a setting and a socket. -/
@[oom_inline] abbrev Worker := c.Setting × c.Socket → ℚ

open scoped Classical in
/-- The cost bound for workers, `P * s ^ 128`. -/
@[oom_hint] def workerCost := c.P * c.s ^ ⌜128⌝
open scoped Classical in
/-- The top width bound, `h * s ^ 104`. -/
@[oom_hint] def topWidth := c.h * c.s ^ ⌜104⌝

open scoped Classical in
/-- The worker `w` is `Tagged` with size `2 ^ h`, width `topWidth` and both costs equal to
`workerCost`. -/
def Taggable (w : c.Worker) : Prop :=
  Tagged w (2 ^ c.h) c.topWidth c.s c.workerCost c.workerCost

open scoped Classical in
/-- The exponent budget of a command, `r ^ 3 * E`. -/
@[oom_hint] def shellExp := c.r ^ 3 * c.E
open scoped Classical in
/-- The cost budget for plans, `E / J ^ 6`. -/
@[oom_hint] def planCost := c.E / c.J ^ 6

open scoped Classical in
/-- A command: `T` settings, an address for each slot of each of them, and a signed power-of-two
exponent. -/
@[ext] structure Cmd where
  /-- The `T` settings of the command. -/
  setting : Fin c.T → c.Setting
  /-- The address assigned to each slot of each of the `T` settings. -/
  addr : Fin c.T → c.Slot → c.Addr
  /-- The signed exponent of the power of two in the command. -/
  exponent : Signed c.shellExp

derive_bus Cmd c
open scoped Classical in
instance : Fintype c.Cmd := .ofFinite _

open scoped Classical in
/-- Small controller. Evaluation strategy:
sum over `bits` and over scratchpad contents; get command or `none` (zero term)
from the bits; settings explicit, socket chunks read from same page exterior
or scratch based on commanded address. Multiply worker values and the power
of two specified by the command exponent. -/
structure Plan where
  /-- The number of bits indexing commands, at most `c.planCost`. -/
  bits : ℕ
  small : bits ≤ c.planCost
  /-- The gate-computable map from bit strings to optional commands. -/
  cmd : Bits bits → Option c.Cmd
  gates : Gates cmd c.planCost

open scoped Classical in
attribute [oom_hint] Plan.small

section shell
variable {c : Scale}

open scoped Classical in
/-- The `q`-bit word at page `p` and address `a`, read from the exterior `x` or the scratch `u`
according to the range of `a`. -/
def fetch (x : c.Exterior) (u : c.Scratch) (p : c.Page) (a : c.Addr) : Bits c.q :=
  Fin.addCases (motive := fun _ => Bits c.q) (fun i => x (p, i)) (fun i => u (p, i)) a

open scoped Classical in
/-- The socket seen by the `t`-th factor of command `d`: each slot reads the word at its address in
`x` or `u`. -/
def Cmd.socket (d : c.Cmd) (x : c.Exterior) (u : c.Scratch) (t : Fin c.T) : c.Socket :=
  fun i => fetch x u i.1 (d.addr t i)

open scoped Classical in
/-- The value of a command: `2 ^ exponent` times the sum over all scratches of the product of the
`T` worker evaluations. -/
def Cmd.eval (d : c.Cmd) (w : c.Worker) (x : c.Exterior) : ℚ :=
  2 ^ d.exponent.val * ∑ u, ∏ t, w (d.setting t, d.socket x u t)

open scoped Classical in
/-- The value of a plan: the sum of the values of its commands, with absent commands contributing
zero. -/
def Plan.eval (p : c.Plan) (w : c.Worker) (x : c.Exterior) : ℚ :=
  ∑ b, (p.cmd b).elim 0 (fun d => d.eval w x)

end shell

/-! ## Prepared graph -/

open scoped Classical in
/-- Binary vectors of length `dH`. -/
@[oom_inline] abbrev Lane := Fin c.dH → ZMod 2
open scoped Classical in
/-- Slice indices, `Fin (H / q)`. -/
@[oom_inline] abbrev Slice := Fin (c.H / c.q)
open scoped Classical in
/-- Equivalences identifying lanes with pairs of a slice and a bit position below `q`. -/
abbrev Unlane := c.Lane ≃ c.Slice × Fin c.q

open scoped Classical in
theorem card_lane : Nat.card c.Lane = c.H := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card, H_eq]

open scoped Classical in
attribute [oom_hint] card_lane

open scoped Classical in
/-- The exponent budget for a graph, `E * s ^ 400`. -/
@[oom_hint] def graphExp := c.E * c.s ^ ⌜400⌝
open scoped Classical in
/-- The graph size, `graphExp / H`. -/
@[oom_hint] def graphSize := c.graphExp / c.H
open scoped Classical in
/-- The signed indices bounded by `graphExp`, used to index the powers of two in a graph evaluation.
-/
@[oom_inline] abbrev GraphIndex := Signed c.graphExp

open scoped Classical in
/-- The directions along which a node has an outgoing and incoming cable. -/
@[oom_inline] abbrev Dir := Fin 6

open scoped Classical in
/-- A signed network with n rows of H lanes. Across rows and lanes there
are binary cables: step d sends row v to another row with an XOR shift of
lane. Each cell sees one bit of exterior (or padding); `pin` assigns chunks
to slices of rows for this. A uniform cell computation within each row,
including dependence on one coordinate of the lane, and a bit of information
about the index in an outer exponent sum. -/
structure Prepared where
  /-- The number of vertices of the prepared graph, at most `c.graphSize`. -/
  n : ℕ
  small : n ≤ c.graphSize
  /-- The embedding of outer indices into pairs of a vertex and a slice. -/
  pin : c.Outer ↪ Fin n × c.Slice
  /-- The permutation of vertices for each direction. -/
  step : Dir → Equiv.Perm (Fin n)
  /-- The lane shift attached to each direction and vertex. -/
  shift : Dir → Fin n → c.Lane
  /-- The coordinate in `Fin c.dH` assigned to each vertex. -/
  coord : Fin n → Fin c.dH
  /-- The gate-computable Boolean flag on graph indices for each vertex. -/
  flag : Fin n → c.GraphIndex → Bool
  gates : ∀ v, Gates (flag v) (c.h ^ 2)
  /-- Incoming, outgoing, exterior pin, lane bit, flag for exponent. -/
  sign : Fin n → (Dir → Bool) → (Dir → Bool) → Bool → ZMod 2 → Bool → SignType

open scoped Classical in
attribute [oom_hint] Prepared.small

namespace Prepared
variable {c : Scale} (g : c.Prepared) (u : c.Unlane)

open scoped Classical in
/-- The input bit at vertex `v` and lane `l`: the exterior bit that `g.pin` attaches there, or
`false` if none. -/
def input (x : c.Exterior) (v : Fin g.n) (l : c.Lane) : Bool :=
  Function.extend g.pin x (fun _ _ => false) (v, (u l).1) (u l).2

open scoped Classical in
/-- Boolean labellings of every vertex, lane and direction. -/
@[oom_inline] abbrev Cables := Fin g.n → c.Lane → Dir → Bool

open scoped Classical in
/-- The bit of the labelling `b` arriving at vertex `v`, lane `l`, direction `d` from the
neighbouring vertex along the shifted lane. -/
def incoming (b : g.Cables) (v : Fin g.n) (l : c.Lane) (d : Dir) : Bool :=
  let s := (g.step d).symm v
  b s (l + g.shift d s) d

open scoped Classical in
/-- The local sign at vertex `v` and lane `l`, given by `g.sign` on the incoming and outgoing bits,
the input, coordinate bit and flag. -/
def atCell (x : c.Exterior) (j : c.GraphIndex) (b : g.Cables) (v : Fin g.n) (l : c.Lane) :
    SignType :=
  g.sign v (g.incoming b v l) (b v l) (g.input u x v l) (l (g.coord v)) (g.flag v j)

open scoped Classical in
/-- The coefficient of index `j`: the sum over cable labellings of the product of all local signs.
-/
def coeff (x : c.Exterior) (j : c.GraphIndex) : ℚ :=
  ∑ b, ∏ v, ∏ l, (g.atCell u x j b v l : ℚ)

open scoped Classical in
/-- The value of the graph on the exterior `x`: the sum of `2 ^ j * coeff j` over graph indices `j`.
-/
def eval (x : c.Exterior) : ℚ :=
  ∑ j : c.GraphIndex, 2 ^ j.val * g.coeff u x j

end Prepared

open scoped Classical in
/-- Feedback: one worker for approximating all prepared graphs via small plans. -/
def Feedback : Prop :=
  ∃ w : c.Worker, c.Taggable w ∧
    ∃ u : c.Unlane, ∀ g : c.Prepared, ∃ p : c.Plan,
      ∀ x, Near (10 * c.r * c.E) (g.eval u x) (p.eval w x)

end OAI.NumberTheory.HeckeWeil.Flats.Scale
