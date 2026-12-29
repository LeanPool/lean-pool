/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Scale
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.CheckSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Near
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Scale

variable (c : Scale)

open scoped Classical in
@[oom_hint] def pageCount := 2 * c.k * (c.P / c.q / c.T)
open scoped Classical in
@[oom_hint] def extFill := c.T ^ 2 - c.T ^ 2 / c.r ^ ⌜1000⌝
open scoped Classical in
@[oom_hint] def innerFill := c.T ^ 2 / c.r ^ ⌜2000⌝

open scoped Classical in
@[oom_inline] abbrev Page := Fin c.pageCount
open scoped Classical in
@[oom_inline] abbrev Outer := c.Page × Fin c.extFill
open scoped Classical in
@[oom_inline] abbrev Inner := c.Page × Fin c.innerFill
open scoped Classical in
@[oom_inline] abbrev Addr := Fin (c.extFill + c.innerFill)
open scoped Classical in
@[oom_inline] abbrev Slot := c.Page × Fin c.T
open scoped Classical in
@[oom_inline] abbrev Exterior := c.Outer → Bits c.q
open scoped Classical in
@[oom_inline] abbrev Scratch := c.Inner → Bits c.q

open scoped Classical in
@[oom_hint] def settingLen := c.P / c.J ^ 8
open scoped Classical in
@[oom_inline] abbrev Setting := Bits c.settingLen
open scoped Classical in
@[oom_inline] abbrev Socket := c.Slot → Bits c.q
open scoped Classical in
@[oom_inline] abbrev Worker := c.Setting × c.Socket → ℚ

open scoped Classical in
@[oom_hint] def workerCost := c.P * c.s ^ ⌜128⌝
open scoped Classical in
@[oom_hint] def topWidth := c.h * c.s ^ ⌜104⌝

open scoped Classical in
def Taggable (w : c.Worker) : Prop :=
  Tagged w (2 ^ c.h) c.topWidth c.s c.workerCost c.workerCost

open scoped Classical in
@[oom_hint] def shellExp := c.r ^ 3 * c.E
open scoped Classical in
@[oom_hint] def planCost := c.E / c.J ^ 6

open scoped Classical in
@[ext] structure Cmd where
  setting : Fin c.T → c.Setting
  addr : Fin c.T → c.Slot → c.Addr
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
  bits : ℕ
  small : bits ≤ c.planCost
  cmd : Bits bits → Option c.Cmd
  gates : Gates cmd c.planCost

open scoped Classical in
attribute [oom_hint] Plan.small

section shell
variable {c : Scale}

open scoped Classical in
def fetch (x : c.Exterior) (u : c.Scratch) (p : c.Page) (a : c.Addr) : Bits c.q :=
  Fin.addCases (motive := fun _ => Bits c.q) (fun i => x (p, i)) (fun i => u (p, i)) a

open scoped Classical in
def Cmd.socket (d : c.Cmd) (x : c.Exterior) (u : c.Scratch) (t : Fin c.T) : c.Socket :=
  fun i => fetch x u i.1 (d.addr t i)

open scoped Classical in
def Cmd.eval (d : c.Cmd) (w : c.Worker) (x : c.Exterior) : ℚ :=
  2 ^ d.exponent.val * ∑ u, ∏ t, w (d.setting t, d.socket x u t)

open scoped Classical in
def Plan.eval (p : c.Plan) (w : c.Worker) (x : c.Exterior) : ℚ :=
  ∑ b, (p.cmd b).elim 0 (fun d => d.eval w x)

end shell

/-! ## Prepared graph -/

open scoped Classical in
@[oom_inline] abbrev Lane := Fin c.dH → ZMod 2
open scoped Classical in
@[oom_inline] abbrev Slice := Fin (c.H / c.q)
open scoped Classical in
abbrev Unlane := c.Lane ≃ c.Slice × Fin c.q

open scoped Classical in
theorem card_lane : Nat.card c.Lane = c.H := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card, H_eq]

open scoped Classical in
attribute [oom_hint] card_lane

open scoped Classical in
@[oom_hint] def graphExp := c.E * c.s ^ ⌜400⌝
open scoped Classical in
@[oom_hint] def graphSize := c.graphExp / c.H
open scoped Classical in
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
  n : ℕ
  small : n ≤ c.graphSize
  pin : c.Outer ↪ Fin n × c.Slice
  step : Dir → Equiv.Perm (Fin n)
  shift : Dir → Fin n → c.Lane
  coord : Fin n → Fin c.dH
  flag : Fin n → c.GraphIndex → Bool
  gates : ∀ v, Gates (flag v) (c.h ^ 2)
  /-- Incoming, outgoing, exterior pin, lane bit, flag for exponent. -/
  sign : Fin n → (Dir → Bool) → (Dir → Bool) → Bool → ZMod 2 → Bool → SignType

open scoped Classical in
attribute [oom_hint] Prepared.small

namespace Prepared
variable {c : Scale} (g : c.Prepared) (u : c.Unlane)

open scoped Classical in
def input (x : c.Exterior) (v : Fin g.n) (l : c.Lane) : Bool :=
  Function.extend g.pin x (fun _ _ => false) (v, (u l).1) (u l).2

open scoped Classical in
@[oom_inline] abbrev Cables := Fin g.n → c.Lane → Dir → Bool

open scoped Classical in
def incoming (b : g.Cables) (v : Fin g.n) (l : c.Lane) (d : Dir) : Bool :=
  let s := (g.step d).symm v
  b s (l + g.shift d s) d

open scoped Classical in
def atCell (x : c.Exterior) (j : c.GraphIndex) (b : g.Cables) (v : Fin g.n) (l : c.Lane) :
    SignType :=
  g.sign v (g.incoming b v l) (b v l) (g.input u x v l) (l (g.coord v)) (g.flag v j)

open scoped Classical in
def coeff (x : c.Exterior) (j : c.GraphIndex) : ℚ :=
  ∑ b, ∏ v, ∏ l, (g.atCell u x j b v l : ℚ)

open scoped Classical in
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
