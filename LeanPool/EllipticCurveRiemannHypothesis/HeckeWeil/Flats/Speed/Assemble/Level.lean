/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.BoxSpec

/-!
# One level of the assembly

The blocks, tag parameters and budgets used at a single level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical in
/-- At a level:
* `d` is the remaining arity logarithm (`h` down to `s`).
* `t` ticks per block (increases by mergers).
* `G` ratio of Tag volume to rail socket bits per tip (also increasing).

Levels are independent of representations; `Stage` links two of them by one
merger step. -/
structure Level (c : Scale) where
  /-- The natural number size `d` of the level, between `c.s` and `c.h`. -/
  d : ℕ
  /-- The natural number `t` of the level, at most `c.T / c.H`. -/
  t : ℕ
  /-- The natural number `G` of the level, between fixed powers of `c.s`. -/
  G : ℕ
  d_low : d ≥ c.s
  d_top : d ≤ c.h
  t_top : t ≤ c.T / c.H
  G_low : G ≥ c.s ^ ⌜140⌝
  G_top : G ≤ c.s ^ ⌜240⌝
  /-- The binary logarithm of `d`. -/
  dBits : ℕ
  /-- The binary logarithm of `t`. -/
  tBits : ℕ
  /-- The binary logarithm of `G`. -/
  GBits : ℕ
  d_pow : d = 2 ^ dBits
  t_pow : t = 2 ^ tBits
  G_pow : G = 2 ^ GBits

namespace Level
open scoped Classical in
attribute [oom_hint] d_low d_top t_top G_low G_top d_pow t_pow G_pow

variable {c : Scale} (l : Level c)

/-! Blocks at this level -/

open scoped Classical in
/-- The number of blocks, `T / t`. -/
@[oom_hint] def count := c.T / l.t
open scoped Classical in
/-- Block indices, `Fin l.count`. -/
@[oom_inline] abbrev Block := Fin l.count
open scoped Classical in
/-- Time indices within a block, `Fin l.t`. -/
@[oom_inline] abbrev Time := Fin l.t

open scoped Classical in
/-- `B`: bits per tip per block -/
@[oom_hint] def B := l.t * c.P

/-! Tag parameters -/

open scoped Classical in
/-- The length `2 ^ l.d`. -/
@[oom_hint] def n := 2 ^ l.d
open scoped Classical in
/-- The width `l.d * s ^ 104`. -/
@[oom_hint] def w := l.d * c.s ^ ⌜104⌝
open scoped Classical in
/-- The product `l.n * l.w`. -/
@[oom_hint] def hop := l.n * l.w

open scoped Classical in
/-- Per-block Tag volume. -/
@[oom_hint] def volume := l.G * l.B

open scoped Classical in
/-- Total Tag volume. -/
@[oom_hint] def U := l.G * c.E

open scoped Classical in
/-- The number of calls, `volume / hop`. -/
@[oom_hint] def calls := l.volume / l.hop

/-! Budgets. Local budgets multiply (per-Tag-bit budget) × (local volume),
except public knob bits are much smaller. -/

open scoped Classical in
/-- Per-block guess bit budget -/
@[oom_hint] def mass := l.volume * c.r0 ^ ⌜10000000⌝

open scoped Classical in
/-- Per-block gate budget -/
@[oom_hint] def cost := l.volume * c.s ^ 32

open scoped Classical in
/-- Absolute exponent budget -/
@[oom_hint] def cap := c.r0 ^ ⌜100000000⌝ * l.U

open scoped Classical in
/-- Global index bit budget -/
@[oom_hint] def bits := c.T ^ ⌜100⌝ * l.G

open scoped Classical in
/-- Per-block knob bit budget -/
@[oom_hint] def knob := l.t * l.bits

open scoped Classical in
/-- Global index evaluation gate budget -/
@[oom_hint] def admin := c.T ^ ⌜1000⌝ * l.G

open scoped Classical in
@[oom_hint] theorem d_strong : l.d ≥ ⌜1000000000000000000⌝ * c.dT := by oom

end Level

open scoped Classical in
/-- Merge fanout per stage (grids dealt to a bundle) -/
@[oom_hint] def fanout (c : Scale) := slots c ^ 4

open scoped Classical in
/-- One descent stage -/
structure Stage (c : Scale) where
  /-- The source level of the descent stage. -/
  src : Level c
  /-- The destination level of the descent stage. -/
  dst : Level c
  /-- The geometry layout numbers used by the stage. -/
  layout : Layout c
  /-- The stage parameter `Q`, equal to `layout.factor * radixExtra * src.G`. -/
  Q : ℕ
  Q_eq : Q = layout.factor * radixExtra * src.G
  /-- The number of cells, equal to `(2 * Q) ^ c.k`. -/
  cells : ℕ
  cells_eq : cells = (2 * Q) ^ c.k
  /-- The binary logarithm of the number of cells. -/
  cellsBits : ℕ
  cells_pow : cells = 2 ^ cellsBits
  stride : src.d = radixD c.M * dst.d
  merger : dst.t = fanout c * cells * src.t
  growth : dst.G = 2 ^ ⌜100⌝ * src.G

namespace Stage

open scoped Classical in
attribute [oom_hint] Q_eq cells_pow stride merger growth

variable {c : Scale} (s : Stage c)

open scoped Classical in
@[oom_hint] theorem cells_le : s.cells ≤ c.T := by oom [s.merger]

open scoped Classical in
/-- Box dimensions: level lowered once -/
def focus : Focus c where
  d := s.dst.d
  b := s.dst.n
  w := s.dst.w
  v := 4 * s.src.w
  d_low := s.dst.d_low
  d_top := s.dst.d_top
  bits := s.dst.dBits
  binary := s.dst.d_pow
  b_eq := rfl
  w_eq := rfl
  v_eq := by oom

open scoped Classical in
@[oom_hint] theorem focus_d : s.focus.d = s.dst.d := rfl
open scoped Classical in
@[oom_hint] theorem focus_b : s.focus.b = s.dst.n := rfl
open scoped Classical in
@[oom_hint] theorem focus_w : s.focus.w = s.dst.w := rfl
open scoped Classical in
@[oom_hint] theorem focus_v : s.focus.v = 4 * s.src.w := rfl
open scoped Classical in
@[oom_hint] theorem focus_hop : s.focus.hop = s.dst.hop := rfl

open scoped Classical in
/-- Short calls per call after radix -/
@[oom_hint] def radSlots := radixSlots (radixD c.M) s.src.n s.dst.n

open scoped Classical in
/-- A short call position (one cell) -/
@[oom_inline] abbrev Slot := Fin s.src.calls × Fin s.radSlots

open scoped Classical in
/-- Cell's outgoing Tag slots -/
@[oom_inline] abbrev Wire := s.Slot × Fin (slots c)

open scoped Classical in
/-- Grid positions (cells) -/
@[oom_inline] abbrev Pos := Fin c.k → Bool × Fin s.Q

open scoped Classical in
lemma card_pos : Nat.card s.Pos = s.cells := by
  rw [s.cells_eq, Nat.card_fun, Nat.card_prod]
  simp

open scoped Classical in
/-- Grid count, = bundle count × fanout -/
@[oom_hint] def grids := fanout c * s.dst.count

open scoped Classical in
/-- Grid indices, `Fin s.grids`. -/
@[oom_inline] abbrev Grid := Fin s.grids

open scoped Classical in
/-- Distant terminal length -/
@[oom_hint] def L := c.r ^ 10 * s.Q

open scoped Classical in
@[oom_hint] theorem d_le : s.dst.d ≤ s.src.d := by oom

open scoped Classical in
/-- Short call slots measured at destination width: volume multiplied by a constant -/
lemma short_volume :
    Nat.card s.Slot * s.dst.hop = radixExtra * s.src.volume := by oom

open scoped Classical in
/-- Total catalyst bits per cell per tip -/
lemma catalyst_length :
    Nat.card s.Slot * s.layout.capacity s.focus = s.Q * s.src.B := by oom

end Stage
open scoped Classical in
attribute [scoped oom_hint] Stage.card_pos

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
