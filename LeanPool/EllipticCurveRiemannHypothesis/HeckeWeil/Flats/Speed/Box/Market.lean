/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.BoxSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.StampSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Euc.Orientation
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Stamp

/-! # The market of the box construction -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp

variable {k M : ℕ}

open scoped Classical in
/-- Finiteness of the set of sites of the frame `F`, obtained from `Fintype.ofFinite`. -/
scoped instance (F : Euc.Frame k) : Fintype F.Site := Fintype.ofFinite _

open scoped Classical in
/-- The margin `1 / (4 * radixD M)`. -/
def margin (M : ℕ) : ℝ := 1 / (4 * radixD M)

open scoped Classical in
lemma margin_pos : 0 < margin M := by
  have : 0 < radixD M := by oom
  unfold margin
  positivity

open scoped Classical in
/-- Fixed after k, M (= Scale.M; catalyst radius is F.M).
h is a padded catalyst multiplier so that after taking all the
catalysts from both phases, total capacity per axis is convenient.
P is a crude size bound. -/
structure Base (k M : ℕ) where
  /-- The Euclidean frame in dimension `k`, valid for `margin M`. -/
  F : Euc.Frame k
  valid : F.Valid (margin M)
  /-- The natural number height `h`, at least `F.h`. -/
  h : ℕ
  /-- The binary logarithm of `h + F.m * F.h`. -/
  d : ℕ
  h_le : F.h ≤ h
  binary : h + F.m * F.h = 2 ^ d
  /-- A crude size bound `P`, at least `1024` and bounding the other parameters. -/
  P : ℕ
  P_min : P ≥ 1024
  P_radix : radixD M ≤ P
  P_k : k ≤ P
  P_h : h ≤ P
  P_m : F.m ≤ P
  P_M : F.M ≤ P
  P_site : Nat.card F.Site ≤ P

open scoped Classical in
attribute [oom_hint] Base.P_min Base.h_le Base.P_h Base.P_m Base.P_M Base.P_site

open scoped Classical in
attribute [scoped oom_hint] Euc.Frame.le

open scoped Classical in
lemma has_base (hk : 1 ≤ k) (fail : ¬ Euc.Flat (k + 1)) :
    Nonempty (Base k M) := by
  obtain ⟨F, v⟩ := Euc.FrameAPI.orientation k hk fail _ (margin_pos (M := M))
  let d := F.h + F.m * F.h
  have md : d < 2 ^ d := Nat.lt_two_pow_self
  let h := 2 ^ d - F.m * F.h
  let P := 1024 + radixD M + k + h + F.m + F.M + Nat.card F.Site
  refine ⟨⟨F, v, h, d, ?_, ?_, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega

open scoped Classical in
@[scoped oom_hint] lemma m_pos (F : Euc.Frame k) : F.m ≥ 1 := F.m_pos
open scoped Classical in
@[scoped oom_hint] lemma h_pos (F : Euc.Frame k) : F.h ≥ 1 := F.h_pos

open scoped Classical in
/-- A direction: a Boolean together with a coordinate in `Fin k`. -/
@[oom_inline] abbrev Dir (k : ℕ) := Bool × Fin k

namespace Base

variable (g : Base k M)

-- Index also on the other side.
open scoped Classical in
@[oom_hint] lemma h_min : g.h ≥ g.F.h := g.h_le

open scoped Classical in
/-- Row indices, `Fin (F.m + 1)`. -/
@[oom_inline] abbrev Row := Fin (g.F.m + 1)
open scoped Classical in
/-- Rung indices, `Fin F.m`. -/
@[oom_inline] abbrev Rung := Fin g.F.m
open scoped Classical in
/-- A vertex: a row together with a site of the frame. -/
@[oom_inline] abbrev Vertex := g.Row × g.F.Site

open scoped Classical in
/-- A row together with an ordered pair of sites. -/
@[oom_inline] abbrev Move := g.Row × g.F.Site × g.F.Site
open scoped Classical in
/-- A rung together with a site. -/
@[oom_inline] abbrev Track := g.Rung × g.F.Site
open scoped Classical in
/-- Nonbridge edges: within a row (Move), or link/closing. -/
@[oom_inline] abbrev Path := g.Move ⊕ Bool × g.Track
open scoped Classical in
/-- Edges of the market: paths together with one bridge for each direction. -/
@[oom_inline] abbrev Edge := g.Path ⊕ Dir k

open scoped Classical in
/-- The edge corresponding to a move within a row. -/
abbrev move (a : g.Move) : g.Edge := .inl (.inl a)
open scoped Classical in
/-- The edge corresponding to a link along a track, of the kind `closing`. -/
abbrev link (closing : Bool) (a : g.Track) : g.Edge := .inl (.inr (closing, a))
open scoped Classical in
/-- The bridge edge in direction `a`. -/
abbrev bridge (a : Dir k) : g.Edge := .inr a

open scoped Classical in
/-- The first rung. -/
def first : g.Rung := ⟨0, g.F.m_pos⟩

open scoped Classical in
/-- The row above rung `j` if `t`, and the row below it otherwise. -/
def level (j : g.Rung) (t : Bool) : g.Row :=
  bif t then j.succ else j.castSucc

open scoped Classical in
/-- Rungs link successive rows. Closing links go from initial to final
row (for regularity, multiple copies). -/
def shift (closing : Bool) (j : g.Rung) (t : Bool) : g.Row :=
  bif closing then (bif t then Fin.last _ else 0) else g.level j t

open scoped Classical in
/-- Center to diode. -/
def diag (j : g.Rung) (a : Dir k) (t : Bool) : g.Vertex :=
  (g.level j t, bif t then g.F.diode a else g.F.center)

open scoped Classical in
/-- The two endpoint vertices of each move, link and bridge edge, selected by `t`. -/
def ends (a : g.Edge) (t : Bool) : g.Vertex :=
  Sum.elim
    (Sum.elim
      (fun m => (m.1, bif t then m.2.2 else m.2.1))
      (fun p => (g.shift p.1 p.2.1 t, p.2.2)))
    (fun b => g.diag g.first b t)
    a

open scoped Classical in
/-- The frame cap. Loops: also enforce splice cost so Chain applies
without appealing here to zero wire-cost to self. -/
def fare (x y : g.F.Site) : ℚ :=
  if x = y then min (g.F.cap x y) g.F.splice else g.F.cap x y

open scoped Classical in
lemma fare_pos (x y : g.F.Site) : 0 < g.fare x y := by
  unfold fare; split <;> simp [g.F.cap_pos, g.F.splice_pos]

open scoped Classical in
lemma fare_le (x y : g.F.Site) : g.fare x y ≤ g.F.cap x y := by
  unfold fare; split <;> simp

open scoped Classical in
lemma fare_mark (x y : g.F.Site) : dist (g.F.mark x) (g.F.mark y) ≤ g.fare x y := by
  unfold fare
  split
  · rw [Rat.cast_min]
    refine le_min (g.F.cap_mark ..) ?_
    subst y
    rw [dist_self]
    exact_mod_cast g.F.splice_pos.le
  · exact g.F.cap_mark ..

open scoped Classical in
/-- The cost of an edge: the frame fare for moves, `1` for links and `0` for bridges. -/
def cost : g.Edge → ℚ :=
  Sum.elim
    (Sum.elim (fun m => g.fare m.2.1 m.2.2) (fun _ => 1))
    (fun _ => 0)

open scoped Classical in
lemma cost_pos (a : g.Path) : 0 < g.cost (.inl a) := by
  cases a
  · exact g.fare_pos ..
  · exact zero_lt_one

open scoped Classical in
lemma cost_nn (a : g.Edge) : 0 ≤ g.cost a := by
  cases a
  · exact (g.cost_pos _).le
  · exact le_refl _

open scoped Classical in
lemma size : 2 ≤ Fintype.card g.Vertex := by
  have : Nonempty g.F.Site := ⟨g.F.center⟩
  simp only [Vertex, Row, Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_trans (by have := g.F.m_pos; omega)
    (Nat.le_mul_of_pos_right _ Fintype.card_pos)

open scoped Classical in
lemma connected (P : g.Vertex → Prop)
    (h : ∀ a, 0 < g.cost a → (P (g.ends a false) ↔ P (g.ends a true))) :
    ∀ x y, P x → P y := by
  have flat (x : g.F.Site) (j : g.Row) : P (0, x) ↔ P (j, x) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (h (g.link false (j, x)) (g.cost_pos _))
  rintro ⟨i, x⟩ ⟨j, y⟩
  rw [← flat, ← flat y j]
  exact (h (g.move (0, x, y)) (g.cost_pos _)).mp

open scoped Classical in
/-- The bound `P ^ 1000`. -/
@[oom_hint] def cap := g.P ^ ⌜1000⌝

open scoped Classical in
/-- The reciprocal of `cap`. -/
def eps : ℚ := (g.cap : ℚ)⁻¹

open scoped Classical in
lemma eps_pos : 0 < g.eps := by
  have : 0 < g.cap := by oom
  unfold eps
  positivity

open scoped Classical in
/-- The market with the box vertices, edges and costs and tolerance `eps`. -/
@[oom_inline] abbrev market : Market where
  S := g.Vertex
  A := g.Edge
  edge := g.ends
  cost := g.cost
  nn := g.cost_nn
  size := g.size
  connected := g.connected
  ε := g.eps
  pos := g.eps_pos

open scoped Classical in
/-- The number `P ^ 200` bounding the colors. -/
@[oom_hint] def tints := g.P ^ ⌜200⌝

open scoped Classical in
/-- A color: for each direction, a number at most `tints`. -/
@[oom_inline] abbrev Color := Dir k → Fin (g.tints + 1)

end Base

open scoped Classical in
/-- Payload + catalysts (frame index × axis, represented using Dir). -/
@[oom_inline] abbrev Demand₁ (k : ℕ) := Unit ⊕ Dir k
open scoped Classical in
/-- Demand for diagonals + catalysts. -/
@[oom_inline] abbrev Base.Demand₂ (g : Base k M) :=
  (Dir k × g.Rung) ⊕ (g.Rung × Dir k)

variable {c : Scale}

open scoped Classical in
/-- Assignments, with the correct scale dependencies. -/
structure Data (c : Scale) extends Base c.k c.M where
  /-- The natural number `N` used in both offer conditions, at most `c.r0`. -/
  N : ℕ
  /-- The parameter of the first offer condition, at most `c.r`. -/
  B₁ : ℕ
  /-- The parameter of the second offer condition, at most `c.S`. -/
  B₂ : ℕ
  P_small : P ^ ⌜100⌝ ≤ c.r0
  colors : Nat.card toBase.Color ≤ c.r0
  N_small : N ≤ c.r0
  B₁_small : B₁ ≤ c.r
  B₂_small : B₂ ≤ c.S
  off₁ : Offers toBase.market (Demand₁ c.k) N (L1 c) (H1 c) B₁
  off₂ : Offers toBase.market toBase.Demand₂ N (L2 c) (H2 c) B₂

open scoped Classical in
attribute [oom_hint] Data.colors Data.N_small Data.B₁_small Data.B₂_small

open scoped Classical in
open Filter in
theorem data_large
    (hk : 1 ≤ k) (fail : ¬ Euc.Flat (k + 1)) :
    Scale.Large k fun c => Nonempty (Data c) := by
  unfold Scale.Large
  apply Eventually.of_forall
  intro M
  obtain ⟨g⟩ := has_base (M := M) hk fail
  obtain ⟨N, _, st⟩ := Stamp.API.stamps g.market
  filter_upwards [eventually_ge_atTop (g.P ^ ⌜100⌝), eventually_ge_atTop N,
    eventually_ge_atTop (Nat.card g.Color)] with R0 hP hN hC
  obtain ⟨B₁, _, off₁⟩ := st (Demand₁ k) ((2 ^ R0) ^ ⌜1000000000⌝)
    ((2 ^ R0) ^ ⌜3000000000⌝) (by oom) (by oom)
  filter_upwards [eventually_ge_atTop B₁] with R h₁
  obtain ⟨B₂, _, off₂⟩ := st g.Demand₂ ((2 ^ R) ^ ⌜1000000000⌝)
    ((2 ^ R) ^ ⌜3000000000⌝) (by oom) (by oom)
  filter_upwards [eventually_ge_atTop B₂] with dS h₂ c
  rintro rfl rfl rfl rfl rfl
  refine ⟨⟨g, N, B₁, B₂, by oom, by oom, by oom, by oom, by oom, ?_, ?_⟩⟩
  · simpa only [L1, H1, c.r0_eq] using off₁
  · simpa only [L2, H2, c.r_eq] using off₂

namespace Data
variable (g : Data c)

open scoped Classical in
@[oom_hint] lemma P_upper : g.P ≤ c.r0 := by oom [g.P_small]

open scoped Classical in
/-- Factor chosen to get capacity per axis exactly the number of catalysts;
see `capacity`. -/
def layout : Layout c where
  M := g.F.M
  factor := 2 * (g.h + g.F.m * g.F.h) * (4 * radixD c.M)
  M_pos := g.F.M_pos
  M_le := by oom
  factor_pos := by oom
  factor_le := by oom [g.P_small, g.P_radix]
  bits := 3 + g.d + (⌜10000⌝ * c.M - 1)
  binary := by
    rw [g.binary, pow_add, pow_add]
    unfold radixD
    ring

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
