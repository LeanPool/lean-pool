/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Block

/-! Prepared rows after lane bundling.

For each `j` (prepared exponent index) multiply together all gates of a block, `L` positions
varying in block index. Thus save in position count; one `L`-bit cable instead of `L` wires.
-/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Seed

open Scale (Dir)

variable {D : Type}

open scoped Classical in
/-- Prepared sign table type. -/
abbrev Truth :=
  (Dir → Bool) → (Dir → Bool) → Bool → ZMod 2 → Bool → SignType

open scoped Classical in
/-- Fixed gate parameters: truth table, block shifts along incoming directions, lane bit
index. -/
@[oom_inline] abbrev Params (c : Scale) := Truth × (Dir → Block c) × Fin c.dH

variable {c : Scale} (e : Dir ↪ D) (g : c.Prepared)

open scoped Classical in
/-- Parameters by base. -/
def params (v : Fin g.n) : Params c :=
  (g.sign v, fun d => (split c (g.shift d ((g.step d).symm v))).2, g.coord v)

open scoped Classical in
/-- Cable width (zero padded). -/
def size (c : Scale) (d : D) := if d ∈ Set.range e then L c else 0

open scoped Classical in
/-- Gate also uses the one flag bit depending on `j`, and new lane. -/
def gate (p : Params c) (flag : Bool) (y : First c) : Gate D Unit where
  w a := size e c a.1
  sign u x :=
    ∏ b : Block c, (p.1 (fun d => bit c (x (e d, true)) (b + p.2.1 d))
      (fun d => bit c (x (e d, false)) b) (bit c (u ()) b)
      ((split c).symm (y, b) p.2.2) flag : ℤ)

open scoped Classical in
/-- Prepared direction (arbitrary on padding). -/
def dir (d : D) : Dir := Function.invFun e d

open scoped Classical in
/-- Forget block shifts (handled by gate); pad to direction set `D` with unused directions,
width zero. -/
def graph : Frame D (Fin g.n) (First c) where
  dart v a :=
    let d := dir e a.1
    if a.2 then
      let u := (g.step d).symm v
      (u, (split c (g.shift d u)).1)
    else (g.step d v, (split c (g.shift d v)).1)

variable (j : c.GraphIndex)

open scoped Classical in
/-- Starting row at exponent. -/
def row : Row D (Fin g.n) (First c) Unit where
  graph := graph e g
  gate z := gate e (params g z.1) (g.flag z.1 j) z.2

open scoped Classical in
lemma good : (row e g j).web.Good := by
  refine ⟨?_, fun z a => rfl⟩
  change (graph e g).Good
  rintro ⟨d, _ | _⟩ z <;> simp [Frame.send, rev, graph, ← add_assoc, lane_sq]

open scoped Classical in
lemma small : (row e g j).Small := by
  intro z u x
  dsimp only [row, gate]
  rw [abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => ?_
  exact (show ∀ s : SignType, |(s : ℤ)| ≤ 1 by intro s; cases s <;> decide) _

open scoped Classical in
/-- Unpack cables to prepared assignment. -/
def bits (x : Cable D (Fin g.n) (First c) → ℕ) : g.Cables :=
  fun v l d => bit c (x ((v, (split c l).1), e d)) (split c l).2

open scoped Classical in
lemma inc (x z b d) :
    g.incoming (bits e g x) z.1 ((split c).symm (z.2, b)) d =
      bit c ((graph e g).feed x z (e d, true)) (b + (params g z.1).2.1 d) := by
  have h : dir e (e d) = d := Function.leftInverse_invFun e.injective d
  simp [Scale.Prepared.incoming, bits, Frame.feed, Frame.send, graph, h, params, add_comm z.2]

open scoped Classical in
/-- Product over block indeed realized. -/
lemma at_block (airdata x z) :
    (((row e g j).gate z).sign ((lines g).ext (air airdata) z) ((row e g j).graph.feed x z) : ℚ) =
      ∏ b, (g.atCell (unlane c) airdata j (bits e g x) z.1 ((split c).symm (z.2, b)) : ℚ) := by
  dsimp only [row, gate]
  push_cast
  refine prod_congr rfl fun b _ => ?_
  rw [input, Scale.Prepared.atCell, funext (inc e g x z b)]
  have out : bits e g x z.1 ((split c).symm (z.2, b)) = fun d =>
      bit c ((graph e g).feed x z (e d, false)) b := by
    funext d; simp [bits, Frame.feed]
  rw [out]
  rfl

variable [Fintype D]

open scoped Classical in
lemma sum_size (c : Scale) : ∑ d, size e c d = 6 * L c := calc
  _ = ∑ d ∈ univ.map e, size e c d := by
    symm
    refine sum_subset (subset_univ _) fun d _ h => ?_
    rw [size, ite_eq_right]
    simpa using h
  _ = _ := by
    rw [sum_map]
    simp [size, Dir]

open scoped Classical in
lemma load (z) : (row e g j).web.load z = 12 * L c := by
  rw [Fabric.load, sum_port]
  dsimp only [Row.web, row, gate]
  rw [sum_size]
  omega

open scoped Classical in
lemma W : (row e g j).web.W = g.n * (Fintype.card (First c) * (6 * L c)) := by
  simp [Fabric.W, row, Row.web, gate, sum_size, mul_assoc]

open scoped Classical in
lemma reindex : Reindex (row e g j).input univ (bits e g) where
  maps _ _ := mem_univ _
  inj x hx y hy eq := by
    funext ⟨z, d⟩
    have hx' := mem_page.mp hx (z, d)
    have hy' := mem_page.mp hy (z, d)
    dsimp only [Row.width, row, Row.web, gate, size] at hx' hy'
    by_cases h : d ∈ Set.range e
    · rw [ite_eq_left h] at hx' hy'
      obtain ⟨d, rfl⟩ := h
      have hbits : bit c (x (z, e d)) = bit c (y (z, e d)) := by
        funext b
        simpa [bits] using congrFun (congrFun (congrFun eq z.1) ((split c).symm (z.2, b))) d
      rw [← bit_ok c hx', ← bit_ok c hy', hbits]
    · rw [ite_eq_right h, pow_zero] at hx' hy'
      omega
  card := by
    rw [Row.card_input, W, card_univ,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_congr (split c).toEquiv]
    rw [← pow_mul, ← pow_mul]
    simp [Block, L, Dir, mul_comm, mul_left_comm, mul_assoc]

open scoped Classical in
/-- Row value equals prepared coefficient by reindexing. -/
theorem eval (x) :
    ((row e g j).eval ((lines g).ext (air x)) : ℚ) = g.coeff (unlane c) x j := by
  rw [Row.eval, Scale.Prepared.coeff]
  push_cast
  apply (reindex e g j).sum
  intro w _
  simp_rw [at_block]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ => ?_
  have t := Equiv.prod_comp (split c).symm.toEquiv
    (fun l => (g.atCell (unlane c) x j (bits e g w) v l : ℚ))
  rw [Fintype.prod_prod_type] at t
  exact t

open scoped Classical in
@[oom_hint] lemma card_truth : Nat.card Truth ≤ 2 ^ ⌜65536⌝ := by
  unfold Truth Dir
  simp only [Nat.card_fun, Nat.card_fin, card_sign]
  simp only [Nat.card_eq_fintype_card, ZMod.card,
    Fintype.card_bool]
  rw [show (2 : ℕ) ^ 6 = 64 by decide]
  oom

end OAI.NumberTheory.HeckeWeil.Flats.Press.Seed
