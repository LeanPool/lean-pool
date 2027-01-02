/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FW.Board
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Rise

/-! # Boards, blocks and steps -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW
open scoped Stage Shape Rise

open scoped Classical in
/-- Index for one projection (hue with glyph). -/
@[ext] structure Block where
  /-- The hue of the block. -/
  hue : Hue
  /-- The glyph decorating the hue of the block. -/
  glyph : Glyph

open scoped Classical in
/-- Compatibility of two blocks, as `FW.Compat` of their hues and glyphs. -/
def Block.Compat (a b : Block) := FW.Compat a.hue a.glyph b.hue b.glyph

open scoped Classical in
theorem Block.Compat.symm {a b : Block} : a.Compat b → b.Compat a := FW.Compat.symm

open scoped Classical in
/-- Projected cardinality. -/
def Block.rank (a : Block) (p : Stage) := p.width (p.full a.hue)

variable {p : Stage}

open scoped Classical in
/-- The block of colour `i` carrying the glyph of board `s` at `i`. -/
def block (s : Board p) (i : Hue) : Block := ⟨i,s.glyph i⟩

open scoped Classical in
/-- The condition that the count of colour `i` on the board is below its full value. -/
def Pending (s : Board p) (i : Hue) := s.n i < p.full i

open scoped Classical in
theorem compat {s : Board p} {i j : Hue} (hi : Pending s i) (hj : Pending s j) (ne : i ≠ j) :
    (block s i).Compat (block s j) :=
  s.compat hi hj ne

open scoped Classical in
/-- The board with every count full and default glyphs. -/
def Stage.blank (p : Stage) : Board p where
  n := p.full
  le _ := le_rfl
  hit := ⟨.red, by decide,rfl⟩
  glyph _ := default
  blank _ _ := rfl
  grey := rfl
  compat h := (lt_irrefl _ h).elim

open scoped Classical in
instance : Nonempty (Board p) := ⟨p.blank⟩

open scoped Classical in
/-- An embedding of boards into functions assigning to each hue a count and a glyph. -/
def encodeBoard (p : Stage) : Board p ↪ (Hue → Fin (p.spec+1) × Glyph) where
  toFun s i := (⟨s.n i,Nat.lt_succ_of_le ((s.le i).trans (p.full_hi i))⟩,s.glyph i)
  inj' := by
    intro s t e
    refine Board.ext (fun i => ?_) (fun i _ => ?_)
    · exact congrArg Fin.val (congrArg Prod.fst (congrFun e i))
    · exact congrArg Prod.snd (congrFun e i)

open scoped Classical in
instance : Fintype (Board p) :=
  Fintype.ofInjective _ (encodeBoard p).injective

namespace Stage
open scoped Classical in
@[scoped lcash_rule] theorem card_board (p : Stage) :
    1 ≤ (Fintype.card (Board p) : ℝ) ∧ (Fintype.card (Board p) : ℝ) ≤ (p.A:ℝ)^2 := by
  refine ⟨by exact_mod_cast Fintype.card_pos,?_⟩
  have h := Fintype.card_le_of_embedding (encodeBoard p)
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,hue_card] at h
  grows [h]
end Stage

open scoped Classical in
/-- Gate channel: block and bit. -/
@[ext] structure PortID where
  /-- The block to which the gate channel belongs. -/
  block : Block
  /-- The bit position within the block. -/
  bit : ℕ

open scoped Classical in
/-- Global edge (one-bit step context). -/
@[ext] structure Step (p : Stage) where
  /-- The board from which the step is taken. -/
  s : Board p
  /-- The pending hue `i` along which the step is taken. -/
  i : Hue
  active : Pending s i

namespace Step
variable (f : Step p)

open scoped Classical in
/-- The board obtained by pushing colour `f.i` of the source board once. -/
def t := f.s.push f.i 1
open scoped Classical in
/-- The block of the source board at colour `f.i`. -/
def a := block f.s f.i

open scoped Classical in
/-- The `Rise` data from the source shape to the pushed shape in colour `f.i`. -/
def r : Rise p :=
  ⟨f.s.toShape, f.t.toShape,f.i,f.s.push_move _ _ f.active⟩

open scoped Classical in
/-- Context-independent step ID (block and count). -/
def id : PortID := ⟨f.a,f.r.bit⟩

open scoped Classical in
@[simp] theorem src : f.r.src = f.s.toShape := rfl
open scoped Classical in
@[simp] theorem dst : f.r.dst = f.t.toShape := rfl
open scoped Classical in
@[simp] theorem hue : f.r.hue = f.i := rfl

open scoped Classical in
/-- The embedding of steps into pairs of a board and a hue. -/
def encode (p : Stage) : Step p ↪ Board p × Hue :=
  ⟨fun f => (f.s,f.i), fun _ _ e => Step.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

open scoped Classical in
instance : Fintype (Step p) := Fintype.ofInjective _ (encode p).injective

end Step

namespace Stage
open scoped Classical in
@[scoped lcash_rule lhs] theorem card_step (p : Stage) :
    (Fintype.card (Step p) : ℝ) ≤ (p.A:ℝ)^3 := by
  have h := Fintype.card_le_of_embedding (Step.encode p)
  rw [Fintype.card_prod,hue_card] at h
  grows [h]

open scoped Classical in
theorem width_mono (p : Stage) : Monotone p.width := by
  intro a b h
  unfold width
  gcongr

open scoped Classical in
theorem width_pos (p : Stage) (k) : 0 < p.width k := pow_pos (by decide) _

end Stage

open scoped Classical in
theorem push_pending {s : Board p} {i j} (k) (ne : i ≠ j) :
    Pending (s.push j k) i ↔ Pending s i := by
  simp [Pending,ne]

open scoped Classical in
theorem push_block (s : Board p) {i j} (k) (ne : i ≠ j) :
    block (s.push j k) i = block s i := by
  rw [block,s.push_glyph_off j k i ne]
  rfl

namespace Step

variable (f : Step p)

open scoped Classical in
/-- Step in parallel context (used with `j` pending). -/
def slide (j) (ne : f.i ≠ j) : Step p :=
  ⟨f.s.push j 1,f.i,(push_pending 1 ne).mpr f.active⟩

open scoped Classical in
theorem slide_id (j ne) : (f.slide j ne).id = f.id :=
  PortID.ext (push_block f.s 1 ne) (f.s.push_off j 1 f.i ne)

open scoped Classical in
theorem slide_t (j ne) : (f.slide j ne).t = f.t.push j 1 :=
  f.s.push_comm j 1 f.i 1

end Step
end OAI.NumberTheory.EllipticRank.Geo
