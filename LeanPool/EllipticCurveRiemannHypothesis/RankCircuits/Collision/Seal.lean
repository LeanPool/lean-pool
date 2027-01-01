/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Mark
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Eng.Marker
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Register
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Daubs and seals of recipe runs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable {z : Archive} (F : Cab z)

open SQ Eng

namespace Assembly.Recipe

/-- The number of a register: `0` for none and `j + 1` for run `j`. -/
def number (d : Recipe) : d.Reg → ℕ
  | none => 0
  | some j => j.val + 1

end Assembly.Recipe

namespace Assembly.Cab

variable (d : Recipe) (q : Strip) (j : d.Reg) {ε : ℝˢ}

/-- The vertical of the torch flag of the cab word at the register number. -/
def daub (ε : ℝˢ) := F.torch.vertical (F.torch.flag (F.word d q (d.number j) ε))

lemma stub_mod (he : Eps ε) (i) :
    F.torch.stub (F.word d q (d.number j) ε i) ≤ Q 29999 := by
  rw [word_eq,icomp_apply,Torch.stub_formula]
  trop [marker_bound d q (d.number j) he.1.le (hpGet F.air.mix i)]

lemma daub_cost (he : Eps ε) : (QS 30000).Mod (z.main.price (F.daub d q j ε)) := by
  have h := (F.torch.flag_signal (F.stub_mod d q j he)).price_st F.torch
  rw [Torch.branch_uniform, Params.priceB_vert] at h
  unfold daub
  trop

/-- The marker on the main station whose matrix is the daub and whose slot data is the cab mark. -/
def «seal» (he : Eps ε) : Marker z.main (QS 30000) where
  matrix := F.daub d q j ε
  cheap := F.daub_cost d q j he
  atSlot := F.mark d q (d.number j) ε
  eq_ver h := F.torch.mast_hom h (F.word_load d q _ _ he)

lemma seal_eq (he : Eps ε) :
    (F.seal d q j he).atSlot = F.mark d q (d.number j) ε := rfl

lemma main_seal (k : d.Run) (he : Eps ε) (q' : Strip) :
    (F.seal d q (some k) he).atSlot = F.mark d q' (k.val + 1) ε :=
  F.mark_independent _ _ (k.val+1) _ (Or.inl (by omega)) _

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
