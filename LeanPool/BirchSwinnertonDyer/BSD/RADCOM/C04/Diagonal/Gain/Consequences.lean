/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Grade
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Move
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Gain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Thin

/-! # Consequences of `ThinGain` -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
open Filter OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Zonal] {E : Curve} {Ps S : GoodSet} {B : Box} {a : ℝ} {K : Kite W E}

private theorem through_step (h : K.Laws Ps B a) (hs : S ≤ Ps)
    (t : Step) (R : E.Point KB) (g : Grade B) (hg : g.v - g.u ≤ a * t.s ^ 2)
    (ih : Through K S B a t R g.u) : Through K S B a t R g.v := by
  obtain ⟨c, hc⟩ := ih
  obtain ⟨d, hd⟩ := ThinGain.bound h hs t g hg R
  refine ⟨c + d + 2 * K.cost (K.base g), ?_⟩
  intro P Q ht D hr hl hu
  specialize hd P Q ht (K.gr g D) (h.reg_gr g hr)
    (K.gr_mono g hl) (K.gr_mono g hu)
  specialize hc P Q ht D hr hl hu
  rw [award_step h]
  unfold gp at hd
  linear_combination hd + hc + h.cost_gr g hr + h.cost_gr g (h.reg_at ht.qmem t.z)

/-- The slot gain estimate, by grading in age. -/
theorem Laws.gain (h : K.Laws Ps B a) (hs : S ≤ Ps) (t : Step) (R : E.Point KB) :
    ∃ c : ℝ, ∀ P Q, Triple S P Q R → ∀ D, W.Reg K.amb D →
      K.atDepth a P t.y ≤ D → D ≤ K.atDepth a P (t.y-t.s) →
      award S B a t P Q R K.rank (K.cod D) ≤
        K.cost D + K.cost (K.atDepth a Q t.z) + c := by
  have hp := mul_pos h.apos (pow_pos t.spos 2)
  obtain ⟨c,hc⟩ := march hp B.h_nonneg (Through K S B a t R) (through_zero h t R)
    (fun x y hx hxy hy => through_step h hs t R ⟨x,y,hx,hxy,hy⟩)
  simp only [h.age_end, K.cod_bot, bot_sup_eq] at hc
  exact ⟨c,hc⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
