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

/-!
# Three-point gain bound

As interface to the local argument, we keep track of the main term
`award`, a linear combination of the three pairwise contact bills
(on a slightly smaller good set where disjointness is assured). The
grade bound works up to a constant that may depend on the grade and the
fixed third label. It holds with any two moving labels and a tested cut
in a depth step.

Here we assemble this bound from grades, leaving the grade bound itself
as a separate service.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
open Filter OAI.NumberTheory.HeckeWeil.AR

/-- Estimated gain at a triple, given ambient rank r and partial
rank x. -/
def award (S : GoodSet) (B : Box) (a : ℝ) (t : Step)
    {E : Curve} (P Q R : E.Point KB) (r x : ℝ) : ℝ :=
  t.gain (B.nuLo*a * (fee S P Q).deg) (B.nuLo*a * (fee S P R).deg)
    (B.nuLo*a * (fee S Q R).deg) r x

/-- Gain inequality on a thin age grade. -/
class ThinGain : Prop where
  bound {W : Coh} [W.Zonal] {E Ps B a} {K : Kite W E} :
    K.Laws Ps B a → ∀ {S}, S ≤ Ps → ∀ (t : Step) (g : Grade B),
      g.v - g.u ≤ a*t.s^2 →
      ∀ R, ∃ c, ∀ P Q, Triple S P Q R → ∀ D, W.Reg K.amb D →
        K.gp g a P t.y ≤ D → D ≤ K.gp g a P (t.y-t.s) →
        award S B a t P Q R (K.mass g) (K.vol g D) ≤
          K.cost D + K.cost (K.gp g a Q t.z) + c

variable {W : Coh} [W.Zonal] {E : Curve} {Ps S : GoodSet} {B : Box} {a : ℝ} {K : Kite W E}

/-- Up to a constant `c`, the three-point `award` is bounded by two costs for all admissible labels
`P`, `Q` and objects `D` in the depth window. -/
def Through (K : Kite W E) (S : GoodSet) (B : Box) (a : ℝ)
    (t : Step) (R : E.Point KB) (u : ℝ) : Prop :=
  ∃ c : ℝ, ∀ P Q, Triple S P Q R → ∀ D, W.Reg K.amb D →
    K.atDepth a P t.y ≤ D → D ≤ K.atDepth a P (t.y-t.s) →
    award S B a t P Q R (K.cod (K.age u)) (K.cod (K.age u ⊔ D)) ≤
      K.cost (K.age u ⊔ D) + K.cost (K.age u ⊔ K.atDepth a Q t.z) + c

theorem through_zero (h : K.Laws Ps B a) (t : Step) (R : E.Point KB) :
    Through K S B a t R 0 := by
  refine ⟨0, ?_⟩
  intro P Q ht D hr _ _
  rw [h.age_zero, sup_of_le_left hr.le, sup_of_le_left (h.reg_at ht.qmem t.z).le,
    K.cod_full, K.cost_full]
  simp [award, Step.gain]

theorem award_step (h : K.Laws Ps B a) (t : Step)
    (P Q R : E.Point KB) (g : Grade B) (D : W.G.Cut) :
    award S B a t P Q R (K.cod (K.age g.v)) (K.cod (K.age g.v ⊔ D)) =
      award S B a t P Q R (K.mass g) (K.vol g (K.gr g D)) +
      award S B a t P Q R (K.cod (K.age g.u)) (K.cod (K.age g.u ⊔ D)) := by
  unfold award
  rw [← Step.gain_add, K.mass_eq, h.vol_gr, sub_add_cancel, sub_add_cancel]

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
