/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.QGram.API
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Decompose

/-!
# Gram tools

Ordinary API derived with `[GramTheory]`.

* Readout via fresh edges. Endpoint independence.
* Real part formula.
* Monotonicity.
* Casimir split.
* Link movement.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

open scoped Quaternion RealInnerProductSpace
open QMat (unitRow)

/-- Equality of quaternions by all fresh edge probes in given colors. -/
lemma edge_probe (s : Finset ℕ) (c d : Color) {x y : ℍ}
    (h : ∀ e : Edge, Disjoint s e.supp → c = color e.a → d = color e.b →
      -2 * (e.q * x).re = -2 * (e.q * y).re) : x = y := by
  suffices ∀ i, ⟪qb i, x⟫ = ⟪qb i, y⟫ by
    rw [← qb.sum_repr' x, ← qb.sum_repr' y]
    simp only [this]
  intro i
  obtain ⟨e,he,ha,hb,hq⟩ := exists_edge s c d (q := star (qb i))
    (by rw [norm_star, qb.orthonormal.1])
  rw [real_inner_quat_def', real_inner_quat_def', ← hq]
  exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) (h e he ha.symm hb.symm)

namespace Tensorial
variable {s t : Finset ℕ} {P J : PSys}
variable {x y : QRow ℕ} {W U : HMat ℕ} {i j : ℕ} {e : Edge} {a b : Color}

section
variable (h : Tensorial J s P) (hj : Test J)
include h hj

end

end Tensorial

/-- Splitting identity between two blocks of a polynomial system,
with independent test extensions. -/
@[expose]
def Blocks (s t : Finset ℕ) (P L R : PSys) : Prop :=
  ∀ ⦃S T⦄, Fresh (s ∪ t) S → Fresh (s ∪ t) T →
    Disjoint (footprint S) (footprint T) →
    ∀ ⦃W U : HMat ℕ⦄, W.On (s ∪ footprint S) → U.On (t ∪ footprint T) →
      P (S ∪ T) (W+U) = L S W * R T U

lemma parseval (X Y : ℍ) :
    ∑ k, (-2 * (qb k * X).re) * (-2 * (qb k * Y).re) = 4 * ⟪X,Y⟫ := by
  rw [show ⟪X,Y⟫ = ⟪star X, star Y⟫ by
        rw [Quaternion.inner_def X, real_inner_quat_def' (star X), star_star],
    ← qb.sum_inner_mul_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← real_inner_comm (star X), Quaternion.inner_def, Quaternion.inner_def,
    star_star, star_star]
  ring

namespace Tensorial
variable {s t : Finset ℕ} {P J L R : PSys}
variable (h : Tensorial J (s ∪ t) P) (hj : Test J)
    (hl : Tensorial J s L) (hr : Tensorial J t R)
    (hb : Blocks s t P L R) {W U : HMat ℕ} (hw : W.On s) (hu : U.On t)

include h hj hl hr hb hw hu

end Tensorial
end OAI.NumberTheory.BSD.RADCOM.Eul
