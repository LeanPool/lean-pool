/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootColor

/-! Transporting a small projected increment across a conjugation.
Anchoring the colors inside the current set gives commutator control
for both factors in the comparison. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
  {x y s t : Perm ι} {f : ι → ℝ} {e d δ : ℝ}

/-- The operator norm bound for the commutator of a permutation with a projection. -/
def Commutes (P : Matrix ι ι ℝ) (s : Perm ι) (e : ℝ) : Prop :=
  ∀ w, len (shift s *ᵥ P *ᵥ w - P *ᵥ shift s *ᵥ w) ≤ e * len w

theorem commutes_of_turn (ep : 0 ≤ e) (h : turn P s ≤ e ^ 2) : Commutes P s e := by
  intro w
  simpa only [sub_mulVec, ← mulVec_mulVec] using op_len ep (op_of_mass h) w

theorem Commutes.move (h : Commutes P s e) (w : ι → ℝ) :
    len (P *ᵥ w) ≤ len (P *ᵥ shift s *ᵥ w) + e * len w := by
  have a := (len_diff _ _).trans (h w)
  rw [moved_len] at a
  linarith only [a]

theorem Together.translate (h : Together P f δ x y) (cx : Commutes P x e) :
    len (P *ᵥ jump f (x⁻¹ * y)) ≤ δ * len f + e * len (jump f (x⁻¹ * y)) := by
  apply (cx.move _).trans
  apply add_le_add_left
  rw [jump, mulVec_sub, ← shift_comp, mul_inv_cancel_left, mulVec_sub]
  exact h _ (.inr rfl)

theorem Together.rotate (h : Together P f δ x y)
    (cx : Commutes P x e) (cy : Commutes P y e) (w : ι → ℝ) (hw : P *ᵥ w = w) :
    len (jump w (x⁻¹ * y)) ≤ (δ + 2 * e) * len w := by
  have a := cx w
  have b := cy w
  rw [hw, len_comm] at a
  rw [hw] at b
  rw [jump_pair]
  linarith only [len_chain (shift y *ᵥ w) (P *ᵥ shift y *ᵥ w) (shift x *ᵥ w),
    len_chain (P *ᵥ shift y *ᵥ w) (P *ᵥ shift x *ᵥ w) (shift x *ᵥ w),
    h _ (.inl hw), a, b]

theorem Together.vary (h : Together P f δ x y) (idp : P * P = P) (st : star P = P)
    (cx : Commutes P x e) (cy : Commutes P y e) (cs : Commutes P (x⁻¹ * y) e)
    (ep : 0 ≤ e) (dp : 0 ≤ δ) (w : ι → ℝ) :
    len (P *ᵥ jump w (x⁻¹ * y)) ≤ (δ + 3 * e) * len w := by
  have a := (h.rotate cx cy (P *ᵥ w) (by rw [mulVec_mulVec, idp])).trans
    (mul_le_mul_of_nonneg_left (len_proj idp st w) (by positivity))
  have b := cs w
  rw [len_comm] at b
  rw [jump, mulVec_sub]
  rw [jump] at a
  linarith only [len_chain (P *ᵥ shift (x⁻¹ * y) *ᵥ w) (shift (x⁻¹ * y) *ᵥ P *ᵥ w) (P *ᵥ w),
    a, b]

theorem turn_jump (f : ι → ℝ) (s t : Perm ι) :
    shift t *ᵥ jump f (t⁻¹ * s * t) = jump f s + jump (jump f t) s := by
  simp only [jump, mulVec_sub, ← shift_comp, ← mul_assoc,
    mul_inv_cancel, one_mul]
  abel

theorem Together.conjugate (h : Together P f δ x y) (idp : P * P = P) (st : star P = P)
    (cx : Commutes P x e) (cy : Commutes P y e) (cs : Commutes P (x⁻¹ * y) e)
    (ct : Commutes P t d) (ep : 0 ≤ e) (dp : 0 ≤ δ) :
    len (P *ᵥ jump f (t⁻¹ * (x⁻¹ * y) * t)) ≤ δ * len f + e * len (jump f (x⁻¹ * y)) +
        (δ + 3 * e) * len (jump f t) + d * len (jump f (t⁻¹ * (x⁻¹ * y) * t)) := by
  apply (ct.move _).trans
  rw [turn_jump, mulVec_add]
  exact add_le_add ((len_add _ _).trans (add_le_add (h.translate cx)
    (h.vary idp st cx cy cs ep dp _))) le_rfl

end BGT.Root
