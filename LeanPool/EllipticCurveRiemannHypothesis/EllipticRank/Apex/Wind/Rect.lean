/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Mass

/-! # Rectangular sectors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Wind

open Set MeasureTheory

variable {ι : Type}

open scoped Classical in
/-- Closed box given center and full widths. -/
def rect (c w : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, |x i - c i| ≤ w i / 2}

open scoped Classical in
theorem rect_Icc (c w : ι → ℝ) :
    rect c w = Icc (fun i => c i - w i/2) (fun i => c i + w i/2) := by
  ext x
  simp only [rect, mem_ofPred_eq, mem_Icc, Pi.le_def, ← forall_and]
  exact forall_congr' fun i => by
      rw [abs_le]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;>
        linarith

variable [Fintype ι]

open scoped Classical in
omit [Fintype ι] in
theorem rect_compact (c w : ι → ℝ) : IsCompact (rect c w) := by
  rw [rect_Icc]; exact isCompact_Icc

omit [Fintype ι] in
open scoped Classical in
theorem rect_interior [Finite ι] {x c w : ι → ℝ} :
    x ∈ interior (rect c w) ↔ ∀ i, |x i - c i| < w i / 2 := by
  cases nonempty_fintype ι
  rw [rect_Icc, ← pi_univ_Icc, interior_pi_set (by simp)]
  simp only [mem_univ_pi, interior_Icc, mem_Ioo, abs_lt]
  exact forall_congr' fun i => by constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

open scoped Classical in
theorem volume_rect (c w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    volume.real (rect c w) = ∏ i, w i := by
  rw [rect_Icc, measureReal_def, Real.volume_Icc_pi_toReal]
  · apply Finset.prod_congr rfl; intros; ring
  · intro i; dsimp; linarith [hw i]

open scoped Classical in
/-- The sector whose carrier is the rectangle `rect c w` with positive widths `w`. -/
def Sector.ofRect (c w : ι → ℝ) (hw : ∀ i, 0 < w i) : Sector ι where
  carrier := rect c w
  poly := by rw [rect_Icc]; exact .Icc ..
  compact := rect_compact ..
  solid := ⟨c, rect_interior.mpr fun i => by simpa using hw i⟩

open scoped Classical in
@[simp] theorem Sector.coe_ofRect (c w : ι → ℝ) (hw) :
    (Sector.ofRect c w hw : Set (Slope ι)) = rect c w := rfl

open scoped Classical in
theorem Sector.cone_rect {K : Sector ι} {c w : ι → ℝ} (h : (K : Set (Slope ι)) = rect c w)
    {p : Mom ι} :
    p ∈ K.cone ↔ 0 ≤ p none ∧ ∀ i, |p (some i) - p none * c i| ≤ p none * w i / 2 := by
  constructor
  · rintro ⟨r,hr,x,hx,rfl⟩
    have xm : x ∈ rect c w := h ▸ hx
    simp only [Pi.smul_apply, smul_eq_mul, dir_none, dir_some, mul_one]
    exact ⟨hr, fun i => by
      rw [← mul_sub, abs_mul, abs_of_nonneg hr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (xm _) hr⟩
  · rintro ⟨hp,g⟩
    rcases hp.eq_or_lt with hp|hp
    · simp only [← hp, zero_mul, sub_zero, zero_div, abs_nonpos_iff] at g
      have : p = 0 := by
        ext (_|i)
        · exact hp.symm
        · exact g i
      simp [this]
    · rw [Sector.cone_iff hp]
      change slope p ∈ (K : Set (Slope ι))
      rw [h]
      intro i
      rw [← mul_le_mul_iff_right₀ hp, ← abs_of_pos hp, ← abs_mul, mul_sub]
      simpa [slope, mul_div_cancel₀ _ hp.ne', abs_of_pos hp, ← mul_div_assoc] using g i

end OAI.NumberTheory.EllipticRank.Wind
