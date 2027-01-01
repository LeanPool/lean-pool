/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Numbers

/-! # Numerical parameters: volumes, drive and ticks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq
open Igneous (pencilWidth pencilWidthN shearBase)

/-- The hypernatural `pencilWidthN * QN 10000000 ^ 20`. -/
def volLong : ℕˢ := pencilWidthN * QN 10000000 ^ (20:ℕ)
/-- The hypernatural `pencilWidthN * QN 10000000 ^ 21`. -/
def volExtra : ℕˢ := pencilWidthN * QN 10000000 ^ (21:ℕ)

@[trop_trigger NSA.hnatCast]
theorem volLong_real : (volLong : ℝˢ) = pencilWidth * Q 10000000 ^ (20:ℕ) := by
  unfold volLong
  push_cast
  rfl

@[trop_trigger NSA.hnatCast]
theorem volExtra_real : (volExtra : ℝˢ) = pencilWidth * Q 10000000 ^ (21:ℕ) := by
  unfold volExtra
  push_cast
  rfl

/-- The floor of `shearBase / (pencilWidth * Q 10000000 ^ 22)`. -/
def drive : ℤˢ := hfloor (shearBase / (pencilWidth * Q 10000000 ^ (22:ℕ)))
/-- The ratio `drive / shearBase`. -/
def tick : ℝˢ := drive / shearBase

/-- The number of whole ticks in `z`, namely `hfloor (z / tick)`. -/
@[internal] def ticks (z : ℝˢ) : ℤˢ := hfloor (z / tick)

/-- The pointwise number of whole ticks of an internal real function. -/
@[internal] def tickMany {S : Obj.{0}} (z : S ⟶ᵢ fixed ℝ) : S ⟶ᵢ fixed ℤ :=
  ★[t := tick](fun s => ⌊z s / t⌋)

lemma tickMany_apply {S : Obj.{0}} (z : S ⟶ᵢ fixed ℝ) (s : S) :
    tickMany z s = ticks (z s) := by standardize; rfl

private lemma hfloor_cmp (x : ℝˢ) :
    x - 1 ≤ hfloor x ∧ (hfloor x : ℝˢ) ≤ x := by
  standardize
  exact ⟨(Int.sub_one_lt_floor x).le, Int.floor_le x⟩

@[trop_trigger NSA.hintCast]
theorem drive_round :
    let x := shearBase / (pencilWidth * Q 10000000 ^ (22:ℕ))
    x - 1 ≤ (drive : ℝˢ) ∧ (drive : ℝˢ) ≤ x := hfloor_cmp _

@[trop_trigger tick] theorem tick_def : tick = drive / shearBase := rfl

lemma drive_pos : 0 < drive := by
  exact_mod_cast (show (0:ℝˢ) < drive by trop)

lemma tick_pos : 0 < tick := by trop

lemma ticks_zero : ticks 0 = 0 := by standardize; simp

@[trop_trigger NSA.hintCast]
theorem ticks_round (z : ℝˢ) :
    z/tick - 1 ≤ ticks z ∧ (ticks z : ℝˢ) ≤ z/tick := hfloor_cmp _

@[trop_trigger NSA.hintCast]
theorem ticks_phase (z : ℝˢ) :
    |ticks z * tick - z| ≤ tick := by
  have h := ticks_round z
  rw [le_div_iff₀ tick_pos, sub_le_iff_le_add, div_le_iff₀ tick_pos, add_mul, one_mul] at h
  rw [abs_le]; exact ⟨neg_le_sub_iff_le_add.mpr h.1, (sub_nonpos.mpr h.2).trans tick_pos.le⟩

/-- The hypernatural `m` is a power of two. -/
@[internal] def TwoSize (m : ℕˢ) : Prop := ∃ b : ℕˢ, m = 2^b

namespace TwoSize
variable {m m' : ℕˢ}

lemma pos : TwoSize m → 0 < m := by
  standardize
  rintro ⟨_,rfl⟩
  positivity

lemma mul : TwoSize m → TwoSize m' → TwoSize (m*m') := by
  standardize
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨i+j,(pow_add ..).symm⟩

lemma pow (k : ℕ) : TwoSize m → TwoSize (m^k) := by
  standardize
  rintro ⟨i,rfl⟩
  exact ⟨i*k,(pow_mul ..).symm⟩

lemma dvd : TwoSize m → TwoSize m' → (m : ℝˢ) ≤ m' → m ∣ m' := by
  standardize
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩ le
  rw [Nat.cast_le, Nat.pow_le_pow_iff_right (by decide)] at le
  exact pow_dvd_pow _ le

lemma qn (i : ℕ) : TwoSize (QN i) := ⟨Qbits i,rfl⟩

end TwoSize

/-- Working capacity bound multiplier base. -/
@[trop_unfold] abbrev pasFuel : ℝˢ := Q 25000000

/-- The size `m` is bounded by `pencilWidth` at the scale `pasFuel`. -/
@[trop_unfold] def Vol (m : ℕˢ) : Prop := (m : ℝˢ) ≼ₐ[pasFuel] pencilWidth

lemma TwoSize.dvd_cabin {m : ℕˢ} (h : TwoSize m) (hm : Vol m) :
    m ∣ pencilWidthN * pencilWidthN :=
  h.dvd ((qn _).mul (qn _)) (by push_cast; trop)

lemma vol_volLong : Vol volLong := by trop
lemma vol_volExtra : Vol volExtra := by trop

lemma twoSize_volLong : TwoSize volLong :=
  (TwoSize.qn _).mul ((TwoSize.qn _).pow _)

lemma twoSize_volExtra : TwoSize volExtra :=
  (TwoSize.qn _).mul ((TwoSize.qn _).pow _)

lemma volLong_dvd : volLong ∣ pencilWidthN * pencilWidthN :=
  twoSize_volLong.dvd_cabin vol_volLong

lemma volExtra_dvd : volExtra ∣ pencilWidthN * pencilWidthN :=
  twoSize_volExtra.dvd_cabin vol_volExtra

example : (volLong : ℝˢ) ≺ₐ[Q 1000000] volExtra := by trop

example (z : ℝˢ) (hz : z ≼ₐ[pasFuel] 1) :
    |ticks z * tick - z| ≺ₐ[Q 10000000] 1 ∧ (ticks z : ℝˢ) ≼ₐ[pasFuel] pencilWidth := by trop

end OAI.NumberTheory.RankCircuits.Pas
