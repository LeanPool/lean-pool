/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.Page
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lab.Cable

/-! # Atomic effects and signs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab

open scoped Classical in
/-- The square of `min |x| (clip * K)`. -/
def weigh (x : ℝˢ) : ℝˢ := min |x| (clip*K) ^ 2

open scoped Classical in
/-- The real sign of `s`: `1` if `s` is `plus` and `-1` otherwise. -/
def sign (s : Bit) : ℝˢ := if s = plus then 1 else -1

open scoped Classical in
/-- Rescore in integer units. Variance: clipped square plus
a linear term to make it monotone (reflected rule for opposite sign).
Coefficient: scale by absolute coefficient; swap input signs via
`side` if negative. -/
def effect (c : Cell) (s : Bit) (x : ℝˢ) : ℝˢ :=
  if c = variance then sign s * weigh x + 2*(clip*K)*x
  else |(val c : ℝˢ)| * x

open scoped Classical in
@[legal] theorem legal_effect : Legal effect := by unfold effect weigh sign; legal

open scoped Classical in
@[simp] theorem sign_plus : sign plus = 1 := by simp [sign]
open scoped Classical in
@[simp] theorem sign_minus : sign minus = -1 := by simp [sign]

open scoped Classical in
theorem sign_rev (s) : sign (rev s) = - sign s := by
  rcases signs s with rfl | rfl <;> simp

open scoped Classical in
theorem weigh_gap (x y : ℝˢ) :
    |weigh x - weigh y| ≤ 2*(clip*K)*|x-y| := by
  have t : 0 ≤ clip*K := by trop
  unfold weigh
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (by positivity)]
    linarith [min_le_right |x| (clip*K), min_le_right |y| (clip*K)]
  · trop +ring

open scoped Classical in
theorem effect_mono (c s) : Monotone (effect c s) := by
  intro x y h
  unfold effect; split
  · have := (abs_le.mp (weigh_gap y x))
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
    rcases signs s with rfl | rfl <;> simp only [sign_plus,sign_minus] <;> linarith
  · gcongr

open scoped Classical in
theorem effect_flip (c s x) : effect c (rev s) x = -effect c s (-x) := by
  unfold effect; split
  · rw [sign_rev]; unfold weigh; rw [abs_neg]; ring
  · ring

open scoped Classical in
theorem effect_mod (c s) {x p : ℝˢ} (m : K ≼ₐ[p] 1)
    (h : x ≼ₐ[p] 1) : effect c s x ≼ₐ[p] 1 := by
  unfold effect sign weigh
  split_ifs <;> xtrop +cash [val_le c]

open scoped Classical in
theorem effect_raw (c s) {x : ℝˢ} (h : |x| ≤ rawRad) :
    |effect c s x| ≤ atomRad := by
  xtrop +cash [effect_mod c s (p := Q 507100000) (by trop) (x := x) (by xtrop +cash)]

variable {G : Scale} [Deep G]
open scoped Classical in
/-- The curve `effect c s` as an element of `Curve G`. -/
def dial (G : Scale) [Deep G] (c : Cell) (s : Bit) : Curve G where
  run := effect c s
  mono := effect_mono c s
  mod _ h := effect_mod c s (by trop) h
  legal := by legal

open scoped Classical in
@[legal] theorem legal_dial : Legal (dial G) := by unfold dial; legal

open scoped Classical in
theorem dial_rev (c s) : dial G c (rev s) = (dial G c s).flip := by
  unfold dial Curve.flip
  congr 1
  exact funext (effect_flip c s)

open scoped Classical in
theorem dial_tame (c s) : (dial G c s).Tame (peak G) := by
  intro x h; exact effect_mod c s (by rtrop) h

open scoped Classical in
theorem dial_whole (c s) : (dial G c s).Whole := by
  intro x
  have : ∃ i : ℤˢ, effect c s x = i := by
    unfold effect weigh sign
    rw [show K = (Kz : ℝˢ) from by xtrop +cash, show clip = (clipZ : ℝˢ) from by xtrop +cash]
    split_ifs <;> standardize <;> norm_cast <;> exact ⟨_,rfl⟩
  change ↑(hfloor (effect c s x)) = effect c s x
  obtain ⟨i,h⟩ := this
  rw [h]
  standardize; simp

open scoped Classical in
/-- The sign `rev s` if `c` is not the variance cell and `val c < 0`, and `s` otherwise. -/
def side (c : Cell) (s : Bit) : Bit :=
  if c ≠ variance ∧ val c < 0 then rev s else s

open scoped Classical in
@[legal] theorem legal_side : Legal side := by unfold side; legal

open scoped Classical in
theorem side_rev (c s) : side c (rev s) = rev (side c s) := by
  unfold side; split <;> rfl

open scoped Classical in
@[simp] theorem side_variance (s) : side variance s = s := by simp [side]

end OAI.NumberTheory.RankCircuits.XTR.Player
