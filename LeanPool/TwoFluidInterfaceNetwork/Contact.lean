/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.TwoFluidInterfaceNetwork.Evolution
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-!
# Width evolution with contact-triggered compression

The closing speed and initial gap determine the first tick at which the sampled gap
is nonpositive. In the coupled model, spreading acts at every tick and compression
acts on updates from nonpositive gaps. For this model the first width observation
strictly below the uncompressed trajectory identifies the sampled contact tick.
-/

namespace LeanPool.TwoFluidInterfaceNetwork

public section

/-- Candidate for the first nonpositive sampled gap when the rear interface is faster. -/
@[expose] def firstContact (x1 x2 v1 v2 : Rat) : Nat :=
  ⌈(x2 - x1) / (v1 - v2)⌉₊

/-- For strictly closing interfaces, the gap is nonpositive exactly from the ceiling
of the rational crossing time onward. -/
theorem gap_nonpos_iff_firstContact_le {x1 x2 v1 v2 : Rat} (hv : v2 < v1) (n : Nat) :
    gapIter x1 x2 v1 v2 n ≤ 0 ↔ firstContact x1 x2 v1 v2 ≤ n := by
  rw [(gap_evolution_closed_form n).1, firstContact, Nat.ceil_le, div_le_iff₀ (sub_pos.mpr hv)]
  constructor <;> intro h <;> nlinarith only [h]

/-- In the closing regime, equality of sampled positions requires the crossing time itself
to equal the sampled tick. A nonintegral crossing time gives no exact sampled meeting. -/
theorem gap_eq_zero_iff_crossing_time {x1 x2 v1 v2 : Rat} (hv : v2 < v1) (n : Nat) :
    gapIter x1 x2 v1 v2 n = 0 ↔ (n : Rat) = (x2 - x1) / (v1 - v2) := by
  rw [(gap_evolution_closed_form n).1, eq_div_iff (sub_pos.mpr hv).ne']
  constructor <;> intro h <;> nlinarith only [h]

/-- The width spreads at all ticks. Compression acts during the update from tick `n`
only when the sampled gap at tick `n` is nonpositive. -/
@[expose] def contactWidth (x1 x2 v1 v2 c s w : Rat) : Nat → Rat
  | 0 => w
  | n + 1 =>
    widthStep (if gapIter x1 x2 v1 v2 n ≤ 0 then c else 0) s
      (contactWidth x1 x2 v1 v2 c s w n)

private theorem contactWidth_before {x1 x2 v1 v2 c s w : Rat} (hv : v2 < v1) :
    ∀ n ≤ firstContact x1 x2 v1 v2, contactWidth x1 x2 v1 v2 c s w n = w + (n : Rat) * s := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [contactWidth]
  | succ n ih =>
    intro hn
    have hgap : ¬gapIter x1 x2 v1 v2 n ≤ 0 := by
      rw [gap_nonpos_iff_firstContact_le hv]
      omega
    rw [contactWidth, ite_eq_right hgap, ih (Nat.le_of_succ_le hn), widthStep, Nat.cast_succ]
    ring

private theorem contactWidth_after {x1 x2 v1 v2 c s w : Rat} (hv : v2 < v1) (m : Nat) :
    contactWidth x1 x2 v1 v2 c s w (firstContact x1 x2 v1 v2 + m) =
      widthIter c s (contactWidth x1 x2 v1 v2 c s w (firstContact x1 x2 v1 v2)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hgap : gapIter x1 x2 v1 v2 (firstContact x1 x2 v1 v2 + m) ≤ 0 :=
      (gap_nonpos_iff_firstContact_le hv _).2 (Nat.le_add_right _ _)
    rw [Nat.add_succ, contactWidth, ite_eq_left hgap, ih, widthIter]

/-- The width at tick `n` is free spreading through `min n k` ticks, followed by
exactly `n - k` compression updates, where `k` is the first nonpositive gap sample. -/
theorem contactWidth_closed_form {x1 x2 v1 v2 c s w : Rat} (hv : v2 < v1) (n : Nat) :
    contactWidth x1 x2 v1 v2 c s w n =
      widthIter c s (w + (↑(min n (firstContact x1 x2 v1 v2)) : Rat) * s)
        (n - firstContact x1 x2 v1 v2) := by
  by_cases h : n ≤ firstContact x1 x2 v1 v2
  · rw [contactWidth_before hv n h, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h, widthIter_zero]
  · have hk : firstContact x1 x2 v1 v2 ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [Nat.min_eq_right hk]
    calc
      contactWidth x1 x2 v1 v2 c s w n =
          contactWidth x1 x2 v1 v2 c s w
            (firstContact x1 x2 v1 v2 + (n - firstContact x1 x2 v1 v2)) := by
              rw [Nat.add_sub_of_le hk]
      _ = _ := by rw [contactWidth_after hv, contactWidth_before hv _ le_rfl]

/-- Nonnegative widths and spreading stay nonnegative when compression is between zero and one,
including trajectories that do not reach contact. -/
theorem contactWidth_nonneg {x1 x2 v1 v2 c s w : Rat}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s) (hw : 0 ≤ w) (n : Nat) :
    0 ≤ contactWidth x1 x2 v1 v2 c s w n := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [contactWidth]
    split
    · exact widthStep_nonneg hc hc1 hs ih
    · exact widthStep_nonneg le_rfl zero_le_one hs ih

private theorem widthIter_lt_free_spreading {c s w : Rat}
    (hc : 0 < c) (hc1 : c ≤ 1) (hs : 0 ≤ s) (hw : 0 < w) (n : Nat) :
    widthIter c s w (n + 1) < w + (↑(n + 1) : Rat) * s := by
  induction n with
  | zero =>
    simp only [widthIter, widthStep, Nat.zero_add, Nat.cast_one, one_mul]
    nlinarith only [mul_pos hc hw]
  | succ n ih =>
    rw [widthIter, widthStep, Nat.cast_succ]
    have hwidth : 0 ≤ widthIter c s w (n + 1) := widthIter_nonneg hc.le hc1 hs hw.le _
    nlinarith only [ih, mul_nonneg hc.le hwidth]

/-- With positive initial width and physical compression, the coupled width falls strictly below
free spreading at a tick exactly when at least one compression update has occurred. The first
such observation is therefore one tick after the first nonpositive gap sample. -/
theorem contactWidth_lt_free_spreading_iff {x1 x2 v1 v2 c s w : Rat}
    (hv : v2 < v1) (hc : 0 < c) (hc1 : c ≤ 1) (hs : 0 ≤ s) (hw : 0 < w) (n : Nat) :
    contactWidth x1 x2 v1 v2 c s w n < w + (n : Rat) * s ↔ firstContact x1 x2 v1 v2 < n := by
  let k := firstContact x1 x2 v1 v2
  change _ ↔ k < n
  by_cases h : k < n
  · have hkn : k ≤ n := h.le
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt h).ne'
    have hu : 0 < w + (k : Rat) * s :=
      add_pos_of_pos_of_nonneg hw (mul_nonneg (Nat.cast_nonneg _) hs)
    have heq : n = k + (m + 1) := by omega
    have hcast : (n : Rat) = (k : Rat) + (↑(m + 1) : Rat) := by exact_mod_cast heq
    have hwidth := widthIter_lt_free_spreading hc hc1 hs hu m
    rw [contactWidth_closed_form hv]
    change widthIter c s (w + (↑(min n k) : Rat) * s) (n - k) < _ ↔ _
    rw [Nat.min_eq_right hkn, hm]
    refine iff_of_true ?_ h
    rw [hcast, add_mul, ← add_assoc]
    exact hwidth
  · rw [contactWidth_before hv n (Nat.le_of_not_gt h)]
    simp [h]

end

end LeanPool.TwoFluidInterfaceNetwork
