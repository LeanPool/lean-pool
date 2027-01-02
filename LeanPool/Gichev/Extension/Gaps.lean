/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Energy

/-!
# Positive gaps and feasible configurations for the Niven system
-/

@[expose] public section

noncomputable section
namespace Niven
variable {m : ℕ}
/-- An ordered tuple of `m` real root parameters. -/
abbrev Roots (m : ℕ) := Fin m → ℝ
/-- Constraint indices for the three boundary gaps and the pairwise separations. -/
abbrev Rows (m : ℕ) := Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m × Fin m

/-- Gap from the lower endpoint, normalized on the lower root block. -/
def gapLow (k : ℕ) (t : ℝ) (x : Roots m) (i : Fin m) :=
  if i.val < k then x i else t + (1 - t) * x i
/-- Gap from the interior breakpoint in the local coordinate of each block. -/
def gapMid (k : ℕ) (x : Roots m) (i : Fin m) :=
  if i.val < k then 1 - x i else x i
/-- Gap from the upper endpoint, normalized on the upper root block. -/
def gapHigh (k : ℕ) (t : ℝ) (x : Roots m) (i : Fin m) :=
  if i.val < k then 1 - t * x i else 1 - x i
/-- Separation for an ordered pair of roots, normalized within each block. -/
def sep (k : ℕ) (t : ℝ) (x : Roots m) (i j : Fin m) :=
  if i < j then
    if i.val < k ∧ k ≤ j.val then t * (1 - x i) + (1 - t) * x j else x j - x i
  else 1

/-- The boundary and separation gaps of the split root configuration. -/
def gaps (k : ℕ) (t : ℝ) (x : Roots m) : Rows m → ℝ
  | .inl i => gapLow k t x i
  | .inr (.inl i) => gapMid k x i
  | .inr (.inr (.inl i)) => gapHigh k t x i
  | .inr (.inr (.inr (i, j))) => sep k t x i j

/-- Integer exponents of the boundary gaps and pairwise separations. -/
def weight (a b : ℕ) : Rows m → ℕ
  | .inl _ => a
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => b
  | .inr (.inr (.inr _)) => 4

theorem interior {k : ℕ} {t : ℝ} {x : Roots m} (hp : ∀ j, 0 < gaps k t x j)
    (i : Fin m) : 0 < x i ∧ x i < 1 := by
  have l : 0 < gapLow k t x i := hp (.inl i)
  have m' : 0 < gapMid k x i := hp (.inr (.inl i))
  have r : 0 < gapHigh k t x i := hp (.inr (.inr (.inl i)))
  by_cases h : i.val < k
  · simp only [gapLow, gapMid, h, ite_true] at l m'
    exact ⟨l, by linarith⟩
  · simp only [gapMid, gapHigh, h, ite_false] at m' r
    exact ⟨m', by linarith⟩

theorem feasible (m k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : Roots m, ∀ j, 0 < gaps k t x j := by
  let x : Roots m := fun i => ((i.val : ℝ) + 1) / (m + 1)
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have h (i : Fin m) : 0 < x i ∧ x i < 1 := by
    refine ⟨div_pos (by positivity) hm, (div_lt_iff₀ hm).mpr ?_⟩
    rw [one_mul]
    exact add_lt_add_left (by exact_mod_cast i.isLt) _
  have mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < t * a + (1 - t) * b := by
    rcases ht.1.eq_or_lt with ht0|ht0
    · rw [←ht0]; simpa
    exact add_pos_of_pos_of_nonneg (mul_pos ht0 ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)
  refine ⟨x, ?_⟩
  rintro (i|i|i|⟨i, j⟩)
  · change 0 < gapLow _ _ _ _
    unfold gapLow; split
    · exact (h i).1
    · simpa using mix zero_lt_one (h i).1
  · change 0 < gapMid _ _ _
    unfold gapMid; split
    · exact sub_pos.mpr (h i).2
    · exact (h i).1
  · change 0 < gapHigh _ _ _ _
    unfold gapHigh; split
    · linarith [mix (sub_pos.mpr (h i).2) zero_lt_one]
    · exact sub_pos.mpr (h i).2
  · change 0 < sep k t x i j
    unfold sep
    split
    next hij =>
      split
      · exact mix (sub_pos.mpr (h i).2) (h j).1
      · apply sub_pos.mpr
        exact (div_lt_div_iff_of_pos_right hm).mpr (by gcongr; exact_mod_cast hij)
    · exact zero_lt_one

/-- The weighted Niven gap system for a split after the first `k` roots. -/
def system (m k a b : ℕ) (ha : 0 < a) (hb : 0 < b) : System (Fin m) (Rows m) where
  gap := gaps k
  wt := weight a b
  positive := by rintro (i|i|i|⟨i, j⟩) <;> simp [weight, ha, hb]
  cont := by
    rintro (i|i|i|⟨i, j⟩) <;> simp only [gaps, gapLow, gapMid, gapHigh, sep] <;>
      split_ifs <;> fun_prop
  mid := by
    rintro t x y (i|i|i|⟨i, j⟩) <;> simp only [gaps, gapLow, gapMid, gapHigh, sep] <;>
      split_ifs <;> ring
  separates := by
    intro t x y h
    funext i
    have hh : gapMid k x i = gapMid k y i := h (.inr (.inl i))
    unfold gapMid at hh
    split_ifs at hh <;> linarith
  bounded := by
    intro t x h
    exact ⟨fun i => (interior h i).1.le, fun i => (interior h i).2.le⟩
  feasible := feasible m k

end Niven
end
