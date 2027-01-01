/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Bracket
public import LeanPool.LiYau.Vector.BracketWord

/-! # Positive gains for arbitrary bracket words via the Jacobi identity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
variable {u v : ℝ → 𝓓_{K}(E, ℝ)} {s t : ℝ}
variable [FiniteDimensional ℝ E] [Fintype ι] {X : ι → VF E} {T : VF E}
  {W : Set (ℝ → 𝓓_{K}(E, ℝ))} {U V Z : VF E}

open VectorForm (Word)
/-- Evaluate an iterated bracket word in the given smooth vector fields. -/
def word (X : ι → VF E) : Word ι → VF E
  | .leaf i => X i
  | .bracket a b => bracket (word X a) (word X b)

/-- The gain attached to a word, multiplied across each bracket operation. -/
def fraction : Word ι → ℝ
  | .leaf _ => 1/2
  | .bracket a b => fraction a * fraction b

omit [Fintype ι] in
theorem fraction_range (a : Word ι) : 0 < fraction a ∧ fraction a ≤ 1 := by
  induction a with
  | leaf => norm_num [fraction]
  | bracket _ _ h j => exact ⟨mul_pos h.1 j.1,(mul_le_of_le_one_left j.1.le h.2).trans j.2⟩

omit [FiniteDimensional ℝ E] in
theorem Growth.sub (a : Growth ν s u) (b : Growth ν s v) : Growth ν s (u-v) := by
  have n : Growth ν s (-v) := by
    apply Rate.le b
    intro r
    rw [Pi.neg_apply,← neg_one_smul ℝ,size_smul,abs_of_nonneg
      (mul_nonneg (abs_nonneg _) (size_pos _))]
    simp
  rw [sub_eq_add_neg]
  exact a.add n

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem jacobi (U V Z : VF E) (u : F) :
    act (bracket (bracket U V) Z) u =
      act (bracket U (bracket V Z)) u - act (bracket V (bracket U Z)) u := by
  funext r
  simp only [act,Pi.sub_apply,comm,map_sub]
  abel

theorem word_action (d : Stable W) (a : Order ν s W) (p : Resolves T X W) (w : Word ι)
    (b : Gain ν s W V t) (l : t ≤ 1) :
    Gain ν s W (bracket (word X w) V) (fraction w * t) := by
  induction w generalizing V t with
  | leaf i =>
    have h := Gain.commute d a (base a p i) b le_rfl l
    simpa [fraction,word,div_eq_mul_inv,mul_comm] using h
  | bracket i j h m =>
    have v := h (m b l) (by nlinarith [(fraction_range j).1,(fraction_range j).2])
    have u := m (h b l) (by nlinarith [(fraction_range i).1,(fraction_range i).2])
    intro f k
    rw [word,jacobi,fraction,mul_assoc]
    rw [mul_left_comm (fraction j)] at u
    exact (v f k).sub (u f k)

theorem word_gain (d : Stable W) (a : Order ν s W) (p : Resolves T X W) (w : Word ι) :
    Gain ν s W (word X w) (fraction w) := by
  induction w with
  | leaf i =>
    intro f m
    exact (base a p i f m).mono (by norm_num [fraction]; linarith)
  | bracket i j _ h => exact word_action d a p i h (fraction_range j).2

end
end LiYau.Subelliptic
