/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Bracket

/-! # Uniform gains for all iterated bracket words -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
variable {u v : ℝ → 𝓓_{K}(E, ℝ)} {s t : ℝ}
variable [FiniteDimensional ℝ E] [Fintype ι] {X : ι → Fields E} {T : Fields E}
  {W : Set (ℝ → 𝓓_{K}(E, ℝ))} {U V Z : Fields E}

open VectorForm (Word)
/-- Evaluate a bracket word in the given parameterized fields. -/
def word (X : ι → Fields E) : Word ι → Fields E
  | .leaf i => X i
  | .bracket a b => commutator (word X a) (word X b)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem jacobi (U V Z : Fields E) (u : F) :
    act (commutator (commutator U V) Z) u =
      act (commutator U (commutator V Z)) u - act (commutator V (commutator U Z)) u := by
  funext r
  simp only [act,Pi.sub_apply,commutator,Subelliptic.comm,map_sub]
  abel

theorem word_action (d : Stable W) (a : Order ν s W) (p : Resolves T X W) (w : Word ι)
    (b : Gain ν s W V t) (l : t ≤ 1) :
    Gain ν s W (commutator (word X w) V) (fraction w * t) := by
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
end LiYau.Varying
