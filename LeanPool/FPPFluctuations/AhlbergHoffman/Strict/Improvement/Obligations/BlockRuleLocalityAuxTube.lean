/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block

/-!
# Tubes, merged worlds and the rescaled window tube

Source: Part V, Section 9.5. Merging a merged world again on a smaller region is merging the
original world;
and a block tube of radius `Lb` about the nominal range `[j b, (j + 1) b + a₁]` lies in the
radius-ten tube about the
rescaled window `[a', b']` when the range is within `3 b` of `[D a', D b']` and `(Lb + 3 b) / D ≤
10`
(`‖frame A‖ ≤ 1`).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.BlockRuleLocalityAux

variable {U : PrivateField} {Λ : Type}

/-- Merging a world already merged on a larger region is merging the original world. -/
theorem mergeWorld_mergeWorld {J I : Set Plane} (hJI : J ⊆ I) (x y z : World U Λ) :
    mergeWorld J (mergeWorld I x y) z = mergeWorld J x z := by
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · by_cases h : edgeMidpoint e ∈ J
    · simp [mergeWorld, h, hJI h]
    · simp [mergeWorld, h]
  · by_cases h : U.location i ∈ J
    · simp [mergeWorld, h, hJI h]
    · simp [mergeWorld, h]
  · by_cases h : edgeMidpoint e ∈ J
    · simp [mergeWorld, h, hJI h]
    · simp [mergeWorld, h]

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The oblique norm of the direction `A` is at most one. -/
theorem norm_frame_directionA_le_one (g : RoadGeometry f) : ‖g.frame (directionA g)‖ ≤ 1 := by
  have h0 : (0 : ℝ) ≤ g.s := (Rat.cast_nonneg (K := ℝ)).2 g.s_pos.le
  have h1 : (g.s : ℝ) ≤ 1 := by
    have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    have h' : (g.s : ℝ) < 1 / 4 := by simpa using h
    linarith
  have e : g.frame (directionA g) = ![1, (g.s : ℝ)] := by
    ext i
    fin_cases i <;> simp [directionA, frameV, frameW]
  rw [e]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
      abs_of_nonneg h0]
    exact h1

/-- A point of the block tube about the nominal height `τ`, with `τ` within `3 β` of the rescaled
window `[D a', D b']`,
lies in the radius-ten tube about the window at scale `D n`. -/
theorem exists_window_point (g : RoadGeometry f) (n D : ℕ+) (Lb β a' b' τ : ℝ) (hab : a' ≤ b') (hβ :
0 ≤ β)
    (z : Plane) (hLb : (Lb + 3 * β) / (D : ℝ) ≤ 10) (hτ1 : (D : ℝ) * a' - 3 * β ≤ τ)
    (hτ2 : τ ≤ (D : ℝ) * b' + 3 * β) (hz : ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb) :
    ∃ t ∈ Icc a' b', ‖g.frame ((1 / ((D * n : ℕ+) : ℝ)) • z - t • directionA g)‖ ≤ 10 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast D.pos
  have h3 : 0 ≤ 3 * β / (D : ℝ) := by positivity
  have h1 : a' ≤ τ / (D : ℝ) + 3 * β / (D : ℝ) := by
    rw [← add_div, le_div_iff₀ hD]; linarith
  have h2 : τ / (D : ℝ) - 3 * β / (D : ℝ) ≤ b' := by
    rw [← sub_div, div_le_iff₀ hD]; linarith
  set t := max a' (min (τ / (D : ℝ)) b') with ht
  have ht1 : a' ≤ t := le_max_left _ _
  have ht2 : t ≤ b' := max_le hab (min_le_right _ _)
  have hdist : |τ / (D : ℝ) - t| ≤ 3 * β / (D : ℝ) := by
    rw [abs_le]
    constructor
    · have : t ≤ τ / (D : ℝ) + 3 * β / (D : ℝ) :=
        max_le h1 ((min_le_left _ _).trans (by linarith))
      linarith
    · have : τ / (D : ℝ) - 3 * β / (D : ℝ) ≤ t :=
        (le_min (by linarith) h2).trans (le_max_right _ _)
      linarith
  refine ⟨t, ⟨ht1, ht2⟩, ?_⟩
  have e : (1 / ((D * n : ℕ+) : ℝ)) • z - t • directionA g =
      (1 / (D : ℝ)) • ((1 / (n : ℝ)) • z - τ • directionA g) + (τ / (D : ℝ) - t) • directionA g :=
      by
    push_cast
    module
  rw [e, map_add, map_smul, map_smul]
  have hA := norm_frame_directionA_le_one g
  calc ‖(1 / (D : ℝ)) • g.frame ((1 / (n : ℝ)) • z - τ • directionA g) +
        (τ / (D : ℝ) - t) • g.frame (directionA g)‖
      ≤ ‖(1 / (D : ℝ)) • g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ +
        ‖(τ / (D : ℝ) - t) • g.frame (directionA g)‖ := norm_add_le _ _
    _ ≤ (1 / (D : ℝ)) * Lb + 3 * β / (D : ℝ) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
        gcongr
        calc |τ / (D : ℝ) - t| * ‖g.frame (directionA g)‖ ≤ |τ / (D : ℝ) - t| * 1 :=
              mul_le_mul_of_nonneg_left hA (abs_nonneg _)
          _ ≤ 3 * β / (D : ℝ) := by rw [mul_one]; exact hdist
    _ = (Lb + 3 * β) / (D : ℝ) := by ring
    _ ≤ 10 := hLb

/-- The first block index `m₁ = ⌊A / β⌋ - 1` of the window: its range ends below `A` and every block
`j ≥ m₁ - 1`
starts at most `3 β` below `A`. -/
theorem lower_window (β A α : ℝ) (hβ : 0 < β) (hαβ : α < β) :
    (((⌊A / β⌋ - 1 : ℤ) : ℝ) * β + α < A) ∧
      ∀ j : ℤ, ⌊A / β⌋ - 1 - 1 ≤ j → A - 3 * β ≤ (j : ℝ) * β := by
  have hX : A / β * β = A := div_mul_cancel₀ A hβ.ne'
  have h1 : (⌊A / β⌋ : ℝ) ≤ A / β := Int.floor_le _
  have h2 : A / β - 1 < (⌊A / β⌋ : ℝ) := Int.sub_one_lt_floor _
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hβ.le
    push_cast
    nlinarith
  · intro j hj
    have hj' : (⌊A / β⌋ : ℝ) - 2 ≤ (j : ℝ) := by
      have : ⌊A / β⌋ - 2 ≤ j := by omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right (show A / β - 3 ≤ (j : ℝ) by linarith) hβ.le
    nlinarith

/-- The last block index `m₂ = ⌊B / β⌋ + 1` of the window: its start lies above `B` and every block
`j ≤ m₂` ends at most
`3 β` above `B`. -/
theorem upper_window (β B α : ℝ) (hβ : 0 < β) (hαβ : α ≤ β) :
    (B < ((⌊B / β⌋ + 1 : ℤ) : ℝ) * β) ∧
      ∀ j : ℤ, j ≤ ⌊B / β⌋ + 1 → ((j : ℝ) + 1) * β + α ≤ B + 3 * β := by
  have hX : B / β * β = B := div_mul_cancel₀ B hβ.ne'
  have h1 : (⌊B / β⌋ : ℝ) ≤ B / β := Int.floor_le _
  have h2 : B / β < (⌊B / β⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have := mul_lt_mul_of_pos_right h2 hβ
    push_cast
    nlinarith
  · intro j hj
    have hj' : (j : ℝ) ≤ (⌊B / β⌋ : ℝ) + 1 := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_right (show (j : ℝ) + 1 ≤ B / β + 2 by linarith) hβ.le
    nlinarith

end AhlbergHoffman.Strict.Improvement.BlockRuleLocalityAux
