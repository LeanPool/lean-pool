/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Set.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The numerical master rectangle for the fixed-window profile theorem. -/

@[expose] public section

open scoped BigOperators NNReal
open Set

namespace C173.Call47

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem affineStiffnessShift_le (L : Matrix ι ι ℝ) (α κ a k : ℝ) :
    (∑ i, ∑ j, |(a • (1 : Matrix ι ι ℝ) + k • L) i j -
      (α • (1 : Matrix ι ι ℝ) + κ • L) i j|) ≤
      |a - α| * (∑ i, ∑ j, |(1 : Matrix ι ι ℝ) i j|) +
        |k - κ| * (∑ i, ∑ j, |L i j|) := by
  calc
    _ ≤ ∑ i, ∑ j, (|(a - α) * (1 : Matrix ι ι ℝ) i j| + |(k - κ) * L i j|) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [show a * (1 : Matrix ι ι ℝ) i j + k * L i j -
          (α * (1 : Matrix ι ι ℝ) i j + κ * L i j) =
          (a - α) * (1 : Matrix ι ι ℝ) i j + (k - κ) * L i j by ring]
      exact abs_add_le _ _
    _ = _ := by simp only [abs_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- For any finite family of affine stiffness matrices, a common positive master
rectangle satisfies the entrywise shift bound and the fixed-window clock margin
at every positive baseline. The window may be arbitrarily large. -/
theorem finiteMatrixMasterBox_exists {Γ : Type*} [Finite Γ]
    (L : Γ → Matrix ι ι ℝ) {α κ T : ℝ} {H : ℝ≥0}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) :
    let K (G : Γ) (a k : ℝ) : Matrix ι ι ℝ := a • 1 + k • L G
    ∃ amin U ρ alo ahi klo khi : ℝ,
      0 < amin ∧ 0 < U ∧ 0 < ρ ∧ ρ < α / 4 ∧
      alo < α ∧ α < ahi ∧ klo < κ ∧ κ < khi ∧
      let s := Icc alo ahi ×ˢ (Icc klo khi ×ˢ Icc 0 U)
      (∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U) ∧
      (∀ G : Γ, ∀ θ ∈ s,
        (∑ i, ∑ j, |K G θ.1 θ.2.1 i j - K G α κ i j|) ≤ ρ) ∧
      (∀ G : Γ, 2 * (((ρ + 2 * (∑ i, ∑ j, |K G α κ i j|) * ρ + ρ ^ 2) /
        (4 * T)) * ((H : ℝ) + 2)) < α / (2 * T)) := by
  let : Fintype Γ := Fintype.ofFinite Γ
  intro K
  let A : ℝ := ∑ G, ∑ i, ∑ j, |K G α κ i j|
  have hbaseline (G : Γ) : 0 ≤ ∑ i, ∑ j, |K G α κ i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun G _ ↦ hbaseline G
  let B : ℝ := (2 + 2 * A) * ((H : ℝ) + 2)
  have hclock : 0 < (H : ℝ) + 2 := by linarith [H.coe_nonneg]
  have hB : 0 < B := mul_pos (by linarith) hclock
  let ρ : ℝ := min (1 / 2) (min (α / 8) (α / 2 / B))
  have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρhalf : ρ ≤ 1 / 2 := min_le_left _ _
  have hρα : ρ ≤ α / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρB : ρ * B ≤ α / 2 :=
    (le_div_iff₀ hB).mp ((min_le_right _ _).trans (min_le_right _ _))
  let I : ℝ := ∑ i, ∑ j, |(1 : Matrix ι ι ℝ) i j|
  let M : ℝ := ∑ G, ∑ i, ∑ j, |L G i j|
  have hI : 0 ≤ I := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hL (G : Γ) : 0 ≤ ∑ i, ∑ j, |L G i j| := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun G _ ↦ hL G
  let C : ℝ := I + M + 1
  have hC : 0 < C := by dsimp [C]; linarith
  let δ : ℝ := min (α / 2) (min (κ / 2) (ρ / C))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδα : δ ≤ α / 2 := min_le_left _ _
  have hδκ : δ ≤ κ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : δ * C ≤ ρ :=
    (le_div_iff₀ hC).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨α / 2, 1, ρ, α - δ, α + δ, κ - δ, κ + δ,
    by positivity, by norm_num, hρ, by linarith only [hρα, hα],
    by linarith only [hδ], by linarith only [hδ],
    by linarith only [hδ], by linarith only [hδ], ?_, ?_, ?_⟩
  · intro θ hθ
    have ha : α - δ ≤ θ.1 := hθ.1.1
    have hk : κ - δ ≤ θ.2.1 := hθ.2.1.1
    exact ⟨by linarith only [hδα, ha], by linarith only [hδκ, hk, hκ],
      hθ.2.2.1, hθ.2.2.2⟩
  · intro G θ hθ
    have ha : |θ.1 - α| ≤ δ := abs_le.mpr
      ⟨by linarith only [hθ.1.1], by linarith only [hθ.1.2]⟩
    have hk : |θ.2.1 - κ| ≤ δ := abs_le.mpr
      ⟨by linarith only [hθ.2.1.1], by linarith only [hθ.2.1.2]⟩
    have hLG : (∑ i, ∑ j, |L G i j|) ≤ M :=
      Finset.single_le_sum (fun g _ ↦ hL g) (Finset.mem_univ G)
    calc
      _ ≤ |θ.1 - α| * I + |θ.2.1 - κ| * (∑ i, ∑ j, |L G i j|) :=
        affineStiffnessShift_le (L G) α κ θ.1 θ.2.1
      _ ≤ δ * I + δ * M := add_le_add (mul_le_mul_of_nonneg_right ha hI)
        (mul_le_mul hk hLG (hL G) hδ.le)
      _ ≤ δ * C := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hδ.le
      _ ≤ ρ := hδC
  · intro G
    have hAG : (∑ i, ∑ j, |K G α κ i j|) ≤ A :=
      Finset.single_le_sum (fun g _ ↦ hbaseline g) (Finset.mem_univ G)
    have hρone : ρ ≤ 1 := hρhalf.trans (by norm_num)
    have hρsq : ρ ^ 2 ≤ ρ := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hρone hρ.le
    have hclockNum :
        ρ + 2 * (∑ i, ∑ j, |K G α κ i j|) * ρ + ρ ^ 2 ≤ ρ * (2 + 2 * A) := by
      have hlinear := mul_le_mul_of_nonneg_right hAG hρ.le
      nlinarith only [hlinear, hρsq]
    have hmoment :
        (ρ + 2 * (∑ i, ∑ j, |K G α κ i j|) * ρ + ρ ^ 2) * ((H : ℝ) + 2) < α := calc
      _ ≤ ρ * (2 + 2 * A) * ((H : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hclockNum hclock.le
      _ = ρ * B := mul_assoc _ _ _
      _ ≤ α / 2 := hρB
      _ < α := by linarith only [hα]
    have hclear (x y : ℝ) : 2 * (x / (4 * T) * y) = x * y / (2 * T) := by
      field_simp
      ring
    rw [hclear]
    exact div_lt_div_of_pos_right hmoment (by positivity)

end C173.Call47
