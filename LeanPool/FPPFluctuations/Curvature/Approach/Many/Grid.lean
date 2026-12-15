/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-! Packing the cylinder grid at the length of its approach boxes. -/

public section

open scoped NNReal ENNReal
namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At spacing `ρ, w`, a sheared rectangle of dimensions `Tρ L, 2Tw` has bounded occupancy. -/
theorem many_grid_packing (t : ℝ) {L ρ w T : ℕ} (hL : 0 < L) (hρ : 0 < ρ) (hw : 0 < w)
    (Z : Finset (ℤ × ℤ)) (hgrid : ∀ z ∈ Z, (ρ : ℤ) ∣ z.1 ∧ (w : ℤ) ∣ z.2)
    (W : ℝ) (hW : W ≤ 2 * T * w) (a c : ℝ) :
    (Z.filter fun z => a ≤ ((z.1 * L : ℤ) : ℝ) ∧ ((z.1 * L : ℤ) : ℝ) < a + ((T * ρ * L : ℕ) : ℝ) ∧
      c ≤ lineOffset t 0 (cutSite L z.1 z.2) ∧ lineOffset t 0 (cutSite L z.1 z.2) < c + W).card ≤
      (T + 1) * (2 * T + 1) := by
  classical
  let R := Z.filter fun z => a ≤ ((z.1 * L : ℤ) : ℝ) ∧
    ((z.1 * L : ℤ) : ℝ) < a + ((T * ρ * L : ℕ) : ℝ) ∧
    c ≤ lineOffset t 0 (cutSite L z.1 z.2) ∧ lineOffset t 0 (cutSite L z.1 z.2) < c + W
  let x (z : ℤ × ℤ) := (z.1 * L : ℤ)
  let p : ℝ := (ρ : ℝ) * L
  let low₁ : ℤ := ⌊a / p⌋
  let low₂ (z : ℤ × ℤ) : ℤ := ⌊(c + t * (x z : ℝ)) / w⌋
  let tag (z : ℤ × ℤ) : ℤ × ℤ := (z.1 / ρ - low₁, z.2 / w - low₂ z)
  have hp : 0 < p := mul_pos (by exact_mod_cast hρ) (by exact_mod_cast hL)
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hdiv (z) (hz : z ∈ R) :
      ((z.1 / (ρ : ℤ) : ℤ) : ℝ) * p = x z ∧ ((z.2 / (w : ℤ) : ℤ) : ℝ) * w = z.2 := by
    obtain ⟨h₁, h₂⟩ := hgrid z (Finset.mem_filter.mp hz).1
    constructor
    · have h := congrArg (Int.cast : ℤ → ℝ) (Int.ediv_mul_cancel h₁)
      push_cast at h ⊢
      simp only [p, x, Int.cast_mul, Int.cast_natCast, ← mul_assoc, h]
    · exact_mod_cast Int.ediv_mul_cancel h₂
  let D₁ := Finset.Icc (0 : ℤ) T
  let D₂ := Finset.Icc (0 : ℤ) (2 * (T : ℤ))
  have hcard : (D₁ ×ˢ D₂).card = (T + 1) * (2 * T + 1) := by
    simp [D₁, D₂, Int.card_Icc]
    omega
  rw [← hcard]
  refine Finset.card_le_card_of_injOn tag ?_ ?_
  · intro z hz
    obtain ⟨_, hx₀, hx₁, hy₀, hy₁⟩ := Finset.mem_filter.mp hz
    obtain ⟨hd₁, hd₂⟩ := hdiv z hz
    have hex : lineOffset t 0 (cutSite L z.1 z.2) = (z.2 : ℝ) - t * (x z : ℝ) := by
      simp only [lineOffset, cutSite, vtx, sub_zero, x]
    rw [hex, ← hd₂] at hy₀ hy₁
    change a ≤ ((x z : ℤ) : ℝ) at hx₀
    change ((x z : ℤ) : ℝ) < _ at hx₁
    rw [← hd₁] at hx₀ hx₁
    have h₁ : a / p ≤ ((z.1 / (ρ : ℤ) : ℤ) : ℝ) := (div_le_iff₀ hp).mpr hx₀
    have h₁' : ((z.1 / (ρ : ℤ) : ℤ) : ℝ) < a / p + T := by
      have hd : ((z.1 / (ρ : ℤ) : ℤ) : ℝ) - T < a / p :=
        (lt_div_iff₀ hp).mpr (by push_cast at hx₁; dsimp [p]; linarith only [hx₁])
      linarith only [hd]
    have h₂ : (c + t * (x z : ℝ)) / w ≤ ((z.2 / (w : ℤ) : ℤ) : ℝ) :=
      (div_le_iff₀ hwr).mpr (by linarith only [hy₀])
    have h₂' : ((z.2 / (w : ℤ) : ℤ) : ℝ) < (c + t * (x z : ℝ)) / w + 2 * T := by
      have hd : ((z.2 / (w : ℤ) : ℤ) : ℝ) - 2 * T < (c + t * (x z : ℝ)) / w :=
        (lt_div_iff₀ hwr).mpr (by linarith only [hy₁, hW])
      linarith only [hd]
    have bound (u : ℝ) (q b : ℤ) (h₀ : u ≤ q) (h₁ : (q : ℝ) < u + b) :
        0 ≤ q - ⌊u⌋ ∧ q - ⌊u⌋ ≤ b := by
      constructor
      · have : ⌊u⌋ ≤ q := by exact_mod_cast (Int.floor_le u).trans h₀
        omega
      · have : (q : ℝ) < (⌊u⌋ : ℝ) + 1 + b := by linarith only [h₁, Int.lt_floor_add_one u]
        have hh : q < ⌊u⌋ + 1 + b := by exact_mod_cast this
        omega
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (bound _ _ _ h₁ h₁'), ?_⟩
    exact Finset.mem_Icc.mpr (bound _ _ _ h₂ (by push_cast; exact h₂'))
  · intro z hz z' hz' he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change z.1 / (ρ : ℤ) - low₁ = z'.1 / (ρ : ℤ) - low₁ at he₁
    have hcol : z.1 = z'.1 := by
      rw [← Int.ediv_mul_cancel (hgrid z (Finset.mem_filter.mp hz).1).1,
        ← Int.ediv_mul_cancel (hgrid z' (Finset.mem_filter.mp hz').1).1, sub_left_inj.mp he₁]
    have hl : low₂ z = low₂ z' := by simp only [low₂, x, hcol]
    change z.2 / (w : ℤ) - low₂ z = z'.2 / (w : ℤ) - low₂ z' at he₂
    rw [hl] at he₂
    have hy : z.2 = z'.2 := by
      rw [← Int.ediv_mul_cancel (hgrid z (Finset.mem_filter.mp hz).1).2,
        ← Int.ediv_mul_cancel (hgrid z' (Finset.mem_filter.mp hz').1).2, sub_left_inj.mp he₂]
    exact Prod.ext hcol hy

/-- The box center inherits the distance of its fine location from both ends. -/
theorem many_grid_margin {L ρ T : ℕ} {a b i : ℤ} {R : ℝ} (hL : 0 < L) (hρ : 1 ≤ ρ)
    (hR : 21 * (T : ℝ) * ρ * L ≤ R) (hT : 1 ≤ T)
    (ha : R ≤ (((i - a) * L : ℤ) : ℝ)) (hb : R ≤ (((b - i) * L : ℤ) : ℝ)) :
    a + 20 * T * ρ ≤ gridCut ρ i ∧ gridCut ρ i + 20 * T * ρ ≤ b := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hTp : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hm := abs_le.mp (abs_gridCut_sub_le ρ hρ i)
  push_cast at ha hb hm
  have hρ' : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hx : (ρ : ℝ) / 2 ≤ T * ρ := by nlinarith only [hTp, hρ']
  have hgap := mul_le_mul_of_nonneg_right hx hLp.le
  have hlow := mul_le_mul_of_nonneg_right hm.1 hLp.le
  have hhigh := mul_le_mul_of_nonneg_right hm.2 hLp.le
  constructor
  · have hh : ((a : ℝ) + 20 * T * ρ) * L ≤ (gridCut ρ i : ℝ) * L := by
      linarith only [ha, hR, hgap, hlow]
    exact_mod_cast le_of_mul_le_mul_right hh hLp
  · have hh : ((gridCut ρ i : ℝ) + 20 * T * ρ) * L ≤ (b : ℝ) * L := by
      linarith only [hb, hR, hgap, hhigh]
    exact_mod_cast le_of_mul_le_mul_right hh hLp

end FPPCurvature
