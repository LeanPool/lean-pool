/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegLocal.Defs
import Mathlib.Data.Int.Interval

/-! # Rounded anchors for the half-open mesh -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regLocal_transverse_add (t : ℝ) (x y z : Vertex 1) :
    regTransverse t x z = regTransverse t x y + regTransverse t y z := by
  unfold regTransverse
  ring

theorem regLocal_transverse_neg (t : ℝ) (x y : Vertex 1) :
    regTransverse t (-x) (-y) = -regTransverse t x y := by
  simp only [regTransverse, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Int.cast_neg]
  ring

theorem regLocal_linear_eq (μ : PtNorm 1) (t b : ℝ) (x y : Vertex 1) :
    regLinear μ t b x y =
      slopeCost μ t * ((y.1 : ℝ) - (x.1 : ℝ)) + b * regTransverse t x y := by
  simp only [regLinear, scLinear, regTransverse, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub]
  ring

theorem regLocal_linear_add (μ : PtNorm 1) (t b : ℝ) (x y z : Vertex 1) :
    regLinear μ t b x z = regLinear μ t b x y + regLinear μ t b y z := by
  simp only [regLocal_linear_eq, regLocal_transverse_add t x y z]
  ring

/-- An anchor with a prescribed longitudinal offset from the lower corner of a cell. -/
noncomputable def regLocalAnchor (m : ℕ) (μ : PtNorm 1) (t θ offset : ℝ) (c : ℤ × ℤ) :
    Vertex 1 :=
  let i := ⌊(c.1 : ℝ) * (m * θ) + offset⌋
  vtx i ⌊t * (i : ℝ) + (c.2 : ℝ) * (scaleR μ m t ^ 2 * θ)⌋

theorem regLocal_anchor_close (m : ℕ) (μ : PtNorm 1) (t θ offset : ℝ)
    (c : ℤ × ℤ) (x : Vertex 1) (hx : regInCell m μ t θ c x) :
    let a := regLocalAnchor m μ t θ offset c
    |((x.1 : ℝ) - (a.1 : ℝ)) + offset| ≤ (m : ℝ) * θ + 1 ∧
    |regTransverse t a x| ≤ scaleR μ m t ^ 2 * θ + 1 := by
  intro a
  let X := (c.1 : ℝ) * (m * θ)
  let Y := (c.2 : ℝ) * (scaleR μ m t ^ 2 * θ)
  have hax : (a.1 : ℝ) ≤ X + offset ∧ X + offset < (a.1 : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hay : regTransverse t 0 a ≤ Y ∧ Y < regTransverse t 0 a + 1 := by
    have hl := Int.floor_le (t * (a.1 : ℝ) + Y)
    have hu := Int.lt_floor_add_one (t * (a.1 : ℝ) + Y)
    change (a.2 0 : ℝ) ≤ _ at hl
    change _ < (a.2 0 : ℝ) + 1 at hu
    simp only [regTransverse, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, sub_zero]
    exact ⟨by linarith, by linarith⟩
  have h₁ : X ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < X + (m : ℝ) * θ := by
    refine ⟨hx.1.1, hx.1.2.trans_eq ?_⟩
    dsimp [X]
    ring
  have h₂ : Y ≤ regTransverse t 0 x ∧
      regTransverse t 0 x < Y + scaleR μ m t ^ 2 * θ := by
    refine ⟨hx.2.1, hx.2.2.trans_eq ?_⟩
    dsimp [Y]
    ring
  have he := regLocal_transverse_add t 0 a x
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem regLocal_mem_floor_cell (m : ℕ) (μ : PtNorm 1) (t θ : ℝ) (x : Vertex 1)
    (hm : 0 < (m : ℝ)) (hq : 0 < scaleR μ m t) (hθ : 0 < θ) :
    regInCell m μ t θ (⌊(x.1 : ℝ) / (m * θ)⌋,
      ⌊regTransverse t 0 x / (scaleR μ m t ^ 2 * θ)⌋) x := by
  have hf (u w : ℝ) (hw : 0 < w) :
      u ∈ Ico ((⌊u / w⌋ : ℝ) * w) (((⌊u / w⌋ : ℝ) + 1) * w) :=
    ⟨(le_div_iff₀ hw).1 (Int.floor_le _), (div_lt_iff₀ hw).1 (Int.lt_floor_add_one _)⟩
  exact ⟨hf _ _ (by positivity), hf _ _ (by positivity)⟩

/-- The possible endpoint cells of a piece starting in the given cell. -/
noncomputable def regLocalCells (θ D : ℝ) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (c.1 - (⌈1 / θ⌉ + 1)) (c.1 + (⌈1 / θ⌉ + 1))) ×ˢ
  (Finset.Icc (c.2 - (⌈(D + 1) / θ⌉ + 1)) (c.2 + (⌈(D + 1) / θ⌉ + 1)))

private theorem regLocal_index_bound {i j : ℤ} {u w width R : ℝ} (hwidth : 0 < width)
    (hu : u ∈ Ico ((i : ℝ) * width) (((i : ℝ) + 1) * width))
    (hw : w ∈ Ico ((j : ℝ) * width) (((j : ℝ) + 1) * width))
    (huw : |w - u| ≤ R) {K : ℤ} (hK : R ≤ (K : ℝ) * width) :
    j ∈ Finset.Icc (i - (K + 1)) (i + (K + 1)) := by
  have hb := abs_le.mp huw
  have h₁ : ((j : ℝ) - i - (K + 1)) * width ≤ 0 := by
    linarith only [hu.2, hw.1, hb.2, hK]
  have h₂ : ((i : ℝ) - j - (K + 1)) * width ≤ 0 := by
    linarith only [hu.1, hw.2, hb.1, hK]
  have h₃ := nonpos_of_mul_nonpos_left h₁ hwidth
  have h₄ := nonpos_of_mul_nonpos_left h₂ hwidth
  rw [Finset.mem_Icc]
  have hleft : (i : ℝ) - ((K : ℝ) + 1) ≤ j := by linarith
  have hright : (j : ℝ) ≤ (i : ℝ) + ((K : ℝ) + 1) := by linarith
  exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩

theorem regLocal_mem_cells {m : ℕ} {μ : PtNorm 1} {t θ D : ℝ} {c d : ℤ × ℤ}
    {x y : Vertex 1} (hm : 0 < (m : ℝ)) (hq : 0 < scaleR μ m t) (hθ : 0 < θ)
    (hx : regInCell m μ t θ c x) (hy : regInCell m μ t θ d y)
    (hr : |(y.1 : ℝ) - (x.1 : ℝ)| ≤ m)
    (hu : |regTransverse t x y| ≤ (D + 1) * scaleR μ m t ^ 2) :
    d ∈ regLocalCells θ D c := by
  rw [regLocalCells, Finset.mem_product]
  have hdiv (a : ℝ) : a ≤ (⌈a / θ⌉ : ℝ) * θ := (div_le_iff₀ hθ).1 (Int.le_ceil _)
  have hq2 : 0 ≤ scaleR μ m t ^ 2 := sq_nonneg _
  have he := regLocal_transverse_add t 0 x y
  refine ⟨regLocal_index_bound (by positivity) hx.1 hy.1 hr ?_,
    regLocal_index_bound (by positivity) hx.2 hy.2 (R := (D + 1) * scaleR μ m t ^ 2) ?_ ?_⟩
  · have h := mul_le_mul_of_nonneg_right (hdiv 1) hm.le
    linarith only [h]
  · rwa [show regTransverse t 0 y - regTransverse t 0 x = regTransverse t x y by linarith]
  · have h := mul_le_mul_of_nonneg_right (hdiv (D + 1)) hq2
    linarith only [h]

theorem regLocal_card_cells {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {D : ℝ}, 1 ≤ D → ∀ c : ℤ × ℤ,
      ((regLocalCells θ D c).card : ℝ) ≤ B * D := by
  let K : ℤ := ⌈1 / θ⌉
  have hK : 0 ≤ K := Int.ceil_nonneg (by positivity)
  refine ⟨(2 * (K : ℝ) + 3) * (4 / θ + 5), by positivity, fun {D} hD c => ?_⟩
  let L : ℤ := ⌈(D + 1) / θ⌉
  have hL : 0 ≤ L := Int.ceil_nonneg (by positivity)
  have hcard (i k : ℤ) (hk : 0 ≤ k) :
      ((Finset.Icc (i - (k + 1)) (i + (k + 1))).card : ℝ) = 2 * (k : ℝ) + 3 := by
    rw [Int.card_Icc, ← Int.cast_natCast]
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [regLocalCells, Finset.card_product, Nat.cast_mul, hcard _ _ hK, hcard _ _ hL, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hceil : (L : ℝ) < (D + 1) / θ + 1 := Int.ceil_lt_add_one _
  have hdiv : (D + 1) / θ ≤ 2 * D / θ := by gcongr; linarith
  rw [add_mul]
  have he : 4 / θ * D = 2 * (2 * D / θ) := by ring
  rw [he]
  linarith

end FPPLattice
