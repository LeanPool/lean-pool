/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Height, slope and separation for the affine channel curves of the four rows. -/

@[expose] public section

open Set
open scoped NNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Linear interpolation on a row preserves the endpoint separation. Its required data
radius depends only on the height, offset and rounding envelopes. -/
theorem yMain_affine_channel_data {B D δ α : ℝ} {c : ℕ}
    (hc : 1 ≤ c ∧ c ≤ 2) (hα : 1 / 2 ≤ α) (hB : 0 ≤ B)
    (hD : 4 * B + 1 ≤ D) (left right offset : Fin c → ℝ) (s : ℝ)
    (hs : |s| ≤ 1) (hl : ∀ i, |left i| ≤ B) (hr : ∀ i, |right i| ≤ B)
    (hb : ∀ i, |offset i| ≤ B)
    (hsep : ∀ i j : Fin c, i < j → δ ≤ left j - left i ∧ δ ≤ right j - right i) :
    IsChannelData D δ α (fun i a => lerp (left i) (right i) (a / α) - s) offset := by
  have ha : 0 < α := by linarith only [hα]
  have hD₀ : 0 ≤ D := by linarith only [hD, hB]
  have hw (a : ℝ) (h : a ∈ Icc (0 : ℝ) α) : 0 ≤ a / α ∧ a / α ≤ 1 :=
    ⟨div_nonneg h.1 ha.le, (div_le_iff₀ ha).mpr (by simpa only [one_mul] using h.2)⟩
  have hlerp (x y v : ℝ) : lerp x y v = (1 - v) * x + v * y := by unfold lerp; ring
  refine ⟨hc.1, hc.2, ?_, ?_, ?_, fun i => (hb i).trans (by linarith only [hD, hB])⟩
  · intro l a aMem
    obtain ⟨hv, hv'⟩ := hw a aMem
    change |lerp (left l) (right l) (a / α) - s| ≤ D
    rw [hlerp]
    calc
      _ ≤ |(1 - a / α) * left l + (a / α) * right l| + |s| := by simpa only [sub_zero, zero_sub,
      abs_neg] using
        (abs_sub_le ((1 - a / α) * left l + (a / α) * right l) 0 s)
      _ ≤ |(1 - a / α) * left l| + |(a / α) * right l| + 1 :=
        add_le_add (abs_add_le ..) hs
      _ ≤ (1 - a / α) * B + (a / α) * B + 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv'), abs_of_nonneg hv]
        exact add_le_add_left
          (add_le_add (mul_le_mul_of_nonneg_left (hl l) (sub_nonneg.mpr hv'))
            (mul_le_mul_of_nonneg_left (hr l) hv)) _
      _ ≤ D := by linarith only [hD, hB]
  · intro l
    rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ hD₀]
    intro x _ y _
    have hdiff : |right l - left l| ≤ 2 * B := by
      have h := abs_sub_le (right l) 0 (left l)
      rw [sub_zero, zero_sub, abs_neg] at h
      linarith only [h, hl l, hr l]
    have hd : |right l - left l| / α ≤ D := by
      apply (div_le_iff₀ ha).mpr
      calc
        _ ≤ 2 * B := hdiff
        _ ≤ D * (1 / 2) := by linarith only [hD]
        _ ≤ D * α := mul_le_mul_of_nonneg_left hα hD₀
    rw [Real.dist_eq, Real.dist_eq, show
      lerp (left l) (right l) (x / α) - s - (lerp (left l) (right l) (y / α) - s) =
        (right l - left l) / α * (x - y) by unfold lerp; ring,
      abs_mul, abs_div, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  · intro i j hij a aMem
    obtain ⟨hv, hv'⟩ := hw a aMem
    obtain ⟨hleft, hright⟩ := hsep i j hij
    change δ ≤ lerp (left j) (right j) (a / α) - s -
      (lerp (left i) (right i) (a / α) - s)
    rw [hlerp, hlerp]
    have h1 := mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hv')
    have h2 := mul_le_mul_of_nonneg_left hright hv
    linarith only [h1, h2]

/-- The initial two rows carry the two incoming classes and the final rows only class A. -/
def yMainRowCount (i : Fin 4) : ℕ := if i.val < 2 then 2 else 1

/-- The row's curve index viewed as an incoming class index. -/
def yMainRowClass {i : Fin 4} (l : Fin (yMainRowCount i)) : Cls :=
  clsOf ⟨l.val, l.isLt.trans_le (by unfold yMainRowCount; split <;> omega)⟩

/-- End heights of the four rows in the coordinates through the site. -/
def yMainRowHeights (y₁ y₂ : Cls → ℝ) (y₃ y₄ : ℝ) (i : Fin 4) (l : Fin (yMainRowCount i)) :
    ℝ × ℝ :=
  if i = 0 then (y₁ (yMainRowClass l), sideHeight (yMainRowClass l))
  else if i = 1 then (sideHeight (yMainRowClass l), y₂ (yMainRowClass l))
  else if i = 2 then (y₃, 0) else (0, y₄)

/-- The four offsets in the scaled cost units of the channels. -/
noncomputable def yMainRowOffsets (Q : ℝ) (x₁ x₂ : Cls → ℝ) (z₃ z₄ : ℝ) (i : Fin 4)
    (l : Fin (yMainRowCount i)) : ℝ :=
  if i = 0 then -x₁ (yMainRowClass l) / Q
  else if i = 1 then x₂ (yMainRowClass l) / Q
  else if i = 2 then z₃ / Q else -z₄ / Q

/-- Express the prescribed crossings as a family indexed by the row. -/
theorem yMain_rows_iff (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (S : Fin 4 → ℝ)
    (Hs εv : ℝ) (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ)
    (y₃ z₃ y₄ z₄ : ℝ) (ω : Config 1) :
    RowsPrescribed μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω ↔
      ∀ i : Fin 4,
        ChannelPrescribes μ t r (rowLength i) (S i) Hs εv L (rowCut L r o i) (rowLayers L r i)
          (rowBase t L d r o i)
          (fun l a => lerp (yMainRowHeights y₁ y₂ y₃ y₄ i l).1
            (yMainRowHeights y₁ y₂ y₃ y₄ i l).2 (a / rowLength i) - rowShift μ t L d r o i)
          (yMainRowOffsets (scaleR μ r t) x₁ x₂ z₃ z₄ i) (box i) ω := by
  have ha (a : ℝ) : a / (1 / 2 : ℝ) = 2 * a := by ring
  have h0 : rowLength 0 = 1 := rfl
  have h1 : rowLength 1 = 1 / 2 := rfl
  have h2 : rowLength 2 = 1 / 2 := rfl
  have h3 : rowLength 3 = 1 := rfl
  constructor
  · intro h i
    fin_cases i
    · convert h.1 using 1 <;> try rfl
      exact heq_of_eq (funext fun l => funext fun a => by
        change lerp (y₁ (clsOf l)) (sideHeight (clsOf l)) (a / rowLength 0) - _ = _
        rw [h0, div_one]
        rfl)
    · convert h.2.1 using 1 <;> try rfl
      exact heq_of_eq (funext fun l => funext fun a => by
        change lerp (sideHeight (clsOf l)) (y₂ (clsOf l)) (a / rowLength 1) - _ = _
        rw [h1, ha]
        rfl)
    · convert h.2.2.1 using 1 <;> try rfl
      exact heq_of_eq (funext fun _ => funext fun a => by
        change lerp y₃ 0 (a / rowLength 2) - _ = _
        rw [h2, ha]
        rfl)
    · convert h.2.2.2 using 1 <;> try rfl
      exact heq_of_eq (funext fun _ => funext fun a => by
        change lerp 0 y₄ (a / rowLength 3) - _ = _
        rw [h3, div_one]
        rfl)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h 0 using 1 <;> try rfl
      exact heq_of_eq (funext fun l => funext fun a => by
        symm
        change lerp (y₁ (clsOf l)) (sideHeight (clsOf l)) (a / rowLength 0) - _ = _
        rw [h0, div_one])
    · convert h 1 using 1 <;> try rfl
      exact heq_of_eq (funext fun l => funext fun a => by
        symm
        change lerp (sideHeight (clsOf l)) (y₂ (clsOf l)) (a / rowLength 1) - _ = _
        rw [h1, ha])
    · convert h 2 using 1 <;> try rfl
      exact heq_of_eq (funext fun _ => funext fun a => by
        symm
        change lerp y₃ 0 (a / rowLength 2) - _ = _
        rw [h2, ha])
    · convert h 3 using 1 <;> try rfl
      exact heq_of_eq (funext fun _ => funext fun a => by
        symm
        change lerp 0 y₄ (a / rowLength 3) - _ = _
        rw [h3, div_one])

/-- The witness height bounds and the two incoming separations supply the channel data for
each prescribed row. -/
theorem yMain_row_data {B D δ Q : ℝ} (hB : 1 ≤ B) (hD : 4 * B + 1 ≤ D)
    (hδ : δ ≤ 2) (hQ : 0 < Q) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (hY₁ : ∀ J, |y₁ J| ≤ B) (hY₂ : ∀ J, |y₂ J| ≤ B)
    (hY₃ : |y₃| ≤ B) (hY₄ : |y₄| ≤ B)
    (hX₁ : ∀ J, |x₁ J| / Q ≤ B) (hX₂ : ∀ J, |x₂ J| / Q ≤ B)
    (hZ₃ : |z₃| / Q ≤ B) (hZ₄ : |z₄| / Q ≤ B)
    (hs₁ : δ ≤ y₁ .B - y₁ .A) (hs₂ : δ ≤ y₂ .B - y₂ .A)
    (i : Fin 4) (σ : ℝ) (hσ : |σ| ≤ 1) :
    IsChannelData D δ (rowLength i)
      (fun l a => lerp (yMainRowHeights y₁ y₂ y₃ y₄ i l).1
        (yMainRowHeights y₁ y₂ y₃ y₄ i l).2 (a / rowLength i) - σ)
      (yMainRowOffsets Q x₁ x₂ z₃ z₄ i) := by
  have hc : 1 ≤ yMainRowCount i ∧ yMainRowCount i ≤ 2 := by
    unfold yMainRowCount
    split <;> decide
  have ha : 1 / 2 ≤ rowLength i := by fin_cases i <;> norm_num [rowLength]
  have hside (J : Cls) : |sideHeight J| ≤ B := by
    cases J <;> simpa [sideHeight] using hB
  have hzero : |(0 : ℝ)| ≤ B := by rw [abs_zero]; exact zero_le_one.trans hB
  have hdiff : δ ≤ sideHeight .B - sideHeight .A := by norm_num [sideHeight]; exact hδ
  apply yMain_affine_channel_data hc ha (zero_le_one.trans hB) hD _ _ _ σ hσ
  · intro l
    fin_cases i
    · exact hY₁ _
    · exact hside _
    · exact hY₃
    · exact hzero
  · intro l
    fin_cases i
    · exact hside _
    · exact hY₂ _
    · exact hzero
    · exact hY₄
  · intro l
    fin_cases i
    · change |-x₁ (yMainRowClass l) / Q| ≤ B
      simpa only [abs_div, abs_neg, abs_of_pos hQ] using hX₁ (yMainRowClass l)
    · change |x₂ (yMainRowClass l) / Q| ≤ B
      simpa only [abs_div, abs_of_pos hQ] using hX₂ (yMainRowClass l)
    · change |z₃ / Q| ≤ B
      simpa only [abs_div, abs_of_pos hQ] using hZ₃
    · change |-z₄ / Q| ≤ B
      simpa only [abs_div, abs_neg, abs_of_pos hQ] using hZ₄
  · intro l l' hll
    fin_cases i <;> fin_cases l <;> fin_cases l' <;>
      first | exact False.elim ((by decide : ¬ _) hll) | exact ⟨hs₁, hdiff⟩ | exact ⟨hdiff, hs₂⟩

end FPPCurvature
