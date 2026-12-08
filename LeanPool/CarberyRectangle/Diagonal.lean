/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Grid
public import LeanPool.CarberyRectangle.Extrema
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Diagonal copies at a prescribed density

The final rescaling argument in Section 3 of the manuscript. Each copy lies in
a different open diagonal square. Sharing a single coordinate forces two of
its points to come from the same square. -/

@[expose] public section
open Set MeasureTheory
open scoped Pointwise

namespace Carbery

private noncomputable def undo (b t x : ℝ) := (x - t) / b

private noncomputable def copy (S : Set (ℝ × ℝ)) (b t : ℝ) : Set (ℝ × ℝ) :=
  (fun p ↦ (undo b t p.1, undo b t p.2)) ⁻¹' S

private theorem copy_image (S : Set (ℝ × ℝ)) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    copy S b t = ((t, t) + ·) '' (b • S) := by
  ext p
  constructor
  · intro hp
    let q := (undo b t p.1, undo b t p.2)
    have hq : q ∈ S := hp
    refine ⟨b • q, ⟨q, hq, rfl⟩, ?_⟩
    ext <;> dsimp [q, undo] <;> field_simp <;> ring
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    change (undo b t (t + b * q.1), undo b t (t + b * q.2)) ∈ S
    simpa [undo, hb.ne'] using hq

private theorem copy_open {S : Set (ℝ × ℝ)} (h : IsOpen S) (b t : ℝ) :
    IsOpen (copy S b t) := by
  apply h.preimage
  unfold undo
  fun_prop

private theorem copy_measure {S : Set (ℝ × ℝ)} {b : ℝ} (hb : 0 < b) (t : ℝ) :
    volume (copy S b t) = ENNReal.ofReal (b ^ 2) * volume S := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [copy_image S hb t, image_add_left, measure_preimage_add,
    Measure.addHaar_smul_of_nonneg volume hb.le]
  simp

private theorem in_band {S : Set (ℝ × ℝ)} (hs : S ⊆ Ioo 0 1 ×ˢ Ioo 0 1)
    {m : ℕ} (_hm : 0 < (m : ℝ)) {b : ℝ} (hb : 0 < b) (hbm : b ≤ 1 / m)
    {p : ℝ × ℝ} {i : Fin m} (hp : p ∈ copy S b ((i : ℝ) / m)) :
    p ∈ Grid.band i ×ˢ Grid.band i := by
  obtain ⟨hx, hy⟩ := hs hp
  have single (x : ℝ) (hx : undo b (i / m) x ∈ Ioo 0 1) : x ∈ Grid.band i := by
    obtain ⟨hl, hr⟩ := hx
    change 0 < (x - i / m) / b at hl
    change (x - i / m) / b < 1 at hr
    have l := (lt_div_iff₀ hb).mp hl
    have r := (div_lt_iff₀ hb).mp hr
    change (i : ℝ) / m < x ∧ x < ((i : ℝ) + 1) / m
    rw [add_div]
    constructor <;> linarith
  exact ⟨single _ hx, single _ hy⟩

private theorem band_unique {m : ℕ} (hm : 0 < (m : ℝ)) {i j : Fin m} {x : ℝ}
    (h : x ∈ Grid.band i) (g : x ∈ Grid.band j) : i = j := by
  have a := (div_lt_iff₀ hm).mp h.1
  have b := (lt_div_iff₀ hm).mp h.2
  have c := (div_lt_iff₀ hm).mp g.1
  have d := (lt_div_iff₀ hm).mp g.2
  have h₁ : i.val < j.val + 1 := by exact_mod_cast a.trans d
  have h₂ : j.val < i.val + 1 := by exact_mod_cast c.trans b
  exact Fin.ext (by omega)

private theorem diagonal_span {S : Set (ℝ × ℝ)} {A b : ℝ} {m : ℕ}
    (hs : S ⊆ Ioo 0 1 ×ˢ Ioo 0 1) (hm : 0 < (m : ℝ))
    (hb : 0 < b) (hbm : b ≤ 1 / m)
    (hA : ∀ x₁ x₂ y₁ y₂ : ℝ, {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ S →
      |x₁ - x₂| * |y₁ - y₂| ≤ A)
    {x₁ x₂ y₁ y₂ : ℝ}
    (h : {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ ⋃ i : Fin m, copy S b (i / m)) :
    |x₁ - x₂| * |y₁ - y₂| ≤ b ^ 2 * A := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h (show (x₁, y₁) ∈ _ by simp))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (h (show (x₂, y₁) ∈ _ by simp))
  obtain ⟨k, hk⟩ := mem_iUnion.mp (h (show (x₂, y₂) ∈ _ by simp))
  obtain ⟨l, hl⟩ := mem_iUnion.mp (h (show (x₁, y₂) ∈ _ by simp))
  have r₁ := in_band hs hm hb hbm hi
  have r₂ := in_band hs hm hb hbm hj
  have r₃ := in_band hs hm hb hbm hk
  have r₄ := in_band hs hm hb hbm hl
  obtain rfl := band_unique hm r₁.2 r₂.2
  obtain rfl := band_unique hm r₂.1 r₃.1
  obtain rfl := band_unique hm r₁.1 r₄.1
  let u := undo b ((i : ℝ) / m)
  have ha := hA (u x₁) (u x₂) (u y₁) (u y₂) (by
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using
      (show (u x₁, u y₁) ∈ S ∧ (u x₂, u y₁) ∈ S ∧ (u x₂, u y₂) ∈ S ∧ (u x₁, u y₂) ∈ S from
        ⟨hi, hj, hk, hl⟩))
  have hd (x y : ℝ) : |u x - u y| = |x - y| / b := by
    dsimp [u, undo]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hb]
  rw [hd, hd, div_mul_div_comm,←sq] at ha
  simpa [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hb)).mp ha

/-- Pass from an open example of density `a` to any prescribed density
`0 < α ≤ a` by placing equally scaled copies in distinct diagonal squares. -/
theorem diagonal_dilution {S : Set (ℝ × ℝ)} {a α A : ℝ}
    (hopen : IsOpen S) (hs : S ⊆ Ioo 0 1 ×ˢ Ioo 0 1)
    (hvol : (volume S).toReal = a) (hα : 0 < α) (ha : α ≤ a) (hA₀ : 0 ≤ A)
    (hA : ∀ x₁ x₂ y₁ y₂ : ℝ, {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ S →
      |x₁ - x₂| * |y₁ - y₂| ≤ A) :
    ∃ E : Set (ℝ × ℝ), IsOpen E ∧ E ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ∧
      (volume E).toReal = α ∧ maxRectangleArea E ≤ 2 * (α / a) ^ 2 * A := by
  have ha₀ := hα.trans_le ha
  let m := ⌊a / α⌋₊
  have hm₁ : 1 ≤ m := (Nat.one_le_floor_iff _).mpr ((one_le_div hα).mpr ha)
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hmα : (m : ℝ) * α ≤ a := (le_div_iff₀ hα).mp (Nat.floor_le (div_nonneg ha₀.le hα.le))
  have ha₂ : a ≤ 2 * (m : ℝ) * α := by
    have hh := (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one (a / α))
    change a < ((m : ℝ) + 1) * α at hh
    exact hh.le.trans (mul_le_mul_of_nonneg_right (by linarith) hα.le)
  let b := Real.sqrt (α / (m * a))
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb₂ : b ^ 2 = α / (m * a) := Real.sq_sqrt (by positivity)
  have hbm : b ≤ 1 / m := by
    apply (sq_le_sq₀ hb.le (by positivity)).mp
    rw [hb₂, div_pow, one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hmα hm.le]
  let C (i : Fin m) := copy S b (i / m)
  refine ⟨⋃ i, C i, isOpen_iUnion (fun i ↦ copy_open hopen _ _), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨hx, hy⟩ := in_band hs hm hb hbm hi
    have hh {x : ℝ} (hz : x ∈ Grid.band i) : x ∈ Ioo 0 1 := by
      have hl : 0 ≤ (i : ℝ) / m := by positivity
      have hr : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      exact ⟨hl.trans_lt hz.1, hz.2.trans_le ((div_le_one hm).mpr hr)⟩
    exact ⟨hh hx, hh hy⟩
  · have hdis : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hzi hzj
      exact hij (band_unique hm (in_band hs hm hb hbm hzi).1 (in_band hs hm hb hbm hzj).1)
    have hfin : volume S ≠ ⊤ := fun h ↦ by simp [h] at hvol; linarith
    have hci (i : Fin m) : volume.real (C i) = b ^ 2 * a := by
      change (volume (copy S b _)).toReal = _
      rw [copy_measure hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), hvol]
    change volume.real (⋃ i, C i) = α
    rw [measureReal_iUnion_fintype hdis (fun i ↦ (copy_open hopen _ _).measurableSet)
      (fun i ↦ ?_)]
    · simp only [hci, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hb₂]; field_simp
    · change volume (copy S b _) ≠ ⊤
      rw [copy_measure hb]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  · apply (maxRectangleArea_le (mul_nonneg (sq_nonneg b) hA₀)
      (fun _ _ _ _ h ↦ diagonal_span hs hm hb hbm hA h)).trans
    apply mul_le_mul_of_nonneg_right _ hA₀
    rw [hb₂, div_pow, mul_div_assoc']
    apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos ha₀)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ha₂ (mul_nonneg hα.le ha₀.le)]

end Carbery
