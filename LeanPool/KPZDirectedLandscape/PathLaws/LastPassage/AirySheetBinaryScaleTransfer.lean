/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointRowLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumSheetExtremeMaximizers

/-! # Airy sheet binary scale transfer -/

@[expose] public section

namespace PathLaws.DL

/-- The duration action for the normalization in DOV Proposition 9.2.
The sheet scaling in lines 2223–2225 uses a cube-root scale. For the
output scale `r` of lines 2234–2235, the duration is `D = r^3`. The
reduction in line 2309 applies duration factor `1 / D` and returns by
factor `D`. This field-action identity, the seam-image identity and the
extremal transfer below give the details of that reduction. -/
theorem scaleField_compose {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : C(ℝ × ℝ, ℝ)) :
    scaleField a (scaleField b f) = scaleField (a * b) f := by
  -- Multiply the two amplitude and spatial powers before rearranging coordinates.
  have hmul : (a * b) ^ ((1 : ℝ) / 3) = a ^ ((1 : ℝ) / 3) * b ^ ((1 : ℝ) / 3) := Real.mul_rpow ha.le
    hb.le
  have hinv : (a * b) ^ (-(2 : ℝ) / 3) = a ^ (-(2 : ℝ) / 3) * b ^ (-(2 : ℝ) / 3) := Real.mul_rpow
    ha.le hb.le
  ext p
  simp only [scaleField, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, hmul, hinv]
  rw [← mul_assoc]
  congr 1
  congr 1; ring_nf

private theorem scaleField_apply_div {c : ℝ} (hc : 0 < c)
    (f : C(ℝ × ℝ, ℝ)) (x z : ℝ) :
    scaleField c f (x, z) = c ^ ((1 : ℝ) / 3) *
      f (x / c ^ ((2 : ℝ) / 3), z / c ^ ((2 : ℝ) / 3)) := by
  -- Invert the positive spatial factor to express scaled coordinates as quotients.
  have hinv : c ^ (-(2 : ℝ) / 3) = (c ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hc.le]
  simp only [scaleField, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [hinv]
  rfl

/-- The seam argmax set scales by the spatial factor in DOV Proposition 9.2. -/
theorem sheetSeamMaximizers_scaleField {c x z : ℝ} (hc : 0 < c)
    (A B : C(ℝ × ℝ, ℝ)) :
    sheetSeamMaximizers (fun p => scaleField c A p) (fun p => scaleField c B p) (x, z) =
      (fun w => c ^ ((2 : ℝ) / 3) * w) ''
        sheetSeamMaximizers (fun p => A p) (fun p => B p)
          (x / c ^ ((2 : ℝ) / 3), z / c ^ ((2 : ℝ) / 3)) := by
  let u := c ^ ((2 : ℝ) / 3)
  have hu : 0 < u := Real.rpow_pos_of_pos hc _
  have hv : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  -- The substitutions y = u * w and w = y / u preserve comparisons.
  ext y
  constructor
  · intro hy
    refine ⟨y / u, ?_, ?_⟩
    · intro w
      have h := hy (u * w)
      change scaleField c A (x, u * w) + scaleField c B (u * w, z) ≤
        scaleField c A (x, y) + scaleField c B (y, z) at h
      rw [scaleField_apply_div hc, scaleField_apply_div hc,
        scaleField_apply_div hc, scaleField_apply_div hc] at h
      change c ^ ((1 : ℝ) / 3) * A (x / u, (u * w) / u) +
        c ^ ((1 : ℝ) / 3) * B ((u * w) / u, z / u) ≤ _ at h
      rw [mul_div_cancel_left₀ w (ne_of_gt hu), ← mul_add, ← mul_add] at h
      exact le_of_mul_le_mul_left h hv
    · exact mul_div_cancel₀ y (ne_of_gt hu)
  · rintro ⟨w, hw, rfl⟩ v
    change scaleField c A (x, v) + scaleField c B (v, z) ≤
      scaleField c A (x, u * w) + scaleField c B (u * w, z)
    rw [scaleField_apply_div hc, scaleField_apply_div hc,
      scaleField_apply_div hc, scaleField_apply_div hc]
    change c ^ ((1 : ℝ) / 3) * A (x / u, v / u) +
      c ^ ((1 : ℝ) / 3) * B (v / u, z / u) ≤
      c ^ ((1 : ℝ) / 3) * A (x / u, (u * w) / u) +
      c ^ ((1 : ℝ) / 3) * B ((u * w) / u, z / u)
    rw [mul_div_cancel_left₀ w (ne_of_gt hu), ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hw (v / u)) hv.le

/-- Attained composition transfers under field scaling, as in DOV Proposition 9.2. -/
theorem scaleField_attained_composition {c : ℝ} (hc : 0 < c)
    (A B P : C(ℝ × ℝ, ℝ))
    (hP : ∀ x z, (∀ y, A (x, y) + B (y, z) ≤ P (x, z)) ∧
      ∃ y, P (x, z) = A (x, y) + B (y, z)) :
    ∀ x z, (∀ y, scaleField c A (x, y) + scaleField c B (y, z) ≤
      scaleField c P (x, z)) ∧ ∃ y, scaleField c P (x, z) =
      scaleField c A (x, y) + scaleField c B (y, z) := by
  intro x z
  let u := c ^ ((2 : ℝ) / 3)
  have hu : 0 < u := Real.rpow_pos_of_pos hc _
  have hv : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  -- Transfer the upper bound and transport an attaining seam by multiplication by u.
  obtain ⟨hupper, w, hw⟩ := hP (x / u) (z / u)
  constructor
  · intro y
    rw [scaleField_apply_div hc, scaleField_apply_div hc, scaleField_apply_div hc,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (hupper (y / u)) hv.le
  · refine ⟨u * w, ?_⟩
    rw [scaleField_apply_div hc, scaleField_apply_div hc, scaleField_apply_div hc]
    change c ^ ((1 : ℝ) / 3) * P (x / u, z / u) =
      c ^ ((1 : ℝ) / 3) * A (x / u, (u * w) / u) +
      c ^ ((1 : ℝ) / 3) * B ((u * w) / u, z / u)
    rw [mul_div_cancel_left₀ w (ne_of_gt hu), hw, mul_add]

/-- The extreme selections of `exists_monotone_sheetSeam_extremes` retain their
extremality and product-order monotonicity under the DOV Proposition 9.2 scaling. -/
theorem scaleField_sheetSeam_extremes {c : ℝ} (hc : 0 < c)
    (A B : C(ℝ × ℝ, ℝ)) (left right : ℝ × ℝ → ℝ)
    (hlm : Monotone left) (hrm : Monotone right)
    (hext : ∀ p, IsLeast (sheetSeamMaximizers (fun q => A q) (fun q => B q) p) (left p) ∧
      IsGreatest (sheetSeamMaximizers (fun q => A q) (fun q => B q) p) (right p)) :
    let u := c ^ ((2 : ℝ) / 3)
    let L := fun p : ℝ × ℝ => u * left (p.1 / u, p.2 / u)
    let R := fun p : ℝ × ℝ => u * right (p.1 / u, p.2 / u)
    Monotone L ∧ Monotone R ∧ ∀ p,
      IsLeast (sheetSeamMaximizers (fun q => scaleField c A q)
        (fun q => scaleField c B q) p) (L p) ∧
      IsGreatest (sheetSeamMaximizers (fun q => scaleField c A q)
        (fun q => scaleField c B q) p) (R p) := by
  dsimp only
  let u := c ^ ((2 : ℝ) / 3)
  have hu : 0 < u := Real.rpow_pos_of_pos hc _
  constructor
  · intro p q hpq
    exact mul_le_mul_of_nonneg_left (hlm ⟨div_le_div_of_nonneg_right hpq.1 hu.le,
      div_le_div_of_nonneg_right hpq.2 hu.le⟩) hu.le
  constructor
  · intro p q hpq
    exact mul_le_mul_of_nonneg_left (hrm ⟨div_le_div_of_nonneg_right hpq.1 hu.le,
      div_le_div_of_nonneg_right hpq.2 hu.le⟩) hu.le
  · rintro ⟨x, z⟩
    rw [sheetSeamMaximizers_scaleField hc A B]
    constructor
    · constructor
      · exact ⟨left (x / u, z / u), (hext (x / u, z / u)).1.1, rfl⟩
      · rintro y ⟨w, hw, rfl⟩
        exact mul_le_mul_of_nonneg_left ((hext (x / u, z / u)).1.2 hw) hu.le
    · constructor
      · exact ⟨right (x / u, z / u), (hext (x / u, z / u)).2.1, rfl⟩
      · rintro y ⟨w, hw, rfl⟩
        exact mul_le_mul_of_nonneg_left ((hext (x / u, z / u)).2.2 hw) hu.le

end PathLaws.DL
end
