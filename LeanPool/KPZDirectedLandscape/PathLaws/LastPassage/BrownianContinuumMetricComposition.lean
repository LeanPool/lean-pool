/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicContinuumFloor
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteGreatestCut

/-! # Brownian continuum metric composition -/

@[expose] public section

namespace PathLaws.DL

/-- The physical seam map in DOV `E:last-pass` is an increasing bijection
from admissible spatial seams to the full closed physical interval. -/
theorem brownian_continuum_seam_coordinates (n r A Y : ℝ) (hn : 1 ≤ n)
    :
    (∀ u ∈ Set.Icc A Y, ∃! z : ℝ,
      r + 2 * z * n ^ (-(1 : ℝ) / 3) = u) ∧
    (∀ z w : ℝ, r + 2 * z * n ^ (-(1 : ℝ) / 3) ≤
      r + 2 * w * n ^ (-(1 : ℝ) / 3) ↔ z ≤ w) := by
  -- The scaling coefficient is strictly positive, so it has an inverse.
  have hn0 : 0 < n := by linarith
  have hp : 0 < n ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hn0 _
  have hc : 0 < 2 * n ^ (-(1 : ℝ) / 3) := by positivity
  constructor
  · intro u _
    refine ⟨(u - r) / (2 * n ^ (-(1 : ℝ) / 3)), ?_, ?_⟩
    · field_simp; ring
    · intro z hz
      apply (eq_div_iff hc.ne').2
      nlinarith only [hz]
  · intro z w
    constructor
    · intro h
      nlinarith only [h, hp]
    · intro h
      nlinarith only [h, hp]

 /-- The `prefixRows` and `commonRowSuffix` restrictions of descending
Brownian rows include the same seam row, as in DOV `E:last-pass`. -/
theorem brownian_continuum_common_row_profiles {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (ω : Ω) (a b : ℕ) (ℓ j : ℤ)
    (hj : ℓ - (a : ℤ) = j) :
    let f : RowProfiles (a + b) := fun i => B (ℓ - i.val) ω
    prefixRows (a := a) (b := b) f = (fun i => B (ℓ - i.val) ω) ∧
    commonRowSuffix (a := a) (b := b) f = (fun i => B (j - i.val) ω) := by
  -- The prefix begins at the original top row.
  constructor
  · rfl
  · -- The suffix begins at the common row and keeps descending.
    funext i
    simp only [commonRowSuffix, Nat.cast_add]
    congr 1
    omega

/-- The two centers in DOV `E:last-pass` add to the center of the full
physical interval for every seam, including the endpoints. -/
theorem brownian_continuum_centers_add (n t r s A Z Y : ℝ) :
    Real.sqrt n * ((r - t) + (Z - A)) +
      Real.sqrt n * ((s - r) + (Y - Z)) =
      Real.sqrt n * ((s - t) + (Y - A)) := by
  -- Time increments and physical displacements both telescope.
  ring

/-- Descending row passages compose at the common integer row, with a
greatest maximizing cut; this specializes `exists_greatest_common_and_adjacent_cut`. -/
theorem brownian_integer_row_composition {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (ω : Ω) (ℓ j k : ℤ)
    (hjl : j ≤ ℓ) (hkj : k < j) (A Y : ℝ) (hAY : A ≤ Y) :
    let f : RowProfiles ((ℓ - k).toNat) := fun i => B (ℓ - i.val) ω
    let left : RowProfiles ((ℓ - j).toNat) := fun i => B (ℓ - i.val) ω
    let right : RowProfiles ((j - k).toNat) := fun i => B (j - i.val) ω
    let xy : TimeInterval := ⟨(A, Y), hAY⟩
    (∀ z : Set.Icc A Y,
      lastPassage left (xy.leftOfSeam z) + lastPassage right (xy.rightOfSeam z) ≤
        lastPassage f xy) ∧
    ∃ z : Set.Icc A Y,
      lastPassage left (xy.leftOfSeam z) + lastPassage right (xy.rightOfSeam z) =
        lastPassage f xy ∧
      ∀ w : Set.Icc A Y,
        lastPassage left (xy.leftOfSeam w) + lastPassage right (xy.rightOfSeam w) =
          lastPassage f xy → w.val ≤ z.val := by
  -- Express each integer gap by its natural-number length.
  let a := (ℓ - j).toNat
  let b := (j - k).toNat
  have ha : (a : ℤ) = ℓ - j := Int.toNat_of_nonneg (by omega)
  have hb : (b : ℤ) = j - k := Int.toNat_of_nonneg (by omega)
  have hp : (ℓ - k).toNat = a + b := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by omega), Nat.cast_add, ha, hb]
    omega
  have hbpos : 0 < b := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hj : ℓ - (a : ℤ) = j := by omega
  -- Transport the full row family once, then use the accepted cut theorem.
  dsimp only
  change (∀ z : Set.Icc A Y,
      lastPassage (fun i : Fin (a + 1) => B (ℓ - i.val) ω)
          (TimeInterval.leftOfSeam (⟨(A, Y), hAY⟩ : TimeInterval) z) +
        lastPassage (fun i : Fin (b + 1) => B (j - i.val) ω)
          (TimeInterval.rightOfSeam (⟨(A, Y), hAY⟩ : TimeInterval) z) ≤ _ ) ∧
    ∃ z : Set.Icc A Y,
      lastPassage (fun i : Fin (a + 1) => B (ℓ - i.val) ω)
        (TimeInterval.leftOfSeam (⟨(A, Y), hAY⟩ : TimeInterval) z) +
      lastPassage (fun i : Fin (b + 1) => B (j - i.val) ω)
        (TimeInterval.rightOfSeam (⟨(A, Y), hAY⟩ : TimeInterval) z) =
        lastPassage (fun i : Fin ((ℓ - k).toNat + 1) => B (ℓ - i.val) ω) ⟨(A, Y), hAY⟩ ∧
      ∀ w : Set.Icc A Y,
        lastPassage (fun i : Fin (a + 1) => B (ℓ - i.val) ω)
          (TimeInterval.leftOfSeam (⟨(A, Y), hAY⟩ : TimeInterval) w) +
        lastPassage (fun i : Fin (b + 1) => B (j - i.val) ω)
          (TimeInterval.rightOfSeam (⟨(A, Y), hAY⟩ : TimeInterval) w) =
          lastPassage (fun i : Fin ((ℓ - k).toNat + 1) => B (ℓ - i.val) ω) ⟨(A, Y), hAY⟩ →
        w.val ≤ z.val
  rw [hp, hd] at *
  let f : RowProfiles (a + (d + 1)) := fun i => B (ℓ - i.val) ω
  let xy : TimeInterval := ⟨(A, Y), hAY⟩
  have hprofiles := brownian_continuum_common_row_profiles B ω a (d + 1) ℓ j hj
  dsimp only at hprofiles
  obtain ⟨z, hz, _, hgreat, _⟩ := exists_greatest_common_and_adjacent_cut a d f xy
  have hle (w : Set.Icc A Y) :
      lastPassage (fun i : Fin (a + 1) => B (ℓ - i.val) ω) (xy.leftOfSeam w) +
      lastPassage (fun i : Fin (d + 1 + 1) => B (j - i.val) ω) (xy.rightOfSeam w) ≤
        lastPassage f xy := by
    have h := lastPassage_common_row_le a (d + 1) f xy w
    rw [hprofiles.1, hprofiles.2] at h
    exact h
  rw [hprofiles.1, hprofiles.2] at hz hgreat
  exact ⟨hle, z, hz, hgreat⟩

/-- At finite scale the literal DOV `E:last-pass` readout composes over
all admissible spatial seams, and its maximum has a greatest maximizer. -/
theorem brownian_continuum_metric_composition {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (n x y t r s : ℝ)
    (hn : 1 ≤ n) (htr : t < r) (hrs : r < s)
    (hrow₁ : -⌊r * n⌋ < -⌊t * n⌋)
    (hrow₂ : -⌊s * n⌋ < -⌊r * n⌋)
    (horder : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y * n ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
    let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
    let S := {z : ℝ // A ≤ r + 2 * z * n ^ (-(1 : ℝ) / 3) ∧
      r + 2 * z * n ^ (-(1 : ℝ) / 3) ≤ Y}
    let F := fun z : S =>
      brownianPublicContinuumReadout B n x z.val t r hn htr hrow₁.le z.property.1 ω +
      brownianPublicContinuumReadout B n z.val y r s hn hrs hrow₂.le z.property.2 ω
    let P := brownianPublicContinuumReadout B n x y t s hn (htr.trans hrs)
      (le_trans hrow₂.le hrow₁.le) horder ω
    P = sSup (Set.range F) ∧
      ∃ z : S, F z = P ∧ ∀ w : S, F w = P → w.val ≤ z.val := by
  dsimp only
  let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
  let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
  let xy : TimeInterval := ⟨(A, Y), horder⟩
  let f : RowProfiles ((-⌊t * n⌋ - -⌊s * n⌋).toNat) :=
    fun i => B (-⌊t * n⌋ - i.val) ω
  let left : RowProfiles ((-⌊t * n⌋ - -⌊r * n⌋).toNat) :=
    fun i => B (-⌊t * n⌋ - i.val) ω
  let right : RowProfiles ((-⌊r * n⌋ - -⌊s * n⌋).toNat) :=
    fun i => B (-⌊r * n⌋ - i.val) ω
  -- Apply finite composition to the three actual floored rows.
  obtain ⟨hbound, u, hu, hgreat⟩ := brownian_integer_row_composition B ω
    (-⌊t * n⌋) (-⌊r * n⌋) (-⌊s * n⌋) hrow₁.le hrow₂ A Y horder
  let S := {z : ℝ // A ≤ r + 2 * z * n ^ (-(1 : ℝ) / 3) ∧
    r + 2 * z * n ^ (-(1 : ℝ) / 3) ≤ Y}
  let F := fun z : S =>
    brownianPublicContinuumReadout B n x z.val t r hn htr hrow₁.le z.property.1 ω +
    brownianPublicContinuumReadout B n z.val y r s hn hrs hrow₂.le z.property.2 ω
  let P := brownianPublicContinuumReadout B n x y t s hn (htr.trans hrs)
    (le_trans hrow₂.le hrow₁.le) horder ω
  change P = sSup (Set.range F) ∧ ∃ z : S, F z = P ∧
    ∀ w : S, F w = P → w.val ≤ z.val
  let seam (z : S) : Set.Icc A Y := ⟨r + 2 * z.val * n ^ (-(1 : ℝ) / 3), z.property⟩
  -- The two literal centers telescope after expanding the readouts.
  have hF (z : S) : F z = n ^ ((1 : ℝ) / 6) *
      (lastPassage left (xy.leftOfSeam (seam z)) +
       lastPassage right (xy.rightOfSeam (seam z)) -
       Real.sqrt n * ((s - t) + (Y - A))) := by
    rw [← brownian_continuum_centers_add n t r s A
      (r + 2 * z.val * n ^ (-(1 : ℝ) / 3)) Y]
    dsimp [F, brownianPublicContinuumReadout, left, right, xy, seam, A, Y,
      TimeInterval.leftOfSeam, TimeInterval.rightOfSeam]
    ring
  have hP : P = n ^ ((1 : ℝ) / 6) *
      (lastPassage f xy - Real.sqrt n * ((s - t) + (Y - A))) := by
    rfl
  have hp : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos (by linarith) _
  -- Use the inverse affine map to pull back the greatest physical cut.
  obtain ⟨z, hz, _⟩ := (brownian_continuum_seam_coordinates n r A Y hn).1 u u.property
  let z₀ : S := ⟨z, by rw [hz]; exact u.property⟩
  have hseam : seam z₀ = u := Subtype.ext hz
  have hmax : F z₀ = P := by
    rw [hF, hP, hseam, hu]
  have hle (w : S) : F w ≤ P := by
    rw [hF, hP]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hbound (seam w)) _) hp.le
  have hgreatest (w : S) (hw : F w = P) : w.val ≤ z₀.val := by
    have heq : lastPassage left (xy.leftOfSeam (seam w)) +
        lastPassage right (xy.rightOfSeam (seam w)) = lastPassage f xy := by
      rw [hF, hP] at hw
      have := (mul_left_cancel₀ hp.ne' hw)
      linarith
    have hcut := hgreat (seam w) heq
    exact ((brownian_continuum_seam_coordinates n r A Y hn).2 w.val z₀.val).1
      (by change (seam w).val ≤ (seam z₀).val; rw [hseam]; exact hcut)
  -- An attained upper bound is the supremum of the child-sum range.
  constructor
  · apply le_antisymm
    · rw [← hmax]
      exact le_csSup ⟨P, by rintro _ ⟨w, rfl⟩; exact hle w⟩ (Set.mem_range_self z₀)
    · exact csSup_le ⟨F z₀, Set.mem_range_self z₀⟩ (by rintro _ ⟨w, rfl⟩; exact hle w)
  · exact ⟨z₀, hmax, hgreatest⟩

end PathLaws.DL
