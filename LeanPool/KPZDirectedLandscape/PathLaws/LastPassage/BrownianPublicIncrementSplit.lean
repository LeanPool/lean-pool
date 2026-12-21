/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteGreatestCut
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceMarginal

/-! # Brownian public increment split -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

/-- The common-row pieces read the physical slices, including the seam row;
see `prefixSliceValue`, `suffixSliceValue`, and `commonRowSuffix`. -/
theorem common_cut_slice_readout {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (a d : ℕ) (ℓ j : ℤ) (hℓ : ℓ = j + (a + d + 1 : ℕ))
    (A C : ℝ) (hAC : A ≤ C) (z : Set.Icc A C) (ω : Ω) :
    let p : ℕ+ := ⟨a + 1, by omega⟩
    let q : ℕ+ := ⟨d + 2, by omega⟩
    let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
    let xy : TimeInterval := ⟨(A, C), hAC⟩
    lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
      lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
    prefixSliceValue B p ℓ A ⟨z.val - A, sub_nonneg.mpr z.property.1⟩ ω +
      suffixSliceValue B q j C ⟨C - z.val, sub_nonneg.mpr z.property.2⟩ ω := by
  -- The prefix starts at ℓ and ends at the common row ℓ - a.
  dsimp only
  unfold prefixSliceValue suffixSliceValue
  congr 1
  · congr 1
    · apply Subtype.ext
      simp only [TimeInterval.leftOfSeam]
      congr 1
      change _ = A + (z.val - A)
      ring
  -- The suffix starts at ℓ - a = j + (d + 1) and ends at j.
  · congr 1
    · funext i
      dsimp [commonRowSuffix]
      congr 1
      have hi := i.isLt
      push_cast at hℓ ⊢
      omega
    · apply Subtype.ext
      simp only [TimeInterval.rightOfSeam]
      congr 1
      change _ = C - (C - z.val)
      ring

/-- The deterministic public time increment splits at every maximizing common-row
cut, and has a greatest such cut, by `lastPassage_common_row_le` and
`exists_greatest_common_and_adjacent_cut` (DOV L:metric and E:Ln). -/
theorem brownian_public_time_increment_split {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (n H r : ℝ) (hn : 1 ≤ n) (_hH : 0 < H) (hr : 0 < r)
    (a d : ℕ) (_ha : (a : ℝ) = n * H) (_hd : ((d + 1 : ℕ) : ℝ) = n * r)
    (ℓ j : ℤ) (hℓ : ℓ = j + (a + d + 1 : ℕ))
    (A Y C : ℝ) (hAY : A ≤ Y) (hC : C = Y + r) (ω : Ω) :
    let p : ℕ+ := ⟨a + 1, by omega⟩
    let q : ℕ+ := ⟨d + 2, by omega⟩
    let f : RowProfiles (a + d + 1) := fun i => B (ℓ - i.val) ω
    let xy : TimeInterval := ⟨(A, C), by linarith⟩
    let L := fun S : ℝ≥0 => n ^ (1 / 6 : ℝ) *
      (prefixSliceValue B p ℓ A S ω - Real.sqrt n * (H + S))
    let R := fun T : ℝ≥0 => n ^ (1 / 6 : ℝ) *
      (suffixSliceValue B q j C T ω - Real.sqrt n * (r + T))
    let Δ := n ^ (1 / 6 : ℝ) *
      (lastPassage f xy - Real.sqrt n * (H + r + C - A)) - L (Y - A).toNNReal
    R r.toNNReal ≤ Δ ∧
    (∀ z : Set.Icc A C,
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
        lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
          lastPassage f xy →
      Δ = R (C - z.val).toNNReal + L (z.val - A).toNNReal - L (Y - A).toNNReal) ∧
    ∃ z : Set.Icc A C,
      lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
        lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
          lastPassage f xy ∧
      ∀ w : Set.Icc A C,
        lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
          lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
            lastPassage f xy → w.val ≤ z.val := by
  dsimp only
  -- The finite common-row inequality at Y gives the lower bound.
  let y : Set.Icc A C := ⟨Y, hAY, by linarith⟩
  have hy := lastPassage_common_row_le a (d + 1) (fun i => B (ℓ - i.val) ω)
    (⟨(A, C), by linarith⟩ : TimeInterval) y
  have hread := common_cut_slice_readout B a d ℓ j hℓ A C (by linarith) y ω
  dsimp only at hy hread
  have hbound := hread.symm.le.trans hy
  have hpow : 0 ≤ n ^ (1 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hmul := mul_le_mul_of_nonneg_left hbound hpow
  have hyr : C - Y = r := by linarith
  have hyNN : (⟨Y - A, sub_nonneg.mpr hAY⟩ : ℝ≥0) = (Y - A).toNNReal := by
    ext; simp [Real.toNNReal_of_nonneg (sub_nonneg.mpr hAY)]
  have hrNN : (⟨C - Y, by linarith⟩ : ℝ≥0) = r.toNNReal := by
    ext; simp [hyr, Real.toNNReal_of_nonneg hr.le]
  dsimp [y] at hmul
  rw [hyNN, hrNN] at hmul
  have hya : ((Y - A).toNNReal : ℝ) = Y - A := by simp [Real.toNNReal_of_nonneg (sub_nonneg.mpr
    hAY)]
  have hrr : (r.toNNReal : ℝ) = r := by simp [Real.toNNReal_of_nonneg hr.le]
  constructor
  · rw [hya, hrr]
    subst C
    convert sub_le_sub_right hmul
      (n ^ (1 / 6 : ℝ) * prefixSliceValue B (⟨a + 1, by omega⟩ : ℕ+) ℓ A
        (Y - A).toNNReal ω + n ^ (1 / 6 : ℝ) * (r + r) * Real.sqrt n) using 1 <;> ring_nf
    exact add_sub_right_comm _ _ _
  constructor
  · intro z hz
    -- The two linear centers add to the full center at every cut.
    have hzread := common_cut_slice_readout B a d ℓ j hℓ A C (by linarith) z ω
    dsimp only at hzread
    rw [hzread] at hz
    have hleft : ((z.val - A).toNNReal : ℝ) = z.val - A :=
      by simp [Real.toNNReal_of_nonneg (sub_nonneg.mpr z.property.1)]
    have hright : ((C - z.val).toNNReal : ℝ) = C - z.val :=
      by simp [Real.toNNReal_of_nonneg (sub_nonneg.mpr z.property.2)]
    have hleftNN : (⟨z.val - A, sub_nonneg.mpr z.property.1⟩ : ℝ≥0) =
        (z.val - A).toNNReal := by ext; simp [hleft]
    have hrightNN : (⟨C - z.val, sub_nonneg.mpr z.property.2⟩ : ℝ≥0) =
        (C - z.val).toNNReal := by ext; simp [hright]
    rw [hleftNN, hrightNN] at hz
    rw [hleft, hright]
    rw [← hz]
    ring
  · -- The accepted greatest-cut theorem supplies the common-row witness.
    obtain ⟨z, hz, _, hgreat, _⟩ := exists_greatest_common_and_adjacent_cut a d
      (fun i => B (ℓ - i.val) ω) (⟨(A, C), by linarith⟩ : TimeInterval)
    exact ⟨z, hz, hgreat⟩

end PathLaws.DL
