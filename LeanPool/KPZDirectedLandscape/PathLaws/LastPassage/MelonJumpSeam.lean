/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteGreatestCut
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteOccupiedPointComposition

/-! # Melon jump seam -/

@[expose] public section

namespace PathLaws.DL

/-! DOV L:zk-unif-bound uses source coordinates `x`, `y` and physical seam
coordinates separately. The physical interval runs from `2 * x * N^(-1/3)`
to `1 + 2 * y * N^(-1/3)`, and source seam `z` has physical time
`1 + 2 * z * N^(-1/3)`. This is the corrected clock of DL-ERRATA §2
and the directed-landscape scope ruling of 2026-12-11. -/

private theorem seam_passage_transport {k m : ℕ} (h : k = m)
    (f : RowProfiles k) (g : RowProfiles m)
    (hfg : ∀ (i : Fin (k + 1)) (j : Fin (m + 1)), i.val = j.val → f i = g j)
    (xy : TimeInterval) : lastPassage f xy = lastPassage g xy := by
  -- Equal row coordinates identify the profile functions.
  subst m
  congr 1
  funext i
  exact hfg i i rfl

/-- The centered prefix quantity in DOV E:triangle2. -/
noncomputable def melonSeamF (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (x : ℝ) (z : Set.Icc xy.val.1 xy.val.2) : ℝ :=
  N.val ^ (1 / 6 : ℝ) *
    (lastPassage (prefixRows (a := a + 1) (b := d) f) (xy.leftOfSeam z) -
      f ⟨a + 1, by omega⟩ z.val) + 2 * x * N.val ^ (1 / 3 : ℝ)

/-- The centered suffix quantity in DOV E:triangle2. -/
noncomputable def melonSeamG (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (y : ℝ) (z : Set.Icc xy.val.1 xy.val.2) : ℝ :=
  N.val ^ (1 / 6 : ℝ) *
    (f ⟨a + 1, by omega⟩ z.val +
      lastPassage (commonRowSuffix (a := a + 1) (b := d) f) (xy.rightOfSeam z)) -
      2 * y * N.val ^ (1 / 3 : ℝ) - 2 * N.val ^ (2 / 3 : ℝ)

/-- The centered full passage quantity in DOV E:triangle2. -/
noncomputable def melonSeamH (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (x y : ℝ) : ℝ :=
  N.val ^ (1 / 6 : ℝ) * lastPassage f xy - 2 * N.val ^ (2 / 3 : ℝ) -
    2 * (y - x) * N.val ^ (1 / 3 : ℝ)

/-- The centered common-row triangle inequality, DOV E:triangle2. -/
theorem melonSeam_triangle (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (x y : ℝ)
    (z : Set.Icc xy.val.1 xy.val.2) :
    melonSeamF a d f xy N x z + melonSeamG a d f xy N y z ≤
      melonSeamH a d f xy N x y := by
  -- The uncentered common-row cut is bounded by the full passage.
  have hcut := lastPassage_common_row_le (a + 1) d f xy z
  have hscale := mul_le_mul_of_nonneg_left hcut (Real.rpow_nonneg N.property.le (1 / 6 : ℝ))
  -- The shared row and the source centering cancel.
  dsimp [melonSeamF, melonSeamG, melonSeamH]
  nlinarith

/-- The prefix quantity increases in the physical seam, DOV L:double-mono. -/
theorem melonSeamF_mono (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (x : ℝ) :
    Monotone (melonSeamF a d f xy N x) := by
  -- Positive scaling and constant centering preserve prefix monotonicity.
  have hm := (lastPassage_double_mono (a + 1) d f xy).2.1
  intro z w hzw
  dsimp [melonSeamF]
  have h := mul_le_mul_of_nonneg_left (hm hzw) (Real.rpow_nonneg N.property.le (1 / 6 : ℝ))
  linarith

/-- The suffix quantity decreases in the physical seam, DOV L:double-mono. -/
theorem melonSeamG_antitone (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (y : ℝ) :
    Antitone (melonSeamG a d f xy N y) := by
  -- Positive scaling and constant centering preserve suffix antitonicity.
  have hm := (lastPassage_double_mono (a + 1) d f xy).2.2
  intro z w hzw
  dsimp [melonSeamG]
  have h := mul_le_mul_of_nonneg_left (hm hzw) (Real.rpow_nonneg N.property.le (1 / 6 : ℝ))
  linarith

/-- The centered seam identity at the greatest optimizer’s jump into row `a + 1`,
DOV E:Hnxy. The receiving row may be terminal (`d = 0`). -/
theorem melonSeam_at_greatestOptimizer (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (x y : ℝ) :
    let t := greatestOptimizer f xy
    let z : Set.Icc xy.val.1 xy.val.2 :=
      ⟨t.val ⟨a, by omega⟩, t.property.1.1 _, t.property.1.2 _⟩
    melonSeamF a d f xy N x z + melonSeamG a d f xy N y z =
      melonSeamH a d f xy N x y := by
  dsimp only
  let t := greatestOptimizer f xy
  let z : Set.Icc xy.val.1 xy.val.2 :=
    ⟨t.val ⟨a, by omega⟩, t.property.1.1 _, t.property.1.2 _⟩
  -- The jump enters row a+1, whose right endpoint is the next jump or the terminal time.
  let q : Fin (((a + 1) + d) + 1) := ⟨a + 1, by omega⟩
  have hrows : rowSlice f 0 (Fin.last ((a + 1) + d)) (by simp) = f := by
    funext i
    change f ⟨0 + i.val, _⟩ = f i
    exact congrArg f (Fin.ext (by simp))
  have ho : pathOccupies 0 (Fin.last ((a + 1) + d)) xy t z.val q := by
    dsimp only [pathOccupies, Fin.val_last, Fin.val_zero, Nat.sub_zero]
    refine ⟨⟨a + 1, by omega⟩, by simp [q], ?_, ?_⟩
    · rw [withEndpoints_eq_interior _ _ _ _ ⟨a, by omega⟩ (by simp)]
    · by_cases hd : d = 0
      · subst d
        have hi : (⟨a + 1, by omega⟩ : Fin (((a + 1) + 0) + 1)).succ =
            (Fin.last ((a + 1) + 0)).succ := by ext; simp
        rw [hi]
        simpa only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last, Fin.snoc_last] using
          z.property.2
      · rw [withEndpoints_eq_interior _ _ _ _ ⟨a + 1, by omega⟩ (by simp)]
        exact t.property.2 (by simp)
  -- Compose the maximizing path at that occupied point and identify all three slices.
  have ht : pathLength (rowSlice f 0 (Fin.last ((a + 1) + d)) (by simp)) xy t =
      lastPassage (rowSlice f 0 (Fin.last ((a + 1) + d)) (by simp)) xy := by
    rw [hrows]
    exact (extremalOptimizer_spec f xy).2.1
  have hc := lastPassage_eq_add_of_pathOccupies f (show (0 : Fin (((a + 1) + d) + 1)) ≤ Fin.last _
    by simp) xy t ht ho
  have heq : lastPassage (prefixRows (a := a + 1) (b := d) f) (xy.leftOfSeam z) +
      lastPassage (commonRowSuffix (a := a + 1) (b := d) f) (xy.rightOfSeam z) =
        lastPassage f xy := by
    dsimp only at hc
    rw [hrows] at hc
    dsimp [q] at hc
    have hp : lastPassage (rowSlice f 0 (⟨a + 1, by omega⟩ : Fin (((a + 1) + d) + 1)) (by simp))
      (xy.leftOfSeam z) =
        lastPassage (prefixRows (a := a + 1) (b := d) f) (xy.leftOfSeam z) := by
      apply seam_passage_transport (by simp)
      intro i j hij
      apply congrArg f
      apply Fin.ext
      simpa [rowSlice, prefixRows] using hij
    have hs : lastPassage (rowSlice f (⟨a + 1, by omega⟩ : Fin (((a + 1) + d) + 1)) (Fin.last ((a +
      1) + d)) (by change a + 1 ≤ (a + 1) + d; omega)) (xy.rightOfSeam z) =
        lastPassage (commonRowSuffix (a := a + 1) (b := d) f) (xy.rightOfSeam z) := by
      apply seam_passage_transport (by simp)
      intro i j hij
      apply congrArg f
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    dsimp only [TimeInterval.leftOfSeam, TimeInterval.rightOfSeam] at hp hs
    change lastPassage f xy = _ at hc
    have hh := congrArg₂ (fun u v : ℝ => u + v) hp hs
    exact hh.symm.trans hc.symm
  -- Cancel the shared row and match the centering terms.
  change melonSeamF a d f xy N x z + melonSeamG a d f xy N y z = _
  dsimp [melonSeamF, melonSeamG, melonSeamH]
  rw [← heq]
  ring

end PathLaws.DL

end
