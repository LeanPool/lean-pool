/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonJumpSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteLastPassage.LastPassageEqEndpointsSubSInfGapSum

/-! # Melon jump outer bounds -/

@[expose] public section

namespace PathLaws.DL

private theorem gap_inf_nonneg {k : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (horder : ∀ j : Fin k, ∀ s ∈ Set.Icc xy.val.1 xy.val.2,
      f j.castSucc s ≤ f j.succ s) :
    0 ≤ sInf (Set.range (gapSum f (xy := xy))) := by
  -- Each admissible jump lies in the interval and has a nonnegative gap.
  apply le_csInf
  · exact ⟨_, ⟨⟨fun _ => xy.val.1, ⟨⟨fun _ => le_rfl, fun _ => xy.property⟩,
      fun _ _ _ => le_rfl⟩⟩, rfl⟩⟩
  · rintro _ ⟨t, rfl⟩
    apply Finset.sum_nonneg
    intro j _
    exact sub_nonneg.mpr (horder j (t.val j) ⟨t.property.1.1 j, t.property.1.2 j⟩)

/-- DOV L:zk-unif-bound: the suffix and the shared-row height are bounded
by the top-row endpoint, using `lastPassage_eq_endpoints_sub_sInf_gapSum_provider`. -/
theorem melonSeam_suffix_le (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2)
    (horder : ∀ i j : Fin (((a + 1) + d) + 1), i ≤ j →
      ∀ s ∈ Set.Icc xy.val.1 xy.val.2, f i s ≤ f j s) :
    f ⟨a + 1, by omega⟩ z.val +
      lastPassage (commonRowSuffix (a := a + 1) (b := d) f) (xy.rightOfSeam z) ≤
      f (Fin.last ((a + 1) + d)) xy.val.2 := by
  -- Every suffix gap is a gap between ordered rows of the original profile.
  have hg := gap_inf_nonneg (commonRowSuffix (a := a + 1) (b := d) f)
    (xy.rightOfSeam z) (by
      intro j s hs
      apply horder _ _ (by simp) s
      exact ⟨z.property.1.trans hs.1, hs.2⟩)
  -- The endpoint formula cancels the shared-row value.
  rw [lastPassage_eq_endpoints_sub_sInf_gapSum_provider]
  dsimp [commonRowSuffix, TimeInterval.rightOfSeam] at hg ⊢
  have htop : (⟨a + 1 + d, by omega⟩ : Fin (((a + 1) + d) + 1)) = Fin.last _ := Fin.ext rfl
  rw [htop]
  linarith

/-- DOV L:zk-unif-bound: the centered suffix retains the exact endpoint
centering of `melonSeamG`. -/
theorem melonSeamG_le_top (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (y : ℝ)
    (z : Set.Icc xy.val.1 xy.val.2)
    (horder : ∀ i j : Fin (((a + 1) + d) + 1), i ≤ j →
      ∀ s ∈ Set.Icc xy.val.1 xy.val.2, f i s ≤ f j s) :
    melonSeamG a d f xy N y z ≤ N.val ^ (1 / 6 : ℝ) *
      f (Fin.last ((a + 1) + d)) xy.val.2 - 2 * y * N.val ^ (1 / 3 : ℝ) -
        2 * N.val ^ (2 / 3 : ℝ) := by
  -- Positive scaling preserves the uncentered bound.
  have h := mul_le_mul_of_nonneg_left (melonSeam_suffix_le a d f xy z horder)
    (Real.rpow_nonneg N.property.le (1 / 6 : ℝ))
  dsimp [melonSeamG]
  linarith

/-- DOV L:zk-unif-bound: on the physical endpoint clock the top-row bound
has the exact factor two and endpoint drift. -/
theorem melonSeamG_le_top_physical (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (y : ℝ)
    (z : Set.Icc xy.val.1 xy.val.2)
    (hend : xy.val.2 = 1 + 2 * y * N.val ^ (-(1 / 3 : ℝ)))
    (horder : ∀ i j : Fin (((a + 1) + d) + 1), i ≤ j →
      ∀ s ∈ Set.Icc xy.val.1 xy.val.2, f i s ≤ f j s) :
    melonSeamG a d f xy N y z ≤ N.val ^ (1 / 6 : ℝ) *
      f (Fin.last ((a + 1) + d)) (1 + 2 * y * N.val ^ (-(1 / 3 : ℝ))) -
      2 * y * N.val ^ (1 / 3 : ℝ) - 2 * N.val ^ (2 / 3 : ℝ) := by
  -- Substitute the physical endpoint in the centered suffix estimate.
  simpa only [hend] using melonSeamG_le_top a d f xy N y z horder

/-! The accepted `pitmanCanonicalAction_zero` and
`pitmanCanonicalAction_ordered` give the pinning and adjacent ordering of the
canonical melon; `pitman_greene_endpoint_sum` records the reversal to
bottom-to-top indexing. Transitivity gives the pairwise ordering used here.
The common positive height scale and common drift in `rescaledBrownianMelonRow`
preserve this ordering; zero pinning refers to the original physical time zero,
before centering, rather than the rescaled spatial coordinate zero. -/

/-- DOV E:FnkGnk-3: for a profile pinned at zero and ordered on the physical
window, the centered prefix at source zero vanishes. -/
theorem melonSeamF_zero (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n})
    (z : Set.Icc xy.val.1 xy.val.2) (hstart : xy.val.1 = 0)
    (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ i j : Fin (((a + 1) + d) + 1), i ≤ j →
      ∀ s ∈ Set.Icc xy.val.1 xy.val.2, f i s ≤ f j s) :
    melonSeamF a d f xy N 0 z = 0 := by
  let p := prefixRows (a := a + 1) (b := d) f
  let uv := xy.leftOfSeam z
  -- Ordered prefix gaps give a nonnegative infimum.
  have hg : 0 ≤ sInf (Set.range (gapSum p (xy := uv))) := by
    apply gap_inf_nonneg
    intro j s hs
    apply horder _ _ (by simp) s
    exact ⟨hs.1, hs.2.trans z.property.2⟩
  -- The tuple with every jump at zero has gap sum zero.
  let t : jumpSimplex (a + 1) uv :=
    ⟨fun _ => xy.val.1, ⟨⟨fun _ => le_rfl, fun _ => z.property.1⟩,
      fun _ _ _ => le_rfl⟩⟩
  have ht : gapSum p t = 0 := by simp [gapSum, gap, t, p, prefixRows, hstart, hzero]
  have hb := (gapSum_range_compact_bounded_ordinary p uv).2.2.2
  have hi : sInf (Set.range (gapSum p (xy := uv))) = 0 :=
    le_antisymm (by simpa [ht] using csInf_le hb ⟨t, rfl⟩) hg
  -- The prefix endpoint formula then cancels the shared row.
  dsimp [melonSeamF]
  rw [lastPassage_eq_endpoints_sub_sInf_gapSum_provider, hi]
  simp [prefixRows, TimeInterval.leftOfSeam, hstart, hzero]

/-- DOV E:FnkGnk-3: at zero source the suffix is bounded by the full
centered passage, using `melonSeam_triangle` and `melonSeamF_zero`. -/
theorem melonSeamG_le_H_zero (a d : ℕ) (f : RowProfiles ((a + 1) + d))
    (xy : TimeInterval) (N : {n : ℝ // 0 < n}) (y : ℝ)
    (z : Set.Icc xy.val.1 xy.val.2) (hstart : xy.val.1 = 0)
    (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ i j : Fin (((a + 1) + d) + 1), i ≤ j →
      ∀ s ∈ Set.Icc xy.val.1 xy.val.2, f i s ≤ f j s) :
    melonSeamG a d f xy N y z ≤ melonSeamH a d f xy N 0 y := by
  -- Insert the zero prefix into the accepted triangle inequality.
  simpa only [melonSeamF_zero a d f xy N z hstart hzero horder, zero_add] using
    melonSeam_triangle a d f xy N 0 y z

end PathLaws.DL

end
