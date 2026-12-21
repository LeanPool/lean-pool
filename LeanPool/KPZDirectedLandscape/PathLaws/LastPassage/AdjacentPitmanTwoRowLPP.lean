/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AdjacentPitmanTransform
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
import Mathlib.Tactic

/-! # Adjacent pitman two row LPP -/

@[expose] public section

open Set
open scoped NNReal

namespace PathLaws.DL

/-- The one-jump formula for DOV Lemma L:wm-lem, with an attained gap maximum. -/
theorem oneJump_lastPassage (f : RowProfiles 1) (xy : TimeInterval)
    (s : ℝ) (hs : s ∈ Icc xy.val.1 xy.val.2)
    (hmax : ∀ t ∈ Icc xy.val.1 xy.val.2, f 0 t - f 1 t ≤ f 0 s - f 1 s) :
    lastPassage f xy = f 1 xy.val.2 - f 0 xy.val.1 + (f 0 s - f 1 s) := by
  -- The sole jump coordinate ranges over the entire interval.
  have hmem (t : jumpSimplex 1 xy) : t.val 0 ∈ Icc xy.val.1 xy.val.2 := by
    exact ⟨t.property.1.1 0, t.property.1.2 0⟩
  let u : jumpSimplex 1 xy := ⟨fun _ => s, ⟨⟨fun _ => hs.1, fun _ => hs.2⟩,
    monotone_const⟩⟩
  -- At each jump, the length is the endpoint term plus the gap.
  have hlen (t : jumpSimplex 1 xy) :
      pathLength f xy t = f 1 xy.val.2 - f 0 xy.val.1 + (f 0 (t.val 0) - f 1 (t.val 0)) := by
    rw [pathLength_eq_endpoints_sub_gapSum_aux]
    simp only [gapSum, Fin.sum_univ_one, gap]
    change f 1 xy.val.2 - f 0 xy.val.1 - (f 1 (t.val 0) - f 0 (t.val 0)) = _
    ring
  -- Compare with the attained maximum of the actual length range.
  obtain ⟨t, ht, htop⟩ := lastPassage_attained_ordinary f xy
  rw [← ht, hlen]
  apply le_antisymm
  · linarith [hmax (t.val 0) (hmem t)]
  · have hu := htop u
    rw [hlen, hlen] at hu
    change f 1 xy.val.2 - f 0 xy.val.1 + (f 0 s - f 1 s) ≤
      f 1 xy.val.2 - f 0 xy.val.1 + (f 0 (t.val 0) - f 1 (t.val 0)) at hu
    exact hu

/-- DOV E:W-Gdef: the negative running minimum is the attained running gap maximum. -/
theorem neg_runningGapMinimum_max (f g : NonnegativePath) (t : ℝ≥0) :
    ∃ s ∈ Icc 0 t, -runningGapMinimum f g t = g s - f s ∧
      ∀ u ∈ Icc 0 t, g u - f u ≤ g s - f s := by
  -- Negating the attained minimum reverses the comparison.
  obtain ⟨s, hs, heq, hmin⟩ := runningGapMinimum_attained f g t
  refine ⟨s, hs, ?_, ?_⟩
  · linarith
  · intro u hu
    have h := hmin u hu
    linarith

/-- The running gap maximum is nondecreasing, as used in DOV E:sup-equal. -/
theorem neg_runningGapMinimum_mono (f g : NonnegativePath) :
    Monotone (fun t => -runningGapMinimum f g t) := by
  -- A maximizer for the smaller interval belongs to the larger interval.
  intro x y hxy
  obtain ⟨s, hs, heq, _⟩ := neg_runningGapMinimum_max f g x
  obtain ⟨t, _, ht, hmax⟩ := neg_runningGapMinimum_max f g y
  change -runningGapMinimum f g x ≤ -runningGapMinimum f g y
  rw [heq, ht]
  exact hmax s ⟨hs.1, hs.2.trans hxy⟩

/-- The maximum identity in DOV equation E:sup-equal, for attained maxima. -/
theorem gap_running_max_identity (f g : NonnegativePath) (x y s q : ℝ≥0)
    (hxy : x ≤ y) (hs : s ∈ Icc x y)
    (hsmax : ∀ t ∈ Icc x y, g t - f t ≤ g s - f s)
    (hq : q ∈ Icc x y)
    (hqmax : ∀ t ∈ Icc x y,
      g t - f t + 2 * runningGapMinimum f g t ≤
        g q - f q + 2 * runningGapMinimum f g q) :
    g s - f s + runningGapMinimum f g y + runningGapMinimum f g x =
      g q - f q + 2 * runningGapMinimum f g q := by
  let M : ℝ≥0 → ℝ := fun t => -runningGapMinimum f g t
  let D : ℝ≥0 → ℝ := fun t => g t - f t
  have hm : Monotone M := neg_runningGapMinimum_mono f g
  have hc : Continuous M := (continuous_runningGapMinimum f g).neg
  have hbound (t : ℝ≥0) : D t ≤ M t := by
    dsimp [D, M]
    have h := runningGapMinimum_le f g t t le_rfl
    linarith
  suffices h : D s - M y - M x = D q - 2 * M q by
    dsimp [D, M] at h
    linarith
  have hqmax' (t : ℝ≥0) (ht : t ∈ Icc x y) :
      D t - 2 * M t ≤ D q - 2 * M q := by
    have h := hqmax t ht
    dsimp [D, M] at *
    linarith
  have hsmax' (t : ℝ≥0) (ht : t ∈ Icc x y) : D t ≤ D s := hsmax t ht
  have hmxq : M x ≤ M q := hm hq.1
  have hmxy : M x ≤ M y := hm hxy
  -- Constant running maximum: the two attained maxima differ by a constant.
  rcases eq_or_lt_of_le hmxy with heq | hlt
  · have hconst (t : ℝ≥0) (ht : t ∈ Icc x y) : M t = M x :=
      le_antisymm (by simpa [← heq] using hm ht.2) (hm ht.1)
    have h1 := hqmax' s hs
    have h2 := hsmax' q hq
    rw [hconst s hs, hconst q hq] at h1
    rw [hconst q hq, ← heq]
    linarith
  · -- The maximizer of M(y) lies in [x,y], so the local maximum is M(y).
    obtain ⟨v, hv, hvval, _⟩ := neg_runningGapMinimum_max f g y
    have hvval' : M y = D v := hvval
    have hxv : x ≤ v := by
      by_contra hn
      have hvx : v ≤ x := le_of_not_ge hn
      have hb := hbound v
      have hmv := hm hvx
      linarith
    have hsv := hsmax' v ⟨hxv, hv.2⟩
    have hsy := hbound s
    have hmsy := hm hs.2
    have hseq : D s = M y := by linarith
    -- Every intermediate maximum level is attained after x by the original gap.
    have hlower : -M x ≤ D q - 2 * M q := by
      by_contra hn
      have hneg : D q - 2 * M q < -M x := lt_of_not_ge hn
      let c : ℝ := (M x + min (M y) (-(D q - 2 * M q))) / 2
      have hcx : M x < c := by
        dsimp [c]
        have := lt_min hlt (by linarith : M x < -(D q - 2 * M q))
        linarith
      have hcy : c < M y := by
        dsimp [c]
        have := min_le_left (M y) (-(D q - 2 * M q))
        linarith
      have hcq : c < -(D q - 2 * M q) := by
        dsimp [c]
        have := min_le_right (M y) (-(D q - 2 * M q))
        linarith
      obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hxy hc.continuousOn ⟨le_of_lt hcx, le_of_lt hcy⟩
      obtain ⟨r, hr, hrval, _⟩ := neg_runningGapMinimum_max f g t
      have hrval' : M t = D r := hrval
      have hxr : x ≤ r := by
        by_contra hn'
        have hrx : r ≤ x := le_of_not_ge hn'
        have hb := hbound r
        have hmr := hm hrx
        linarith
      have hrt := hm hr.2
      have hbr := hbound r
      have hreq : M r = c := by linarith
      have hqr := hqmax' r ⟨hxr, hr.2.trans ht.2⟩
      linarith
    -- The pointwise gap bound gives the reverse inequality.
    have hupper := hbound q
    rw [hseq]
    linarith

/-- Lift the bottom and top nonnegative-time paths to the real-time rows of DOV §2.1. -/
noncomputable def twoRowProfiles (f g : NonnegativePath) : RowProfiles 1 :=
  fun i => if i = 0 then ⟨fun t => g (Real.toNNReal t),
    g.continuous.comp continuous_real_toNNReal⟩ else ⟨fun t => f (Real.toNNReal t),
    f.continuous.comp continuous_real_toNNReal⟩

/-- The one-jump formula for nonnegative-time paths in DOV Lemma L:wm-lem. -/
theorem twoRow_lastPassage (f g : NonnegativePath) (x y : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (s : ℝ≥0) (hs : s ∈ Icc (Real.toNNReal x) (Real.toNNReal y))
    (hmax : ∀ t ∈ Icc (Real.toNNReal x) (Real.toNNReal y),
      g t - f t ≤ g s - f s) :
    lastPassage (twoRowProfiles f g) ⟨(x, y), hxy⟩ =
      f (Real.toNNReal y) - g (Real.toNNReal x) + (g s - f s) := by
  -- The maximizing nonnegative time is also a maximizing real jump time.
  have hy : 0 ≤ y := hx.trans hxy
  have hsreal : (s : ℝ) ∈ Icc x y := by
    constructor
    · simpa [Real.toNNReal_of_nonneg hx] using (show ((Real.toNNReal x : ℝ≥0) : ℝ) ≤ s from hs.1)
    · simpa [Real.toNNReal_of_nonneg hy] using (show (s : ℝ) ≤ (Real.toNNReal y : ℝ≥0) from hs.2)
  have hreal (t : ℝ) (ht : t ∈ Icc x y) :
      twoRowProfiles f g 0 t - twoRowProfiles f g 1 t ≤
        twoRowProfiles f g 0 s - twoRowProfiles f g 1 s := by
    have ht' : Real.toNNReal t ∈ Icc (Real.toNNReal x) (Real.toNNReal y) :=
      ⟨Real.toNNReal_mono ht.1, Real.toNNReal_mono ht.2⟩
    simpa [twoRowProfiles] using hmax (Real.toNNReal t) ht'
  -- Apply the frozen last-passage formula at this jump.
  simpa [twoRowProfiles] using
    oneJump_lastPassage (twoRowProfiles f g) ⟨(x, y), hxy⟩ s hsreal hreal

/-- DOV Lemma L:wm-lem: the adjacent Pitman transform preserves two-row last passage. -/
theorem adjacentPitman_twoRow_lastPassage (f g : NonnegativePath) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    lastPassage (twoRowProfiles f g) ⟨(x, y), hxy⟩ =
      lastPassage (twoRowProfiles (adjacentPitmanFirst f g) (adjacentPitmanSecond f g))
        ⟨(x, y), hxy⟩ := by
  let a := Real.toNNReal x
  let b := Real.toNNReal y
  have hab : a ≤ b := Real.toNNReal_mono hxy
  -- Compactness supplies maximizers for the original and transformed gaps.
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨s, hs, hsmax⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_isMaxOn hne
    (g.continuous.sub f.continuous).continuousOn
  obtain ⟨q, hq, hqmax⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_isMaxOn hne
    ((adjacentPitmanSecond f g).continuous.sub (adjacentPitmanFirst f g).continuous).continuousOn
  have hsmax' : ∀ t ∈ Icc a b, g t - f t ≤ g s - f s := hsmax
  have hqmax' : ∀ t ∈ Icc a b,
      g t - f t + 2 * runningGapMinimum f g t ≤
        g q - f q + 2 * runningGapMinimum f g q := by
    intro t ht
    have h := hqmax ht
    change (g t - f 0 + runningGapMinimum f g t) -
      (f t - g 0 - runningGapMinimum f g t) ≤
      (g q - f 0 + runningGapMinimum f g q) -
      (f q - g 0 - runningGapMinimum f g q) at h
    linarith
  -- DOV E:sup-equal identifies those two attained maxima.
  have hid := gap_running_max_identity f g a b s q hab hs hsmax' hq hqmax'
  -- Substitute the exact transformed paths; their initial shifts cancel.
  have hleft := twoRow_lastPassage f g x y hx hxy s hs hsmax'
  have hright := twoRow_lastPassage (adjacentPitmanFirst f g) (adjacentPitmanSecond f g)
    x y hx hxy q hq hqmax
  rw [hleft, hright]
  change f b - g a + (g s - f s) =
    (f b - g 0 - runningGapMinimum f g b) -
      (g a - f 0 + runningGapMinimum f g a) +
      ((g q - f 0 + runningGapMinimum f g q) -
        (f q - g 0 - runningGapMinimum f g q))
  linarith

end PathLaws.DL

end
