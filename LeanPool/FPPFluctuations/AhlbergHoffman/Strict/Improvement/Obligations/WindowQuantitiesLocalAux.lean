/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocal

/-!
# Helpers for `windowQuantities_local`: the gauges and excesses of a copy on a window are local

Source: Part V, (4.2) and Sections 4.2 and 4.3. Let `T` be the radius-`11` tube of the nominal
segment of a copy over the
levels `[lo - 1, hi + 2]`, let `R ⊇ T` be a region and `w = mergeWorld R x y`.

* `mergeWorld_mergeWorld_of_subset`: for `I ⊆ J`, `mergeWorld I x (mergeWorld J x y) = mergeWorld J
x y`; this
  upgrades the `WindowAgree` of `copyWalk_windowAgree` (which merges along the tube) to a merge
  along any `R ⊇ T`.
* `markedGauge_mergeWorld`: the marked gauge at level `i` is exactly `R`-local when its window `U_x
⊆ R`
  (`mergeWorld U_x (mergeWorld R x y) y' = mergeWorld U_x x y'`).
* `gaugeAt_eq`, `signedExcess_eq`: the interpolated gauge and the signed excess are transported by
the occurrence shift `κ`
  of `WindowAgree`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal

variable {U : PrivateField} {Λ : Type}

/-- Merging along `I ⊆ J` after merging along `J` is merging along `J`. -/
theorem mergeWorld_mergeWorld_of_subset {I J : Set Plane} (h : I ⊆ J) (x y : World U Λ) :
    mergeWorld I x (mergeWorld J x y) = mergeWorld J x y := by
  classical
  unfold mergeWorld
  refine Prod.ext ?_ ?_
  · funext e
    by_cases he : edgeMidpoint e ∈ I
    · simp [he, h he]
    · simp [he]
  · funext ℓ
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : U.location i ∈ I
      · simp [hi, h hi]
      · simp [hi]
    · funext e
      by_cases he : edgeMidpoint e ∈ I
      · simp [he, h he]
      · simp [he]

/-- Merging along `W` of a world merged along `R ⊇ W` forgets the merge along `R`. -/
theorem mergeWorld_mergeWorld_left {W R : Set Plane} (h : W ⊆ R) (x y y' : World U Λ) :
    mergeWorld W (mergeWorld R x y) y' = mergeWorld W x y' := by
  classical
  unfold mergeWorld
  refine Prod.ext ?_ ?_
  · funext e
    by_cases he : edgeMidpoint e ∈ W
    · simp [he, h he]
    · simp [he]
  · funext ℓ
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : U.location i ∈ W
      · simp [hi, h hi]
      · simp [hi]
    · funext e
      by_cases he : edgeMidpoint e ∈ W
      · simp [he, h he]
      · simp [he]

variable {P : Measure Config}

/-- The centered conditional mean along `W` is unchanged by merging the world along a larger region
`R`.
-/
theorem centeredCond_mergeWorld {W R : Set Plane} (h : W ⊆ R) (F : World U Λ → ℝ) (x y : World U Λ)
  :
    centeredCond P W F (mergeWorld R x y) = centeredCond P W F x := by
  unfold centeredCond condMean
  simp only [mergeWorld_mergeWorld_left h]

variable [IsProbabilityMeasure P]

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-- The marked gauge at level `i` is unchanged by merging along a region containing its window `U_x`
(Part V, (4.2)).
-/
theorem markedGauge_mergeWorld (π : RoadPair P g n) (c : RoadCopy Λ) (x y : World π.U Λ) (i : ℤ) {R
  : Set Plane}
    (h : gaugeWindow g n c i ⊆ R) :
    markedGauge π c (mergeWorld R x y) i = markedGauge π c x i := by
  unfold markedGauge
  rw [centeredCond_mergeWorld h]

section Walks

variable {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}

/-- Forward excesses between first cuts of levels `s ≤ t` inside the window are transported by `κ`.
-/
theorem windowAgree_forward_cuts (h : WindowAgree p q ω ω' A B κ) (hh : Plane →L[ℝ] ℝ) (n : ℕ+) {s
  t : ℝ}
    (hs : A ≤ s) (hst : s ≤ t) (ht : t < B) :
    forwardExcess hh n ω' q (cutParameter q s) (cutParameter q t) =
      forwardExcess hh n ω p (cutParameter p s) (cutParameter p t) := by
  rw [h.cutParameter_eq ⟨hs, (hst.trans ht.le)⟩, h.cutParameter_eq ⟨hs.trans hst, ht.le⟩]
  exact h.forwardExcess_eq hh n (cutParameter_mono p hs) (cutParameter_mono p hst)
    (cutParameter_lt_lastParameter_of_lt p ht)

/-- The forward excess from a first cut inside the window to an occurrence is transported by `κ`. -/
theorem windowAgree_forward_cut_occurrence (h : WindowAgree p q ω ω' A B κ) (hh : Plane →L[ℝ] ℝ) (n
  : ℕ+)
    {s u : ℝ} (hs : A ≤ s) (hsB : s ≤ B) (hsu : cutParameter p s ≤ u) (hu : u < lastParameter p B) :
    forwardExcess hh n ω' q (cutParameter q s) (u + κ) = forwardExcess hh n ω p (cutParameter p s)
      u := by
  rw [h.cutParameter_eq ⟨hs, hsB⟩]
  exact h.forwardExcess_eq hh n (cutParameter_mono p hs) hsu hu

/-- The signed excess between two occurrences inside the window is transported by `κ`. -/
theorem windowAgree_signedExcess_eq (h : WindowAgree p q ω ω' A B κ) (hh : Plane →L[ℝ] ℝ) (n : ℕ+)
    {u u' : ℝ} (hu1 : cutParameter p A ≤ u) (hu2 : u < lastParameter p B)
    (hu1' : cutParameter p A ≤ u') (hu2' : u' < lastParameter p B) :
    signedExcess hh n ω' q (u + κ) (u' + κ) = signedExcess hh n ω p u u' := by
  unfold signedExcess
  by_cases hle : u ≤ u'
  · have hle' : u + κ ≤ u' + κ := by linarith
    simp only [hle, hle', ↓reduceIte]
    exact h.forwardExcess_eq hh n hu1 hle hu2'
  · have hle' : ¬ (u + κ ≤ u' + κ) := fun h' => hle (by linarith)
    simp only [hle, hle', ↓reduceIte]
    rw [h.forwardExcess_eq hh n hu1' (le_of_lt (not_le.mp hle)) hu2]

end Walks

/-- The occurrences whose level lies in `[lo, hi]` lie in the window of cuts `[cut (lo - 1), last
(hi + 2))`.
-/
theorem occurrence_mem_window (p : ParametrizedWalk) {lo hi u : ℝ} (hlo : lo ≤ p.val.2 u) (hhi :
  p.val.2 u ≤ hi) :
    cutParameter p (lo - 1) ≤ u ∧ u < lastParameter p (hi + 1 + 1) := by
  refine ⟨(cutParameter_le_iff p _ _).mpr (by linarith), ?_⟩
  by_contra hcon
  have := clock_monotone p (not_lt.mp hcon)
  rw [clock_lastParameter] at this
  linarith

/-- The interpolated gauge of a copy at an occurrence of the window is unchanged by merging along
`R`, up to the
shift `κ` of the occurrence coordinate. -/
theorem gaugeAt_eq (π : RoadPair P g n) (c : RoadCopy Λ) {lo hi : ℝ} {R : Set Plane}
    (hR : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n c i ⊆ R) (x y : World π.U Λ) {κ : ℤ}
    (hκ : WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld R x y)) x.1 (mergeWorld R x y).1
      (lo - 1) (hi + 1 + 1) κ)
    {u : ℝ} (hlo : lo ≤ (copyWalk π c x).val.2 u) (hhi : (copyWalk π c x).val.2 u ≤ hi) :
    gaugeAt π c (mergeWorld R x y) (u + κ) = gaugeAt π c x u := by
  obtain ⟨hu1, hu2⟩ := occurrence_mem_window (copyWalk π c x) hlo hhi
  have hclock : (copyWalk π c (mergeWorld R x y)).val.2 (u + κ) = (copyWalk π c x).val.2 u :=
    hκ.clock u ⟨hu1, hu2.le⟩
  set t := (copyWalk π c x).val.2 u with ht
  have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hfl' : t - 1 < (⌊t⌋ : ℝ) := Int.sub_one_lt_floor t
  have hi1 : ⌊lo⌋ ≤ ⌊t⌋ := Int.floor_mono hlo
  have hi2 : ⌊t⌋ ≤ ⌊hi⌋ := Int.floor_mono hhi
  have hfh : (⌊hi⌋ : ℝ) ≤ hi := Int.floor_le hi
  have hi2' : (⌊t⌋ : ℝ) ≤ hi := by linarith
  -- the cut of level `⌊t⌋ + 1` is in the window
  have hcut1 : cutParameter (copyWalk π c x) ((⌊t⌋ : ℝ) + 1) < lastParameter (copyWalk π c x) (hi +
  1 + 1) :=
    cutParameter_lt_lastParameter_of_lt _ (by linarith)
  have hcf : copyForward π c (mergeWorld R x y) ⌊t⌋ 1 = copyForward π c x ⌊t⌋ 1 := by
    unfold copyForward
    unfold copyCut
    simp only [Nat.cast_one]
    exact windowAgree_forward_cuts hκ f.h n (by linarith) (by linarith) (by linarith)
  have hslope : periodSlope π c (mergeWorld R x y) ⌊t⌋ = periodSlope π c x ⌊t⌋ := by
    unfold periodSlope
    rw [hcf, markedGauge_mergeWorld π c x y _ (hR _ hi1 (by omega)),
      markedGauge_mergeWorld π c x y _ (hR _ (by omega) (by omega))]
  unfold gaugeAt
  simp only [hclock]
  rw [hslope, markedGauge_mergeWorld π c x y _ (hR _ hi1 (by omega))]
  congr 2
  unfold copyCut
  exact windowAgree_forward_cut_occurrence hκ f.h n (by linarith) (by linarith)
    ((cutParameter_le_iff _ _ _).mpr hfl) hu2

end AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal
