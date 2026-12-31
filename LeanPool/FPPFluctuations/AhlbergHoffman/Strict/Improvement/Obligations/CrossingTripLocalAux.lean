/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingTripLocalAuxBasic

/-!
# Helpers for `crossingTrip_local`: the signed trip is a function of the two window records

Source: Part V, Lemma 4.1, (4.5) and Sections 4.1 and 4.2. For a world `x` in which both copy walks
track their nominal lines, and any
world `y`, put `x' = mergeWorld R x y` with `R` containing the radius-`11` tubes of the two copies
over the windows
`[min (i, t - 1) - 1, max (i, t + 1) + 1]` (`t` the crossing parameter of the copy, `i` the level of
its cut).

* `mergeWorld_absorb` and `copyWalk_windowAgree_of_subset`: the copy walk of `x'` is a reindexing of
that of `x` over the
  window of the copy (`WindowAgree`, from `CopyWindowLocalAux`), for any region containing the tube.
* `tripValue_eq_of_agree`: the two reindexings carry the canonical crossing vertex
(`crossingIdx_shift`) and both
  signed excesses (`agree_signedExcess_level`), because the crossing vertex only reads occurrences
  with clocks within
  `6r < 1` of the crossing parameters, and the two cuts lie in the windows.
* `tripValue_mergeWorld_eq`: the resulting equality of the signed trip of `x'` and of `x`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.CrossingTripLocal

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The signed trip through the canonical crossing vertex (the integrand of `crossingTrip_local`).
-/
noncomputable def tripValue (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane) (i i' : ℤ)
    (w : World π.U Λ) : ℝ :=
  Option.elim (crossingVertex π cA cB o w) 0 fun k =>
    signedExcess f.h n w.1 (copyWalk π cA w) (copyCut π cA w i) (k.1 : ℝ) +
      signedExcess f.h n w.1 (copyWalk π cB w) (k.2 : ℝ) (copyCut π cB w i')

/-- Merging along a region `I` and then along a smaller region `T` of the same world changes
nothing.
-/
theorem mergeWorld_absorb {U : PrivateField} {T I : Set Plane} (h : T ⊆ I) (x y : World U Λ) :
    mergeWorld T x (mergeWorld I x y) = mergeWorld I x y := by
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · by_cases hm : edgeMidpoint e ∈ T
    · simp [mergeWorld, hm, h hm]
    · simp [mergeWorld, hm]
  · by_cases hm : U.location i ∈ T
    · simp [mergeWorld, hm, h hm]
    · simp [mergeWorld, hm]
  · by_cases hm : edgeMidpoint e ∈ T
    · simp [mergeWorld, hm, h hm]
    · simp [mergeWorld, hm]

/-- The copy walk of a world and of its merge along any region containing the tube of the window are
reindexings of
each other on the window (given tracking of the first walk). -/
theorem copyWalk_windowAgree_of_subset {n : ℕ+} (hn : latticeConstant g ≤ n)
    (π : RoadPair P g n) (c : RoadCopy Λ) {A B : ℝ} (hAB : A < B) (I : Set Plane)
    (hI : copyTube g n c A B ⊆ I) (x y : World π.U Λ)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u -
      (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) /
      1000) :
    ∃ κ : ℤ, WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld I x y)) x.1
      (mergeWorld I x y).1 A B κ := by
  have h := copyWalk_windowAgree hn π c hAB x (mergeWorld I x y) htrack
  rwa [mergeWorld_absorb hI] at h

/-- The constant `6r` is at most one. -/
theorem six_mul_le_one (g : RoadGeometry f) : 6 * ((g.s : ℝ) / 1000) ≤ 1 := by
  have hs : (g.s : ℝ) < 1 / 4 := by
    have := (Rat.cast_lt (K := ℝ)).mpr g.s_lt
    simpa using this
  linarith

/-- If the walks of the two copies in `x'` reindex those in `x` over windows of levels `[AA, BA]`
and `[AB, BB]`
containing the levels within one unit of the crossing parameters and the levels of the two cuts,
  the signed trips of
`x'` and `x` agree. -/
theorem tripValue_eq_of_agree (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane) (i i' : ℤ)
    {x x' : World π.U Λ} {AA BA AB BB : ℝ} {κA κB : ℤ}
    (hκA : WindowAgree (copyWalk π cA x) (copyWalk π cA x') x.1 x'.1 AA BA κA)
    (hκB : WindowAgree (copyWalk π cB x) (copyWalk π cB x') x.1 x'.1 AB BB κB)
    (hA1 : AA ≤ copyParameterAt g n cA o - 1) (hA2 : copyParameterAt g n cA o + 1 < BA)
    (hiA1 : AA ≤ i) (hiA2 : (i : ℝ) < BA)
    (hB1 : AB ≤ copyParameterAt g n cB o - 1) (hB2 : copyParameterAt g n cB o + 1 < BB)
    (hiB1 : AB ≤ i') (hiB2 : (i' : ℝ) < BB) :
    tripValue π cA cB o i i' x' = tripValue π cA cB o i i' x := by
  have h6 := six_mul_le_one g
  have hshift : crossingVertex π cA cB o x' =
      (crossingVertex π cA cB o x).map (fun k => (k.1 + κA, k.2 + κB)) := by
    refine crossingIdx_shift (r := (g.s : ℝ) / 1000) ?_ ?_
    · intro k hk
      refine agree_index_eq hκA ?_
      rcases hk with hk | hk
      · left
        have := abs_le.mp hk
        constructor <;> linarith
      · right
        have := abs_le.mp hk
        constructor <;> linarith
    · intro k hk
      refine agree_index_eq hκB ?_
      rcases hk with hk | hk
      · left
        have := abs_le.mp hk
        constructor <;> linarith
      · right
        have := abs_le.mp hk
        constructor <;> linarith
  unfold tripValue
  rw [hshift]
  rcases hc : crossingVertex π cA cB o x with _ | ⟨kA, kB⟩
  · rfl
  · obtain ⟨hkA, hkB⟩ := crossingIdx_spec (r := (g.s : ℝ) / 1000) hc
    have hkA' := abs_le.mp hkA
    have hkB' := abs_le.mp hkB
    have hcutA : copyCut π cA x' i = copyCut π cA x i + κA :=
      hκA.cutParameter_eq ⟨by exact_mod_cast hiA1, by linarith⟩
    have hcutB : copyCut π cB x' i' = copyCut π cB x i' + κB :=
      hκB.cutParameter_eq ⟨by exact_mod_cast hiB1, by linarith⟩
    simp only [Option.map_some, Option.elim_some, Int.cast_add]
    rw [hcutA, hcutB,
      agree_signedExcess_level hκA f.h n
        ⟨by simp only [copyCut, clock_cutParameter]; exact_mod_cast hiA1,
          by simp only [copyCut, clock_cutParameter]; exact hiA2⟩
        ⟨by linarith, by linarith⟩,
      agree_signedExcess_level hκB f.h n
        ⟨by linarith, by linarith⟩
        ⟨by simp only [copyCut, clock_cutParameter]; exact_mod_cast hiB1,
          by simp only [copyCut, clock_cutParameter]; exact hiB2⟩]

/-- The signed trip of the merged world `mergeWorld R x y` equals that of `x`, for a world `x` in
which both copy walks
track their nominal lines, and a region `R` containing the radius-`11` tubes of the two windows. -/
theorem tripValue_mergeWorld_eq (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (cA cB : RoadCopy
Λ)
    (o : Plane) (i i' : ℤ) (R : Set Plane)
    (hR : copyTube g n cA (min (i : ℝ) (copyParameterAt g n cA o - 1) - 1)
        (max (i : ℝ) (copyParameterAt g n cA o + 1) + 1) ∪
      copyTube g n cB (min (i' : ℝ) (copyParameterAt g n cB o - 1) - 1)
        (max (i' : ℝ) (copyParameterAt g n cB o + 1) + 1) ⊆ R)
    (x y : World π.U Λ)
    (htrackA : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π cA x) u -
      (1 / (n : ℝ)) • toPlane cA.shift - (copyWalk π cA x).val.2 u • copyDirection g cA)‖ ≤
          (g.s : ℝ)
      / 1000)
    (htrackB : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π cB x) u -
      (1 / (n : ℝ)) • toPlane cB.shift - (copyWalk π cB x).val.2 u • copyDirection g cB)‖ ≤
          (g.s : ℝ)
      / 1000) :
    tripValue π cA cB o i i' (mergeWorld R x y) = tripValue π cA cB o i i' x := by
  have hAB : ∀ (t : ℝ) (j : ℤ), min (j : ℝ) (t - 1) - 1 < max (j : ℝ) (t + 1) + 1 := by
    intro t j
    have := min_le_left (j : ℝ) (t - 1)
    have := le_max_left (j : ℝ) (t + 1)
    linarith
  obtain ⟨κA, hκA⟩ := copyWalk_windowAgree_of_subset hn π cA (hAB _ i) R
    (fun z hz => hR (Or.inl hz)) x y htrackA
  obtain ⟨κB, hκB⟩ := copyWalk_windowAgree_of_subset hn π cB (hAB _ i') R
    (fun z hz => hR (Or.inr hz)) x y htrackB
  have hm1 : ∀ (t : ℝ) (j : ℤ), min (j : ℝ) (t - 1) - 1 ≤ t - 1 := by
    intro t j
    have := min_le_right (j : ℝ) (t - 1)
    linarith
  have hm2 : ∀ (t : ℝ) (j : ℤ), t + 1 < max (j : ℝ) (t + 1) + 1 := by
    intro t j
    have := le_max_right (j : ℝ) (t + 1)
    linarith
  have hm3 : ∀ (t : ℝ) (j : ℤ), min (j : ℝ) (t - 1) - 1 ≤ j := by
    intro t j
    have := min_le_left (j : ℝ) (t - 1)
    linarith
  have hm4 : ∀ (t : ℝ) (j : ℤ), (j : ℝ) < max (j : ℝ) (t + 1) + 1 := by
    intro t j
    have := le_max_left (j : ℝ) (t + 1)
    linarith
  exact tripValue_eq_of_agree π cA cB o i i' hκA hκB (hm1 _ _) (hm2 _ _) (hm3 _ _) (hm4 _ _)
    (hm1 _ _) (hm2 _ _) (hm3 _ _) (hm4 _ _)

end AhlbergHoffman.Strict.Improvement.CrossingTripLocal
