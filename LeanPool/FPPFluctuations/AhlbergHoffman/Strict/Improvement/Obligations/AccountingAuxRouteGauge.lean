/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxRouteWalk

/-!
# The corrected cost between two occurrences is bounded by period sums

Source: Part V, Section 7.2 ("by (4.8) the absolute values of the two extra intervals are bounded by
the
appropriate full-period sums, even if a cut falls in a pause"). For two occurrences `u, u'` of one
copy whose nominal levels
lie in `[lo, hi]`, `|C(u, u')| ≤ ∑_{⌊lo⌋ ≤ j ≤ ⌊hi⌋} |C_j|`, with `C_j` the corrected period cost
(`periodSlope`).

* `gaugeAt_copyCut`: the gauge at the first cut of level `i` is the marked gauge `ψ_i`.
* `correctedCost_copyCut_right`: for `u` in the marked period `i`, `C(u, cut_{i+1}) = (i + 1 - t)
C_i`.
* `abs_correctedCost_le_sum`: the bound, by induction on the number of marked periods between `u`
and `u'`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

namespace RouteProof

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem forwardExcess_self' (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a :
  ℝ) :
    forwardExcess h n ω p a a = 0 := by
  rw [forwardExcess_eq_sub h n ω p le_rfl]
  ring

/-- The gauge at the first cut of level `i` is the marked gauge. -/
theorem gaugeAt_copyCut (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (i : ℤ) :
    gaugeAt π c x (copyCut π c x (i : ℝ)) = markedGauge π c x i := by
  have hclock : (copyWalk π c x).val.2 (copyCut π c x (i : ℝ)) = (i : ℝ) := by
    unfold copyCut
    exact Roads.clock_cutParameter _ _
  unfold gaugeAt
  simp only [hclock, Int.floor_intCast, sub_self, zero_mul, sub_zero]
  rw [forwardExcess_self']
  ring

/-- For `u` in the marked period `i`, the corrected cost from `u` to the cut of level `i + 1` is `(i
+ 1 - t) C_i`.
-/
theorem correctedCost_copyCut_right (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {i : ℤ}
  {u : ℝ}
    (hu : ⌊(copyWalk π c x).val.2 u⌋ = i) :
    correctedCost π c x u (copyCut π c x ((i + 1 : ℤ) : ℝ)) =
      ((i : ℝ) + 1 - (copyWalk π c x).val.2 u) * periodSlope π c x i := by
  set v := copyCut π c x ((i + 1 : ℤ) : ℝ) with hv
  set ci := copyCut π c x (i : ℝ) with hci
  have hci_le : ci ≤ u := GaugeInterpolationAux.copyCut_le_of_floor_eq π c x hu
  have hci_v : ci ≤ v := by
    rw [hci, hv]
    unfold copyCut
    exact Roads.monotone_cutParameter _ (by push_cast; linarith)
  have hu_v : u ≤ v := by
    by_contra hlt
    push Not at hlt
    have h1 : (copyWalk π c x).val.2 v ≤ (copyWalk π c x).val.2 u :=
        (copyWalk π c x).property.2.1 hlt.le
    have h2 : (copyWalk π c x).val.2 v = ((i + 1 : ℤ) : ℝ) := by
      rw [hv]
      unfold copyCut
      exact Roads.clock_cutParameter _ _
    have h3 : (copyWalk π c x).val.2 u < (i : ℝ) + 1 := by
      have := Int.lt_floor_add_one ((copyWalk π c x).val.2 u)
      rwa [hu] at this
    rw [h2] at h1
    push_cast at h1
    linarith
  have hψv : gaugeAt π c x v = markedGauge π c x (i + 1) := gaugeAt_copyCut π c x (i + 1)
  have hψu := GaugeInterpolationAux.gaugeAt_eq π c x hu
  have hper : periodSlope π c x i =
      forwardExcess f.h n x.1 (copyWalk π c x) ci v - markedGauge π c x (i + 1) + markedGauge π c x
        i := by
    unfold periodSlope copyForward
    simp only [Nat.cast_one, hv, hci, Int.cast_add, Int.cast_one]
  have e1 := forwardExcess_eq_sub f.h n x.1 (copyWalk π c x) hci_le
  have e2 := forwardExcess_eq_sub f.h n x.1 (copyWalk π c x) hci_v
  have e3 := signedExcess_eq_sub f.h n x.1 (copyWalk π c x) u v
  unfold correctedCost
  rw [e3, hψv, hψu, e1]
  rw [hper, e2]
  ring

/-- The corrected cost is additive. -/
theorem correctedCost_add (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (u v w : ℝ) :
    correctedCost π c x u v + correctedCost π c x v w = correctedCost π c x u w := by
  unfold correctedCost
  rw [← signedExcess_add f.h n x.1 (copyWalk π c x) u v w]
  ring

theorem correctedCost_swap (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (u v : ℝ) :
    correctedCost π c x u v = -correctedCost π c x v u := by
  unfold correctedCost
  rw [signedExcess_swap f.h n x.1 (copyWalk π c x) u v]
  ring

/-- The corrected cost between ordered occurrences is bounded by the sum of the corrected period
costs of the marked
periods in between. -/
theorem abs_correctedCost_le_aux (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (N : ℕ) :
    ∀ u u' : ℝ, u ≤ u' → (⌊(copyWalk π c x).val.2 u'⌋ - ⌊(copyWalk π c x).val.2 u⌋).toNat = N →
      |correctedCost π c x u u'| ≤
        ∑ j ∈ Finset.Icc ⌊(copyWalk π c x).val.2 u⌋ ⌊(copyWalk π c x).val.2 u'⌋, |periodSlope π c x
            j|
        := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u u' huu hN
    set i := ⌊(copyWalk π c x).val.2 u⌋ with hi
    set i' := ⌊(copyWalk π c x).val.2 u'⌋ with hi'
    have hii' : i ≤ i' := Int.floor_mono ((copyWalk π c x).property.2.1 huu)
    have hlu : (i : ℝ) ≤ (copyWalk π c x).val.2 u := Int.floor_le _
    have hul : (copyWalk π c x).val.2 u < (i : ℝ) + 1 := Int.lt_floor_add_one _
    rcases eq_or_lt_of_le hii' with heq | hlt
    · -- both occurrences in the marked period `i`
      have hu : ⌊(copyWalk π c x).val.2 u⌋ = i := rfl
      have hu' : ⌊(copyWalk π c x).val.2 u'⌋ = i := heq.symm
      rw [GaugeInterpolationAux.correctedCost_eq π c x hu hu', ← heq, Finset.Icc_self,
        Finset.sum_singleton, abs_mul]
      have h1 : (i : ℝ) ≤ (copyWalk π c x).val.2 u' := by
        have := Int.floor_le ((copyWalk π c x).val.2 u')
        rwa [← hi', ← heq] at this
      have h2 : (copyWalk π c x).val.2 u' < (i : ℝ) + 1 := by
        have := Int.lt_floor_add_one ((copyWalk π c x).val.2 u')
        rwa [← hi', ← heq] at this
      have : |(copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      calc |(copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u| * |periodSlope π c x i|
          ≤ 1 * |periodSlope π c x i| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = |periodSlope π c x i| := one_mul _
    · set v := copyCut π c x ((i + 1 : ℤ) : ℝ) with hv
      have hu : ⌊(copyWalk π c x).val.2 u⌋ = i := rfl
      have hclv : (copyWalk π c x).val.2 v = ((i + 1 : ℤ) : ℝ) := by
        rw [hv]
        unfold copyCut
        exact Roads.clock_cutParameter _ _
      have hu_v : u ≤ v := by
        by_contra hlt'
        push Not at hlt'
        have h1 : (copyWalk π c x).val.2 v ≤ (copyWalk π c x).val.2 u :=
            (copyWalk π c x).property.2.1 hlt'.le
        rw [hclv] at h1
        push_cast at h1
        linarith
      have hv_u' : v ≤ u' := by
        rw [hv]
        unfold copyCut
        rw [Roads.cutParameter_le_iff]
        have : (i' : ℝ) ≤ (copyWalk π c x).val.2 u' := Int.floor_le _
        have h3 : ((i + 1 : ℤ) : ℝ) ≤ (i' : ℝ) := by exact_mod_cast hlt
        linarith
      have hfv : ⌊(copyWalk π c x).val.2 v⌋ = i + 1 := by
        rw [hclv, Int.floor_intCast]
      have hN' : (⌊(copyWalk π c x).val.2 u'⌋ - ⌊(copyWalk π c x).val.2 v⌋).toNat < N := by
        rw [hfv, ← hi']
        omega
      have hrest := ih _ hN' v u' hv_u' rfl
      rw [hfv] at hrest
      have hsplit := correctedCost_add π c x u v u'
      have hleft := correctedCost_copyCut_right π c x (u := u) hu
      have hrange : Finset.Icc i i' = insert i (Finset.Icc (i + 1) i') := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      rw [← hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ hrest)
      rw [← hv] at hleft
      rw [hleft, abs_mul]
      have : |(i : ℝ) + 1 - (copyWalk π c x).val.2 u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      calc |(i : ℝ) + 1 - (copyWalk π c x).val.2 u| * |periodSlope π c x i|
          ≤ 1 * |periodSlope π c x i| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = |periodSlope π c x i| := one_mul _

/-- `|C(u, u')| ≤ ∑_{⌊lo⌋ ≤ j ≤ ⌊hi⌋} |C_j|` if the nominal levels of `u, u'` lie in `[lo, hi]`. -/
theorem abs_correctedCost_le_sum (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {u u' lo hi
: ℝ}
    (hu₁ : lo ≤ (copyWalk π c x).val.2 u) (hu₂ : (copyWalk π c x).val.2 u ≤ hi)
    (hu'₁ : lo ≤ (copyWalk π c x).val.2 u') (hu'₂ : (copyWalk π c x).val.2 u' ≤ hi) :
    |correctedCost π c x u u'| ≤ ∑ j ∈ Finset.Icc ⌊lo⌋ ⌊hi⌋, |periodSlope π c x j| := by
  have key : ∀ u u' : ℝ, u ≤ u' → lo ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u' ≤ hi →
      |correctedCost π c x u u'| ≤ ∑ j ∈ Finset.Icc ⌊lo⌋ ⌊hi⌋, |periodSlope π c x j| := by
    intro u u' huu h1 h2
    refine (abs_correctedCost_le_aux π c x _ u u' huu rfl).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨(Int.floor_mono h1).trans hj.1, hj.2.trans (Int.floor_mono h2)⟩
  rcases le_total u u' with huu | huu
  · exact key u u' huu hu₁ hu'₂
  · rw [correctedCost_swap, abs_neg]
    exact key u' u huu hu'₁ hu₂

end RouteProof

end AhlbergHoffman.Strict.Improvement.AccountingAux
