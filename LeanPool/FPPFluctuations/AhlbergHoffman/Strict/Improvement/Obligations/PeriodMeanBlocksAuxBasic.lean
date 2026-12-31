/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkClockTrackingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeInterpolationAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.OccurrenceCost
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Positions

/-!
# Deterministic helpers for the period mean of the concatenated road

Source: Part V, Section 9.5. For one realization of the road `Γ` that concatenates the block walks
`W m`:

* the nominal clock of a block walk stays strictly below its final level before the last occurrence
  (`walkClock_lt_end`); hence the first cut of the level `T m / D` is the start `e m` of the block
  `m`
  (`cutParameter_blocks`);
* the forward excess of the occurrence interval between the starts of two blocks is the excess of
the block walk
  (`forwardExcess_of_walk`), and the forward excess over the chain of blocks is the sum over the
  blocks
  (`forwardExcess_chain`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- Before its last occurrence the nominal clock of a block walk stays strictly below its final
level.
-/
theorem walkClock_lt_end (g : RoadGeometry f) (n : ℕ+) (t u : ℝ) (w : AnyWalk)
    (htu : t + (g.s : ℝ) ≤ u) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < (w.length : ℝ)) :
    walkClock g n t u w y < u := by
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hL : (0 : ℝ) < w.length := hy0.trans_lt hy
  rw [← WalkClockTrackingAux.clock_eq_walkClock]
  unfold WalkClockTrackingAux.clock
  have hF := WalkClockTrackingAux.abscissa_continuous g n w
  have hm := WalkClockTrackingAux.running_mono (L := (w.length : ℝ)) hF
  have h0 : (0 : ℝ) ∈ Icc 0 (w.length : ℝ) := ⟨le_rfl, hL.le⟩
  have hl : (w.length : ℝ) ∈ Icc 0 (w.length : ℝ) := ⟨hL.le, le_rfl⟩
  have hy' : y ∈ Icc 0 (w.length : ℝ) := ⟨hy0, hy.le⟩
  have hr : (WalkClockTrackingAux.running (WalkClockTrackingAux.abscissa g n w) y -
        WalkClockTrackingAux.running (WalkClockTrackingAux.abscissa g n w) 0) /
      (WalkClockTrackingAux.running (WalkClockTrackingAux.abscissa g n w) (w.length : ℝ) -
        WalkClockTrackingAux.running (WalkClockTrackingAux.abscissa g n w) 0) ≤ 1 :=
    div_le_one_of_le₀ (sub_le_sub_right (hm hy' hl hy.le) _) (sub_nonneg.2 (hm h0 hl hL.le))
  have hv : y / (w.length : ℝ) < 1 := (div_lt_one hL).2 hy
  have ha : 0 ≤ u - t - g.s := by linarith only [htu]
  have h1 := mul_le_mul_of_nonneg_left hr ha
  have h2 := mul_lt_mul_of_pos_left hv hs
  linarith only [h1, h2]

/-- The first cut of the level `T m / D` is the start `e m` of the block `m`, for a road that
concatenates the block
walks `W m` (the clock of the block `m` is the nominal clock divided by `D`). -/
theorem cutParameter_blocks (g : RoadGeometry f) (n : ℕ+) (D : ℝ) (hD : 0 < D) (Γ :
ParametrizedWalk)
    (T : ℤ → ℤ) (W : ℤ → AnyWalk) (e : ℤ → ℤ)
    (he : ∀ m, e (m + 1) = e m + (W m).length)
    (hT : ∀ m, (T m : ℝ) + g.s ≤ T (m + 1))
    (hclock : ∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ (W m).length →
      Γ.val.2 ((e m : ℝ) + y) = walkClock g n (T m : ℝ) (T (m + 1) : ℝ) (W m) y / D)
    (m : ℤ) : cutParameter Γ ((T m : ℝ) / D) = e m := by
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hstart : ∀ m, Γ.val.2 (e m : ℝ) = (T m : ℝ) / D := by
    intro m
    have := hclock m 0 le_rfl (Nat.cast_nonneg _)
    rwa [add_zero, walkClock_zero] at this
  apply le_antisymm
  · exact (Roads.cutParameter_le_iff Γ _ _).2 (hstart m).ge
  · by_contra hcon
    have hlt : cutParameter Γ ((T m : ℝ) / D) < e m := lt_of_not_ge hcon
    have hc := Roads.clock_cutParameter Γ ((T m : ℝ) / D)
    have hprev : (T (m - 1) : ℝ) / D < (T m : ℝ) / D := by
      have := hT (m - 1)
      rw [sub_add_cancel] at this
      exact div_lt_div_of_pos_right (by linarith only [this, hs]) hD
    by_cases hge : (e (m - 1) : ℝ) ≤ cutParameter Γ ((T m : ℝ) / D)
    · have hem := he (m - 1)
      rw [sub_add_cancel] at hem
      have hy : cutParameter Γ ((T m : ℝ) / D) - e (m - 1) < ((W (m - 1)).length : ℝ) := by
        have : (e m : ℝ) = e (m - 1) + (W (m - 1)).length := by exact_mod_cast hem
        linarith only [hlt, this]
      have hck := hclock (m - 1) (cutParameter Γ ((T m : ℝ) / D) - e (m - 1))
        (by linarith only [hge]) hy.le
      rw [add_sub_cancel, hc] at hck
      simp only [sub_add_cancel] at hck
      have hlt' := walkClock_lt_end g n (T (m - 1) : ℝ) (T (m - 1 + 1) : ℝ) (W (m - 1))
        (hT (m - 1)) (by linarith only [hge]) hy
      rw [sub_add_cancel] at hlt'
      have := div_lt_div_of_pos_right hlt' hD
      linarith only [hck, this]
    · have hle : Γ.val.2 (cutParameter Γ ((T m : ℝ) / D)) ≤ Γ.val.2 (e (m - 1) : ℝ) :=
        Γ.property.2.1 (le_of_not_ge hge)
      rw [hc, hstart] at hle
      linarith only [hle, hprev]

/-- The forward excess between the starts of a block of a road that traverses the walk `w` from the
occurrence `a`
is the excess of `w`. -/
theorem forwardExcess_of_walk (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (w : AnyWalk) (a : ℤ) (hv : ∀ i : ℕ, i ≤ w.length → p.val.1 (a + (i : ℤ)) = w.2.2.getVert i) :
    forwardExcess h n ω p (a : ℝ) ((a + (w.length : ℤ) : ℤ) : ℝ) = AnyWalk.excess h n ω w := by
  have hcost : fractionalOccurrenceCost ω p (a : ℝ) ((a + (w.length : ℤ) : ℤ) : ℝ) =
      (walkCost ω w.2.2 : ℝ) := by
    have h1 := Roads.sum_overlap_int
      (fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) (a := a) (b := a +
          w.length)
      (by omega)
    unfold fractionalOccurrenceCost
    rw [Int.floor_intCast, Int.ceil_intCast]
    change (∑ k ∈ Finset.Icc a (a + (w.length : ℤ)), Roads.occurrenceOverlap (a : ℝ)
      ((a + (w.length : ℤ) : ℤ) : ℝ) k * (ω ⟨s(p.val.1 k, p.val.1 (k + 1)),
          p.property.1 k⟩ : ℝ)) = _
    rw [h1, Roads.walkCost_eq_sum_getVert]
    have himg : Finset.Ico a (a + (w.length : ℤ)) =
        (Finset.range w.length).image (fun i : ℕ => a + (i : ℤ)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hk
        exact ⟨(k - a).toNat, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [himg, Finset.sum_image (fun i _ j _ hij => by simpa using hij),
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (ω ⟨s(p.val.1 (a + (i : ℤ)), p.val.1 (a + (i : ℤ) +
          1)),
        p.property.1 (a + (i : ℤ))⟩ : ℝ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) < w.length := j.isLt
    have e0 := hv j hj.le
    have e1 : p.val.1 (a + (j : ℤ) + 1) = w.2.2.getVert (j + 1) := by
      have := hv ((j : ℕ) + 1) (by omega)
      rw [← this]
      rw [show a + (j : ℤ) + 1 = a + (((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring]
    exact congrArg (fun e : Edge => (ω e : ℝ)) (Subtype.ext (by simp only [e0, e1]))
  have hdisp : walkPoint p ((a + (w.length : ℤ) : ℤ) : ℝ) - walkPoint p (a : ℝ) =
      toPlane w.2.1 - toPlane w.1 := by
    rw [Roads.walkPoint_int, Roads.walkPoint_int]
    have e0 := hv 0 (Nat.zero_le _)
    have e1 := hv w.length le_rfl
    simp only [Nat.cast_zero, add_zero] at e0
    have e2 : w.2.2.getVert w.length = w.2.1 := SimpleGraph.Walk.getVert_length w.2.2
    have e3 : w.2.2.getVert 0 = w.1 := SimpleGraph.Walk.getVert_zero w.2.2
    rw [e0, e1, e2, e3]
  unfold forwardExcess AnyWalk.excess walkExcess
  rw [hcost, hdisp]

/-- The forward excess over a chain of occurrence points is the sum over the links. -/
theorem forwardExcess_chain (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (e : ℕ → ℝ) (he : ∀ m, e m ≤ e (m + 1)) (M : ℕ) :
    forwardExcess h n ω p (e 0) (e M) =
      ∑ m ∈ Finset.range M, forwardExcess h n ω p (e m) (e (m + 1)) := by
  have hmono : Monotone e := monotone_nat_of_le_succ he
  induction M with
  | zero =>
    have := GaugeInterpolationAux.forwardExcess_add h n ω p (le_refl (e 0)) (le_refl (e 0))
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith only [this]
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (GaugeInterpolationAux.forwardExcess_add h n ω p (hmono (Nat.zero_le M)) (he M)).symm

end AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux
