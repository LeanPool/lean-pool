/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.PackedEnvelope
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkMax.WindowMax
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.PackedWindows

/-! Exact lattice coordinates and the anchor constraint within a time block. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem packedHitTail_time_round (ε : TASEP.Positive) (d : ℕ) :
    ⌊(ε.val * (d : ℝ)) / ε.val⌋.toNat = d := by
  rw [mul_comm, mul_div_cancel_right₀ _ ε.property.ne', Int.floor_natCast, Int.toNat_natCast]

/-- The number of available steps in the packed hitting window of length `N + 1`. -/
noncomputable def packedHitTailPrefix (ε : TASEP.Positive) (n N : ℕ) : ℕ :=
  min n ⌊((N : ℝ) + 1) / ε.val⌋₊

/-- The maximum walk excursion in the packed hitting window, in rescaled height units. -/
noncomputable def packedHitTailWindow (ε : TASEP.Positive) {n : ℕ} (N : ℕ)
    (w : Fin n → ℕ) : ℝ :=
  Real.sqrt ε.val * geometricWalkMaximum
    (fun j : Fin (packedHitTailPrefix ε n N) => w (Fin.castLE (min_le_left ..) j))

theorem packedHitTail_prefix_length (ε : TASEP.Positive) (hε : ε.val ≤ 1) (n N : ℕ) :
    ε.val * ((packedHitTailPrefix ε n N : ℝ) + 1) ≤ (N : ℝ) + 2 := by
  have hn : 0 ≤ ((N : ℝ) + 1) / ε.val := div_nonneg (by positivity) ε.property.le
  have hf : (packedHitTailPrefix ε n N : ℝ) ≤ ((N : ℝ) + 1) / ε.val :=
    (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le hn)
  have hc := (le_div_iff₀ ε.property).mp hf
  linarith only [hc, hε]

private theorem packedHitTail_prefix_walk {n m : ℕ} (hm : m ≤ n) (w : Fin n → ℕ)
    {d : ℕ} (hd : d ≤ m) :
    geometricWalk w d = geometricWalk (fun j : Fin m => w (Fin.castLE hm j)) d := by
  let f (i : ℕ) := if hi : i < n then
    (if i < d then centeredStep (w ⟨i, hi⟩) else 0) else 0
  have hf (l : ℕ) (hl : d ≤ l) (hln : l ≤ n) :
      geometricWalk (fun j : Fin l => w (Fin.castLE hln j)) d = ∑ i ∈ Finset.range d, f i := by
    unfold geometricWalk
    calc
      _ = ∑ i ∈ Finset.range l, f i := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        simp [f, j.isLt.trans_le hln, Fin.castLE]
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.range_mono hl)
        intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        simp [f, not_lt.mpr hi]
  exact (hf n (hd.trans hm) le_rfl).trans (hf m hd hm).symm

theorem packedHitTail_window_nonneg (ε : TASEP.Positive) {n : ℕ} (N : ℕ)
    (w : Fin n → ℕ) : 0 ≤ packedHitTailWindow ε N w :=
  mul_nonneg (Real.sqrt_nonneg _) (geometricWalkMaximum_nonneg _)

theorem packedHitTail_block_anchor {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (hε : Real.sqrt ε.val ≤ 1)
    (z : ℝ) (w : Fin (TASEP.packedSites h ε).card → ℕ) {S β B : ℝ} (N : ℕ)
    (hh : packedFirstHit h ε z w = some (S, β)) (hβ : β ≤ B)
    (hN : S < (N : ℝ) + 1) :
    z ≤ B + 1 + packedHitTailWindow ε N w := by
  obtain ⟨d, rfl, he, _⟩ := packedHitTail_success h ε z w hh
  have hd : d.val ≤ packedHitTailPrefix ε (TASEP.packedSites h ε).card N := by
    apply le_min d.isLt.le
    apply Nat.le_floor
    exact (le_div_iff₀ ε.property).mpr (by linarith only [hN])
  have hw : geometricWalk w d.val ≤ geometricWalkMaximum
      (fun j : Fin (packedHitTailPrefix ε (TASEP.packedSites h ε).card N) =>
        w (Fin.castLE (min_le_left ..) j)) := by
    rw [packedHitTail_prefix_walk (min_le_left ..) w hd]
    exact (le_abs_self _).trans (le_geometricWalkMaximum_iff.mpr ⟨⟨d.val, by omega⟩, le_rfl⟩)
  have hround := Int.sub_floor_div_mul_lt z (Real.sqrt_pos.2 ε.property)
  have hm := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg ε.val)
  unfold packedHitTailWindow
  linarith only [hround, hm, he, hε, hβ]

end KPZDirectedLandscape.KPZFixedPoint
