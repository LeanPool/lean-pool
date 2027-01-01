/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Graph.Cover

/-! # Uniform linear growth of a finite metric graph -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace MetricGraph
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

variable {ι : Type*} {a b c d : ℝ}
namespace Network
variable (G : Network ι X) {i j : ι}

variable [MeasurableSpace X] [BorelSpace X]
local notation "ℓ" => (μH[1] : Measure X)

theorem piece (i : ι) (a b : ℝ) :
    ℓ ((G.edge i).γ '' Icc a b) ≤ ENNReal.ofReal (b-a) := by
  simpa [Real.volume_Icc] using
    (G.edge i).lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) (Icc a b)

theorem ends_bound (i : ι) (p : 0 < r) : ℓ (G.ends i r) ≤ ENNReal.ofReal (2*r) := by
  refine (measure_union_le _ _).trans ((add_le_add (G.piece i _ _) (G.piece i _ _)).trans ?_)
  rw [sub_zero,sub_sub_cancel,two_mul,ENNReal.ofReal_add p.le p.le]

variable [Fintype ι]
include G

theorem volume (x : X) (p : 0 < r) :
    ℓ (ball x r) ≤ ENNReal.ofReal (2*((Fintype.card ι : ℝ)+1)*r) := by
  obtain ⟨i,s,b⟩ := G.cover_ball x r
  refine (measure_mono (ball_subset_closedBall.trans b)).trans
    ((measure_union_le _ _).trans ((add_le_add (G.piece i _ _) ((measure_iUnion_le _).trans
      (tsum_le_tsum (fun j => G.ends_bound j p)))).trans ?_))
  rw [show s + r - (s-r) = 2*r by ring,tsum_fintype,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

omit [Fintype ι] in
theorem locally_finite [Finite ι] : IsLocallyFiniteMeasure ℓ := by
  let := Fintype.ofFinite ι
  constructor
  intro x
  exact ⟨ball x 1,ball_mem_nhds x one_pos,(G.volume x one_pos).trans_lt ENNReal.ofReal_lt_top⟩

end Network
end MetricGraph
end
end LiYau
