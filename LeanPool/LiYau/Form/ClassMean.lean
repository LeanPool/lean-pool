/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassCompare

/-! # Comparison of earlier local mass with a single later value -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b t ε : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}
  {I : Set ℝ} {v vt : ℝ → X → ℝ}
open IsDirichlet
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]
  [μ.IsOpenPosMeasure] (h : D.IsDirichlet) {p : ℝ → X → X → ℝ} (K : h.Kernel p)
  {B H : Set X} {r : ℝ} {x : X}

include K in
theorem SmoothPatch.mean_at (q : D.SmoothPatch (Icc a b) U f) (o : IsOpen U)
    (ab : a < b) (k : IsCompact H) (i : H ⊆ U)
    (hr : 0 < r) (j : ball x r ⊆ H)
    (z : MeasurableSet B) (w : B ⊆ U) (l : μ B < ⊤)
    (e : D.Matches U (f b) (v b)) (c : ContinuousAt (v b) x)
    (aε : 0 ≤ ε) (u : ∀ s ∈ Ioc 0 (b - a), ∀ y ∈ ball x r, ∀ z ∉ H, p s y z ≤ ε)
    (d : ∀ y ∈ ball x r, ∀ z ∈ B, 2 * ε ≤ p (b - a) y z) :
    ε * (∫ y in B, D.j (f a) y ∂μ) ≤ v b x := by
  by_contra! contra
  obtain ⟨L,hL,h'⟩ := exists_between contra
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds x hr) (c.preimage_mem_nhds (gt_mem_nhds hL)))
  have i' : ball x δ ⊆ ball x r := sub.trans inter_subset_left
  have m : μ (ball x δ) < ⊤ := (measure_mono (i'.trans j)).trans_lt k.measure_lt_top
  have n := q.mean_bound h K o ab k i measurableSet_ball (i'.trans j) m z w l aε
    (fun s hs y hy => u s hs y (i' hy)) (fun y hy => d y (i' hy)) (L:=L) (by
      filter_upwards [(ae_restrict_iff' o.measurableSet).mp e] with y hy hy'
      rw [hy (i (j (i' hy')))]
      exact le_of_lt (show v b y < L from (sub hy').2))
  rw [mul_assoc] at n
  exact h'.not_ge (le_of_mul_le_mul_left n (ENNReal.toReal_pos (measure_ball_pos μ x hδ).ne' m.ne))

end
end LiYau.FormData
