/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Approx
public import LeanPool.LiYau.Vector.Control
public import LeanPool.LiYau.RightComparison

/-! # Forward comparison along subunit arcs in a coordinate neighborhood -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
open LiYau.Envelope
variable {K T : Set X} {L : ι → ℝ} {γ : ℝ → X} {u w : ℝ}

theorem strict_lower (c : horizontalPair V f f x < 1) (j : (∑ i, a i ^ 2) ≤ 1) :
    -1 < ∑ i, a i * horizontal (V i) f x := by
  have g : ∑ i, horizontal (V i) f x ^ 2 < 1 := by simpa only [sq,horizontalPair] using c
  have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
    (fun i => horizontal (V i) f x)).trans_lt ((mul_le_of_le_one_left
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) j).trans_lt g)
  nlinarith

theorem arc_chart (c : CMDiff ∞ φ) (k : IsCompact K) (m : K.Nonempty)
    (t : IsCompact T) (s : T ⊆ interior K) (i : InjOn φ K)
    (l : ∀ x ∈ K, ∀ y ∈ K, ∀ j, ‖push φ (V j) x - push φ (V j) y‖ ≤ L j * ‖φ x - φ y‖)
    (b : Continuous f) (p : Contact V f) (e : u ≤ w)
    (j : ContinuousOn γ (Icc u w)) (h : MapsTo γ (Icc u w) T)
    (d : ∀ v ∈ Ico u w, ∃ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 ∧ Velocity V γ v a) :
    f (γ u) - f (γ w) ≤ w-u := by
  by_contra! R
  obtain ⟨r,pr,hr⟩ := exists_between (show 0 < (f (γ u) - f (γ w) - (w-u)) / (2 + (w-u))
    from div_pos (by linarith) (by linarith))
  rw [lt_div_iff₀ (by linarith : 0 < 2+(w-u))] at hr
  obtain ⟨n,A,H,M,B,G⟩ := branch_approx c k m t s i l b p pr
  let F := fun z => branch f (cost φ) n z (A z)
  have C : Continuous F := continuous_max k (branch_continuous b (cost_cont c.continuous) n) H M
  have q : F (γ u) / (1+r) + 1*u ≤ F (γ w) / (1+r) + 1*w := by
    refine compare_right e ((C.div_const _).comp_continuousOn j) ?_
    intro z hz
    obtain ⟨a,ha,v⟩ := d z hz
    let y := A (γ z)
    have g := G _ (h (Ico_subset_Icc_self hz)) _ (H _) (M _)
    have y' := right_gain (strict_lower g ha) (v.apply (scaled_smooth c f n y (1+r)))
    filter_upwards [y'] with z' hz'
    exact hz'.trans_le (add_le_add_left
      (div_le_div_of_nonneg_right (M (γ z') (H (γ z))) (by linarith : 0 ≤ 1+r)) _)
  have left : |F (γ u) - f (γ u)| ≤ r := B _ (h (left_mem_Icc.mpr e))
  have right : |F (γ w) - f (γ w)| ≤ r := B _ (h (right_mem_Icc.mpr e))
  field_simp at q
  linarith [abs_le.mp left,abs_le.mp right]

end VectorForm
end
end LiYau
