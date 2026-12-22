/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ACIntegral
public import LeanPool.LiYau.Vector.EnvelopeAC

/-! # Integral upper gradient inequality inside a coordinate patch -/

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
variable {σ : ℝ → ℝ} {a b : ℝ}

theorem ACPath.chart (h : ACPath V γ σ a b) {d : ℕ} {φ : X → EuclideanSpace ℝ (Fin d)}
    (c : CMDiff ∞ φ) (k : IsCompact K) (m : K.Nonempty)
    (t : IsCompact T) (s : T ⊆ interior K) (i : InjOn φ K)
    (l : ∀ x ∈ K, ∀ y ∈ K, ∀ j, ‖push φ (V j) x - push φ (V j) y‖ ≤ L j * ‖φ x - φ y‖)
    (j : MapsTo γ (Icc a b) T) (q : Continuous f) (p : Contact V f) :
    f (γ a) - f (γ b) ≤ ∫ t in a..b, σ t := by
  let R := ∫ t in a..b, σ t
  by_contra! e
  obtain ⟨r,pr,hr⟩ := exists_between (show 0 < (f (γ a) - f (γ b) - R) / (2 + |R|)
    from div_pos (sub_pos.mpr e) (by positivity))
  rw [lt_div_iff₀ (by positivity : 0 < 2+|R|)] at hr
  obtain ⟨n,A,H,M,B,G⟩ := branch_approx c k m t s i l q p pr
  let F := fun t => branch f (cost φ) n (γ t) (A (γ t))
  have C : AbsolutelyContinuousOnInterval F a b :=
    envelope_ac k c.continuous f H M i (by
      rw [uIcc_of_le h.ordered]
      exact fun _ ht => interior_subset (s (j ht))) (h.ac d φ c)
  have w : 0 < 1+r := by linarith
  have P : F a / (1+r) - F b / (1+r) ≤ R := by
    refine h.compare (g:=fun t => F t / (1+r)) ?_ ?_
    · simpa only [div_eq_inv_mul] using (C.const_mul (1+r)⁻¹)
    intro z hz
    refine ⟨scaled φ f n (1+r) (A (γ z)),scaled_smooth c f n _ _,
      (G _ (j hz) _ (H _) (M _)).le,?_⟩
    filter_upwards with v
    change F z / (1+r) - F z / (1+r) ≤ F v / (1+r) - branch f (cost φ) n (γ v) (A (γ z)) / (1+r)
    rw [sub_self]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (M _ (H _)) w.le)
  rw [← sub_div,div_le_iff₀ w] at P
  have left : |F a - f (γ a)| ≤ r := B _ (j (left_mem_Icc.mpr h.ordered))
  have right : |F b - f (γ b)| ≤ r := B _ (j (right_mem_Icc.mpr h.ordered))
  linarith [abs_le.mp left,abs_le.mp right,mul_le_mul_of_nonneg_left (le_abs_self R) pr.le]

end VectorForm
end
end LiYau
