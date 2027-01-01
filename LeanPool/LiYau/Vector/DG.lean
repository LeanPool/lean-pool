/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Backward
public import LeanPool.LiYau.Vector.Projection

/-! # The Danielli–Garofalo interior estimate implies both backward estimates -/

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
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}

/-- The fixed radius ratio used in the local De Giorgi estimates. -/
def dgScale := 4 * √(2:ℝ)

theorem dgScale_one : 1 ≤ dgScale := by
  unfold dgScale
  nlinarith [sqrt_nonneg (2:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- The nonnegative-solution input (DG-interior), orders zero and one together.
In the manuscript this estimate on each patch is obtained from Danielli and
Garofalo (2008), Theorem 1.1, by the reductions in Appendix DG. -/
def InteriorEstimate (V : ι → Field I X) (A : ι → X → ℝ) (K : Set X) (r C : ℝ) : Prop :=
  ∀ y ∈ K, ∀ t R : ℝ, 0 < R → R ≤ r → ∀ u : ℝ → X → ℝ,
    Caloric V A u (cyl t y (2*R)) → (∀ q ∈ cyl t y (2*R), 0 ≤ u q.1 q.2) →
    ∀ s ∈ Ioo (t - R^2/4) (t - R^2/16),
      u s y + R * (∑ i, |horizontal (V i) (u s) y|) ≤ C * u t y

theorem norm_le_sum (V : ι → Field I X) (f : X → ℝ) (x : X) :
    horizontalNorm V f x ≤ ∑ i, |horizontal (V i) f x| := by
  obtain ⟨α,j,w⟩ := proj_max V f x
  rw [← w]
  apply Finset.sum_le_sum
  intro i _
  have a : |α i| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    exact (Finset.single_le_sum (f:=fun i => α i^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans j
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) a

theorem InteriorEstimate.backward (p : InteriorEstimate V A K r C) :
    Backward V A K r dgScale C := by
  intro y hy t h j l u c n
  let R := dgScale * √h / 2
  have B : dgScale ^ 2 = 32 := by unfold dgScale; rw [mul_pow,sq_sqrt (by norm_num)]; norm_num
  have L : 2 ≤ dgScale := by nlinarith [dgScale_one]
  have z : √h ≤ R := by unfold R; nlinarith [sqrt_nonneg h]
  have a : 0 < R := (sqrt_pos.mpr j).trans_le z
  have q : R^2 = 8*h := by unfold R; rw [div_pow,mul_pow,B,sq_sqrt j.le]; ring
  have e : 2*R = dgScale * √h := by unfold R; ring
  have i := p y hy t R a (by linarith) u (by rwa [e]) (by rwa [e]) (t-h)
    ⟨by linarith,by linarith⟩
  have m : 0 ≤ u (t-h) y := n (t-h,y) (by
    rw [← e]
    exact ⟨⟨by nlinarith,by linarith⟩,mem_closedBall_self (by positivity)⟩)
  have w : 0 ≤ ∑ i, |horizontal (V i) (u (t-h)) y| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨by linarith [mul_nonneg a.le w],(norm_le_sum _ _ _).trans ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (sqrt_pos.mpr j)]
  nlinarith

end VectorForm
end
end LiYau
