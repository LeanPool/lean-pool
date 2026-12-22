/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DilationTime
public import LeanPool.LiYau.Vector.DilationSpeed

/-! # Pullback of a positive classical solution on a closed backward cylinder -/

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
variable {φ ψ : X → X} {a δ M : ℝ}

/-- The pointwise Li–Yau bound for positive caloric functions on the cylinder. -/
def CylinderBound (V : ι → Field I X) (x : X) (R δ M : ℝ) :=
  ∀ t u, Caloric V 0 u (cyl t x R) → (∀ z ∈ cyl t x R, 0 < u z.1 z.2) →
    PointLY V u t x R δ M

theorem Scales.cylinder (d : Scales V φ a) (p : 0 < a) (e : SubunitDistance V)
    (l : 0 < R) (q : CylinderBound V x R δ M) : CylinderBound V (φ x) (a*R) δ M := by
  intro t u c h
  let s := t/a^2
  have E' : a^2*s = t := mul_div_cancel₀ _ (by positivity)
  have j : ∀ z ∈ cyl s x R, (a^2*z.1,φ z.2) ∈ cyl t (φ x) (a*R) := by
    rintro ⟨w,y⟩ ⟨⟨j,k⟩,m⟩
    refine ⟨⟨?_,?_⟩,mem_closedBall.mpr ((d.dist_le p e _ _).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp m) p.le))⟩
    · change t-(a*R)^2 ≤ a^2*w
      rw [← E',mul_pow,← mul_sub]
      exact mul_le_mul_of_nonneg_left j (sq_nonneg _)
    · exact (mul_le_mul_of_nonneg_left k (sq_nonneg a)).trans E'.le
  have z : (a^2*s,φ x) ∈ cyl t (φ x) (a*R) := by
    rw [E']
    exact ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,mem_closedBall_self (by positivity)⟩
  have b := q s _ (d.caloric c j) (fun w hw => h _ (j w hw))
  have g := d.point p l (c.joint z) (h _ z) b
  rwa [E'] at g

/-- It suffices to have expanding maps fixing the origin, with a preimage
for every point. Neither a dilation group law nor a volume formula is required. -/
def Expands (V : ι → Field I X) (o : X) :=
  ∀ a : ℝ, 0 < a → ∃ φ ψ : X → X, Scales V φ a ∧ Scales V ψ a⁻¹ ∧
    ψ o = o ∧ Function.RightInverse ψ φ

variable {o : X}
theorem Expands.shrink (d : Expands V o) (e : SubunitDistance V) (x : X)
    (p : 0 < r) (l : 0 < R) (g : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ ∃ φ : X → X, Scales V φ a ∧ ∃ y ∈ closedBall o b,
      φ y = x ∧ R/a ≤ r := by
  let a := max (R/r) (dist x o/b)
  have k : 0 < a := lt_of_lt_of_le (by positivity : 0 < R/r) (le_max_left _ _)
  obtain ⟨φ,ψ,h,j,f,w⟩ := d a k
  refine ⟨a,k,φ,h,ψ x,mem_closedBall.mpr ?_,w x,(div_le_iff₀ k).mpr ?_⟩
  · have u := j.dist_le (inv_pos.mpr k) e x o
    rw [f] at u
    exact u.trans ((inv_mul_le_iff₀ k).mpr ((div_le_iff₀ g).mp (le_max_right _ _)))
  · rw [mul_comm]
    exact (div_le_iff₀ p).mp (le_max_left _ _)

end VectorForm
end
end LiYau
