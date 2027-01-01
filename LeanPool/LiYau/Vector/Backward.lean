/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.CaloricLinear
public import LeanPool.LiYau.LocalMechanism

/-! # Temporal regularization from backward estimates at the center -/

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

/-- The two inequalities of (backward-local), on the indicated set of centers. -/
def Backward (V : ι → Field I X) (A : ι → X → ℝ) (K : Set X) (r b C : ℝ) : Prop :=
  ∀ y ∈ K, ∀ t h : ℝ, 0 < h → b * √h ≤ r → ∀ u : ℝ → X → ℝ,
    Caloric V A u (cyl t y (b * √h)) → (∀ q ∈ cyl t y (b * √h), 0 ≤ u q.1 q.2) →
    u (t-h) y ≤ C * u t y ∧ horizontalNorm V (u (t-h)) y ≤ C / √h * u t y

theorem subscale {z : X} (hb : 1 ≤ b) (_p : 0 < h) (e : 0 < R)
    (j : cyl s z (b * √h) ⊆ cyl t x R) :
    z ∈ closedBall x R ∧ b * √h ≤ R := by
  have y := j (mem_cyl_self (mul_nonneg (by linarith : 0 ≤ b) (sqrt_nonneg _)))
  have a := j (show (s-(b * √h)^2,z) ∈ cyl s z (b * √h) from
    ⟨⟨le_rfl,by nlinarith⟩,mem_closedBall_self (mul_nonneg (by linarith) (sqrt_nonneg _))⟩)
  exact ⟨y.2,by nlinarith [show s ≤ t from y.1.2,show t-R^2 ≤ s-(b * √h)^2 from a.1.1]⟩

theorem Backward.positive [I.Boundaryless] (H' : Backward V A K r b C)
    (hb : 1 ≤ b) (hc : 1 ≤ C) (p : 0 < R) (j : R ≤ r)
    (k : IsCompact (closedBall x (2 * R))) (l : closedBall x R ⊆ K)
    (q : Caloric V A u (cyl t x R)) (e : ∀ z ∈ cyl t x R, 0 < u z.1 z.2)
    (z : ℝ × X) (hz : z ∈ cyl t x (R / 2)) :
    0 ≤ dt u z.1 z.2 + (4 * theta0 b C / R^2) * u z.1 z.2 := by
  have B := temporal_compact hb hc p k e q.continuous q.time.continuous
    (fun y hy => (q.joint hy).time)
    (fun s y h a i => by
      obtain ⟨m,n⟩ := subscale hb a p i
      exact (H' y (l m) s h a (n.trans j) u (q.mono i) (fun w hw => (e w (i hw)).le)).1)
    (fun M s y h a i n => by
      obtain ⟨m,v⟩ := subscale hb a p i
      exact (H' y (l m) s h a (v.trans j) _ ((q.auxiliary M).mono i) n).1)
    (by positivity : 0 < R/2) (by linarith) hz
  have U := e z (cyl_mono (by positivity) (by linarith) hz)
  rw [show theta0 b C / (R - R/2)^2 = 4 * theta0 b C / R^2 by field_simp; ring] at B
  linarith [(le_div_iff₀ U).mp B]

end VectorForm
end
end LiYau
