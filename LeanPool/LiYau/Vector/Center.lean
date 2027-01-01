/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BackwardStep
public import LeanPool.LiYau.Vector.Log

/-! # The pointwise Li–Yau inequality at the cylinder center -/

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

/-- The pointwise logarithmic Li–Yau inequality with coefficient `M / R²`. -/
def PointLY (V : ι → Field I X) (u : ℝ → X → ℝ) (t : ℝ) (x : X) (R δ M : ℝ) : Prop :=
  horizontalPair V (Real.log ∘ u t) (Real.log ∘ u t) x -
    δ * deriv (fun s => Real.log (u s x)) t ≤ M / R^2

theorem Backward.center [I.Boundaryless] (H' : Backward V A K r b C)
    (hb : 1 ≤ b) (hc : 1 ≤ C) (p : 0 < R) (j : R ≤ r)
    (k : IsCompact (closedBall x (2 * R))) (l : closedBall x R ⊆ K)
    (q : Caloric V A u (cyl t x R)) (e : ∀ z ∈ cyl t x R, 0 < u z.1 z.2) :
    PointLY V u t x R (9*C ^ 2) (9*C ^ 2*(4*theta0 b C + 4*b^2)) := by
  let θ := 4 * theta0 b C / R^2
  have a : 0 ≤ θ := by
    have := theta0_nonneg (b:=b) hc
    unfold θ
    positivity
  have m := H'.positive hb hc p j k l q e
  have w : 0 ≤ dt u t x + θ*u t x := m _ (mem_cyl_self (by positivity))
  have g : 0 < u t x := e _ (mem_cyl_self p.le)
  have f := q.joint (mem_cyl_self p.le)
  have d : 0 < b := by linarith
  have n : 0 ≤ dt u t x / u t x + θ := by
    rw [show dt u t x / u t x + θ = (dt u t x + θ * u t x) / u t x by field_simp]
    exact div_nonneg w g.le
  unfold PointLY
  rw [log_energy V f.space g,(f.time.log g.ne').deriv]
  have z := optimize_h (G:=horizontalNorm V (u t) x / u t x) (h1:=R^2 / (4*b^2))
    (div_nonneg (sqrt_nonneg _) g.le) n (show 0 ≤ C by linarith) (by positivity)
    (fun r hr hj => by
      rw [div_le_iff₀ g]
      have E : C * (1 / √r + 2 * (dt u t x / u t x + θ) * √r) * u t x =
          C / √r * u t x + 2*C*√r*(dt u t x + θ*u t x) := by field_simp
      rw [E]
      exact H'.step hb p j (l (mem_closedBall_self p.le)) q e a m hr hj)
  have E : dt u t x / u t x + θ + 1 / (R^2 / (4*b^2)) =
      dt u t x / u t x + (4*theta0 b C + 4*b^2) / R^2 := by
    unfold θ
    field_simp
    ring
  rw [E] at z
  rw [mul_add] at z
  rw [mul_div_assoc (9*C ^ 2) (4*theta0 b C + 4*b^2)]
  linarith

end VectorForm
end
end LiYau
