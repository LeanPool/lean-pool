/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Backward
public import LeanPool.LiYau.Vector.Projection
public import LeanPool.LiYau.SquareRootTime

/-! # Pointwise gradient comparison by a square-root change of time -/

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

theorem Backward.step [I.Boundaryless] (H' : Backward V A K r b C)
    (hb : 1 ≤ b) (p : 0 < R) (j : R ≤ r) (l : x ∈ K)
    (q : Caloric V A u (cyl t x R)) (e : ∀ z ∈ cyl t x R, 0 < u z.1 z.2)
    (a : 0 ≤ θ) (m : ∀ z ∈ cyl t x (R / 2), 0 ≤ dt u z.1 z.2 + θ * u z.1 z.2)
    (ph : 0 < h) (hh : h ≤ R ^ 2 / (4 * b ^ 2)) :
    horizontalNorm V (u t) x ≤ C / √h * u t x + 2*C*√h*(dt u t x + θ*u t x) := by
  have y : 0 < b := by linarith
  have B (s) (hs : s ∈ Icc 0 h) : b * √s ≤ R/2 := by
    have L := (le_div_iff₀ (by positivity : 0 < 4*b^2)).mp (hs.2.trans hh)
    have E : (b * √s)^2 ≤ (R/2)^2 := by rw [mul_pow,sq_sqrt hs.1]; linarith
    nlinarith
  have J (s) (hs : s ∈ Icc 0 h) : Joint I u (t-s) x := by
    have g : s ≤ R^2 := by
      have := (le_div_iff₀ (by positivity : 0 < 4*b^2)).mp (hs.2.trans hh)
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 4*b^2 by nlinarith) hs.1]
    exact q.joint ⟨⟨by linarith,by linarith [hs.1]⟩,mem_closedBall_self p.le⟩
  have L (s) (hs : s ∈ Icc 0 h) : cyl t x (b * √s) ⊆ cyl t x (R/2) :=
    cyl_mono (by positivity) (B s hs)
  have D := cyl_mono (t:=t) (x:=x) (by positivity : 0 ≤ R/2) (by linarith : R/2 ≤ R)
  obtain ⟨α,d,g⟩ := proj_max V (u t) x
  rw [← g]
  have z := H' x l t h ph ((B h ⟨ph.le,le_rfl⟩).trans (by linarith))
    u (q.mono ((L h ⟨ph.le,le_rfl⟩).trans D))
    (fun z hz => (e z (D (L h ⟨ph.le,le_rfl⟩ hz))).le)
  refine le_trans (square_time (F:=fun s => proj V α (u s) x)
    (G:=fun s => proj V α (dt u (t-s)) x) (t:=t) (C:=C) (W:=dt u t x + θ*u t x)
    ph a (fun s hs => (J s hs).proj_time V α) ?_)
    (add_le_add_left ((proj_bound _ _ _ d).trans z.2) _)
  intro s hs
  have i := Ioc_subset_Icc_self hs
  have Z := H' x l t s hs.1 ((B s i).trans (by linarith))
    _ ((q.auxiliary θ).mono ((L s i).trans D)) (fun z hz => m z (L s i hz))
  rw [← proj_linear V α (J s i).dt.space (J s i).space θ]
  exact (proj_bound _ _ _ d).trans Z.2

end VectorForm
end
end LiYau
