/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DGUniform
public import LeanPool.LiYau.Vector.Center

/-! # A local classical Li–Yau estimate from the patchwise DG input -/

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

variable [LocallyCompactSpace X]

theorem LocalInterior.dg_local (p : LocalInterior V A) (k : IsCompact K) :
    ∃ r C, 0 < r ∧ 1 ≤ C ∧ Backward V A K r dgScale C ∧
      ∀ x ∈ K, ∀ R ≤ r, IsCompact (closedBall x R) := by
  obtain ⟨ε,j,h⟩ := k.exists_isCompact_cthickening
  obtain ⟨r,C,l,d,t⟩ := p.backward k
  refine ⟨min r ε,C,lt_min l j,d,t.weaken dgScale_one (min_le_left _ _) le_rfl,?_⟩
  intro x hx R hR
  exact h.of_isClosed_subset isClosed_closedBall
    ((closedBall_subset_closedBall (hR.trans (min_le_right _ _))).trans
      (closedBall_subset_cthickening hx _))

/-- A Li–Yau bound with locally uniform constants on compact sets. -/
def LocalEstimate (V : ι → Field I X) (A : ι → X → ℝ) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ r M δ : ℝ, 0 < r ∧ 0 < M ∧ 1 ≤ δ ∧
    ∀ x ∈ K, ∀ (t R : ℝ), 0 < R → R ≤ r → IsCompact (closedBall x R) ∧
      ∀ u, Caloric V A u (cyl t x R) → (∀ z ∈ cyl t x R, 0 < u z.1 z.2) →
        PointLY V u t x R δ M

theorem LocalInterior.local_ly [I.Boundaryless] (p : LocalInterior V A) : LocalEstimate V A := by
  intro K k
  obtain ⟨ε,j,h⟩ := k.exists_isCompact_cthickening
  obtain ⟨r,C,l,d,z⟩ := p.backward h
  have a : 0 < C := by linarith
  have b : 0 < dgScale := by linarith [dgScale_one]
  have := theta0_nonneg (b:=dgScale) d
  refine ⟨min r (ε/2),9*C ^ 2*(4*theta0 dgScale C + 4*dgScale^2),9*C ^ 2,
    lt_min l (by positivity),by positivity,by nlinarith,?_⟩
  intro x hx t R pr hr
  have y : 2*R ≤ ε := by linarith [hr.trans (min_le_right _ _)]
  have g : closedBall x (2*R) ⊆ cthickening ε K :=
    (closedBall_subset_closedBall y).trans (closedBall_subset_cthickening hx _)
  have f : closedBall x R ⊆ cthickening ε K :=
    (closedBall_subset_closedBall (by linarith : R ≤ 2*R)).trans g
  exact ⟨h.of_isClosed_subset isClosed_closedBall f,
    fun _ q e => z.center dgScale_one d pr (hr.trans (min_le_left _ _))
      (h.of_isClosed_subset isClosed_closedBall g) f q e⟩

end VectorForm
end
end LiYau
