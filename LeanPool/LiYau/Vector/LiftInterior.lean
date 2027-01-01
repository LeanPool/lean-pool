/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.LiftOperator

/-! # Descent of the interior estimate along the product projection -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → Field 𝓘(ℝ, E) E} {D : β → F}
local notation "J" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,E × F)
variable {f : E → ℝ} {z : E × F} {u : ℝ → E → ℝ} {t : ℝ}
variable [Fintype ι] [Fintype β]

theorem Caloric.lift_product {U : Set (ℝ × E)} {T : Set (ℝ × (E × F))}
    (h : Caloric V (euclideanCorrection V) u U)
    (k : MapsTo (fun q : ℝ × (E × F) => (q.1,q.2.1)) T U) (D : β → F) :
    Caloric (liftSystem V D) (euclideanCorrection (liftSystem V D))
      (fun s => u s ∘ Prod.fst) T := by
  let G := fun q : ℝ × (E × F) => (q.1,q.2.1)
  have c : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) P)
      (ModelWithCorners.prod 𝓘(ℝ,ℝ) J) ∞ G :=
    contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd)
  intro q i
  filter_upwards [(c.continuous.tendsto q).eventually
    (eventually_eventually_nhds.mpr (h _ (k i)))] with y j
  refine ⟨j.self_of_nhds.1.comp y (c y),?_⟩
  have g : Joint J u y.1 y.2.1 := j.mono fun _ a => a.1
  rw [lift_laplace V D g]
  exact j.self_of_nhds.2

theorem interior_project (a : Accessible (liftSystem V D)) {x : E}
    (h : InteriorAt (liftSystem V D) (euclideanCorrection (liftSystem V D)) (x, 0)) :
    InteriorAt V (euclideanCorrection V) x := by
  obtain ⟨r,C,p,q,b⟩ := h
  refine ⟨r,C,p,q,?_⟩
  have c : Continuous (fun y : E => (y,(0:F))) := continuous_id.prodMk continuous_const
  filter_upwards [(c.tendsto x).eventually b] with y j
  intro t R l m v g n s w
  have k := a.project_cylinder (y,0) t (2*R)
  have e := j t R l m _ (g.lift_product k D) (fun z i => n _ (k i)) s w
  have i : (s,y) ∈ travelCylinder V t y (2*R) := by
    refine ⟨⟨by nlinarith [w.1],by nlinarith [w.2]⟩,?_⟩
    exact (Travel.refl V y).lower.trans (by positivity)
  have f := (g.joint i).space.contDiffAt
  have d := lift_first V D (z:=(y,0)) f
  rw [d] at e
  exact e

end
end LiYau.VectorForm
