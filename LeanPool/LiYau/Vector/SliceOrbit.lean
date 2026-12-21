/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SliceOpen

/-! # Short orbits and smooth slices of reachable points -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {u w : E} {ψ : E → X}
open VectorField
local notation "J" => 𝓘(ℝ,E)
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)

/-- Endpoint of a short continuous family of trips starting near x. -/
def Orbit (V : ι → Field I X) (x : X) (r : ℝ) (z : X) :=
  ∃ F : X → X, F x = z ∧ ContinuousAt F x ∧
    ∀ᶠ y in 𝓝 x, ∃ t < r, Travel V y (F y) t

omit [FiniteDimensional ℝ E] in
theorem Orbit.self (V : ι → Field I X) (x : X) (p : 0 < r) : Orbit V x r x :=
  ⟨id,rfl,continuousAt_id,Eventually.of_forall fun y => ⟨0,p,Travel.refl V y⟩⟩

omit [FiniteDimensional ℝ E] in
theorem Orbit.comp (h : Orbit V x r y) (k : Orbit V y s z) : Orbit V x (r+s) z := by
  obtain ⟨F,rfl,c,a⟩ := h
  obtain ⟨G,rfl,d,b⟩ := k
  refine ⟨G ∘ F,rfl,d.comp c,?_⟩
  filter_upwards [a,c.eventually b] with w i j
  obtain ⟨u,l,m⟩ := i
  obtain ⟨v,p,q⟩ := j
  exact ⟨_,add_lt_add l p,m.join q⟩

omit [FiniteDimensional ℝ E] in
theorem Orbit.back (h : ∀ᶠ z in 𝓝 y, Orbit V x r z) :
    ∀ᶠ w in 𝓝 x, ∃ s < r+r, Travel V x w s := by
  obtain ⟨F,rfl,c,a⟩ := h.self_of_nhds
  filter_upwards [a,c.eventually h] with w i j
  obtain ⟨u,l,m⟩ := i
  obtain ⟨G,e,_,k⟩ := j
  obtain ⟨v,p,q⟩ := k.self_of_nhds
  rw [e] at q
  exact ⟨_,add_lt_add p l,q.join m.reverse⟩

/-- A smooth coordinate slice parameterizing points in the prescribed travel orbit. -/
def Slice (V : ι → Field I X) (x : X) (r : ℝ) (P : Submodule ℝ E) :=
  ∃ (s : ℝ) (u : E) (ψ : E → X), s < r ∧ u ∈ P ∧ (mfderiv J I ψ u).IsInvertible ∧
    (∀ᶠ z in 𝓝 u, ContMDiffAt J I ∞ ψ z) ∧ (∀ᶠ z in 𝓝 u, z ∈ P → Orbit V x s (ψ z))

omit [FiniteDimensional ℝ E] in
theorem Slice.start [I.Boundaryless] (V : ι → Field I X) (x : X) (p : 0 < r) :
    Slice V x r ⊥ := by
  obtain ⟨ψ,u,e,b,c⟩ := slice_start (I:=I) x
  let L : E → E := fun v => u + v
  have a : ∀ v, ContMDiffAt J J ∞ L v := fun _ =>
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.add contDiffAt_id)
  have f : L 0 = u := add_zero _
  refine ⟨r/2,0,ψ ∘ L,half_lt_self p,Submodule.zero_mem _,?_,?_,?_⟩
  · have j := c.self_of_nhds
    rw [mfderiv_comp _ (by rw [f];exact j.mdifferentiableAt (by simp))
      ((a _).mdifferentiableAt (by simp))]
    apply ContinuousLinearMap.IsInvertible.comp (by rw [f]; exact b)
    rw [mfderiv_eq_fderiv,show fderiv ℝ L 0 = ContinuousLinearMap.id ℝ E from
      ((hasFDerivAt_id (𝕜:=ℝ) (0:E)).const_add u).fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  · have m : Tendsto L (𝓝 0) (𝓝 u) := f ▸ (a 0).continuousAt.tendsto
    filter_upwards [m.eventually c] with z d
    exact d.comp _ (a z)
  refine Eventually.of_forall fun z i => ?_
  rw [Submodule.mem_bot] at i
  rw [i,Function.comp_apply,f,e]
  exact Orbit.self V x (half_pos p)

theorem Slice.finish (h : Slice V x r ⊤) :
    ∀ᶠ w in 𝓝 x, ∃ s < r+r, Travel V x w s := by
  obtain ⟨s,u,ψ,p,_,b,c,d⟩ := h
  have m : ∀ᶠ z in 𝓝 (ψ u), Orbit V x s z :=
    slice_open c.self_of_nhds b (show ∀ᶠ z in 𝓝 u, Orbit V x s (ψ z) from
      d.mono fun _ i => i Submodule.mem_top)
  filter_upwards [Orbit.back m] with w i
  obtain ⟨t,j,k⟩ := i
  exact ⟨_,j.trans (add_lt_add p p),k⟩

end VectorForm
end
end LiYau
