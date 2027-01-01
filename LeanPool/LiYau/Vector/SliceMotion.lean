/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SliceDerivative

/-! # Short travel along smooth local flows in either time direction -/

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
local notation "T" => 𝓘(ℝ,ℝ)
local notation "K" => ModelWithCorners.prod T I
variable {F : ℝ × X → X} {L : E →L[ℝ] ℝ} {R : E →L[ℝ] E}

/-- Local ODE input. Smooth dependence jointly on time and initial point
is only required near (0,x), with no completeness or group law assumed. -/
def LocalFlows (V : ι → Field I X) : Prop :=
  ∀ (i : ι) (x : X), ∃ F : ℝ × X → X, (∀ y, F (0,y) = y) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),x), ContMDiffAt K I ∞ F p ∧
      HasMFDerivAt T I (fun t => F (t,p.2)) p.1
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((V i).val (F (p.1,p.2))))

omit [FiniteDimensional ℝ E] in
theorem flow_travel (i : ι) (h : ∀ s : ℝ, |s| ≤ |t| →
    HasMFDerivAt T I γ s ((1 : ℝ →L[ℝ] ℝ).smulRight ((V i).val (γ s)))) :
    Travel V (γ 0) (γ t) |t| := by
  classical
  let a : ι → ℝ := fun j => if i = j then 1 else 0
  have b : ∑ i, a i ^ 2 ≤ 1 := by simp [a,ite_pow]
  have v (s : ℝ) (p : |s| ≤ |t|) : Velocity V γ s a := by
    simpa [Velocity,a,ite_smul] using h s p
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p]
    have c (s : ℝ) (j : s ∈ Icc 0 t) : |s| ≤ |t| := by
      rw [abs_of_nonneg j.1,abs_of_nonneg p]; exact j.2
    exact Travel.arc p (fun s j => (h s (c _ j)).continuousAt.continuousWithinAt)
      fun s j => ⟨_,b,v _ (c s (Ioo_subset_Icc_self j))⟩
  have m (s : ℝ) (j : s ∈ Icc 0 (-t)) : Velocity V (fun u => γ (0-u)) s (-a) := by
    apply Velocity.reverse
    exact v _ (by rw [zero_sub,abs_neg,abs_of_nonneg j.1,abs_of_nonpos p];exact j.2)
  have w : Travel V (γ (0-0)) (γ (0- -t)) (-t) :=
    Travel.arc (γ:=fun u => γ (0-u)) (neg_nonneg.mpr p)
      (fun s j => (HasMFDerivAt.continuousAt (m s j)).continuousWithinAt)
      fun s j => ⟨-a,by simpa using b,m _ (Ioo_subset_Icc_self j)⟩
  simpa [abs_of_nonpos p] using w

omit [FiniteDimensional ℝ E] in
theorem flow_orbit (i : ι) (e : ∀ y, F (0, y) = y) (p : 0 < r)
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), x), ContMDiffAt K I ∞ F z ∧
      HasMFDerivAt T I (fun t => F (t, z.2)) z.1
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((V i).val (F (z.1, z.2))))) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), Orbit V z.2 r (F z) := by
  rw [nhds_prod_eq,eventually_prod_iff] at h
  obtain ⟨A,a,B,b,k⟩ := h
  obtain ⟨δ,j,l⟩ := Metric.mem_nhds_iff.mp a
  rw [nhds_prod_eq,eventually_prod_iff]
  refine ⟨fun t => |t| < δ ∧ |t| < r,by
    filter_upwards [ball_mem_nhds (0:ℝ) j,ball_mem_nhds (0:ℝ) p] with t ht jt
    simpa [mem_ball,Real.dist_eq] using And.intro ht jt,fun y => ∀ᶠ w in 𝓝 y, B w,
    eventually_eventually_nhds.mpr b,?_⟩
  intro t ht y hy
  have u (s : ℝ) (i : |s| ≤ |t|) : A s := l (by simpa [mem_ball,Real.dist_eq] using i.trans_lt ht.1)
  refine ⟨fun w => F (t,w),rfl,(k (u t le_rfl) hy.self_of_nhds).1.continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id),?_⟩
  filter_upwards [hy] with w hw
  · refine ⟨_,ht.2,?_⟩
    simpa only [e] using flow_travel (γ:=fun s => F (s,w)) (t:=t) i
      (fun s j => (k (u s j) hw).2)

end VectorForm
end
end LiYau
