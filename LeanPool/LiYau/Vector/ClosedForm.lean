/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import LeanPool.LiYau.Vector.Clamp
public import LeanPool.LiYau.Vector.Density

/-! # The regular strongly local Dirichlet form of a finite family of smooth vector fields -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem markov [IsFiniteMeasureOnCompacts μ] (a : Space μ V) :
    ∃ b : Space μ V, (∀ᵐ x ∂μ, (form μ V).j b x = min 1 (max 0 ((form μ V).j a x))) ∧
      (form μ V).energy b b ≤ (form μ V).energy a a := by
  let D := form μ V
  let P (x : ℝ) := min 1 (max 0 x)
  have p : LipschitzWith 1 P := (LipschitzWith.id.const_max 0).const_min 1
  have m : MemLp (P ∘ (D.j a)) 2 μ :=
    (Lp.memLp (D.j a)).norm.mono' (p.continuous.comp_aestronglyMeasurable
      (Lp.memLp _).aestronglyMeasurable) (by
        filter_upwards with x
        simpa [P,Function.comp_apply] using p.dist_le_mul (D.j a x) 0)
  let v := m.toLp _
  have r : ⇑v =ᵐ[μ] P ∘ (D.j a) := m.coeFn_toLp
  obtain ⟨u,e,t⟩ := seq a
  choose w j h using fun n => core_contract (u n) (e n)
  have l : Tendsto (fun n => D.j (w n)) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have y := (D.j.continuous.tendsto a).comp t
    rw [tendsto_iff_norm_sub_tendsto_zero] at y
    apply squeeze_zero (fun _ => norm_nonneg _) _ y
    intro n
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (D.j (w n)) v,Lp.coeFn_sub (D.j (u n)) (D.j a),
      j n,r] with x hx hy hz hv
    change D.j (w n) x = P (D.j (u n) x) at hz
    change ‖(D.j (w n)-v) x‖ ≤ ‖(D.j (u n)-D.j a) x‖
    rw [hx,hy,Pi.sub_apply,Pi.sub_apply,hz,hv,Function.comp_apply]
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using p.dist_le_mul (D.j (u n) x) (D.j a x)
  have y := (D.energy.continuous.clm_apply continuous_id).tendsto a
  obtain ⟨b,s,z⟩ := lower l h (y.comp t)
  exact ⟨b,by rw [s]; exact r,z⟩

variable [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X]

/-- No spanning, bracket generation, metric identity, or volume bound is needed here. -/
theorem dirichlet (μ : Measure X) [IsLocallyFiniteMeasure μ] (V : ι → Field I X)
  (D : HasAdjoints μ V) :
    (form μ V).IsDirichlet := by
  refine ⟨injective μ V D,dense μ V,?_,?_,graph_norm,markov,?_,?_,
    fun _ o _ t _ r e => local_energy D o t r e⟩
  · intro a b
    rw [energy,energy]
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  · intro a
    rw [energy_self]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro a
    obtain ⟨u,m,t⟩ := seq a
    apply mem_closure_of_tendsto t
    filter_upwards with n
    obtain ⟨f,c,k,r⟩ := m n
    exact ⟨f,c.continuous,k,r none⟩
  · intro f c k ε p
    obtain ⟨g,t,s⟩ := c.exists_contMDiff_approx I ⊤ (ε:=fun _ => ε) continuous_const (fun _ => p)
    have l : HasCompactSupport (g : X → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact k.isCompact (s.trans subset_closure)
    obtain ⟨a,r⟩ := smooth_mem μ V g.contMDiff l
    exact ⟨a,g,g.contMDiff.continuous,l,r none,fun x => by simpa [Real.dist_eq] using t x⟩

end VectorForm
end
end LiYau
