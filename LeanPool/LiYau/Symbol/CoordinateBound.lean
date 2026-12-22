/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Coordinates

/-! # A Lipschitz bound uniform in the cotangent direction, including zero eigenvalues -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {φ : X → G}
  {ψ : G → X} {v w : G}
variable [FiniteDimensional ℝ G]

theorem coord_bound (c : CMDiff ∞ φ) (d : ContMDiffAt 𝓘(ℝ, G) I ∞ ψ v) :
    ∃ (C : ℝ) (U : Set G), U ∈ 𝓝 v ∧ ∀ z ∈ U, ∀ w ∈ U, ∀ u : G,
      √(A.coordForm φ (ψ w) u u) ≤ √(A.coordForm φ (ψ z) u u) +
        C * ‖u‖ * ‖w-z‖ := by
  let _ := FiniteDimensional.proper ℝ G
  let Q := fun p : G × G => A.coordForm φ (ψ p.1) p.2 p.2
  have b (u : G) : ContDiffAt ℝ 2 Q (v,u) := by
    have H : ContMDiffAt 𝓘(ℝ,G × G) (I.prod 𝓘(ℝ,G)) ∞
        (fun p : G × G => (ψ p.1,p.2)) (v,u) :=
      (d.comp _ contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt
    exact (((A.coord_joint c) _).comp _ H).contDiffAt.of_le (by simp)
  have n (p) : 0 ≤ Q p := A.coord_nonneg _ _ _
  obtain ⟨C,U,o,l⟩ := root_uniform n (isCompact_sphere (0:G) 1) b
  refine ⟨C,U,o,fun z i w j u => ?_⟩
  by_cases e : u = 0
  · simp [e]
  let a := ‖u‖⁻¹ • u
  have h : a ∈ sphere (0:G) 1 := by
    simp [a,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have k : ‖u‖ • a = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr e) _
  have g (y : G) : √(A.coordForm φ (ψ y) u u) = ‖u‖ * √(Q (y,a)) := by
    conv => lhs; rw [← k]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← sq,
      sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]
    rfl
  rw [g,g]
  linarith [mul_le_mul_of_nonneg_left (l z i w j a h) (norm_nonneg u)]

variable [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]

theorem coord_patch (x : X) (e : E ≃L[ℝ] G) :
    ∃ (φ : X → G) (K : Set X) (L : ℝ), CMDiff ∞ φ ∧ IsCompact K ∧ x ∈ interior K ∧
      InjOn φ K ∧ ∀ y ∈ K, ∀ z ∈ K, ∀ u : G, √(A.coordForm φ y u u) ≤
        √(A.coordForm φ z u u) + L * ‖u‖ * ‖φ y-φ z‖ := by
  obtain ⟨φ,ψ,c,j,r⟩ := coordinates I e x
  obtain ⟨L,T,t,l⟩ := A.coord_bound c j
  have m : ∀ᶠ z in 𝓝 x, ψ (φ z) = z ∧ φ z ∈ T := r.and ((c.continuous.tendsto x).eventually t)
  obtain ⟨K,k,u,s⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr m)
  have h (z) (hz : z ∈ K) : ψ (φ z) = z ∧ φ z ∈ T := interior_subset (s hz)
  refine ⟨φ,K,L,c,k,u,?_,?_⟩
  · intro z b w d e'
    exact (h z b).1.symm.trans ((congrArg ψ e').trans (h w d).1)
  intro y i z b u
  simpa only [(h y i).1,(h z b).1] using l _ (h z b).2 _ (h y i).2 u

end DiffusionSymbol
end
end LiYau
