/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Gamma

/-! # Identifying the energy density for smooth functions without support restrictions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace FormData.IsDirichlet
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {a b : F}
variable [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace HorizontalForm
variable (B : HorizontalForm D V)
include B

omit B [Group X] [MeasurableSpace X] [BorelSpace X] [LieGroup I ∞ X] in
theorem smooth_bump (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] {K : Set X} (k : IsCompact K) :
    ∃ (g : X → ℝ) (U : Set X), ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ HasCompactSupport g ∧
      IsOpen U ∧ K ⊆ U ∧ EqOn g 1 U := by
  obtain ⟨U,o,i,_,s⟩ := exists_open_between_and_isCompact_closure k isOpen_univ (subset_univ _)
  obtain ⟨W,p,j,_,w⟩ := exists_open_between_and_isCompact_closure s isOpen_univ (subset_univ _)
  obtain ⟨g,c,_,l,e⟩ := exists_contMDiff_support_eq_eq_one_iff I p isClosed_closure j
  have compactSupport : HasCompactSupport g := by
    rw [HasCompactSupport, tsupport, l]
    exact w
  exact ⟨g, U, c, compactSupport, o, i, fun x hx => (e x).mp (subset_closure hx)⟩

theorem gamma_smooth (c : CMDiff ∞ f) :
    h.localGamma d f =ᵐ[μ] horizontalPair V f f := by
  have q (n : ℕ) : ∀ᵐ x ∂μ, x ∈ compactCovering X n → h.localGamma d f x
    = horizontalPair V f f x := by
    obtain ⟨g,U,i,k,o,p,j⟩ := smooth_bump I (isCompact_compactCovering X n)
    have e : EqOn f (g*f) U := by
      intro x hx
      rw [Pi.mul_apply,show g x = 1 from j hx,one_mul]
    have l := h.localGamma_local d o (f:=f) (g:=g*f) (c:=0)
      (Eventually.of_forall fun x hx => by rw [e hx,add_zero])
    filter_upwards [(ae_restrict_iff' o.measurableSet).mp l,B.gamma_core d (i.mul c) k.mul_right]
      with x hx hy hz
    rw [hx (p hz),hy]
    have a : f =ᶠ[𝓝 x] g*f := Filter.mem_of_superset (o.mem_nhds (p hz)) (fun _ hw => e hw)
    simp only [horizontalPair,horizontal_congr _ a]
  filter_upwards [ae_all_iff.mpr q] with x hx
  obtain ⟨n,hn⟩ :=
    mem_iUnion.mp (show x ∈ ⋃ n, compactCovering X n by rw [iUnion_compactCovering];trivial)
  exact hx n hn

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
