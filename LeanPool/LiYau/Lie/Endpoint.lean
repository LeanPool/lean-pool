/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Construction
public import LeanPool.LiYau.Lie.Heat
public import LeanPool.LiYau.Lie.Cylinder

/-! # First-power horizontal heat bound from a closed form without a kernel input -/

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
variable [I.Boundaryless] [IsTopologicalGroup X] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {t R c : ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [IsIsometricSMul X X]
include m
open Kernel

theorem heat_endpoint (hc : 1 ≤ c) (Dbl : ∀ r > 0, VolumeBound μ r c)
    (ht : 0 < t) (u : CMDiff ∞ f) (k : HasCompactSupport f) :
    ∃ g w : X → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ Continuous w ∧
      (∀ a : F, ⇑(D.j a) =ᵐ[μ] f → ⇑(h.heat t (D.j a)) =ᵐ[μ] g) ∧
      (∀ v : Lp ℝ 2 μ, ⇑v =ᵐ[μ] horizontalNorm V f → ⇑(h.heat t v) =ᵐ[μ] w) ∧
      (∃ v : Lp ℝ 2 μ, ⇑v =ᵐ[μ] horizontalNorm V f) ∧
      ∀ x, horizontalNorm V g x ≤ groupCost hc * w x := by
  obtain ⟨p,K,_⟩ := (B.left (h:=h)).kernel_exists d m hc (Dbl 1 one_pos) one_pos
  obtain ⟨a,e⟩ := B.mem _ u k
  have j : ⇑(h.formSlope d a) =ᵐ[μ] horizontalNorm V f := by
    filter_upwards [h.formSlope_rep d e,B.gamma_core d u k] with y hy hz
    rw [hy,hz];rfl
  refine ⟨_,_,B.heat_smooth K ht u k,K.pair_continuous ht j,?_,?_,⟨_,j⟩,
    B.endpoint d K m hc Dbl ht u k⟩
  · intro b r
    rw [h.injective (Lp.ext (r.trans e.symm))]
    apply (K.heat_version ht _).trans
    exact Eventually.of_forall fun x => (K.pair_eq ht x e).symm
  intro v r
  apply (K.heat_version ht _).trans
  exact Eventually.of_forall fun x => (K.pair_eq ht x r).symm

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem kernel_dimension {Q : ℕ} {T : X → X}
    (l : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ) :
    ∃ p, h.Kernel p ∧ h.HasLY d p (4*dimensionC Q) 0 (dimensionDelta Q) := by
  have hc := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=Q)
  obtain ⟨p,K,L⟩ := (B.left (h:=h)).kernel_exists d m hc (dilation_doubling l v 1) one_pos
  refine ⟨p,K,(K.LY_all_scales h d m (localGroupA_pos hc)).mp ?_⟩
  intro r hr
  exact K.group_local_LY d L m hc (dilation_doubling l v r) hr

omit [I.Boundaryless] in
theorem dimension_local {Q : ℕ} {T : X → X}
    (l : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ)
    {u w : ℝ → X → ℝ} (hr : 0 < R) (s : D.LocalSol (cyl t x R) u w)
    (n : ∀ z ∈ cyl t x R, 0 < u z.1 z.2)
    (a : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (u t) y) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      dimensionDelta Q * (w t x / u t x) ≤ dimensionC Q / R^2 := by
  obtain ⟨p,K,_⟩ := B.kernel_dimension d m l v
  exact B.homogeneous_local_LY d K m l v hr s n a

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
