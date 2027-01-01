/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DistributionL2

/-! # The full space-time distributional identity follows from the form definition -/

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
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable {J L : Set ℝ} {O U : Set X} {u w : ℝ → X → ℝ}
include B

variable {T : ℝ}

/-- The distributional heat equation against all smooth compactly supported tests.
The sign is that of the formal adjoint of the negative of ∂ₜ − L. -/
def DistributionalOn (μ : Measure X) (V : ι → Field I X) (A : ι → X → ℝ)
    (T : ℝ) (U : Set X) (u : ℝ → X → ℝ) :=
  (∀ K : Set (ℝ × X), IsCompact K → K ⊆ Ioo 0 T ×ˢ U →
    MemLp u.uncurry 2 (((volume : Measure ℝ).prod μ).restrict K)) ∧
  ∀ w : ℝ → X → ℝ, ContMDiff P S ∞ w.uncurry → HasCompactSupport w.uncurry →
    tsupport w.uncurry ⊆ Ioo 0 T ×ˢ U →
    Integrable (adjointTest V A w * u.uncurry) ((volume : Measure ℝ).prod μ) ∧
    (∫ z, (adjointTest V A w * u.uncurry) z ∂((volume : Measure ℝ).prod μ)) = 0

/-- The distributional heat equation on the whole spatial domain. -/
def Distributional (μ : Measure X) (V : ι → Field I X) (A : ι → X → ℝ)
    (T : ℝ) (u : ℝ → X → ℝ) := DistributionalOn μ V A T univ u

omit [μ.IsOpenPosMeasure] in
theorem weak_distributional_on (oU : IsOpen U) (p : 0 < T) (h : (form μ V).Weak (Ioo 0 T) U u) :
    DistributionalOn μ V A T U u := by
  refine ⟨fun _ k i => weak_square_on oU p h k i,?_⟩
  intro w c k i
  have b := weak_square_on oU p h k.isCompact i
  have m : MemLp (adjointTest V A w) 2 ((volume : Measure ℝ).prod μ) :=
    (adjoint_continuous B c).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact k.isCompact adjoint_support)
  have g : Integrable (adjointTest V A w * u.uncurry) ((volume : Measure ℝ).prod μ) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((m.restrict _).integrable_mul b)
    intro z hz
    have r : adjointTest V A w z = 0 := by_contra fun j => hz (adjoint_support j)
    rw [Pi.mul_apply,r,zero_mul]
  refine ⟨g,?_⟩
  rw [integral_prod _ g]
  exact distributional_on B oU p h c k i

omit [μ.IsOpenPosMeasure] in
theorem weak_distributional (p : 0 < T) (h : (form μ V).Weak (Ioo 0 T) univ u) :
    Distributional μ V A T u :=
  weak_distributional_on B isOpen_univ p h

end VectorForm
end
end LiYau
