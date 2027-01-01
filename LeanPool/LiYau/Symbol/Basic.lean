/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SmoothDensity

/-! # Smooth nonnegative symbols without a global square root -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A smooth symmetric symbol, tested on differentials of smooth real functions.
The rank can drop. No differentiability of any square root is assumed. -/
structure DiffusionSymbol (I : ModelWithCorners ℝ E H) (X : Type*)
    [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X] where
  /-- The positive symmetric map from covectors to tangent vectors at each point. -/
  map : ∀ x : X, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x
  symm : ∀ (x : X) (ξ η : TangentSpace I x →L[ℝ] ℝ), ξ (map x η) = η (map x ξ)
  nonneg : ∀ (x : X) (ξ : TangentSpace I x →L[ℝ] ℝ), 0 ≤ ξ (map x ξ)
  smooth : ∀ f : X → ℝ, CMDiff ∞ f →
    ContMDiff I I.tangent ∞ (fun x => (map x (mvfderiv I f x) : TangentBundle I X))

namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)

/-- The smooth gradient field obtained by applying the symbol to the differential. -/
def grad (c : CMDiff ∞ f) : Field I X :=
  ⟨fun x => A.map x (mvfderiv I f x),A.smooth f c⟩

/-- The pairing of two differentials through the diffusion symbol. -/
def pair (f g : X → ℝ) (x : X) := mvfderiv I g x (A.map x (mvfderiv I f x))

theorem pair_nonneg (f : X → ℝ) (x : X) : 0 ≤ A.pair f f x := A.nonneg x _

theorem pair_comm (f g : X → ℝ) (x : X) : A.pair f g x = A.pair g f x := A.symm x _ _

theorem pair_continuous (c : CMDiff ∞ f) (d : CMDiff ∞ g) : Continuous (A.pair f g) :=
  VectorForm.horizontal_continuous (A.grad c) d

theorem pair_congr (e : f =ᶠ[𝓝 x] g) : A.pair f f x = A.pair g g x := by
  unfold pair mvfderiv
  rw [e.mfderiv_eq]
  rfl

theorem pair_support (g : X → ℝ) (k : HasCompactSupport f) :
    HasCompactSupport (A.pair f g) := by
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro x i
  by_contra l
  have t : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp l
  apply i
  rw [A.pair_comm]
  change mvfderiv I f x _ = _
  unfold mvfderiv
  rw [t.mfderiv_eq]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (A.map x (mvfderiv I g x)))
    (mvfderiv_zero (I:=I) (x:=x))

theorem pair_mul (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    g x * A.pair f f x = A.pair f (f*g) x - (2:ℝ)⁻¹ * A.pair (f*f) g x := by
  rw [A.pair_comm (f*f) g]
  change _ = VectorForm.horizontal (A.grad c) (f*g) x - (2:ℝ)⁻¹ * VectorForm.horizontal
    (A.grad d) (f*f) x
  rw [VectorForm.horizontal_mul _ c d,VectorForm.horizontal_mul _ c c]
  change _ = f x * A.pair f g x + g x * A.pair f f x -
    (2:ℝ)⁻¹ * (f x * A.pair g f x + f x * A.pair g f x)
  rw [A.pair_comm f g]
  ring

end DiffusionSymbol
end
end LiYau
