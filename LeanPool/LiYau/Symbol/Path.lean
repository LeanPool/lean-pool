/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Basic
public import LeanPool.LiYau.Vector.Control

/-! # The subunit distance of a diffusion symbol and its upper tests -/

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
variable {y : X} {γ : ℝ → X} {σ : ℝ → ℝ} {a b u w t r : ℝ}

/-- The defining polar speed inequality, including at a change of rank. -/
def SpeedLE (x : X) (v : TangentSpace I x) (r : ℝ) :=
  ∀ ξ : TangentSpace I x →L[ℝ] ℝ, ξ (A.map x ξ) ≤ 1 → |ξ v| ≤ r

/-- Existence of a path derivative with the stipulated symbol speed bound. -/
def HasSpeed (γ : ℝ → X) (t r : ℝ) :=
  ∃ v : TangentSpace I (γ t), HasMFDerivAt 𝓘(ℝ,ℝ) I γ t
    ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧ A.SpeedLE (γ t) v r

/-- An absolutely continuous path with an integrable bound on its symbol speed. -/
structure ACPath (γ : ℝ → X) (σ : ℝ → ℝ) (a b : ℝ) : Prop where
  ordered : a ≤ b
  continuous : ContinuousOn γ (Icc a b)
  ac : ∀ (n : ℕ) (φ : X → EuclideanSpace ℝ (Fin n)), CMDiff ∞ φ →
    AbsolutelyContinuousOnInterval (φ ∘ γ) a b
  integrable : IntervalIntegrable σ volume a b
  speed : ∀ᵐ t : ℝ, t ∈ Icc a b → A.HasSpeed γ t (σ t)

/-- The distance obtained by minimizing integrated speed over admissible paths. -/
def SubunitDistance :=
  ∀ x y, IsGLB {r : ℝ | ∃ γ σ, A.ACPath γ σ 0 1 ∧ γ 0 = x ∧ γ 1 = y ∧
    r = ∫ t in (0:ℝ)..1, σ t} (dist x y)

/-- The unit symbol bound on smooth functions touching the given function from above. -/
def Contact (f : X → ℝ) :=
  ∀ (x : X) (g : X → ℝ), CMDiff ∞ g → IsLocalMax (f-g) x → A.pair g g x ≤ 1

variable {A}
theorem HasSpeed.test (p : A.HasSpeed γ t r) (c : CMDiff ∞ f)
    (j : A.pair f f (γ t) ≤ 1) :
    ∃ d : ℝ, HasDerivAt (f ∘ γ) d t ∧ |d| ≤ r := by
  obtain ⟨v,h,s⟩ := p
  exact ⟨mvfderiv I f (γ t) v,
    hasDerivAt_comp_of_hasMFDerivAt h ((c (γ t)).mdifferentiableAt (by simp)), s _ j⟩

theorem ACPath.restrict (p : A.ACPath γ σ a b) (e : u ≤ w) (s : Icc u w ⊆ Icc a b) :
    A.ACPath γ σ u w := by
  have j : uIcc u w ⊆ uIcc a b := by rwa [uIcc_of_le e,uIcc_of_le p.ordered]
  exact ⟨e,p.continuous.mono s,fun n φ c => (p.ac n φ c).mono j,p.integrable.mono_set j,
    p.speed.mono fun _ h x => h (s x)⟩

theorem ACPath.compare (p : A.ACPath γ σ a b) {g : ℝ → ℝ}
    (c : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ t ∈ Icc a b, ∃ f : X → ℝ, CMDiff ∞ f ∧ A.pair f f (γ t) ≤ 1 ∧
      IsLocalMin (g - f ∘ γ) t) :
    g a - g b ≤ ∫ t in a..b, σ t := by
  rw [← neg_sub (g b),← c.integral_deriv_eq_sub,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_mono_ae_restrict p.ordered c.intervalIntegrable_deriv.neg
    p.integrable
  rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [p.speed,c.ae_differentiableAt] with t e j i
  obtain ⟨f,d,l,m⟩ := h t i
  obtain ⟨r,y,z⟩ := (e i).test d l
  have q := m.hasDerivAt_eq_zero ((j (Icc_subset_uIcc i)).hasDerivAt.sub y)
  simp only [Pi.neg_apply]
  linarith [abs_le.mp z]


end DiffusionSymbol
end
end LiYau
