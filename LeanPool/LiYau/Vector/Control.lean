/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Graph

/-! # Variable-field subunit arcs and the smooth dual upper bound -/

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

/-- The tangent derivative of a curve in terms of its control coefficients. -/
def Velocity (V : ι → Field I X) (γ : ℝ → X) (t : ℝ) (a : ι → ℝ) : Prop :=
  HasMFDerivAt 𝓘(ℝ,ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight
    (∑ i, a i • (V i).val (γ t)))

/-- Travel in the specified time along finitely many differentiable subunit arcs.
The control may vary with time, and no velocity is prescribed at the joins. -/
inductive Travel (V : ι → Field I X) : X → X → ℝ → Prop
  | arc {r : ℝ} {γ : ℝ → X} (p : 0 ≤ r) (c : ContinuousOn γ (Icc 0 r))
      (d : ∀ t ∈ Ioo 0 r, ∃ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 ∧ Velocity V γ t a) :
      Travel V (γ 0) (γ r) r
  | join {x y z : X} {r s : ℝ} (p : Travel V x y r) (q : Travel V y z s) :
      Travel V x z (r+s)

/-- Identification of the ambient distance with the infimum of subunit travel times. -/
def ControlDistance (V : ι → Field I X) : Prop :=
  ∀ x y, IsGLB {r | Travel V x y r} (dist x y)


omit [IsManifold I ∞ X] in
/-- Differentiate a manifold observation along a curve with the given tangent velocity. -/
theorem hasDerivAt_comp_of_hasMFDerivAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : X → B} {velocity : TangentSpace I (γ t)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight velocity))
    (c : MDifferentiableAt I 𝓘(ℝ, B) ψ (γ t)) :
    HasDerivAt (ψ ∘ γ) (mvfderiv I ψ (γ t) velocity) t := by
  have derivative := c.hasMFDerivAt
  have maps : ContinuousLinearMap.toSpanSingleton ℝ (mvfderiv I ψ (γ t) velocity) =
      (mfderiv I 𝓘(ℝ, B) ψ (γ t)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) velocity) := by
    apply ContinuousLinearMap.ext
    intro scalar
    change scalar • mvfderiv I ψ (γ t) velocity = mvfderiv I ψ (γ t) (scalar • velocity)
    rw [map_smul]
  rw [hasDerivAt_iff_hasFDerivAt, maps]
  exact (derivative.comp t h).hasFDerivAt

theorem Velocity.apply (h : Velocity V γ t a) (c : CMDiff ∞ f) :
    HasDerivAt (f ∘ γ) (∑ i, a i * horizontal (V i) f (γ t)) t := by
  have derivative := hasDerivAt_comp_of_hasMFDerivAt h ((c (γ t)).mdifferentiableAt (by simp))
  simpa only [horizontal, map_sum, map_smul, smul_eq_mul] using derivative

theorem Travel.bound (h : Travel V x y r) (c : CMDiff ∞ f)
    (b : ∀ w, horizontalPair V f f w ≤ 1) : |f x - f y| ≤ r := by
  induction h with
  | join _ _ i j => exact (abs_sub_le _ _ _).trans (add_le_add i j)
  | @arc r γ p l d =>
    rcases p.eq_or_lt with e|q
    · subst r
      simp
    have k (t) (i : t ∈ Ioo 0 r) : HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t ∧
        |deriv (f ∘ γ) t| ≤ 1 := by
      obtain ⟨a,z,u⟩ := d t i
      have j := u.apply c
      refine ⟨j.differentiableAt.hasDerivAt,?_⟩
      rw [j.deriv]
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs,one_pow]
      have g : ∑ i, horizontal (V i) f (γ t) ^ 2 ≤ 1 := by
        simpa only [sq,horizontalPair] using b (γ t)
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
        (fun i => horizontal (V i) f (γ t))).trans ((mul_le_of_le_one_left
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) z).trans g)
    obtain ⟨t,i,e⟩ := exists_deriv_eq_slope (f ∘ γ) q (c.continuous.comp_continuousOn l)
      (fun t i => (k t i).1.differentiableAt.differentiableWithinAt)
    have y := (k t i).2
    rw [e,sub_zero,abs_div,abs_of_pos q,div_le_iff₀ q,one_mul,abs_sub_comm] at y
    exact y

theorem ControlDistance.lipschitz (h : ControlDistance V) (c : CMDiff ∞ f)
    (b : ∀ w, horizontalPair V f f w ≤ 1) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  exact (h x y).2 fun _ a => Travel.bound a c b
end VectorForm
end
end LiYau
