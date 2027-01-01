/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.EvaluationLipschitz
public import LeanPool.LiYau.Vector.ACIntrinsic
public import LeanPool.LiYau.Vector.Laplacian
public import LeanPool.LiYau.Vector.Dilation
public import LeanPool.LiYau.Vector.Bump
public import LeanPool.LiYau.EvaluationPositive

/-! # Continuous Hilbert rows from smooth semigroup representatives -/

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
variable [I.Boundaryless]
include B

theorem compact_lipschitz (e : SubunitDistance V) (c : CMDiff ∞ f)
    (k : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x y, |f x - f y| ≤ C * dist x y := by
  have b : HasCompactSupport (horizontalNorm V f) := by
    apply HasCompactSupport.of_support_subset_isCompact k.isCompact
    intro x h
    by_contra n
    exact h (by simp [horizontalNorm,horizontalPair,off _ n])
  obtain ⟨C,j⟩ := b.exists_bound_of_continuous (horizontalNorm_continuous V c)
  let a := max 1 C
  have p : 0 < a := one_pos.trans_le (le_max_left _ _)
  have l : LipschitzWith 1 (fun y => a⁻¹ * f y) := by
    apply (e.admissible_iff D).mp
    apply smooth_admissible D (contMDiff_const.mul c)
    intro x
    have z : horizontalNorm V f x ≤ a :=
      (le_abs_self _).trans ((j x).trans (le_max_right _ _))
    have r : horizontalPair V f f x ≤ a^2 :=
      (Real.sqrt_le_iff.mp z).2
    have u : horizontalPair V (fun y => a⁻¹ * f y) (fun y => a⁻¹ * f y) x =
        (a^2)⁻¹ * horizontalPair V f f x := by
      simp only [horizontalPair,horizontal_scale _ _ (c x),Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [← inv_pow]; ring
    change horizontalPair V (fun y => a⁻¹ * f y) (fun y => a⁻¹ * f y) x ≤ 1
    rw [u,inv_mul_le_iff₀ (by positivity),mul_one]
    exact r
  refine ⟨a,fun x y => ?_⟩
  have z := l.dist_le_mul x y
  rwa [NNReal.coe_one,one_mul,Real.dist_eq,← mul_sub,abs_mul,abs_inv,abs_of_pos p,
    inv_mul_le_iff₀ p] at z

theorem smooth_evaluation (e : SubunitDistance V)
    (s : ∀ t > 0, ∀ v, ∃ f : X → ℝ, CMDiff ∞ f ∧ ⇑((hV).heat t v) =ᵐ[μ] f) :
    Nonempty (EvaluationRows (hV)) := by
  have q (t : ℝ) : ∃ R : X → Lp ℝ 2 μ, Continuous R ∧
      (0 < t → ∀ v, ⇑((hV).heat t v) =ᵐ[μ] fun x => inner ℝ v (R x)) := by
    by_cases j : 0 < t
    · choose u c r using s t j
      have m (x : X) : ∃ χ : X → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
          χ =ᶠ[𝓝 x] 1 ∧ ∀ v, ∃ C : ℝ, ∀ y z, |χ y * u v y - χ z * u v z| ≤ C * dist y z := by
        obtain ⟨χ,l,k,_,_,n⟩ := bump I (isCompact_singleton (x:=x)) isOpen_univ (subset_univ _)
        exact ⟨χ,l.continuous,k,n x (mem_singleton _),
          fun v => compact_lipschitz B e (l.mul (c v)) k.mul_right⟩
      obtain ⟨R,a,l⟩ := rows_of_lipschitz ((hV).heatMap t) (fun v => (c v).continuous) r m
      exact ⟨R,a,fun _ v => (r v).trans (Eventually.of_forall fun x => (l v x).symm)⟩
    exact ⟨fun _ => 0,continuous_const,fun h => (j h).elim⟩
  choose R c l using q
  exact ⟨⟨R,fun t _ => c t,l⟩⟩

end VectorForm
end
end LiYau
