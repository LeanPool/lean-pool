/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Bochner

/-! # Absorbing the commutator terms on a compact full-rank system -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
local notation "Y" => horizontal
namespace Bochner

theorem component (V : ι → Field I X) (i : ι) (f : X → ℝ) (x : X) :
    Y (V i) f x ^ 2 ≤ horizontalPair V f f x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => Y (V j) f x * Y (V j) f x)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ _)

theorem column (V : ι → Field I X) (i : ι) (f : X → ℝ) (x : X) :
    horizontalPair V (Y (V i) f) (Y (V i) f) x ≤ hessian V f x :=
  Finset.single_le_sum (f := fun j => horizontalPair V (Y (V j) f) (Y (V j) f) x)
    (fun _ _ => pair_pos _ _ _) (Finset.mem_univ i)

theorem hessian_pos (V : ι → Field I X) (f : X → ℝ) (x : X) : 0 ≤ hessian V f x :=
  Finset.sum_nonneg fun _ _ => pair_pos _ _ _

theorem absorb {u e g h C δ : ℝ} (p : 0 < C) (d : 0 < δ)
    (a : u ^ 2 ≤ g) (m : e ^ 2 ≤ C * (g + h)) :
    -(C/δ+δ)*g - δ*h ≤ u*e := by
  apply le_of_mul_le_mul_left _ (mul_pos p d)
  field_simp
  nlinarith [sq_nonneg (C*u + δ*e),sq_nonneg (C*u),sq_nonneg (δ*e),
    mul_le_mul_of_nonneg_left a (sq_nonneg C),mul_le_mul_of_nonneg_left m (sq_nonneg δ)]

variable [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]
  [CompactSpace X]
  (s : SmoothDensity I μ ν) (b : ∀ x, FullRank V x)
include s b

theorem err_bound (i j : ι) {a : X → ℝ} (d : CMDiff ∞ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℝ, CMDiff ∞ f → ∀ x,
      error (V j) (V i) a f x ^ 2 ≤ C * (horizontalPair V f f x + hessian V f x) := by
  obtain ⟨B,p,l⟩ := s.field_bound b (lie (V j) (V i))
  obtain ⟨M,q,t⟩ := s.field_bound b (lie (V j) (lie (V j) (V i)))
  obtain ⟨R,k⟩ := isCompact_univ.exists_bound_of_continuousOn d.continuous.continuousOn
  obtain ⟨S,u⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (smooth (V i) d).continuous.continuousOn
  refine ⟨4 * (4*B + M + R^2*B + S^2) + 1,by positivity,?_⟩
  intro f c x
  rw [error_eq s _ _ d c]
  have z := pair_pos V f x
  have y := hessian_pos V f x
  have r := (l x _ (smooth (V j) c)).trans (mul_le_mul_of_nonneg_left (column V j f x) p)
  have m := t x f c
  have v := l x f c
  have n := component V j f x
  have o (a b c d : ℝ) : (2*a + b - c + d)^2 ≤ 4*(4*a^2+b^2+c^2+d^2) := by
    nlinarith [sq_nonneg (2*a-b),sq_nonneg (c+d),sq_nonneg (2*a+b+c-d)]
  refine (o _ _ _ _).trans ?_
  rw [mul_pow,mul_pow]
  have K : (a x)^2 ≤ R^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (k x trivial) _
  have U : (Y (V i) a x)^2 ≤ S^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (u x trivial) _
  have w := mul_le_mul K v (sq_nonneg _) (sq_nonneg R)
  have W := mul_le_mul U n (sq_nonneg _) (sq_nonneg S)
  nlinarith [mul_nonneg p z,mul_nonneg q y,mul_nonneg (mul_nonneg (sq_nonneg R) p) y,
    mul_nonneg (sq_nonneg S) y]


theorem bochner_bound (a : ∀ i, CMDiff ∞ (A i)) :
    ∃ R : ℝ, ∀ f : X → ℝ, CMDiff ∞ f → ∀ x,
      hessian V f x / 2 - R * horizontalPair V f f x ≤
        laplace V A (horizontalPair V f f) x / 2 - horizontalPair V f (laplace V A f) x := by
  choose C p h using fun i j => err_bound s b i j (a j)
  let m : ℝ := Fintype.card ι
  let δ : ℝ := 1 / (2 * (m^2 + 1))
  have d : 0 < δ := by unfold δ; positivity
  have t : m * (m * δ) ≤ 1/2 := by
    unfold δ
    field_simp
    linarith
  refine ⟨∑ i, ∑ j, (C i j / δ + δ),?_⟩
  intro f c x
  rw [expansion _ a c]
  have v : ∑ i, ∑ j, (-(C i j / δ + δ) * horizontalPair V f f x - δ * hessian V f x)
      ≤ ∑ i, ∑ j, Y (V i) f x * error (V j) (V i) (A j) f x :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      absorb (p i j) d (component V i f x) (h i j f c x)
  simp only [Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib,
    ← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
  have l := mul_le_mul_of_nonneg_right t (hessian_pos V f x)
  unfold m at l
  linarith

end Bochner
end
end LiYau.VectorForm
