/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ControlMetric
public import LeanPool.LiYau.Lie.Graph

/-! # Distance scaling from the horizontal differential at the identity -/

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
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable {T : X ≃* X} {b : ℝ}

/-- Differential of a group automorphism on the horizontal directions at the identity. -/
def Scales (V : ι → GroupLieAlgebra I X) (T : X ≃* X) (b : ℝ) : Prop :=
  ∀ i, mfderiv I I T 1 (V i) = b • mulInvariantVectorField (V i) (T 1)

omit [Fintype ι] in
theorem Scales.derivative (h : Scales V T b) (m : CMDiff ∞ T) (c : CMDiff ∞ f)
    (i : ι) (x : X) : horizontal (V i) (f ∘ T) x = b * horizontal (V i) f (T x) := by
  have e : (f ∘ T) ∘ (x * ·) = (f ∘ (T x * ·)) ∘ T := by ext; simp
  have p := horizontal_shift (V i) (c.comp m) x 1
  rw [mul_one,e] at p
  rw [← p]
  have u : mulInvariantVectorField (V i) 1 = V i := by
    unfold mulInvariantVectorField
    rw [show (fun x : X => 1*x) = id by ext; simp,mfderiv_id]
    rfl
  have j : CMDiff ∞ (f ∘ (T x * ·)) := c.comp contMDiff_mul_left
  have l := horizontal_shift (V i) c (T x) (T 1)
  unfold horizontal at l ⊢
  rw [u,mvfderiv_comp_apply _ ((j _).mdifferentiableAt (by simp))
    ((m _).mdifferentiableAt (by simp)),h i,map_smul,smul_eq_mul,l,map_one,mul_one]

theorem Scales.pair (h : Scales V T b) (m : CMDiff ∞ T) (c : CMDiff ∞ f) (x : X) :
    horizontalPair V (f ∘ T) (f ∘ T) x = b^2 * horizontalPair V f f (T x) := by
  unfold horizontalPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.derivative m c]
  ring

omit [LieGroup I ∞ X] in
theorem pair_scale (V : ι → GroupLieAlgebra I X) (c : CMDiff ∞ f) (b : ℝ) (x : X) :
    horizontalPair V (b • f) (b • f) x = b^2 * horizontalPair V f f x := by
  unfold horizontalPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have j : horizontal (V i) (b • f) x = b * horizontal (V i) f x :=
    component_smul V c b (some i) x
  rw [j]
  ring

theorem Scales.distance (h : Scales V T b) (m : CMDiff ∞ T) (n : CMDiff ∞ T.symm)
    (p : 0 < b) (A : HorizontalMetric V) (x y : X) :
    dist (T x) (T y) = b * dist x y := by
  apply le_antisymm
  · apply (A (T x) (T y)).2
    rintro _ ⟨f,c,k,rfl⟩
    have q : ∀ z, horizontalPair V (b⁻¹ • (f ∘ T)) (b⁻¹ • (f ∘ T)) z ≤ 1 := by
      intro z
      rw [pair_scale V (c.comp m),h.pair m c,← mul_assoc,← mul_pow,inv_mul_cancel₀ p.ne',
        one_pow,one_mul]
      exact k _
    have i : b⁻¹ * f (T x) - b⁻¹ * f (T y) ≤ dist x y :=
      (A x y).1 ⟨_,contMDiff_const.mul (c.comp m),q,rfl⟩
    rwa [← mul_sub,inv_mul_le_iff₀ p] at i
  rw [← le_div_iff₀' p]
  apply (A x y).2
  rintro _ ⟨f,c,k,rfl⟩
  have q : ∀ z, horizontalPair V (b • (f ∘ T.symm)) (b • (f ∘ T.symm)) z ≤ 1 := by
    intro z
    rw [pair_scale V (c.comp n),← T.apply_symm_apply z,← h.pair m (c.comp n)]
    simpa [Function.comp_def] using k (T.symm z)
  have i := (A (T x) (T y)).1 ⟨_,contMDiff_const.mul (c.comp n),q,rfl⟩
  apply (le_div_iff₀' p).mpr
  simpa [mul_sub] using i

end Horizontal
end
end LiYau
