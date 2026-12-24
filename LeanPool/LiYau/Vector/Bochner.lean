/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FrameControl

/-! # Bochner expansion for a sum of squares with smooth drift -/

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

omit [Fintype ι] in
theorem add (v : Field I X) (c : CMDiff ∞ f) (d : CMDiff ∞ g) :
    Y v (f+g) = Y v f + Y v g := by
  ext x
  simp only [horizontal,Pi.add_apply,mvfderiv_add ((c x).mdifferentiableAt (by simp))
    ((d x).mdifferentiableAt (by simp))]
  rfl

omit [Fintype ι] in
theorem sub (v : Field I X) (c : CMDiff ∞ f) (d : CMDiff ∞ g) :
    Y v (f-g) = Y v f - Y v g := by
  ext x
  simp only [horizontal,Pi.sub_apply,mvfderiv_sub ((c x).mdifferentiableAt (by simp))
    ((d x).mdifferentiableAt (by simp))]
  rfl

omit [Fintype ι] in
theorem sum (v : Field I X) {F : ι → X → ℝ} (c : ∀ i, CMDiff ∞ (F i)) (S : Finset ι) :
    Y v (fun x => ∑ i ∈ S, F i x) = fun x => ∑ i ∈ S, Y v (F i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => ext x; simp [horizontal,mvfderiv_const]
  | @insert i S h ih =>
    simp_rw [Finset.sum_insert h]
    exact (add v (c i) (ContMDiff.sum (t := S) fun j _ => c j)).trans
      (congrArg (Y v (F i) + ·) ih)

/-- The corrected second-order operator for one field with drift coefficient `a`. -/
def part (v : Field I X) (a f : X → ℝ) : X → ℝ := Y v (Y v f) - a * Y v f

omit [Fintype ι] in
theorem square (v : Field I X) (a : X → ℝ) (c : CMDiff ∞ f) (x : X) :
    part v a (f*f) x = 2 * ((Y v f x)^2 + f x * part v a f x) := by
  have t : Y v (f*f) = f * Y v f + f * Y v f := funext (horizontal_mul v c c)
  have h : CMDiff ∞ (f * Y v f) := c.mul (smooth v c)
  unfold part
  rw [t,add v h h]
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,horizontal_mul v c (smooth v c)]
  ring


theorem part_sum (v : Field I X) (a : X → ℝ) {F : ι → X → ℝ} (c : ∀ i, CMDiff ∞ (F i))
    (x : X) : part v a (fun y => ∑ i, F i y) x = ∑ i, part v a (F i) x := by
  unfold part
  rw [sum _ c,sum _ (fun i => smooth v (c i))]
  simp only [Pi.mul_apply,Pi.sub_apply,Finset.mul_sum,Finset.sum_sub_distrib]

/-- The squared horizontal Hessian norm appearing in the Bochner identity. -/
def hessian (V : ι → Field I X) (f : X → ℝ) (x : X) :=
  ∑ i, horizontalPair V (Y (V i) f) (Y (V i) f) x

/-- The commutator between a corrected second-order operator and a field derivative. -/
def error (v w : Field I X) (a f : X → ℝ) (x : X) :=
  part v a (Y w f) x - Y w (part v a f) x

theorem expansion (V : ι → Field I X) (a : ∀ i, CMDiff ∞ (A i)) (c : CMDiff ∞ f) (x : X) :
    laplace V A (horizontalPair V f f) x / 2 - horizontalPair V f (laplace V A f) x =
      hessian V f x + ∑ i, ∑ j, Y (V i) f x * error (V j) (V i) (A j) f x := by
  let G := fun i => Y (V i) f
  have b (i) : CMDiff ∞ (G i) := smooth _ c
  have h (j) : CMDiff ∞ (part (V j) (A j) f) :=
    (smooth _ (b j)).sub ((a j).mul (b j))
  have t : laplace V A (horizontalPair V f f) x =
      2 * ∑ i, (horizontalPair V (G i) (G i) x + ∑ j, G i x * part (V j) (A j) (G i) x) := by
    change (∑ j, part (V j) (A j) (fun y => ∑ i, (G i * G i) y) x) = _
    simp_rw [part_sum _ _ (F := fun i => G i * G i) (fun i => (b i).mul (b i))]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [square _ _ (b i),← Finset.mul_sum,Finset.sum_add_distrib,sq]
    rw [Finset.mul_sum (a := G i x)]
    rfl
  rw [t,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have l : laplace V A f = fun y => ∑ j, part (V j) (A j) f y := rfl
  rw [l]
  simp only [horizontalPair,sum _ h,error,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,hessian,G]
  ring


variable [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]

omit [Fintype ι] in
theorem error_eq (s : SmoothDensity I μ ν) (v w : Field I X) {a : X → ℝ}
    (b : CMDiff ∞ a) (c : CMDiff ∞ f) (x : X) :
    error v w a f x =
      2 * Y (lie v w) (Y v f) x + Y (lie v (lie v w)) f x -
        a x * Y (lie v w) f x + Y w a x * Y v f x := by
  have t : Y (lie v w) f = Y v (Y w f) - Y w (Y v f) :=
    funext (s.action v w c)
  rw [error,part,part,sub w (smooth v (smooth v c)) (b.mul (smooth v c)),
    Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,horizontal_mul w b (smooth v c),
    s.action v (lie v w) c,s.action v w (smooth v c),t,
    sub v (smooth v (smooth w c)) (smooth w (smooth v c))]
  simp only [Pi.sub_apply]
  ring

end Bochner
end
end LiYau.VectorForm
