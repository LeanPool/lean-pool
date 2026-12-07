/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Joint.Physical
public import LeanPool.C182DirectionalRank.C182Joint.Limit

/-! Convert the positive sector/minor series back to the standard, UNTILTED physical
finite-rank determinant D(I-K+weighted K). This changes the matrix, not just its label. -/

@[expose] public section
noncomputable section
open MeasureTheory Finset C182Fredholm C182Law
open scoped ComplexConjugate ENNReal Topology
namespace C182Joint
variable {X I : Type*} [MeasurableSpace X] [DecidableEq I]
/-- Rescale each mode by the square root of its reciprocal unoccupied weight. -/
def modeScaled (x : I → ℝ) (f : I → X → ℂ) (i : I) (p : X) := (scale (x i):ℂ) * f i p
omit [DecidableEq I] in
theorem modeGram (μ : Measure X) (x : I → ℝ) (f : I → X → ℂ) (a : X → ℝ) (s : Finset I)
    (i j : s) :
    gramMatrix μ (fun j : s => marked a (modeScaled x f) j.val) i j =
    (scale (x i.val):ℂ) * (scale (x j.val):ℂ) * gramMatrix μ (fun j : s => marked a f
        j.val) i j := by
  change (∫ y, _ ∂μ) = _ * ∫ y, _ ∂μ
  rw [←integral_const_mul];apply integral_congr_ae;apply Filter.Eventually.of_forall;intro y
  simp only [marked,modeScaled,map_mul,Complex.conj_ofReal];ring

/-- Add the unoccupied-weight diagonal to the marked Gram matrix on a finite set of modes. -/
def pencil (μ : Measure X) (x : I → ℝ) (f : I → X → ℂ) (a : X → ℝ) (s : Finset I) : Matrix s s ℂ :=
  Matrix.diagonal (fun i => ((1-x i.val:ℝ):ℂ)) + gramMatrix μ (fun j : s => marked a f j.val)
theorem pencil_normalization (μ : Measure X) (x : I → ℝ) (f : I → X → ℂ) (a : X → ℝ)
    (hx : ∀ i, x i < 1) (s : Finset I) :
    (1+gramMatrix μ (fun j : s => marked a (modeScaled x f) j.val)).det.re /
      (∏ i ∈ s, (1+odds x i)) = (pencil μ x f a s).det.re := by
  classical
  let v (i : s) : ℂ := scale (x i.val)
  let D := Matrix.diagonal v
  have h1 (i) : 0 < 1-x i := sub_pos.mpr (hx i)
  have sq (i) : (scale (x i))^2 = (1-x i)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (h1 i).le)
  have odds' (i) : 1+odds x i = (1-x i)⁻¹ := by
    unfold odds;field_simp [(h1 i).ne'];ring
  have neutral (i : s) : v i * v i * ((1-x i.val:ℝ):ℂ) = 1 := by
    change (scale (x i.val):ℂ) * (scale (x i.val):ℂ) * ((1-x i.val:ℝ):ℂ) = 1
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←pow_two,sq,inv_mul_cancel₀ (h1 _).ne',
        Complex.ofReal_one]
  have eq : (1+gramMatrix μ (fun j : s => marked a (modeScaled x f) j.val)) =
      D * pencil μ x f a s * D := by
    ext i j
    simp only [D,Matrix.mul_diagonal,Matrix.diagonal_mul,pencil,Matrix.add_apply,modeGram,
      Matrix.diagonal_apply,Matrix.one_apply]
    by_cases e : i=j
    · subst j;simp only [ite_true];dsimp only [D,v] at *
      linear_combination -(neutral i)
    · simp only [ite_eq_right e,zero_add];dsimp [v];ring
  let d := ∏ i ∈ s, scale (x i)
  have dd : D.det = (d:ℂ) := by
    rw [Matrix.det_diagonal,←Complex.ofReal_prod];exact congrArg Complex.ofReal
        (Finset.prod_coe_sort s (fun i => scale (x i)))
  have d2 : d*d = ∏ i ∈ s,(1+odds x i) := by
    dsimp only [d];rw [←Finset.prod_mul_distrib];apply Finset.prod_congr rfl
    intro i _;rw [←pow_two,sq,odds']
  have pos : 0 < ∏ i ∈ s, (1+odds x i) := Finset.prod_pos fun i _ =>
      by rw [odds'];exact inv_pos.mpr (h1 i)
  rw [eq,Matrix.det_mul,Matrix.det_mul,dd,div_eq_iff pos.ne']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  rw [←d2];ring
end C182Joint
