/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109RationalGuards

/-! Clear the entries of a finite cycle matrix by one common denominator.
The column Gram determinant becomes a polynomial with an exact scaling identity. -/

@[expose] public section

open Matrix C109CycleReduction CXS61.SharedRankOneCycles
open CXS6106n.RationalCertificateClearing

namespace C109GramPolynomial

noncomputable section

variable {σ P : Type*} [Fintype P] [DecidableEq P]

/-- A common denominator for all rational matrix entries. -/
def common (Y : Matrix (Edge P) (Edge P) (RationalExpression σ)) : Polynomial σ :=
  ∏ q : Edge P × Edge P, (Y q.1 q.2).clear.denominator

/-- Entry numerator after using the same denominator for the whole matrix. -/
def scaled (Y : Matrix (Edge P) (Edge P) (RationalExpression σ)) (i j : Edge P) : Polynomial σ :=
  (Y i j).clear.numerator *
    ∏ q ∈ (Finset.univ : Finset (Edge P × Edge P)).erase (i,j),
      (Y q.1 q.2).clear.denominator

/-- The polynomial stack has the same row scaling on both scalar and matrix rows. -/
def stack (Y : Matrix (Edge P) (Edge P) (RationalExpression σ)) :
    Matrix (Fin 2 × (Unit ⊕ Edge P)) (Edge P) (Polynomial σ) :=
  fun r e ↦ MvPolynomial.C (cycle r.1 e) *
    match r.2 with
    | .inl _ => common Y
    | .inr i => scaled Y i e

/-- The polynomial guard for a pure path branch. -/
def gram (Y : Matrix (Edge P) (Edge P) (RationalExpression σ)) : Polynomial σ :=
  ((stack Y)ᵀ * stack Y).det

private theorem scaled_eval (Y : Matrix (Edge P) (Edge P) (RationalExpression σ))
    (x : σ → ℝ) (hv : ∀ i j, (Y i j).ValidAt x) (i j : Edge P) :
    MvPolynomial.eval x (scaled Y i j) =
      MvPolynomial.eval x (common Y) * (Y i j).evaluate x := by
  obtain ⟨_, hd, he⟩ := (Y i j).clear_spec x ((Y i j).validAt_safety x (hv i j))
  have hprod := Finset.mul_prod_erase (Finset.univ : Finset (Edge P × Edge P))
    (fun q ↦ (Y q.1 q.2).clear.denominator) (Finset.mem_univ (i,j))
  change (Y i j).clear.denominator *
    (∏ q ∈ (Finset.univ : Finset (Edge P × Edge P)).erase (i,j), (Y q.1 q.2).clear.denominator) =
    common Y at hprod
  rw [scaled, ← hprod, map_mul, map_mul, he]
  field_simp

private theorem stack_eval (Y : Matrix (Edge P) (Edge P) (RationalExpression σ))
    (x : σ → ℝ) (hv : ∀ i j, (Y i j).ValidAt x) :
    (stack Y).map (MvPolynomial.eval x) =
      MvPolynomial.eval x (common Y) •
        cycleStack (fun i j ↦ (Y i j).evaluate x) (cycle (P := P)) := by
  ext r e
  rcases r with ⟨q, k⟩
  rcases k with _ | i
  · change MvPolynomial.eval x (MvPolynomial.C (cycle q e) * common Y) =
      MvPolynomial.eval x (common Y) * cycle q e
    simp only [map_mul, MvPolynomial.eval_C]
    exact mul_comm _ _
  · change MvPolynomial.eval x (MvPolynomial.C (cycle q e) * scaled Y i e) =
      MvPolynomial.eval x (common Y) * ((Y i e).evaluate x * cycle q e)
    simp only [map_mul, MvPolynomial.eval_C, scaled_eval Y x hv]
    ring

/-- Clearing denominators preserves nonvanishing whenever all entry
expressions are valid. -/
theorem gram_eval_ne_zero_iff
    (Y : Matrix (Edge P) (Edge P) (RationalExpression σ))
    (x : σ → ℝ) (hv : ∀ i j, (Y i j).ValidAt x) :
    MvPolynomial.eval x (gram Y) ≠ 0 ↔
      let M := cycleStack (fun i j ↦ (Y i j).evaluate x) (cycle (P := P))
      (Mᵀ * M).det ≠ 0 := by
  have hD : MvPolynomial.eval x (common Y) ≠ 0 := by
    rw [common, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro q _
    exact ((Y q.1 q.2).clear_spec x
      ((Y q.1 q.2).validAt_safety x (hv q.1 q.2))).2.1
  unfold gram
  rw [RingHom.map_det]
  change (((stack Y)ᵀ * stack Y).map (MvPolynomial.eval x)).det ≠ 0 ↔ _
  rw [Matrix.map_mul, Matrix.transpose_map, stack_eval Y x hv]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.det_smul]
  exact ⟨fun h ↦ (mul_ne_zero_iff.mp h).2,
    fun h ↦ mul_ne_zero (pow_ne_zero _ (mul_ne_zero hD hD)) h⟩

end

end C109GramPolynomial

end
