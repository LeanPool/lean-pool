/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CenteringTwirl

/-! Actual diamond contraction of finite averaging, with no projection
norm or factorization hypothesis. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Kronecker
namespace C113.SchattenOne.Centering
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Map" => Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ

omit [Fintype n] [DecidableEq n] in
lemma matrixAmplification_comp {m : Type*} (F G : Map)
    (X : Matrix (n × m) (n × m) ℂ) :
    C113.matrixAmplification (F.comp G) X =
      C113.matrixAmplification F (C113.matrixAmplification G X) := by
  ext a b; rfl

omit [Fintype n] [DecidableEq n] in
lemma matrixAmplification_sum {m a : Type*} [Fintype a] (F : a → Map)
    (X : Matrix (n × m) (n × m) ℂ) :
    C113.matrixAmplification ((∑ i, F i) : Map) X = ∑ i, C113.matrixAmplification (F i) X := by
  ext x y
  let Y : Matrix n n ℂ := Matrix.of (fun i j ↦ X (i, x.2) (j, y.2))
  change ((∑ i, F i) Y) x.1 y.1 = (∑ i, C113.matrixAmplification (F i) X) x y
  rw [LinearMap.sum_apply, Matrix.sum_apply, Matrix.sum_apply]
  rfl

lemma norm_sum_le {a : Type*} (s : Finset a) (X : a → Matrix n n ℂ) :
    norm (∑ i ∈ s, X i) ≤ ∑ i ∈ s, norm (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (norm_add_le_all_matrices _ _).trans (add_le_add (le_refl _) ih)

/-- Conjugate a linear map by left multiplication by `U` and its adjoint. -/
def leftTranslate (U : Matrix n n ℂ) (T : Map) : Map :=
  (leftMulMap Uᴴ).comp (T.comp (leftMulMap U))

/-- Conjugate a linear map by right multiplication by `U` and its adjoint. -/
def rightTranslate (U : Matrix n n ℂ) (T : Map) : Map :=
  (rightMulMap U).comp (T.comp (rightMulMap Uᴴ))

lemma leftTranslate_probe {m : ℕ}
    (T : Map) (hb : BddAbove (diamondValues T)) (U : Matrix n n ℂ)
    (hU : ‖U‖ ≤ 1) (hUs : ‖Uᴴ‖ ≤ 1)
    (X : Matrix (n × Fin m) (n × Fin m) ℂ) (hX : norm X ≤ 1) :
    norm (C113.matrixAmplification (leftTranslate U T) X) ≤ diamondNorm T := by
  let Y := C113.matrixAmplification (leftMulMap U) X
  have hY : norm Y ≤ 1 := by
    exact (leftMul_amplification_norm_le U X).trans (by nlinarith [norm_nonneg X])
  have hT : norm (C113.matrixAmplification T Y) ≤ diamondNorm T :=
    le_csSup hb ⟨m, Y, hY, rfl⟩
  rw [leftTranslate, matrixAmplification_comp, matrixAmplification_comp]
  exact (leftMul_amplification_norm_le Uᴴ _).trans (by
    change ‖Uᴴ‖ * norm (C113.matrixAmplification T Y) ≤ diamondNorm T
    nlinarith [norm_nonneg (C113.matrixAmplification T Y)])

lemma rightTranslate_probe (T : Map) (hb : BddAbove (diamondValues T))
    (U : Matrix n n ℂ) (hU : ‖U‖ ≤ 1) (hUs : ‖Uᴴ‖ ≤ 1)
    {m : ℕ} (X : Matrix (n × Fin m) (n × Fin m) ℂ) (hX : norm X ≤ 1) :
    norm (C113.matrixAmplification (rightTranslate U T) X) ≤ diamondNorm T := by
  let Y := C113.matrixAmplification (rightMulMap Uᴴ) X
  have hY : norm Y ≤ 1 := by
    exact (rightMul_amplification_norm_le Uᴴ X).trans (by nlinarith [norm_nonneg X])
  have hT : norm (C113.matrixAmplification T Y) ≤ diamondNorm T :=
    le_csSup hb ⟨m, Y, hY, rfl⟩
  rw [rightTranslate, matrixAmplification_comp, matrixAmplification_comp]
  exact (rightMul_amplification_norm_le U _).trans (by
    change ‖U‖ * norm (C113.matrixAmplification T Y) ≤ diamondNorm T
    nlinarith [norm_nonneg (C113.matrixAmplification T Y)])

/-- Average the left translations over the signed permutations. -/
def leftAverage (T : Map) : Map :=
  (Fintype.card (twirlIndex n) : ℂ)⁻¹ • ∑ a : twirlIndex n, leftTranslate (twirlMatrix a) T

/-- Average the right translations over the signed permutations. -/
def rightAverage (T : Map) : Map :=
  (Fintype.card (twirlIndex n) : ℂ)⁻¹ • ∑ a : twirlIndex n, rightTranslate (twirlMatrix a) T

lemma averaged_probe {a : Type*} [Fintype a] [Nonempty a] (F : a → Map)
    (D : ℝ) {m : ℕ} (X : Matrix (n × Fin m) (n × Fin m) ℂ)
    (hF : ∀ i, norm (C113.matrixAmplification (F i) X) ≤ D) :
    norm (C113.matrixAmplification (((Fintype.card a : ℂ)⁻¹ • ∑ i, F i) : Map) X) ≤ D := by
  have hc : (0 : ℝ) < Fintype.card a := by exact_mod_cast Fintype.card_pos
  rw [matrixAmplification_smul, matrixAmplification_sum, norm_smul]
  have hs := norm_sum_le Finset.univ (fun i => C113.matrixAmplification (F i) X)
  have hsum : (∑ i : a, norm (C113.matrixAmplification (F i) X)) ≤ (Fintype.card a : ℝ) * D := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hF i)
  have hnorm : ‖(Fintype.card a : ℂ)⁻¹‖ = (Fintype.card a : ℝ)⁻¹ := by simp
  rw [hnorm]
  calc
    _ ≤ (Fintype.card a : ℝ)⁻¹ * ((Fintype.card a : ℝ) * D) :=
      mul_le_mul_of_nonneg_left (hs.trans hsum) (inv_nonneg.mpr hc.le)
    _ = D := by field_simp

lemma leftAverage_probe (T : Map) (hb : BddAbove (diamondValues T))
    {m : ℕ} (X : Matrix (n × Fin m) (n × Fin m) ℂ) (hX : norm X ≤ 1) :
    norm (C113.matrixAmplification (leftAverage T) X) ≤ diamondNorm T := by
  apply averaged_probe (fun a : twirlIndex n => leftTranslate (twirlMatrix a) T) (diamondNorm T) X
  intro a
  exact leftTranslate_probe T hb (twirlMatrix a) (twirlMatrix_norm_le a)
    (twirlMatrix_star_norm_le a) X hX

lemma rightAverage_probe (T : Map) (hb : BddAbove (diamondValues T))
    {m : ℕ} (X : Matrix (n × Fin m) (n × Fin m) ℂ) (hX : norm X ≤ 1) :
    norm (C113.matrixAmplification (rightAverage T) X) ≤ diamondNorm T := by
  apply averaged_probe (fun a : twirlIndex n => rightTranslate (twirlMatrix a) T) (diamondNorm T) X
  intro a
  exact rightTranslate_probe T hb (twirlMatrix a) (twirlMatrix_norm_le a)
    (twirlMatrix_star_norm_le a) X hX

lemma leftAverage_bddAbove (T : Map) (hb : BddAbove (diamondValues T)) :
    BddAbove (diamondValues (leftAverage T)) := by
  refine ⟨diamondNorm T, ?_⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact leftAverage_probe T hb X hX

lemma rightAverage_bddAbove (T : Map) (hb : BddAbove (diamondValues T)) :
    BddAbove (diamondValues (rightAverage T)) := by
  refine ⟨diamondNorm T, ?_⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact rightAverage_probe T hb X hX

theorem leftAverage_diamond_le (T : Map) (hb : BddAbove (diamondValues T)) :
    diamondNorm (leftAverage T) ≤ diamondNorm T := by
  apply csSup_le ⟨0, zero_mem_diamondValues _⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact leftAverage_probe T hb X hX

theorem rightAverage_diamond_le (T : Map) (hb : BddAbove (diamondValues T)) :
    diamondNorm (rightAverage T) ≤ diamondNorm T := by
  apply csSup_le ⟨0, zero_mem_diamondValues _⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact rightAverage_probe T hb X hX

/-- Remove the left and right averages in succession. -/
def centerMap (T : Map) : Map := (T - leftAverage T) - rightAverage (T - leftAverage T)

theorem centerMap_diamond_le (T : Map) (hb : BddAbove (diamondValues T)) :
    diamondNorm (centerMap T) ≤ 4 * diamondNorm T := by
  have hL := leftAverage_bddAbove T hb
  have hsub := diamondValues_sub_bddAbove T (leftAverage T) hb hL
  have h1 := diamondNorm_sub_le T (leftAverage T) hb hL
  have h2 := leftAverage_diamond_le T hb
  have hR := rightAverage_bddAbove (T - leftAverage T) hsub
  have h3 := diamondNorm_sub_le (T - leftAverage T) (rightAverage (T - leftAverage T)) hsub hR
  have h4 := rightAverage_diamond_le (T - leftAverage T) hsub
  unfold centerMap
  linarith

end C113.SchattenOne.Centering
