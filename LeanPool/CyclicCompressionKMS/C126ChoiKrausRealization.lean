/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126PsdPurification
public import LeanPool.CyclicCompressionKMS.C126TypedCyclicPhysicalRealization

/-!
Finite PSD Choi square factor, explicit column reshape, and actual physical
realization. No channel, representation, completeness, or desired output is a
premise. The partial trace is used with swapped input indices in completeness.
All finite types, including empty types, are admitted by the statements.
-/

@[expose] public section

noncomputable section

namespace C126ChoiKrausRealization

open C126PsdPurification C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix ComplexOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Reshape column r of the actual positive square factor into a Kraus matrix. -/
def choiKraus (J : Matrix (B × A) (B × A) ℂ) (r : B × A) : Rect B A :=
  Matrix.of fun b i => purificationFactor J (b,i) r

/-- Choi action in the output-first, input-second coordinate convention. -/
def choiAction (J : Matrix (B × A) (B × A) ℂ) (X : Rect A A) : Rect B B :=
  Matrix.of fun b c => ∑ i, ∑ j, J (b,i) (c,j) * X i j

/-- Each Choi coefficient is the column-factor contraction, including complex
non-real off-diagonal entries. -/
theorem choiKraus_coefficient (J : Matrix (B × A) (B × A) ℂ)
    (hJ : J.PosSemidef) (b c : B) (i j : A) :
    (∑ r, choiKraus J r b i * star (choiKraus J r c j)) = J (b,i) (c,j) := by
  have h := congrFun (congrFun (purificationFactor_factorization J hJ) (b,i)) (c,j)
  simpa only [choiKraus, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply] using h

/-- The input indices swap before applying the actual partial trace identity. -/
theorem choiKraus_weight_entry (J : Matrix (B × A) (B × A) ℂ)
    (hJ : J.PosSemidef) (i j : A) :
    (∑ r, (choiKraus J r)ᴴ * choiKraus J r) i j =
      ∑ b, J (b,j) (b,i) := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ r, star (choiKraus J r b i) * choiKraus J r b j) =
        ∑ r, choiKraus J r b j * star (choiKraus J r b i) := by
      apply Finset.sum_congr rfl
      intro r _
      exact mul_comm _ _
    _ = J (b,j) (b,i) := choiKraus_coefficient J hJ b b j i

theorem choiKraus_complete (J : Matrix (B × A) (B × A) ℂ)
    (hJ : J.PosSemidef)
    (hTP : ∀ i j, (∑ b, J (b, i) (b, j)) = (1 : Rect A A) i j) :
    Complete (choiKraus J) := by
  ext i j
  rw [choiKraus_weight_entry J hJ, hTP j i]
  simp only [Matrix.one_apply, eq_comm]

/-- Exact Kraus/Choi equality on every complex input, with no positivity or
Hermiticity restriction on X. -/
theorem choiKraus_action (J : Matrix (B × A) (B × A) ℂ)
    (hJ : J.PosSemidef) (X : Rect A A) :
    applyKraus (choiKraus J) X = choiAction J X := by
  ext b c
  simp only [applyKraus, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, choiAction, Matrix.of_apply]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ r, choiKraus J r b i * X i j * star (choiKraus J r c j)) =
        (∑ r, choiKraus J r b i * star (choiKraus J r c j)) * X i j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = J (b,i) (c,j) * X i j := by rw [choiKraus_coefficient J hJ]

/-- The actual complex-linear map on the accepted raw-function Mat interface.
Matrix.of and its inverse explicitly transport the Kraus linear map. -/
def choiLinear (J : Matrix (B × A) (B × A) ℂ) : Mat A →ₗ[ℂ] Mat B where
  toFun X := Matrix.of.symm (krausLinear (choiKraus J) (Matrix.of X))
  map_add' X Y := by
    exact congrArg Matrix.of.symm ((krausLinear (choiKraus J)).map_add
      (Matrix.of X) (Matrix.of Y))
  map_smul' z X := by
    exact congrArg Matrix.of.symm ((krausLinear (choiKraus J)).map_smul z (Matrix.of X))

theorem choiLinear_represents (J : Matrix (B × A) (B × A) ℂ) :
    Represents (choiKraus J) (choiLinear J) := by
  intro X
  rfl

theorem choiLinear_action (J : Matrix (B × A) (B × A) ℂ)
    (hJ : J.PosSemidef) (X : Mat A) :
    Matrix.of (choiLinear J X) = choiAction J (Matrix.of X) :=
  choiKraus_action J hJ (Matrix.of X)

theorem choiLinear_trace (J : Matrix (B × A) (B × A) ℂ)
    (hJ : J.PosSemidef)
    (hTP : ∀ i j, (∑ b, J (b, i) (b, j)) = (1 : Rect A A) i j) (X : Mat A) :
    Matrix.trace (Matrix.of (choiLinear J X)) = Matrix.trace (Matrix.of X) :=
  applyKraus_trace (choiKraus J) (choiKraus_complete J hJ hTP) (Matrix.of X)

theorem choiLinear_posSemidef (J : Matrix (B × A) (B × A) ℂ)
    (X : Mat A) (hX : (Matrix.of X).PosSemidef) :
    (Matrix.of (choiLinear J X)).PosSemidef :=
  applyKraus_posSemidef (choiKraus J) (Matrix.of X) hX

/-- This wrapper is literally the accepted finite Kraus action on ALL inputs. -/
theorem choiLinear_raw_action (J : Matrix (B × A) (B × A) ℂ) :
    (fun X : Rect A A => Matrix.of (choiLinear J (Matrix.of.symm X))) =
      applyKraus (choiKraus J) := rfl

theorem choiLinear_amplified_posSemidef {W : Type} [Finite W]
    (J : Matrix (B × A) (B × A) ℂ)
    (Z : Rect (W × A) (W × A)) (hZ : Z.PosSemidef) :
    (amplify (fun X => Matrix.of (choiLinear J (Matrix.of.symm X))) Z).PosSemidef := by
  rw [choiLinear_raw_action]
  exact amplify_applyKraus_posSemidef (choiKraus J) Z hZ

theorem choiLinear_amplified_trace {W : Type} [Fintype W]
    (J : Matrix (B × A) (B × A) ℂ) (hJ : J.PosSemidef)
    (hTP : ∀ i j, (∑ b, J (b, i) (b, j)) = (1 : Rect A A) i j)
    (Z : Rect (W × A) (W × A)) :
    Matrix.trace (amplify (fun X => Matrix.of (choiLinear J (Matrix.of.symm X))) Z) =
      Matrix.trace Z := by
  rw [choiLinear_raw_action]
  exact amplify_trace (applyKraus (choiKraus J))
    (applyKraus_trace (choiKraus J) (choiKraus_complete J hJ hTP)) Z

theorem choiLinear_density (J : Matrix (B × A) (B × A) ℂ)
    (hJ : J.PosSemidef)
    (hTP : ∀ i j, (∑ b, J (b, i) (b, j)) = (1 : Rect A A) i j)
    (X : Mat A) (hX : Density (Matrix.of X)) :
    Density (Matrix.of (choiLinear J X)) := by
  refine ⟨choiLinear_posSemidef J X hX.1, ?_⟩
  rw [choiLinear_trace J hJ hTP X]
  exact hX.2

theorem choiLinear_amplified_density {W : Type} [Fintype W]
    (J : Matrix (B × A) (B × A) ℂ) (hJ : J.PosSemidef)
    (hTP : ∀ i j, (∑ b, J (b, i) (b, j)) = (1 : Rect A A) i j)
    (Z : Rect (W × A) (W × A)) (hZ : Density Z) :
    Density (amplify (fun X => Matrix.of (choiLinear J (Matrix.of.symm X))) Z) := by
  refine ⟨choiLinear_amplified_posSemidef J Z hZ.1, ?_⟩
  rw [choiLinear_amplified_trace J hJ hTP Z]
  exact hZ.2

/-- PSD J and its actual partial-trace-I identity CONSTRUCT an actual linear
map, all-input Choi law, Kraus representation and completeness. -/
theorem exists_choi_realization (J : Matrix (B × A) (B × A) ℂ)
    (hJ : J.PosSemidef)
    (hTP : ∀ i j, (∑ b, J (b, i) (b, j)) = (1 : Rect A A) i j) :
    ∃ (K : (B × A) → Rect B A) (F : Mat A →ₗ[ℂ] Mat B),
      K = choiKraus J ∧ F = choiLinear J ∧ Represents K F ∧ Complete K ∧
      (∀ X, Matrix.of (F X) = choiAction J (Matrix.of X)) := by
  exact ⟨choiKraus J, choiLinear J, rfl, rfl, choiLinear_represents J,
    choiKraus_complete J hJ hTP, choiLinear_action J hJ⟩

end C126ChoiKrausRealization
