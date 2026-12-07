/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ChoiKrausRealization
public import Mathlib.Data.Matrix.Basis

/-!
# Finite complex-linear completely positive trace-preserving maps have Kraus families

The positivity premise is ordinary complete positivity of the full block
amplification `id_W ⊗ Φ` for every finite reference W. Choi positivity is a
conclusion, proved by applying that premise to the explicit unnormalized
maximally entangled rank-one operator with reference A and swapping its indices.
Neither a Kraus family nor its desired Choi representation is a premise.
The constructed family acts as Φ on every complex matrix, including non-Hermitian
inputs. No nonempty input or output index assumption is used.
-/

@[expose] public section

noncomputable section
namespace C126AbstractCPTPKraus

open C126TypedCyclicPhysicalRealization C126ChoiKrausRealization
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Complete positivity of the ordinary full block amplification. Off-diagonal
reference blocks are retained by the already accepted definition `amplify`. -/
def CompletelyPositive (Φ : Rect A A →ₗ[ℂ] Rect B B) : Prop :=
  ∀ (W : Type) [Fintype W] (Z : Rect (W × A) (W × A)),
    Z.PosSemidef → (amplify Φ Z).PosSemidef

/-- Trace preservation on all complex operators. -/
def TracePreserving (Φ : Rect A A →ₗ[ℂ] Rect B B) : Prop :=
  ∀ X, Matrix.trace (Φ X) = Matrix.trace X

/-- The actual matrix-unit Choi operator in output-first convention. -/
def actualChoi (Φ : Rect A A →ₗ[ℂ] Rect B B) : Rect (B × A) (B × A) :=
  Matrix.of fun x y => Φ (Matrix.single x.2 y.2 1) x.1 y.1

/-- Coefficients of the unnormalized standard maximally entangled vector. -/
def maxEntangledVector (A : Type) [DecidableEq A] : A × A → ℂ :=
  fun x => if x.1 = x.2 then 1 else 0

/-- The standard rank-one positive operator, without dividing by dimension.
The unnormalized form also covers the empty finite input type. -/
def maxEntangledProjector (A : Type) [DecidableEq A] : Rect (A × A) (A × A) :=
  Matrix.vecMulVec (maxEntangledVector A) (star (maxEntangledVector A))

omit [Fintype A] in
theorem maxEntangledProjector_posSemidef :
    (maxEntangledProjector A).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (maxEntangledVector A)

omit [Fintype A] in
/-- Its (i,j) reference block is exactly the complex matrix unit E_ij. -/
theorem maxEntangledProjector_block (i j : A) :
    (Matrix.of fun a a' => maxEntangledProjector A (i,a) (j,a')) =
      Matrix.single i j (1 : ℂ) := by
  ext a a'
  by_cases h : i = a <;> by_cases h' : j = a' <;>
    simp [maxEntangledProjector, maxEntangledVector, Matrix.vecMulVec,
      Matrix.single, h, h']

omit [Fintype A] [Fintype B] [DecidableEq B] in
/-- The actual Choi matrix is literally the amplified entangled operator,
with reference/output indices permuted to output/reference order. -/
theorem actualChoi_eq_amplified_entangled
    (Φ : Rect A A →ₗ[ℂ] Rect B B) :
    actualChoi Φ =
      (amplify Φ (maxEntangledProjector A)).submatrix Prod.swap Prod.swap := by
  ext x y
  rcases x with ⟨b,i⟩
  rcases y with ⟨c,j⟩
  simp only [actualChoi, Matrix.of_apply, Matrix.submatrix_apply,
    Prod.swap_prod_mk, amplify]
  rw [maxEntangledProjector_block]

omit [Fintype A] [Fintype B] [DecidableEq B] in
/-- Only the actual A-reference positivity consequence is needed here. This
premise is separately derived from genuine complete positivity below. -/
theorem actualChoi_posSemidef_of_reference_positive
    (Φ : Rect A A →ₗ[ℂ] Rect B B)
    (hA : (amplify Φ (maxEntangledProjector A)).PosSemidef) :
    (actualChoi Φ).PosSemidef := by
  rw [actualChoi_eq_amplified_entangled]
  exact hA.submatrix Prod.swap

omit [Fintype A] [Fintype B] [DecidableEq B] in
/-- Genuine complete positivity yields actual Choi positivity. -/
theorem actualChoi_posSemidef [Finite A] (Φ : Rect A A →ₗ[ℂ] Rect B B)
    (hCP : CompletelyPositive Φ) : (actualChoi Φ).PosSemidef := by
  let _ : Fintype A := Fintype.ofFinite A
  exact actualChoi_posSemidef_of_reference_positive Φ
    (hCP A (maxEntangledProjector A) maxEntangledProjector_posSemidef)

/-- The complex trace of E_ij equals the corresponding identity entry. -/
theorem trace_matrixUnit (i j : A) :
    Matrix.trace (Matrix.single i j (1 : ℂ)) = (1 : Rect A A) i j := by
  by_cases h : i = j
  · subst j
    simp
  · calc
      Matrix.trace (Matrix.single i j (1 : ℂ)) = 0 :=
        Matrix.trace_single_eq_of_ne i j (1 : ℂ) h
      _ = (1 : Rect A A) i j := by simp [h]

omit [DecidableEq B] in
/-- All-complex-input TP gives the actual output partial trace of Choi. -/
theorem actualChoi_partialTrace (Φ : Rect A A →ₗ[ℂ] Rect B B)
    (hTP : TracePreserving Φ) (i j : A) :
    (∑ b, actualChoi Φ (b,i) (b,j)) = (1 : Rect A A) i j := by
  change Matrix.trace (Φ (Matrix.single i j 1)) = _
  rw [hTP, trace_matrixUnit]

/-- Complex matrix-unit expansion, valid also for the empty finite type. -/
theorem matrix_eq_sum_smul_matrixUnit (X : Rect A A) :
    X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
    Matrix.matrix_eq_sum_single X

omit [Fintype B] [DecidableEq B] in
/-- Complex linearity reconstructs the map on EVERY complex operator. -/
theorem actualChoi_action (Φ : Rect A A →ₗ[ℂ] Rect B B) (X : Rect A A) :
    choiAction (actualChoi Φ) X = Φ X := by
  calc
    choiAction (actualChoi Φ) X =
        ∑ i, ∑ j, X i j • Φ (Matrix.single i j 1) := by
      ext b c
      simp only [choiAction, actualChoi, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = Φ (∑ i, ∑ j, X i j • Matrix.single i j 1) := by
      simp only [map_sum, map_smul]
    _ = Φ X := by rw [← matrix_eq_sum_smul_matrixUnit X]

/-- The actual canonical Kraus family: reshape columns of sqrt(actualChoi Φ). -/
def canonicalKraus (Φ : Rect A A →ₗ[ℂ] Rect B B) : (B × A) → Rect B A :=
  choiKraus (actualChoi Φ)

theorem canonicalKraus_complete (Φ : Rect A A →ₗ[ℂ] Rect B B)
    (hCP : CompletelyPositive Φ) (hTP : TracePreserving Φ) :
    Complete (canonicalKraus Φ) :=
  choiKraus_complete (actualChoi Φ) (actualChoi_posSemidef Φ hCP)
    (actualChoi_partialTrace Φ hTP)

/-- Literal equality of the canonical Kraus action and Φ on all complex inputs. -/
theorem canonicalKraus_action (Φ : Rect A A →ₗ[ℂ] Rect B B)
    (hCP : CompletelyPositive Φ) (X : Rect A A) :
    applyKraus (canonicalKraus Φ) X = Φ X := by
  rw [canonicalKraus, choiKraus_action _ (actualChoi_posSemidef Φ hCP),
    actualChoi_action]

/-- Finite-dimensional complex-linear CPTP maps admit the explicitly chosen
complete finite Kraus family indexed by B × A, even when finite types are empty
and the hypotheses are consistent. -/
theorem exists_complete_kraus_of_cptp (Φ : Rect A A →ₗ[ℂ] Rect B B)
    (hCP : CompletelyPositive Φ) (hTP : TracePreserving Φ) :
    ∃ K : (B × A) → Rect B A,
      K = canonicalKraus Φ ∧ Complete K ∧
        (∀ X : Rect A A, applyKraus K X = Φ X) := by
  exact ⟨canonicalKraus Φ, rfl, canonicalKraus_complete Φ hCP hTP,
    canonicalKraus_action Φ hCP⟩

/-- The selected finite Kraus linear map is literally the original linear map. -/
theorem canonicalKraus_linear_eq (Φ : Rect A A →ₗ[ℂ] Rect B B)
    (hCP : CompletelyPositive Φ) : krausLinear (canonicalKraus Φ) = Φ := by
  ext X b c
  exact congrFun (congrFun (canonicalKraus_action Φ hCP X) b) c

/-- All-input covariance transports unchanged through the explicit realization. -/
theorem canonicalKraus_covariant (Φ : Rect A A →ₗ[ℂ] Rect B B)
    (hCP : CompletelyPositive Φ) (UA : Rect A A) (UB : Rect B B)
    (hcov : ∀ X : Rect A A, Φ (UA * X * UAᴴ) = UB * Φ X * UBᴴ)
    (X : Rect A A) :
    applyKraus (canonicalKraus Φ) (UA * X * UAᴴ) =
      UB * applyKraus (canonicalKraus Φ) X * UBᴴ := by
  rw [canonicalKraus_action Φ hCP, canonicalKraus_action Φ hCP]
  exact hcov X

end C126AbstractCPTPKraus
