/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126HaarChoiCoreDraft
public import LeanPool.CyclicCompressionKMS.C126HaarOrbitDataDraft
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic

/-! Explicit informationally complete rays, positive effects, complex Born-coordinate identities
and the associated reconstruction definition. The incidence-sum and risk conclusions use the
separate global joins. -/

@[expose] public section

noncomputable section
namespace C126FiniteICMeasurementDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/-- A strictly increasing pair of basis indices. -/
abbrev Pair (d : ℕ) := {ij : Fin d × Fin d // ij.1 < ij.2}
/-- The phase label consisting of an imaginary-part flag and a sign flag. -/
abbrev Phase := Bool × Bool
/-- The outcomes formed by basis indices and phase-labelled pairs of distinct basis indices. -/
abbrev Outcome (d : ℕ) := Fin d ⊕ (Pair d × Phase)

theorem twoAtLeast : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
local notation "realTwo" => (@OfNat.ofNat ℝ 2 (@instOfNatAtLeastTwo ℝ 2 _ twoAtLeast))

/-- Positive for d≥1. Defined in ℝ so no truncated natural subtraction. -/
def c (d : ℕ) : ℝ := realTwo * d - 1

theorem c_pos {d : ℕ} (hd : 0 < d) : 0 < c d := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_iff.mpr hd)
  unfold c
  linarith

/-- The coordinate unit vector at the given basis index. -/
def unit {d : ℕ} (i : Fin d) : Fin d → ℂ := fun k => if k = i then 1 else 0

/-- First Bool: imaginary axis. Second Bool: negative sign. -/
def phase : Phase → ℂ
  | (false, false) => 1
  | (false, true) => -1
  | (true, false) => Complex.I
  | (true, true) => -Complex.I

/-- The two-coordinate vector with coefficient one at the first index and phase `ζ` at the second.
-/
def ray {d : ℕ} (i j : Fin d) (ζ : ℂ) : Fin d → ℂ := unit i + ζ • unit j
/-- The rank-at-most-one matrix given by a vector and its conjugate transpose. -/
def outer {A : Type} (v : A → ℂ) : Matrix A A ℂ := Matrix.vecMulVec v (star v)

theorem outer_posSemidef {A : Type} (v : A → ℂ) : (outer v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

/-- Effects use unnormalized pair rays with coefficient 1/(2c).
No division by any Born probability occurs. -/
def effect (d : ℕ) : Outcome d → Matrix (Fin d) (Fin d) ℂ
  | .inl i => ((c d)⁻¹ : ℝ) • outer (unit i)
  | .inr (ij,s) => ((realTwo * c d)⁻¹ : ℝ) • outer (ray ij.val.1 ij.val.2 (phase s))

theorem effect_posSemidef {d : ℕ} (hd : 0 < d) (y : Outcome d) :
    (effect d y).PosSemidef := by
  cases y with
  | inl i => exact (outer_posSemidef _).smul (inv_nonneg.mpr (c_pos hd).le)
  | inr q =>
      exact (outer_posSemidef (ray q.1.val.1 q.1.val.2 (phase q.2))).smul
        (inv_nonneg.mpr (mul_nonneg (by norm_num) (c_pos hd).le))

/-- The actual raw complex Born trace coefficient; not a postulated law. -/
def probability {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (y : Outcome d) : ℝ :=
  (pair (effect d y) X).re

theorem probability_nonneg {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) (y : Outcome d) :
    0 ≤ probability X y :=
  (Complex.nonneg_iff.mp (pair_nonneg _ _ (effect_posSemidef hd y) hX)).1

theorem probability_complex {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) (y : Outcome d) :
    (probability X y : ℂ) = pair (effect d y) X := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp
      (pair_nonneg _ _ (effect_posSemidef hd y) hX)).2

theorem pair_real_smul {A : Type} [Fintype A] (r : ℝ)
    (E X : Matrix A A ℂ) : pair (r • E) X = (r : ℂ) * pair E X := by
  simp only [pair, Matrix.smul_apply, Complex.real_smul]
  simp only [mul_assoc, ← Finset.mul_sum]

theorem pair_coordinate {d : ℕ} (i : Fin d) (X : Matrix (Fin d) (Fin d) ℂ) :
    pair (outer (unit i)) X = X i i := by
  simp [pair, outer, Matrix.vecMulVec_apply, unit, Pi.star_apply]

/-- Correct complex orientation: ζ multiplies the upper entry X_ij.
In particular ζ=+I gives minus twice its imaginary part on Hermitian X. -/
theorem pair_ray {d : ℕ} (i j : Fin d) (_hij : i ≠ j) (ζ : ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    pair (outer (ray i j ζ)) X =
      X i i + ζ * X i j + star ζ * X j i + (ζ * star ζ) * X j j := by
  simp only [pair, outer, Matrix.vecMulVec_apply, ray, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_add, star_mul,
    add_mul, mul_add, Finset.sum_add_distrib, unit]
  simp [mul_assoc]
  ring

theorem four_rays {d : ℕ} (i j : Fin d) :
    (∑ s : Phase, outer (ray i j (phase s))) =
      4 • (outer (unit i) + outer (unit j)) := by
  ext k l
  simp [Fintype.sum_prod_type, phase, Fintype.univ_bool, outer,
    Matrix.vecMulVec_apply, ray, Pi.star_apply,
    mul_add, add_mul]
  ring_nf
  simp [Complex.I_sq]; ring

/-- The measurement outcome for the given ordered pair of indices and its phase flags. -/
def pairOutcome {d : ℕ} (q : Pair d) (imag minus : Bool) : Outcome d :=
  .inr (q,(imag,minus))

/-- Empirical reconstruction is a Hermitian matrix, not necessarily PSD.
Only a nearest ORBIT state is used for physical preparation. -/
def reconstruct {d : ℕ} (f : Outcome d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if hij : i < j then
    let q : Pair d := ⟨(i,j),hij⟩
    (c d / realTwo : ℝ) •
      (((f (pairOutcome q false false) - f (pairOutcome q false true) : ℝ) : ℂ) +
       Complex.I * ((f (pairOutcome q true true) - f (pairOutcome q true false) : ℝ) : ℂ))
  else if hji : j < i then
    let q : Pair d := ⟨(j,i),hji⟩
    star ((c d / realTwo : ℝ) •
      (((f (pairOutcome q false false) - f (pairOutcome q false true) : ℝ) : ℂ) +
       Complex.I * ((f (pairOutcome q true true) - f (pairOutcome q true false) : ℝ) : ℂ)))
  else ((c d * f (.inl i) : ℝ) : ℂ)

theorem reconstruct_diag {d : ℕ} (f : Outcome d → ℝ) (i : Fin d) :
    reconstruct f i i = ((c d * f (.inl i) : ℝ) : ℂ) := by
  simp [reconstruct]

theorem reconstruct_upper {d : ℕ} (f : Outcome d → ℝ)
    (q : Pair d) :
    reconstruct f q.val.1 q.val.2 = (c d / 2 : ℝ) •
      (((f (pairOutcome q false false) - f (pairOutcome q false true) : ℝ) : ℂ) +
       Complex.I * ((f (pairOutcome q true true) - f (pairOutcome q true false) : ℝ) : ℂ)) := by
  simp only [reconstruct, q.property, dite_true]

/-- Local algebra identity validating BOTH signs independently of positivity. -/
theorem complex_differences (z : ℂ) :
    (((((1 : ℂ) * z + star (1 : ℂ) * star z) -
        ((-1 : ℂ) * z + star (-1 : ℂ) * star z)).re / 4 : ℝ) : ℂ) +
      Complex.I * (((((-Complex.I) * z + star (-Complex.I) * star z) -
        (Complex.I * z + star Complex.I * star z)).re / 4 : ℝ) : ℂ) = z := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

end C126FiniteICMeasurementDraft
