/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173EulerProjectors
public import LeanPool.C173.C173PhysicalExtractor
public import LeanPool.C173.C173PhysicalWords
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Appendix A's cubic extractor for the original C173 diffusion generator. -/

@[expose] public section

open MvPolynomial C173CollectiveCommutator

namespace C173.CubicExtractor

noncomputable section

variable {ι : Type*}

open ScalarExtractor (b coupling force rowSum)

local notation "D" => ScalarExtractor.collective

private theorem D_X (i : ι) : D (X i) = 1 := by
  simp only [ScalarExtractor.collective, mkDerivation_X]

private theorem D_mul (p q : Poly ι) : D (p * q) = D p * q + p * D q := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm q, add_comm]

private theorem D_pow (p : Poly ι) (n : ℕ) :
    D (p ^ n) = (n : Poly ι) * p ^ (n - 1) * D p := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem second_derivative_term (x l : Poly ι) (G R H c : ℝ)
    (hx : D x = 1) (hl : D l = C R) :
    D (D ((l + C G * x ^ 3 + C H) * (C R + C (3 * G) * x ^ 2) - C c * x)) =
      C (6 * G * H) + (C (18 * G * R) * x + C (6 * G) * l) +
        (60 : ℝ) • (C (G ^ 2) * x ^ 3) := by
  simp only [map_add, map_sub, D_mul, D_pow,
    derivation_C, hx, hl, zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero,
    map_pow, map_mul, map_ofNat, Nat.cast_ofNat, Nat.reduceSub, pow_one, Algebra.smul_def,
    MvPolynomial.algebraMap_eq,
    show D (2 : Poly ι) = 0 from Derivation.map_natCast D 2,
    show D (3 : Poly ι) = 0 from Derivation.map_natCast D 3]
  ring

variable [Fintype ι]

private theorem D_coupling (K : ι → ι → ℝ) (i : ι) : D (coupling K i) = C (rowSum K i) := by
  simp only [coupling, rowSum, map_sum, D_mul, derivation_C, D_X, zero_mul, mul_one, zero_add]

/-- The field-dependent constant term of the twice-differentiated multiplier. -/
def constantPart (g h : ι → ℝ) : Poly ι := ∑ i, C (6 * g i * h i)

/-- The linear interaction term of the twice-differentiated multiplier. -/
def linearPart (K : ι → ι → ℝ) (g : ι → ℝ) : Poly ι :=
  ∑ i, (C (18 * g i * rowSum K i) * X i + C (6 * g i) * coupling K i)

/-- The polynomial multiplying in the manuscript's cubic operator `W₃`. -/
def weightedCubic (g : ι → ℝ) : Poly ι := ∑ i, C (g i ^ 2) * X i ^ 3

/-- The exact degree decomposition behind Eq. (A3), before the Euler projector. -/
theorem second_collective_b (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    D (D (b T K g h)) = constantPart g h + linearPart K g + (60 : ℝ) • weightedCubic g := by
  simp only [b, force, map_sum, second_derivative_term _ _ _ _ _ _ (D_X _) (D_coupling _ _)]
  simp only [constantPart, linearPart, weightedCubic, Finset.sum_add_distrib, Finset.smul_sum]

/-- The three summands just displayed are homogeneous of degrees zero, one and three. -/
theorem second_collective_degrees (K : ι → ι → ℝ) (g h : ι → ℝ) :
    (constantPart g h).IsHomogeneous 0 ∧ (linearPart K g).IsHomogeneous 1 ∧
      (weightedCubic g).IsHomogeneous 3 := by
  have hcoupling (i : ι) : (coupling K i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ j
  exact ⟨IsHomogeneous.sum _ _ _ (fun _ _ ↦ isHomogeneous_C _ _),
    IsHomogeneous.sum _ _ _ (fun i _ ↦
      (isHomogeneous_C_mul_X _ i).add ((hcoupling i).C_mul _)),
    IsHomogeneous.sum _ _ _ (fun _ _ ↦ isHomogeneous_C_mul_X_pow _ _ _)⟩

private theorem collective_agrees (p : Poly ι) : collective p = D p := by
  rw [ScalarExtractor.collective_eq_sum_pderiv]
  simp only [collective, LinearMap.sum_apply, Derivation.coeFn_coe]

/-- The first word in Eq. (A3), using the actual polynomial diffusion generator. -/
theorem physical_F (T : ℝ) (hT : T ≠ 0) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hK : ∀ i j, K i j = K j i) :
    let H := physicalOp T (force K g h)
    let A := comm H (mulOp readout)
    (4 * T ^ 2)⁻¹ • comm A (comm A (comm H A)) = mulOp (D (D (b T K g h))) := by
  dsimp only
  rw [PhysicalExtractor.physical_B T K g h hK]
  simp only [physical_comm_A_mul, collective_agrees]
  change (4 * T ^ 2)⁻¹ • (LinearMap.mul ℝ (Poly ι) ((-2 * T) • D ((-2 * T) • D (b T K g h)))) =
    LinearMap.mul ℝ (Poly ι) (D (D (b T K g h)))
  rw [Derivation.map_smul, map_smul, map_smul, smul_smul, smul_smul]
  have hscale : (4 * T ^ 2)⁻¹ * (-2 * T) * (-2 * T) = 1 := by
    field_simp
    ring
  rw [hscale, one_smul]

private theorem physical_ad_multiplier (T : ℝ) (F : ι → Poly ι)
    (p : Poly ι) {n : ℕ} (hp : p.IsHomogeneous n) :
    C173EulerProjectors.ad
        (comm (physicalOp T F) (mulOp (weightedQuadratic fun _ ↦ 1))) (mulOp p) =
      (-4 * T * (n : ℝ)) • mulOp p := by
  have hg := C173EulerProjectors.radial_ad_multiplier T (0 : Poly ι) p hp
  change comm (comm (groundOp T 0) (mulOp (weightedQuadratic fun _ ↦ 1))) (mulOp p) = _ at hg
  change comm (comm (physicalOp T F) (mulOp (weightedQuadratic fun _ ↦ 1))) (mulOp p) = _
  rw [PhysicalWords.physical_double_mul, ← ground_double_mul T 0, hg]

/-- Appendix A's exact signed Euler filter sends the original diffusion word `F` to `W₃`. -/
theorem physical_W3 (T : ℝ) (hT : T ≠ 0) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hK : ∀ i j, K i j = K j i) :
    let H := physicalOp T (force K g h)
    let A := comm H (mulOp readout)
    let F := (4 * T ^ 2)⁻¹ • comm A (comm A (comm H A))
    let J := comm H (mulOp (weightedQuadratic fun _ ↦ 1))
    (5760 * T ^ 2)⁻¹ • comm J (comm J F + (4 * T) • F) = mulOp (weightedCubic g) := by
  dsimp only
  rw [physical_F T hT K g h hK, second_collective_b]
  let S := C173EulerProjectors.ad
    (comm (physicalOp T (force K g h)) (mulOp (weightedQuadratic fun _ ↦ 1)))
  let c := mulOp (constantPart g h)
  let l := mulOp (linearPart K g)
  let w := mulOp (weightedCubic g)
  have hp := second_collective_degrees K g h
  have hc : S c = 0 := by
    simpa only [Nat.cast_zero, mul_zero, zero_smul] using
      physical_ad_multiplier T (force K g h) (constantPart g h) hp.1
  have hl : S l = (-4 * T) • l := by
    simpa only [Nat.cast_one, mul_one] using
      physical_ad_multiplier T (force K g h) (linearPart K g) hp.2.1
  have hw : S w = (-12 * T) • w := by
    have hval : -4 * T * (3 : ℝ) = -12 * T := by ring
    simpa only [Nat.cast_ofNat, hval] using
      physical_ad_multiplier T (force K g h) (weightedCubic g) hp.2.2
  have hF : mulOp (constantPart g h + linearPart K g + (60 : ℝ) • weightedCubic g) =
      c + l + (60 : ℝ) • w := by
    change LinearMap.mul ℝ (Poly ι)
        (constantPart g h + linearPart K g + (60 : ℝ) • weightedCubic g) =
      LinearMap.mul ℝ (Poly ι) (constantPart g h) + LinearMap.mul ℝ (Poly ι) (linearPart K g) +
        (60 : ℝ) • LinearMap.mul ℝ (Poly ι) (weightedCubic g)
    rw [map_add, map_add, map_smul]
  change (5760 * T ^ 2)⁻¹ • S
    (S (mulOp _) + (4 * T) • mulOp _) = w
  rw [hF]
  have hinner : S (c + l + (60 : ℝ) • w) + (4 * T) • (c + l + (60 : ℝ) • w) =
      (4 * T) • c + (-480 * T) • w := by
    simp only [map_add, map_smul, hc, hl, hw]
    module
  rw [hinner, map_add, map_smul, map_smul, hc, hw, smul_zero, zero_add, smul_smul, smul_smul]
  have hscale : (5760 * T ^ 2)⁻¹ * (-480 * T) * (-12 * T) = 1 := by
    field_simp
    ring
  rw [hscale, one_smul]

end

end C173.CubicExtractor
