/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.Ring

/-! Signed polynomial commutators for the C173 ground-state representation. -/

@[expose] public section

open scoped BigOperators
noncomputable section

namespace C173CollectiveCommutator

open MvPolynomial

variable {ι : Type*}

/-- The real polynomials in the site coordinates. -/
abbrev Poly (ι : Type*) := MvPolynomial ι ℝ
/-- Real linear operators on the site polynomials. -/
abbrev Op (ι : Type*) := Poly ι →ₗ[ℝ] Poly ι

/-- Multiplication by one explicit polynomial. -/
def mulOp (f : Poly ι) : Op ι where
  toFun g := f * g
  map_add' g h := mul_add f g h
  map_smul' r g := by simp [Algebra.smul_def, mul_left_comm]

/-- Ordinary commutator on the polynomial core. -/
def comm (P Q : Op ι) : Op ι := P.comp Q - Q.comp P

variable [Fintype ι]

/-- Collective derivative for the calibrated unweighted readout. -/
def collective : Op ι := ∑ i, (pderiv i : Derivation ℝ (Poly ι) (Poly ι)).toLinearMap

/-- Sum of the second coordinate derivatives. -/
def laplacian : Op ι :=
  ∑ i, (pderiv i : Derivation ℝ (Poly ι) (Poly ι)).toLinearMap.comp
    (pderiv i : Derivation ℝ (Poly ι) (Poly ι)).toLinearMap

/-- The unweighted coordinate sum observed in the manuscript. -/
def readout : Poly ι := ∑ i, X i

/-- A linear coordinate readout with explicitly supplied weights. -/
def weightedReadout (w : ι → ℝ) : Poly ι := ∑ i, C (w i) * X i

/-- A diagonal quadratic with explicitly supplied weights. -/
def weightedQuadratic (w : ι → ℝ) : Poly ι := ∑ i, C (w i) * X i ^ 2

/-- The polynomial representative of the ground-state transformed generator. -/
def groundOp (T : ℝ) (U : Poly ι) : Op ι := (-T) • laplacian + mulOp U

/-- A first-order transport operator on the finite polynomial coordinate algebra. -/
def firstOrder (F : ι → Poly ι) : Op ι :=
  ∑ i, (mulOp (F i)).comp (pderiv i : Derivation ℝ (Poly ι) (Poly ι)).toLinearMap

/-- The negative generator in Eq. (7), with the drift force supplied explicitly. -/
def physicalOp (T : ℝ) (F : ι → Poly ι) : Op ι := (-T) • laplacian + firstOrder F

private theorem partial_readout (i : ι) : pderiv i (readout : Poly ι) = 1 := by
  classical
  simp [readout, map_sum, pderiv_X]

/-- The exact polynomial product rule for the Laplacian commutator. -/
theorem laplacian_mul_rule (f g : Poly ι) :
    laplacian (f * g) =
      laplacian f * g + f * laplacian g +
        2 * ∑ i, pderiv i f * pderiv i g := by
  simp only [laplacian, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul, map_add]
  ring

private theorem laplacian_readout : laplacian (readout : Poly ι) = 0 := by
  simp [laplacian, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, partial_readout]

omit [Fintype ι] in
private theorem partial_comm (i j : ι) (f : Poly ι) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  let D (k : ι) : Derivation ℝ (Poly ι) (Poly ι) := pderiv k
  have h : ⁅D i, D j⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    classical
    simp only [Derivation.commutator_apply, D, pderiv_X, Pi.single_apply, zero_apply]
    split_ifs <;> simp
  have hf := congrArg (fun L : Derivation ℝ (Poly ι) (Poly ι) => L f) h
  exact sub_eq_zero.mp (by simpa only [D, Derivation.commutator_apply, zero_apply] using hf)

private theorem laplacian_collective (f : Poly ι) :
    laplacian (collective f) = collective (laplacian f) := by
  simp only [laplacian, collective, LinearMap.sum_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [partial_comm j i f, partial_comm j i (pderiv j f)]

private theorem collective_mul (f g : Poly ι) :
    collective (f * g) = collective f * g + f * collective g := by
  simp only [collective, LinearMap.sum_apply, Derivation.coeFn_coe, pderiv_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

private theorem firstOrder_apply (F : ι → Poly ι) (p : Poly ι) :
    firstOrder F p = ∑ i, F i * pderiv i p := by
  simp only [firstOrder, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  rfl

private theorem firstOrder_mul (F : ι → Poly ι) (p q : Poly ι) :
    firstOrder F (p * q) = firstOrder F p * q + p * firstOrder F q := by
  simp only [firstOrder_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul]
  ring

private theorem collective_firstOrder (F : ι → Poly ι) (p : Poly ι) :
    collective (firstOrder F p) =
      firstOrder (fun i ↦ collective (F i)) p + firstOrder F (collective p) := by
  simp only [firstOrder_apply, map_sum, collective_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : collective (pderiv i p) = pderiv i (collective p) := by
    simp only [collective, LinearMap.sum_apply, Derivation.coeFn_coe, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ partial_comm j i p
  rw [h]

/-- The commutator of the original generator with an arbitrary multiplier. -/
theorem physical_comm_mul (T : ℝ) (F : ι → Poly ι) (f : Poly ι) :
    comm (physicalOp T F) (mulOp f) =
      mulOp (physicalOp T F f) + (-2 * T) • firstOrder (fun i ↦ pderiv i f) := by
  apply LinearMap.ext
  intro p
  change ((-T) • laplacian (f * p) + firstOrder F (f * p)) -
      f * ((-T) • laplacian p + firstOrder F p) =
    ((-T) • laplacian f + firstOrder F f) * p +
      (-2 * T) • firstOrder (fun i ↦ pderiv i f) p
  rw [laplacian_mul_rule, firstOrder_mul, firstOrder_apply (fun i ↦ pderiv i f)]
  simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat]
  ring

/-- The observable commutator `A` in the original diffusion representation. -/
theorem physical_comm_readout (T : ℝ) (F : ι → Poly ι) :
    comm (physicalOp T F) (mulOp readout) =
      (-2 * T) • collective + mulOp (∑ i, F i) := by
  rw [physical_comm_mul]
  apply LinearMap.ext
  intro p
  change ((-T) • laplacian readout + firstOrder F readout) * p +
      (-2 * T) • firstOrder (fun i ↦ pderiv i readout) p =
    (-2 * T) • collective p + (∑ i, F i) * p
  simp only [laplacian_readout, smul_zero, zero_add, firstOrder_apply,
    partial_readout, mul_one, one_mul, collective, LinearMap.sum_apply, Derivation.coeFn_coe]
  exact add_comm _ _

/-- Symmetry of the drift Jacobian cancels the differential part of `B`. -/
theorem physical_comm_twice (T : ℝ) (F : ι → Poly ι)
    (hJacobian : ∀ i, collective (F i) = pderiv i (∑ j, F j)) :
    comm (physicalOp T F) (comm (physicalOp T F) (mulOp readout)) =
      mulOp (physicalOp T F (∑ j, F j)) := by
  rw [physical_comm_readout]
  apply LinearMap.ext
  intro p
  let S : Poly ι := ∑ j, F j
  change physicalOp T F ((-2 * T) • collective p + S * p) -
      ((-2 * T) • collective (physicalOp T F p) + S * physicalOp T F p) =
    physicalOp T F S * p
  have hcomm := LinearMap.congr_fun (physical_comm_mul T F S) p
  change physicalOp T F (S * p) - S * physicalOp T F p =
    physicalOp T F S * p + (-2 * T) • firstOrder (fun i ↦ pderiv i S) p at hcomm
  have hfirst (p : Poly ι) : physicalOp T F (collective p) - collective (physicalOp T F p) =
      -firstOrder (fun i ↦ pderiv i S) p := by
    change ((-T) • laplacian (collective p) + firstOrder F (collective p)) -
      collective ((-T) • laplacian p + firstOrder F p) = _
    simp only [laplacian_collective, map_add, map_smul, collective_firstOrder, hJacobian]
    abel
  rw [map_add, map_smul]
  calc
    _ = (-2 * T) • (physicalOp T F (collective p) - collective (physicalOp T F p)) +
        (physicalOp T F (S * p) - S * physicalOp T F p) := by
          rw [smul_sub]
          abel
    _ = _ := by rw [hfirst, hcomm, smul_neg]; abel

/-- The drift multiplier in `A` commutes with any other multiplier. -/
theorem physical_comm_A_mul (T : ℝ) (F : ι → Poly ι) (f : Poly ι) :
    comm (comm (physicalOp T F) (mulOp readout)) (mulOp f) =
      mulOp ((-2 * T) • collective f) := by
  rw [physical_comm_readout]
  apply LinearMap.ext
  intro p
  let S : Poly ι := ∑ j, F j
  change ((-2 * T) • collective (f * p) + S * (f * p)) -
      f * ((-2 * T) • collective p + S * p) = ((-2 * T) • collective f) * p
  rw [collective_mul]
  simp only [Algebra.smul_def]
  ring

/-- The scalar potential commutes with multiplication. Thus Eq. (8) gives
the exact sign and coefficient `[H,M] = -2T D` for every polynomial potential. -/
theorem ground_comm_readout (T : ℝ) (U : Poly ι) :
    comm (groundOp T U) (mulOp readout) = (-2 * T) • collective := by
  apply LinearMap.ext
  intro f
  change ((-T) • laplacian (readout * f) + U * (readout * f)) -
      readout * ((-T) • laplacian f + U * f) = (-2 * T) • collective f
  rw [laplacian_mul_rule, laplacian_readout]
  simp only [zero_mul, zero_add, partial_readout, one_mul, collective, LinearMap.sum_apply,
    Derivation.coeFn_coe, Algebra.smul_def, map_mul, map_neg, map_ofNat]
  ring

/-- Eq. (8) gives `[H,[H,M]]=M_(2T D U)` on the polynomial core. -/
theorem ground_comm_collective (T : ℝ) (U : Poly ι) :
    comm (groundOp T U) (comm (groundOp T U) (mulOp readout)) =
      mulOp ((2 * T) • collective U) := by
  rw [ground_comm_readout]
  apply LinearMap.ext
  intro f
  change ((-T) • laplacian ((-2 * T) • collective f) + U * ((-2 * T) • collective f)) -
      (-2 * T) • collective ((-T) • laplacian f + U * f) =
      ((2 * T) • collective U) * f
  rw [map_smul, laplacian_collective, map_add, map_smul, collective_mul]
  simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat]
  ring

/-- The double multiplier commutator used to form weighted readout words. -/
theorem ground_double_mul (T : ℝ) (U f g : Poly ι) :
    comm (comm (groundOp T U) (mulOp f)) (mulOp g) =
      mulOp ((-2 * T) • ∑ i, pderiv i f * pderiv i g) := by
  have hcomm (p : Poly ι) : comm (groundOp T U) (mulOp f) p =
      (-T) • (laplacian f * p + 2 * ∑ i, pderiv i f * pderiv i p) := by
    change ((-T) • laplacian (f * p) + U * (f * p)) -
      f * ((-T) • laplacian p + U * p) = _
    rw [laplacian_mul_rule]
    simp only [Algebra.smul_def, map_neg]
    ring
  apply LinearMap.ext
  intro p
  change comm (groundOp T U) (mulOp f) (g * p) -
      g * comm (groundOp T U) (mulOp f) p = _
  rw [hcomm, hcomm]
  suffices hSum : (∑ i, pderiv i f * pderiv i (g * p)) =
      (∑ i, pderiv i f * pderiv i g) * p + g * ∑ i, pderiv i f * pderiv i p by
    rw [hSum]
    simp only [mulOp, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, map_mul,
      map_neg, map_ofNat]
    ring
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul]
  ring

private theorem partial_weightedReadout (w : ι → ℝ) (i : ι) :
    pderiv i (weightedReadout w) = C (w i) := by
  classical
  simp [weightedReadout, map_sum, pderiv_X, Pi.single_apply]

private theorem partial_weightedQuadratic (w : ι → ℝ) (i : ι) :
    pderiv i (weightedQuadratic w) = C (2 * w i) * X i := by
  classical
  simp only [weightedQuadratic, map_sum, pderiv_C_mul, pderiv_pow, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, pderiv_X, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, mul_one, map_mul, map_ofNat]
    ring
  · intro j _ hji
    simp [hji]
  · simp

/-- The unnormalized quadratic-linear recursion of §3.3, with the exact factor `-4T`. -/
theorem ground_quadratic_linear (T : ℝ) (U : Poly ι) (c : ℝ) (a w : ι → ℝ) :
    comm (comm (groundOp T U) (mulOp (weightedQuadratic a + C c)))
        (mulOp (weightedReadout w)) =
      (-4 * T) • mulOp (weightedReadout fun i ↦ a i * w i) := by
  rw [ground_double_mul]
  apply LinearMap.ext
  intro p
  change ((-2 * T) • ∑ i, pderiv i (weightedQuadratic a + C c) *
      pderiv i (weightedReadout w)) * p = (-4 * T) • (weightedReadout (fun i ↦ a i * w i) * p)
  simp only [map_add, pderiv_C, add_zero, partial_weightedQuadratic, partial_weightedReadout]
  simp only [Algebra.smul_def, ← mul_assoc, weightedReadout, Finset.mul_sum]
  apply congrArg (· * p)
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_neg, map_ofNat]
  ring

/-- The unnormalized scalar power-sum word of Eq. (14). -/
theorem ground_linear_linear (T : ℝ) (U : Poly ι) (w : ι → ℝ) :
    comm (comm (groundOp T U) (mulOp readout)) (mulOp (weightedReadout w)) =
      (-2 * T * ∑ i, w i) • (LinearMap.id : Op ι) := by
  rw [ground_double_mul]
  apply LinearMap.ext
  intro p
  change ((-2 * T) • ∑ i, pderiv i readout * pderiv i (weightedReadout w)) * p =
    (-2 * T * ∑ i, w i) • p
  simp only [partial_readout, partial_weightedReadout, one_mul, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_mul, map_sum, mul_assoc]

/-- The next commutator is scalar multiplication by minus twice the
temperature times the dimension. -/
theorem double_comm_readout (T : ℝ) (U : Poly ι) :
    comm (comm (groundOp T U) (mulOp readout)) (mulOp readout) =
      (-2 * T * (Fintype.card ι : ℝ)) • (LinearMap.id : Op ι) := by
  rw [ground_comm_readout]
  apply LinearMap.ext
  intro f
  change (-2 * T) • collective (readout * f) -
      readout * ((-2 * T) • collective f) = (-2 * T * (Fintype.card ι : ℝ)) • f
  have hRule : collective (readout * f) =
      (Fintype.card ι : Poly ι) * f + readout * collective f := by
    simp only [collective, LinearMap.sum_apply, Derivation.coeFn_coe, pderiv_mul,
      partial_readout, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hRule]
  simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat, map_natCast]
  ring

end C173CollectiveCommutator
