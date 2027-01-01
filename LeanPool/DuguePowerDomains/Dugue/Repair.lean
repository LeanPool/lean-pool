/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Coefficient repair in the fresh variable

Write `r = τ/H` and `a = (τ - ℓ)/H`. We expand
`exp (r * (exp (u + w) - 1) - a * w)` in the two real variables `u,w`.
The proof includes absolute convergence before exchanging the three summation indices.
The substitution `u = H y U`, `w = H y V` is then finite in every degree of `y`.
-/

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Dugue

open Real Finset
open scoped Nat

/-- Internal component of the Dugué power-domain formalization. -/
def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n ! : ℝ)

private theorem sum_expTerm (x : ℝ) : HasSum (expTerm x) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem norm_expTerm (x : ℝ) : Summable fun n => ‖expTerm x n‖ := by
  simpa only [Real.norm_eq_abs, expTerm, abs_div, abs_pow, Nat.abs_cast]
    using! (sum_expTerm |x|).summable

/-- Internal component of the Dugué power-domain formalization. -/
def block (r a u w : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  expTerm r p.1 *
    (expTerm (p.1 * u) p.2.1 * expTerm ((p.1 - a) * w) p.2.2)

private theorem sum_row (r a u w : ℝ) (z : ℕ) :
    HasSum (fun ij : ℕ × ℕ => block r a u w (z, ij))
      (expTerm r z * (exp (z * u) * exp ((z - a) * w))) := by
  have hu := sum_expTerm (z * u)
  have hw := sum_expTerm ((z - a) * w)
  exact (hu.mul hw (summable_mul_of_summable_norm (norm_expTerm _) (norm_expTerm _))).mul_left _

private theorem sum_rows (r a u w : ℝ) :
    HasSum (fun z : ℕ => expTerm r z * (exp (z * u) * exp ((z - a) * w)))
      (exp (r * exp (u + w) - a * w)) := by
  rw [sub_eq_add_neg, Real.exp_add]
  refine ((sum_expTerm (r * exp (u + w))).mul_right _).congr_fun ?_
  intro z
  dsimp only [expTerm]
  rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_add,
    show (z : ℝ) * u + (z - a) * w = z * (u + w) + -(a * w) by ring, Real.exp_add]
  ring

private theorem summable_block (r a u w : ℝ) : Summable (block r a u w) := by
  have hmaj : Summable (block |r| (-|a|) |u| |w|) := by
    refine (summable_prod_of_nonneg ?_).2 ⟨fun z => (sum_row _ _ _ _ z).summable, ?_⟩
    · intro p
      simp only [block, expTerm, sub_neg_eq_add]
      positivity
    · exact (sum_rows |r| (-|a|) |u| |w|).summable.congr fun z =>
        (sum_row |r| (-|a|) |u| |w| z).tsum_eq.symm
  refine Summable.of_norm_bounded hmaj ?_
  rintro ⟨z, i, j⟩
  have h : |(z : ℝ) - a| ≤ z + |a| := by
    simpa only [Nat.abs_cast] using abs_sub (z : ℝ) a
  simp only [block, expTerm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    Nat.abs_cast, sub_neg_eq_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (abs_nonneg w)) j)
      (by positivity)) (by positivity)) (by positivity)

/-- Internal component of the Dugué power-domain formalization. -/
def momentTerm (r a : ℝ) (i j z : ℕ) : ℝ :=
  expTerm r z * (z : ℝ) ^ i * (z - a) ^ j

/-- Internal component of the Dugué power-domain formalization. -/
def moment (r a : ℝ) (i j : ℕ) : ℝ :=
  ∑' z, momentTerm r a i j z

private theorem summable_momentTerm (r a : ℝ) (i j : ℕ) :
    Summable (momentTerm r a i j) := by
  have h := (summable_block r a 1 1).prod_symm.prod_factor (i, j)
  have hi : (i ! : ℝ) ≠ 0 := by positivity
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  refine (h.mul_right ((i ! : ℝ) * j !)).congr ?_
  intro z
  simp only [Prod.swap_prod_mk, block, expTerm, momentTerm, mul_one]
  field_simp

/-- The Poisson expectation of the coefficient of `u^i w^j`. -/
def repairCoeff (r a : ℝ) (i j : ℕ) : ℝ :=
  exp (-r) * moment r a i j / ((i ! : ℝ) * j !)

/-- Absolute convergence and equality with the exponential multiplier for every real argument. -/
theorem hasSum_repairCoeff (r a u w : ℝ) :
    HasSum (fun ij : ℕ × ℕ => repairCoeff r a ij.1 ij.2 * u ^ ij.1 * w ^ ij.2)
      (exp (r * (exp (u + w) - 1) - a * w)) := by
  have h := summable_block r a u w
  have he := (h.hasSum.prod_fiberwise (sum_row r a u w)).unique (sum_rows r a u w)
  rw [show r * (exp (u + w) - 1) - a * w = -r + (r * exp (u + w) - a * w) by ring,
    Real.exp_add, ← he, ← (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq]
  refine (h.prod_symm.hasSum.mul_left (exp (-r))).prod_fiberwise ?_
  rintro ⟨i, j⟩
  simp only [repairCoeff]
  have hs : HasSum (momentTerm r a i j) (moment r a i j) :=
    (summable_momentTerm r a i j).hasSum
  refine ((((hs.mul_left _).div_const _).mul_right _).mul_right _).congr_fun ?_
  intro z
  simp only [Prod.swap_prod_mk, block, momentTerm, expTerm, mul_pow]
  ring

private theorem moment_zero (r a : ℝ) : moment r a 0 0 = exp r := by
  simpa only [moment, momentTerm, pow_zero, mul_one] using (sum_expTerm r).tsum_eq

private theorem moment_succ_left (r a : ℝ) (i j : ℕ) :
    moment r a (i + 1) j = moment r a i (j + 1) + a * moment r a i j := by
  have h := (summable_momentTerm r a i (j + 1)).hasSum.add
    ((summable_momentTerm r a i j).hasSum.mul_left a)
  refine (h.congr_fun (g := momentTerm r a (i + 1) j) ?_).tsum_eq
  intro z
  simp only [momentTerm, pow_succ]
  ring

/-- The Poisson index shift followed by the binomial theorem. -/
private theorem moment_one_left (r a : ℝ) (n : ℕ) :
    moment r a 1 n =
      r * ∑ k ∈ range (n + 1), moment r a 0 k * (n.choose k : ℝ) := by
  have hs : HasSum
      (fun z => ∑ k ∈ range (n + 1), momentTerm r a 0 k z * (n.choose k : ℝ))
      (∑ k ∈ range (n + 1), moment r a 0 k * (n.choose k : ℝ)) :=
    hasSum_sum (f := fun k z => momentTerm r a 0 k z * (n.choose k : ℝ))
      (fun k _ => (summable_momentTerm r a 0 k).hasSum.mul_right _)
  unfold moment
  rw [(summable_momentTerm r a 1 n).tsum_eq_zero_add,
    show momentTerm r a 1 n 0 = 0 by simp [momentTerm], zero_add]
  refine ((hs.mul_left r).congr_fun (g := fun z => momentTerm r a 1 n (z + 1)) ?_).tsum_eq
  intro z
  have hz : expTerm r (z + 1) * ((z : ℝ) + 1) = r * expTerm r z := by
    simp only [expTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp
  simp only [momentTerm, Nat.cast_add, Nat.cast_one, pow_one, pow_zero, mul_one, hz,
    show (z : ℝ) + 1 - a = z - a + 1 by ring]
  rw [add_pow, mul_assoc, Finset.mul_sum (range (n + 1)) _ (expTerm r z)]
  simp only [mul_assoc, one_pow, mul_one]

private theorem moment_pure_succ (r a : ℝ) (n : ℕ) :
    moment r a 0 (n + 1) = (r - a) * moment r a 0 n +
      r * ∑ k ∈ range n, moment r a 0 k * (n.choose k : ℝ) := by
  have h := moment_one_left r a n
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
    show 1 = 0 + 1 by rfl, moment_succ_left] at h
  linarith only [h]

private theorem exp_cancel (r : ℝ) : exp (-r) * exp r = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

@[simp] theorem repairCoeff_const (r a : ℝ) : repairCoeff r a 0 0 = 1 := by
  simp [repairCoeff, moment_zero, exp_cancel]

@[simp] theorem repairCoeff_linear_w (r a : ℝ) : repairCoeff r a 0 1 = r - a := by
  have h : moment r a 0 1 = (r - a) * exp r := by
    simpa [moment_zero] using moment_pure_succ r a 0
  simp only [repairCoeff, h, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one,
    div_one, mul_left_comm (exp (-r)), exp_cancel]

@[simp] theorem repairCoeff_linear_u (r a : ℝ) : repairCoeff r a 1 0 = r := by
  have h : moment r a 1 0 = r * exp r := by
    simpa [moment_zero] using moment_one_left r a 0
  simp only [repairCoeff, h, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one,
    div_one, mul_left_comm (exp (-r)), exp_cancel]

private theorem repairCoeff_of_moment {r a : ℝ} {i j : ℕ} (h : 0 ≤ moment r a i j) :
    0 ≤ repairCoeff r a i j := by
  unfold repairCoeff
  positivity

/-- On the cone, the shift is at most the Poisson mean. There is no upper bound on the mean. -/
theorem repairCoeff_nonneg_of_le {r a : ℝ} (hr : 0 ≤ r) (ha : a ≤ r) (i j : ℕ) :
    0 ≤ repairCoeff r a i j := by
  apply repairCoeff_of_moment
  by_cases h : 0 ≤ a
  · induction i generalizing j with
    | zero =>
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        cases j with
        | zero => rw [moment_zero]; exact (exp_pos _).le
        | succ n =>
          rw [moment_pure_succ]
          refine add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (ih n (by omega)))
            (mul_nonneg hr (sum_nonneg fun k hk => ?_))
          exact mul_nonneg (ih k ((mem_range.mp hk).trans (Nat.lt_succ_self _)))
            (Nat.cast_nonneg _)
    | succ i ih =>
      rw [moment_succ_left]
      exact add_nonneg (ih _) (mul_nonneg h (ih _))
  · refine tsum_nonneg fun z => ?_
    have hz : 0 ≤ (z : ℝ) - a := sub_nonneg.mpr ((le_of_not_ge h).trans (Nat.cast_nonneg _))
    unfold momentTerm expTerm
    positivity

/-- The atom at one offsets the possible negative contribution of the atom at zero. -/
theorem poisson_offset {r a : ℝ} {n : ℕ} (hr : 0 ≤ r) (hb : r ≤ 1 / 8)
    (ha : 0 ≤ a) (hc : a ≤ 2 * r) (hn : 2 ≤ n) :
    0 ≤ (-a)^n + r * (1-a)^n := by
  have hp : 0 < 1-a := by linarith
  have hl : 0 ≤ a/(1-a) := div_nonneg ha hp.le
  have hu : a/(1-a) ≤ 8*r/3 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg hr (show 0 ≤ 1 / 4 - a by linarith)]
  have hd : a^n ≤ r * (1-a)^n := by
    rw [← div_le_iff₀ (pow_pos hp n), ← div_pow]
    calc
      _ ≤ (a/(1-a))^2 := pow_le_pow_of_le_one hl (by linarith) hn
      _ ≤ (8*r/3)^2 := pow_le_pow_left₀ hl hu 2
      _ ≤ r := by nlinarith [mul_nonneg hr (show 0 ≤ 1 / 8-r by linarith)]
  have he := neg_abs_le ((-a)^n)
  rw [abs_pow, abs_neg, abs_of_nonneg ha] at he
  linarith

/-- On the compact part, every coefficient of total degree at least two is nonnegative. -/
theorem repairCoeff_nonneg_high {r a : ℝ} (hr : 0 ≤ r) (hb : r ≤ 1 / 8)
    (ha : 0 ≤ a) (hc : a ≤ 2 * r) (i j : ℕ) (hd : 2 ≤ i + j) :
    0 ≤ repairCoeff r a i j := by
  apply repairCoeff_of_moment
  have hz : ∀ z : ℕ, 1 ≤ z → 0 ≤ momentTerm r a i j z := by
    intro z h
    have h1 : 1 ≤ (z : ℝ) := by exact_mod_cast h
    have h2 : 0 ≤ (z : ℝ) - a := by linarith
    unfold momentTerm expTerm
    positivity
  unfold moment
  rw [← (summable_momentTerm r a i j).sum_add_tsum_nat_add 2]
  refine add_nonneg ?_ (tsum_nonneg fun z => hz _ (by omega))
  rw [sum_range_succ, sum_range_one]
  cases i with
  | zero =>
    simpa [momentTerm, expTerm] using poisson_offset hr hb ha hc (show 2 ≤ j by omega)
  | succ i =>
    rw [show momentTerm r a (i+1) j 0 = 0 by simp [momentTerm], zero_add]
    exact hz 1 le_rfl

section Slices

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Homogeneous degree `n` in the new variable, after substituting `H y U, H y V`. -/
def repairSlice (H r a : ℝ) (U V : R) (n : ℕ) : R :=
  ∑ ij ∈ antidiagonal n, (H ^ n * repairCoeff r a ij.1 ij.2) • (U ^ ij.1 * V ^ ij.2)

@[simp] theorem repairSlice_zero (H r a : ℝ) (U V : R) :
    repairSlice H r a U V 0 = 1 := by
  simp [repairSlice]

theorem repairSlice_one (H r a : ℝ) (U V : R) :
    repairSlice H r a U V 1 = (H * r) • U + (H * (r-a)) • V := by
  rw [repairSlice, show 1 = 0 + 1 by rfl, Finset.Nat.sum_antidiagonal_succ]
  simp [add_comm]

theorem hasSum_repairSlice (H r a U V y : ℝ) :
    HasSum (fun n => repairSlice H r a U V n * y^n)
      (exp (r * (exp (H*y*(U+V)) - 1) - a*H*y*V)) := by
  have h := hasSum_repairCoeff r a (H*y*U) (H*y*V)
  rw [show H*y*U + H*y*V = H*y*(U+V) by ring,
    show a*(H*y*V) = a*H*y*V by ring] at h
  refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr h).sigma ?_
  intro n
  rw [repairSlice, Finset.sum_mul, ← Finset.sum_finset_coe]
  refine (hasSum_fintype _).congr_fun ?_
  rintro ⟨⟨i,j⟩, hij⟩
  have he : i + j = n := mem_antidiagonal.mp hij
  subst n
  change repairCoeff r a i j * (H*y*U)^i * (H*y*V)^j =
    (H^(i + j) * repairCoeff r a i j) * (U^i * V^j) * y^(i + j)
  rw [pow_add, pow_add]
  ring

/-- Rows of the corrected generating function, before its positive normalization. -/
def repaired (H τ ℓ : ℝ) (A U V : R) (n : ℕ) : R :=
  A * repairSlice H (τ/H) ((τ-ℓ)/H) U V n

@[simp] theorem repaired_zero (H τ ℓ : ℝ) (A U V : R) :
    repaired H τ ℓ A U V 0 = A := by
  simp [repaired]

theorem repaired_one {H : ℝ} (hH : H ≠ 0) (τ ℓ : ℝ) (A U V : R) :
    repaired H τ ℓ A U V 1 = A * (τ • U + ℓ • V) := by
  rw [repaired, repairSlice_one, show H * (τ/H) = τ by field_simp,
    show H * (τ/H - (τ-ℓ)/H) = ℓ by field_simp; ring]

theorem hasSum_repaired {H : ℝ} (hH : H ≠ 0) (τ ℓ A U V y : ℝ) :
    HasSum (fun n => repaired H τ ℓ A U V n * y^n)
      (A * exp (τ/H * (exp (H*y*(U+V)) - 1) + (ℓ-τ)*y*V)) := by
  have h := (hasSum_repairSlice H (τ/H) ((τ-ℓ)/H) U V y).mul_left A
  rw [show (τ-ℓ)/H*H*y*V = -((ℓ-τ)*y*V) by field_simp; ring, sub_neg_eq_add] at h
  simpa only [repaired, mul_assoc] using h

end Slices

open MvPowerSeries

variable {σ : Type*} {A U V : MvPowerSeries σ ℝ}

/-- Coefficientwise positivity with zero coefficients allowed. -/
def CoeffNonneg (F : MvPowerSeries σ ℝ) : Prop := ∀ d, 0 ≤ coeff d F

theorem CoeffNonneg.mul (hA : CoeffNonneg A) (hU : CoeffNonneg U) :
    CoeffNonneg (A * U) := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_nonneg fun ij _ => mul_nonneg (hA _) (hU _)

theorem CoeffNonneg.pow (hA : CoeffNonneg A) (n : ℕ) : CoeffNonneg (A ^ n) := by
  classical
  induction n with
  | zero =>
    intro d
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hA

theorem repairSlice_nonneg {H r a : ℝ} (hH : 0 ≤ H) (hU : CoeffNonneg U)
    (hV : CoeffNonneg V) (n : ℕ) (hc : ∀ i j, i + j = n → 0 ≤ repairCoeff r a i j) :
    CoeffNonneg (repairSlice H r a U V n) := by
  intro d
  rw [repairSlice, map_sum]
  refine sum_nonneg fun ij hij => ?_
  rw [coeff_smul]
  exact mul_nonneg (mul_nonneg (pow_nonneg hH _) (hc _ _ (mem_antidiagonal.mp hij)))
    (((hU.pow _).mul (hV.pow _)) _)

/-- In the cone the correction is positive in every degree, even for unbounded `τ`. -/
theorem repaired_cone {H τ ℓ : ℝ} (hH : 0 < H) (ht : 0 ≤ τ) (hl : 0 ≤ ℓ)
    (hA : CoeffNonneg A) (hU : CoeffNonneg U) (hV : CoeffNonneg V) (n : ℕ) :
    CoeffNonneg (repaired H τ ℓ A U V n) := by
  refine hA.mul (repairSlice_nonneg hH.le hU hV n fun i j _ => ?_)
  exact repairCoeff_nonneg_of_le (div_nonneg ht hH.le)
    (div_le_div_of_nonneg_right (sub_le_self τ hl) hH.le) i j

/-- With `H ≥ 8τ` and `|ℓ| ≤ τ`, all constraints reduce to the one linear test. -/
theorem repaired_iff {H τ ℓ : ℝ} (hH : 0 < H) (hb : 8 * τ ≤ H) (hl : |ℓ| ≤ τ)
    (hA : CoeffNonneg A) (hU : CoeffNonneg U) (hV : CoeffNonneg V) :
    (∀ n, CoeffNonneg (repaired H τ ℓ A U V n)) ↔ CoeffNonneg (A * (τ • U + ℓ • V)) := by
  constructor
  · intro h
    rw [← repaired_one hH.ne']
    exact h 1
  intro h n
  rcases n with _ | _ | n
  · rwa [repaired_zero]
  · rwa [repaired_one hH.ne']
  refine hA.mul (repairSlice_nonneg hH.le hU hV _ fun i j hij =>
    repairCoeff_nonneg_high ?_ ?_ ?_ ?_ i j (by omega))
  · exact div_nonneg ((abs_nonneg _).trans hl) hH.le
  · rw [div_le_iff₀ hH]
    linarith
  · exact div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans hl)) hH.le
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hl).1]) hH.le

theorem repaired_linear_coeff {H τ ℓ : ℝ} (hH : H ≠ 0) (ht : τ ≠ 0)
    (A U V : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) :
    coeff d (repaired H τ ℓ A U V 1) = τ * coeff d (A * (U + (ℓ/τ) • V)) := by
  rw [repaired_one hH, ← coeff_smul, ← mul_smul_comm, smul_add, smul_smul,
    show τ * (ℓ/τ) = ℓ by field_simp]

/-! ### From the finite event to the linear test -/


/-- The integer box between the origin and `v`. -/
def lowerBox (v : σ →₀ ℕ) : Finset (σ →₀ ℕ) :=
  (antidiagonal v).image Prod.fst

@[simp] theorem mem_lowerBox {v b : σ →₀ ℕ} : b ∈ lowerBox v ↔ b ≤ v := by
  simp only [lowerBox, mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, h, rfl⟩
    rw [← mem_antidiagonal.mp h]
    exact le_add_right le_rfl
  · intro h
    exact ⟨(b, v-b), mem_antidiagonal.mpr (add_tsub_cancel_of_le h), rfl⟩

private theorem box_mul_coeff (A U : MvPowerSeries σ ℝ) (w : σ →₀ ℕ) :
    coeff w (A * U) = ∑ x ∈ lowerBox w, coeff x A * coeff (w-x) U := by
  rw [coeff_mul, lowerBox, Finset.sum_image]
  · refine sum_congr rfl fun xy hxy => ?_
    rw [← mem_antidiagonal.mp hxy, add_tsub_cancel_left]
  · intro p hp q hq h
    apply Prod.ext h
    apply add_left_cancel (a := q.1)
    rw [mem_antidiagonal.mp hq, ← h, mem_antidiagonal.mp hp]

/-- Mass of the translate of `B` shifted down by `t`, dropping negative coordinates. -/
def shiftMass (A : MvPowerSeries σ ℝ) (B : Finset (σ →₀ ℕ)) (t : σ →₀ ℕ) : ℝ :=
  ∑ b ∈ B, if t ≤ b then coeff (b-t) A else 0

@[simp] theorem shiftMass_zero (A : MvPowerSeries σ ℝ) (B : Finset (σ →₀ ℕ)) :
    shiftMass A B 0 = ∑ b ∈ B, coeff b A := by
  simp [shiftMass]

/-- Mark the reflected event `v-B`. -/
def marker (B : Finset (σ →₀ ℕ)) (v : σ →₀ ℕ) : MvPowerSeries σ ℝ :=
  ∑ b ∈ B, monomial (v-b) 1

theorem marker_coeff {B : Finset (σ →₀ ℕ)} {v : σ →₀ ℕ} (hv : ∀ b ∈ B, b ≤ v)
    (w : σ →₀ ℕ) : coeff w (marker B v) = if w ≤ v ∧ v-w ∈ B then 1 else 0 := by
  rw [marker, map_sum]
  by_cases h : w ≤ v ∧ v-w ∈ B
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem _ h.2, tsub_tsub_cancel_of_le h.1,
      coeff_monomial_same]
    intro b hb hne
    apply coeff_monomial_ne
    intro he
    exact hne (by rw [he, tsub_tsub_cancel_of_le (hv b hb)])
  · rw [ite_eq_right h]
    refine sum_eq_zero fun b hb => coeff_monomial_ne ?_ _
    intro he
    exact h ⟨he ▸ tsub_le_self, by rw [he, tsub_tsub_cancel_of_le (hv b hb)]; exact hb⟩

theorem marker_mul_coeff {B : Finset (σ →₀ ℕ)} {v w : σ →₀ ℕ}
    (hv : ∀ b ∈ B, b ≤ v) (hw : w ≤ v) (A : MvPowerSeries σ ℝ) :
    coeff w (A * marker B v) = shiftMass A B (v-w) := by
  rw [marker, Finset.mul_sum, map_sum, shiftMass]
  refine sum_congr rfl fun b hb => ?_
  have hi : v-b ≤ w ↔ v-w ≤ b := tsub_le_iff_right.trans tsub_le_iff_left.symm
  have hs : w-(v-b) = b-(v-w) := by
    calc
      _ = (v-(v-w))-(v-b) := by rw [tsub_tsub_cancel_of_le hw]
      _ = _ := tsub_tsub_tsub_cancel_left (hv b hb)
  simp only [coeff_mul_monomial, mul_one, hi, hs]

theorem marker_nonneg {B : Finset (σ →₀ ℕ)} {v : σ →₀ ℕ}
    (hv : ∀ b ∈ B, b ≤ v) : CoeffNonneg (marker B v) := by
  intro w
  rw [marker_coeff hv]
  split <;> simp

/-- Inside the box, take the complement of `V`. Outside, use the majorant `D`. -/
def boxComplement (v : σ →₀ ℕ) (V D : MvPowerSeries σ ℝ) : MvPowerSeries σ ℝ :=
  fun w => if w ≤ v then 1 - coeff w V else coeff w D

theorem boxComplement_nonneg {B : Finset (σ →₀ ℕ)} {v : σ →₀ ℕ}
    (hv : ∀ b ∈ B, b ≤ v) {D : MvPowerSeries σ ℝ} (hD : CoeffNonneg D) :
    CoeffNonneg (boxComplement v (marker B v) D) := by
  intro w
  rw [coeff_apply, boxComplement, marker_coeff hv]
  split
  · split <;> simp
  · exact hD _

/-- The full mass in the lower box is split between the event and its complement. -/
theorem boxComplement_mass {v w : σ →₀ ℕ} (hw : w ≤ v) (A V D : MvPowerSeries σ ℝ) :
    coeff w (A * boxComplement v V D) + coeff w (A * V) =
      ∑ x ∈ lowerBox w, coeff x A := by
  rw [box_mul_coeff, box_mul_coeff, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [coeff_apply (boxComplement _ _ _), boxComplement,
    ite_eq_left (tsub_le_self.trans hw : w-x ≤ v)]
  ring

private theorem outside_domination {v w : σ →₀ ℕ} {D : MvPowerSeries σ ℝ}
    (hw : ¬ w ≤ v) (hA : CoeffNonneg A) (hU : CoeffNonneg (boxComplement v V D)) :
    coeff 0 A * coeff w D ≤ coeff w (A * boxComplement v V D) := by
  rw [box_mul_coeff]
  have h := Finset.single_le_sum
    (f := fun x => coeff x A * coeff (w-x) (boxComplement v V D))
    (fun x _ => mul_nonneg (hA x) (hU _)) (mem_lowerBox.mpr (show 0 ≤ w by simp))
  simpa only [tsub_zero, coeff_apply (boxComplement _ _ _), boxComplement, ite_eq_right hw] using h

/-- For the allowed parameters, the translate bound and box mass suffice. The hypothesis
`houtside` only concerns the part that lies beyond the chosen box. -/
theorem linear_test_allowed {B : Finset (σ →₀ ℕ)} {v t : σ →₀ ℕ}
    (hv : ∀ b ∈ B, b + t ≤ v) {D : MvPowerSeries σ ℝ} (hD : CoeffNonneg D)
    (hA : CoeffNonneg A)
    (hbox : 3 / 4 ≤ ∑ x ∈ lowerBox t, coeff x A)
    (hshift : ∀ z, shiftMass A B z ≤ 1 / 4)
    (houtside : ∀ w, ¬ w ≤ v → coeff w (A * marker B v) ≤ coeff 0 A * coeff w D)
    {θ : ℝ} (hθ : -1 ≤ θ) :
    CoeffNonneg (A * (boxComplement v (marker B v) D + θ • marker B v)) := by
  have hv' : ∀ b ∈ B, b ≤ v := fun b hb => le_trans (le_add_right le_rfl) (hv b hb)
  have hU := boxComplement_nonneg hv' hD
  have hV := marker_nonneg hv'
  intro w
  rw [mul_add, mul_smul_comm, map_add, coeff_smul]
  have h1 := (hA.mul hV) w
  have h2 := mul_le_mul_of_nonneg_right hθ h1
  suffices he : coeff w (A * marker B v) ≤ coeff w (A * boxComplement v (marker B v) D) by
    linarith
  by_cases hw : w ≤ v
  · have hm := boxComplement_mass hw A (marker B v) D
    rw [marker_mul_coeff hv' hw] at hm ⊢
    by_cases ht : t ≤ w
    · have hsub : lowerBox t ⊆ lowerBox w :=
        fun _ hx => mem_lowerBox.mpr ((mem_lowerBox.mp hx).trans ht)
      have hbig := hbox.trans (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hA x)
      linarith [hshift (v-w)]
    · have hempty : shiftMass A B (v-w) = 0 := by
        refine sum_eq_zero fun b hb => ite_eq_right ?_
        intro hz
        have he : b + t ≤ b+w := (hv b hb).trans (tsub_le_iff_right.mp hz)
        exact ht (le_of_add_le_add_left he)
      rw [hempty]
      exact (hA.mul hU) _
  · exact (houtside w hw).trans (outside_domination hw hA hU)

/-- At the forbidden parameter the chosen coefficient is strictly negative. -/
theorem linear_test_forbidden {B : Finset (σ →₀ ℕ)} {v : σ →₀ ℕ} (hv : ∀ b ∈ B, b ≤ v)
    (D : MvPowerSeries σ ℝ) (hA : CoeffNonneg A) (hmass : HasSum (fun x => coeff x A) 1)
    {θ : ℝ} (hB : 1 < (1 - θ) * ∑ b ∈ B, coeff b A) :
    coeff v (A * (boxComplement v (marker B v) D + θ • marker B v)) < 0 := by
  have hle : ∑ x ∈ lowerBox v, coeff x A ≤ 1 := by
    simpa only [hmass.tsum_eq] using hmass.summable.sum_le_tsum (lowerBox v) (fun x _ => hA x)
  have h := boxComplement_mass (le_refl v) A (marker B v) D
  rw [mul_add, mul_smul_comm, map_add, coeff_smul]
  rw [marker_mul_coeff hv (le_refl v), tsub_self, shiftMass_zero] at h ⊢
  linarith

/-! ### One event, one repair for a compact family -/

/-- Absolute convergence of the coefficients at every common radius. -/
def EntireCoeffs (A : MvPowerSeries σ ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → Summable (fun d : σ →₀ ℕ => |coeff d A| * R ^ d.sum (fun _ k => k))

theorem EntireCoeffs.mul (hA : EntireCoeffs A) (hU : EntireCoeffs U) : EntireCoeffs (A*U) := by
  intro R hR
  have h := (hA R hR).mul_of_nonneg (hU R hR) (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun d : σ →₀ ℕ => |coeff d A| * R ^ d.sum (fun _ k => k))
      (g := fun d : σ →₀ ℕ => |coeff d U| * R ^ d.sum (fun _ k => k)) h)
  intro w
  rw [coeff_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hR _))
  rw [Finset.sum_mul]
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  have he : w.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
    rw [← mem_antidiagonal.mp hp]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  rw [he, pow_add, abs_mul]
  ring

theorem EntireCoeffs.smul (hA : EntireCoeffs A) (c : ℝ) : EntireCoeffs (c • A) := by
  intro R hR
  simpa only [coeff_smul, abs_mul, mul_assoc] using (hA R hR).mul_left |c|

theorem marker_entire {B : Finset (σ →₀ ℕ)} {v : σ →₀ ℕ} (hv : ∀ b ∈ B, b ≤ v) :
    EntireCoeffs (marker B v) := by
  intro R _
  refine summable_of_ne_finset_zero (s := lowerBox v) fun d hd => ?_
  simp [marker_coeff hv, mt mem_lowerBox.mpr hd]

theorem boxComplement_entire (v : σ →₀ ℕ) (V : MvPowerSeries σ ℝ)
    {D : MvPowerSeries σ ℝ} (hD : EntireCoeffs D) : EntireCoeffs (boxComplement v V D) := by
  intro R hR
  let f (A : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) := |coeff d A| * R ^ d.sum (fun _ k => k)
  have h : Summable (fun d => f (boxComplement v V D) d - f D d) := by
    refine summable_of_ne_finset_zero (s := lowerBox v) fun d hd => ?_
    simp only [f, coeff_apply (boxComplement _ _ _), boxComplement,
      ite_eq_right (mt mem_lowerBox.mpr hd), sub_self]
  exact (h.add (hD R hR)).congr (fun _ => sub_add_cancel _ _)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {F : K → MvPowerSeries σ ℝ}

theorem common_box (hc : ∀ d, Continuous fun q => coeff d (F q))
    (hf : ∀ q, CoeffNonneg (F q)) (hm : ∀ q, HasSum (fun d => coeff d (F q)) 1) :
    ∃ t, ∀ q, (3 : ℝ)/4 ≤ ∑ x ∈ lowerBox t, coeff x (F q) := by
  let W (s : Finset (σ →₀ ℕ)) := {q | (3 : ℝ)/4 < ∑ x ∈ s, coeff x (F q)}
  have ho : ∀ s, IsOpen (W s) := fun s =>
    isOpen_lt continuous_const (continuous_finsetSum _ fun x _ => hc x)
  have hu : Set.univ ⊆ ⋃ s, W s := by
    intro q _
    have h := (hm q).eventually (lt_mem_nhds (show (3 : ℝ)/4 < 1 by norm_num))
    exact Set.mem_iUnion.mpr h.exists
  have hm' : Monotone W := by
    intro s t h q hq
    exact lt_of_lt_of_le hq (sum_le_sum_of_subset_of_nonneg h fun x _ _ => hf q x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_directed_cover W ho hu hm'.directed_le
  refine ⟨s.sup id, fun q => le_trans (le_of_lt (hs (Set.mem_univ q))) ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_lowerBox.mpr (le_sup (f := id) hx)) fun x _ _ => hf q x

/-- Use one entire majorant `G` for the allowed coefficient arrays. Scaling `G V` by
the reciprocal of a common lower bound on the zero coefficients works outside the box. -/
private theorem common_majorant {G : MvPowerSeries σ ℝ}
    (hc : ∀ d, Continuous fun q => coeff d (F q)) (hp : ∀ q, 0 < coeff 0 (F q))
    (hg : CoeffNonneg G) (hge : EntireCoeffs G) (hbound : ∀ q d, coeff d (F q) ≤ coeff d G)
    (hv : CoeffNonneg V) (hve : EntireCoeffs V) :
    ∃ D : MvPowerSeries σ ℝ, CoeffNonneg D ∧ EntireCoeffs D ∧
      ∀ q w, coeff w (F q * V) ≤ coeff 0 (F q) * coeff w D := by
  obtain ⟨m, hm, hm'⟩ := isCompact_univ.exists_forall_le' (hc 0).continuousOn (fun q _ => hp q)
  refine ⟨m⁻¹ • (G * V), ?_, (hge.mul hve).smul _, ?_⟩
  · intro d
    rw [coeff_smul]
    exact mul_nonneg (inv_nonneg.mpr hm.le) ((hg.mul hv) _)
  intro q w
  have h : coeff w (F q * V) ≤ coeff w (G * V) := by
    rw [coeff_mul, coeff_mul]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hbound q _) (hv _)
  rw [coeff_smul, ← mul_assoc]
  refine h.trans (le_mul_of_one_le_left ((hg.mul hv) w) ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ hm, one_mul]
  exact hm' q (Set.mem_univ q)

/-- The repair step for a single finite event. The family `F` represents the allowed
compact set. Its coefficients admit an entire upper bound `G`. The target `A` has
the larger event probability. The same `U,V` also work for all cone parameters
by `repaired_cone`. -/
theorem event_repair {G : MvPowerSeries σ ℝ}
    {H τ₀ ℓ₀ : ℝ} (hH : 0 < H) (ht₀ : 0 < τ₀) {τ ℓ : K → ℝ}
    (ht : ∀ q, 0 < τ q) (hb : ∀ q, 8 * τ q ≤ H) (hl : ∀ q, |ℓ q| ≤ τ q)
    (hc : ∀ d, Continuous fun q => coeff d (F q))
    (hf : ∀ q, CoeffNonneg (F q)) (hm : ∀ q, HasSum (fun d => coeff d (F q)) 1)
    (hp : ∀ q, 0 < coeff 0 (F q))
    (hg : CoeffNonneg G) (hge : EntireCoeffs G) (hbound : ∀ q d, coeff d (F q) ≤ coeff d G)
    (hA : CoeffNonneg A) (hmA : HasSum (fun d => coeff d A) 1)
    (B : Finset (σ →₀ ℕ)) (hs : ∀ q z, shiftMass (F q) B z ≤ 1 / 4)
    (hB : 1 < (1 - ℓ₀ / τ₀) * ∑ b ∈ B, coeff b A) :
    ∃ (U V : MvPowerSeries σ ℝ) (v : σ →₀ ℕ),
      CoeffNonneg U ∧ CoeffNonneg V ∧ EntireCoeffs U ∧ EntireCoeffs V ∧
      (∀ q n, CoeffNonneg (repaired H (τ q) (ℓ q) (F q) U V n)) ∧
      coeff v (repaired H τ₀ ℓ₀ A U V 1) < 0 := by
  obtain ⟨t, htbox⟩ := common_box hc hf hm
  let v := B.sup id + t
  have hv : ∀ b ∈ B, b + t ≤ v := fun b h => add_le_add_left (le_sup (f := id) h) t
  have hv' : ∀ b ∈ B, b ≤ v := fun b h => le_trans (le_add_right le_rfl) (hv b h)
  have hV := marker_nonneg hv'
  have hVe := marker_entire hv'
  obtain ⟨D, hD, hDe, hDom⟩ := common_majorant hc hp hg hge hbound hV hVe
  have hU := boxComplement_nonneg hv' hD
  refine ⟨boxComplement v (marker B v) D, marker B v, v, hU, hV,
    boxComplement_entire _ _ hDe, hVe, ?_, ?_⟩
  · intro q
    apply (repaired_iff hH (hb q) (hl q) (hf q) hU hV).mpr
    intro d
    rw [← repaired_one hH.ne', repaired_linear_coeff hH.ne' (ht q).ne']
    refine mul_nonneg (ht q).le
      (linear_test_allowed hv hD (hf q) (htbox q) (hs q) (fun w _ => hDom q w) ?_ d)
    rw [le_div_iff₀ (ht q), neg_one_mul]
    exact (abs_le.mp (hl q)).1
  · rw [repaired_linear_coeff hH.ne' ht₀.ne']
    exact mul_neg_of_pos_of_neg ht₀ (linear_test_forbidden hv' D hA hmA hB)


/-! ### Local uniform bounds for the Poisson expansion -/

private theorem momentTerm_bound {r a R T : ℝ} (hr : |r| ≤ R) (ha : |a| ≤ T)
    (i j z : ℕ) : |momentTerm r a i j z| ≤ momentTerm R (-T) i j z := by
  have h : |(z : ℝ) - a| ≤ z + T := by
    simpa only [Nat.abs_cast] using
      (abs_sub (z : ℝ) a).trans (by simpa using add_le_add_right ha (z : ℝ))
  have hR := (abs_nonneg _).trans hr
  simp only [momentTerm, expTerm, abs_mul, abs_div, abs_pow, Nat.abs_cast, sub_neg_eq_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hr z) (by positivity))
    (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) h j) (by positivity) (by positivity)

theorem repairCoeff_bound {r a R T : ℝ} (hr : |r| ≤ R) (ha : |a| ≤ T)
    (i j : ℕ) : |repairCoeff r a i j| ≤ exp (2*R) * repairCoeff R (-T) i j := by
  have h : |moment r a i j| ≤ moment R (-T) i j :=
    (show |moment r a i j| ≤ ∑' z, |momentTerm r a i j z| from by
      simpa only [Real.norm_eq_abs] using! norm_tsum_le_tsum_norm (f := momentTerm r a i j)
        (by simpa only [Real.norm_eq_abs] using (summable_momentTerm r a i j).abs)).trans
      ((summable_momentTerm r a i j).abs.tsum_le_tsum (momentTerm_bound hr ha i j)
        (summable_momentTerm R (-T) i j))
  unfold repairCoeff
  rw [abs_div, abs_mul, abs_of_pos (exp_pos _), abs_mul, Nat.abs_cast, Nat.abs_cast,
    ← mul_div_assoc, ← mul_assoc, ← Real.exp_add, show 2*R + -R = R by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs r).trans hr))
    h (abs_nonneg _) (exp_pos _).le) (by positivity)

theorem continuous_repairCoeff {E : Type*} [TopologicalSpace E] {r a : E → ℝ}
    (hr : Continuous r) (ha : Continuous a) (i j : ℕ) :
    Continuous (fun q => repairCoeff (r q) (a q) i j) := by
  have h : Continuous (fun q => moment (r q) (a q) i j) := by
    rw [continuous_iff_continuousAt]
    intro q
    let R := |r q| + 1
    let T := |a q| + 1
    let S := {p | |r p| < R ∧ |a p| < T}
    have he : IsOpen S := (isOpen_lt hr.abs continuous_const).inter
      (isOpen_lt ha.abs continuous_const)
    have hs : q ∈ S := ⟨lt_add_one _, lt_add_one _⟩
    have hc : ContinuousOn (fun p => moment (r p) (a p) i j) S := by
      unfold moment
      refine continuousOn_tsum (f := fun z p => momentTerm (r p) (a p) i j z)
        (fun z => ?_) (summable_momentTerm R (-T) i j) (fun z p hp => ?_)
      · unfold momentTerm expTerm
        exact ((((hr.pow _).div_const _).mul continuous_const).mul
          ((continuous_const.sub ha).pow _)).continuousOn
      · rw [Real.norm_eq_abs]
        exact momentTerm_bound hp.1.le hp.2.le i j z
    exact hc.continuousAt (he.mem_nhds hs)
  unfold repairCoeff
  exact ((Real.continuous_exp.comp hr.neg).mul h).div_const _

end Dugue
