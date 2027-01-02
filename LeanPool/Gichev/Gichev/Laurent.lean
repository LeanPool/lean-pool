/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Blowup

/-!
# Laurent polynomials and winding on circles
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real
/-- Polynomial representing the cosine on the unit circle after multiplication by the circle
variable. -/
def cosPoly : Polynomial ℂ := Polynomial.C (1 / 2) * (Polynomial.X ^ 2 + 1)
/-- Polynomial representing the sine on the unit circle after multiplication by the circle
variable. -/
def sinPoly : Polynomial ℂ := Polynomial.C (-Complex.I / 2) * (Polynomial.X ^ 2 - 1)

theorem deg_cos : cosPoly.natDegree ≤ 2 :=
  (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (by simp))
theorem deg_sin : sinPoly.natDegree ≤ 2 :=
  (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))

theorem eval_unit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    let z := (x : ℂ) + y * Complex.I
    cosPoly.eval z = z * x ∧ sinPoly.eval z = z * y := by
  intro z
  have he : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hi := Complex.I_sq
  simp only [cosPoly, sinPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, z]
  constructor
  · linear_combination -he / 2 + (y : ℂ) ^ 2 / 2 * hi
  · linear_combination -Complex.I / 2 * he +
      (-Complex.I * (y : ℂ) ^ 2 / 2 - (x : ℂ) * y) * hi

/-- Clearing negative exponents in the Laurent polynomial on the unit circle. -/
def clear (P : Plane) (k N : ℕ) (r : ℝ) : Polynomial ℂ :=
  ∑ d ∈ P.support, Polynomial.C ((P.coeff d : ℂ) * (r : ℂ) ^ (d.degree - k)) *
    (Polynomial.X ^ (N - d.degree) * (cosPoly ^ (d 0) * sinPoly ^ (d 1)))

variable {P : Plane} {k N : ℕ}

theorem clear_cont (P : Plane) (k N : ℕ) :
    Continuous (fun w : ℝ × ℂ => (clear P k N w.1).eval w.2) := by
  simp only [clear, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have u := cosPoly.continuous
  have v := sinPoly.continuous
  apply continuous_finsetSum
  intro d hd
  fun_prop

theorem clear_eval (hN : P.totalDegree ≤ N) (k : ℕ) (r : ℝ)
    {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    let z := (x : ℂ) + y * Complex.I
    (clear P k N r).eval z = z ^ N * blow P k r x y := by
  intro z
  rw [clear, Polynomial.eval_finsetSum, blow, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdeg : d.degree ≤ N := (le_totalDegree hd).trans hN
  obtain ⟨hc, hs⟩ := eval_unit h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.ofReal_mul, Complex.ofReal_pow, z, hc, hs, mul_pow]
  have hz : z ^ (N - d.degree) * z ^ (d 0) * z ^ (d 1) = z ^ N := by
    rw [←pow_add, ←pow_add, add_assoc, ← powers_deg, Nat.sub_add_cancel hdeg]
  rw [← hz]; ring

theorem clear_zero (h : starts P k) (N : ℕ) (z : ℂ) :
    (clear P k N 0).eval z = z ^ (N - k) * (clear P k k 0).eval z := by
  unfold clear
  rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rcases (h d hd).eq_or_lt with he|he
  · simp [← he]; ring
  · simp [zero_pow (Nat.sub_pos_of_lt he).ne']

theorem clear_deg (h : starts P k) :
    (clear P k k 0).natDegree ≤ 2 * k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rcases (h d hd).eq_or_lt with he|he
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    rw [←he, Nat.sub_self, pow_zero, one_mul]
    apply Polynomial.natDegree_mul_le.trans
    have hu := (Polynomial.natDegree_pow_le (p := cosPoly) (n := d 0)).trans
      (Nat.mul_le_mul_left _ deg_cos)
    have hv := (Polynomial.natDegree_pow_le (p := sinPoly) (n := d 1)).trans
      (Nat.mul_le_mul_left _ deg_sin)
    have := powers_deg d
    omega
  · simp [zero_pow (Nat.sub_pos_of_lt he).ne']

/-- Combine the two rescaled polynomials as real and imaginary parts after clearing negative
powers. -/
def family (P Q : Plane) (k N : ℕ) (r : ℝ) :=
  clear P k N r + Polynomial.C Complex.I * clear Q k N r

theorem family_eval (Q : Plane) (k N : ℕ) (r : ℝ) (z : ℂ) :
    (family P Q k N r).eval z =
      (clear P k N r).eval z + Complex.I * (clear Q k N r).eval z := by
  simp [family]

variable {Q : Plane}

theorem family_zero (hp : starts P k) (hq : starts Q k) (N : ℕ) (z : ℂ) :
    (family P Q k N 0).eval z = z ^ (N - k) * (family P Q k k 0).eval z := by
  rw [family_eval, family_eval, clear_zero hp N, clear_zero hq N]; ring

theorem family_ne (hp : starts P k) (hq : starts Q k)
    (hne : homogeneousComponent k P ≠ 0 ∨ homogeneousComponent k Q ≠ 0) :
    family P Q k k 0 ≠ 0 := by
  intro he
  let N := max P.totalDegree Q.totalDegree
  have hh (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : blow P k 0 x y = 0 ∧ blow Q k 0 x y = 0 := by
    let z := (x : ℂ) + y * Complex.I
    have hz : z ≠ 0 := by
      intro hez
      have h₁ := congrArg Complex.re hez
      have h₂ := congrArg Complex.im hez
      simp [z] at h₁ h₂
      simp [h₁, h₂] at h
    have hv := family_zero hp hq N z
    rw [he, Polynomial.eval_zero, mul_zero, family_eval, clear_eval (le_max_left _ _) _ _ h,
      clear_eval (le_max_right _ _) _ _ h] at hv
    have ht : z ^ N * (⟨blow P k 0 x y, blow Q k 0 x y⟩ : ℂ) = 0 := by
      rw [Complex.mk_eq_add_mul_I, ← hv]; ring
    exact Complex.ext_iff.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hz))
  rcases hne with h|h
  · obtain ⟨x, y, hx, hy⟩ := blow_not_zero hp h
    exact hy (hh x y hx).1
  · obtain ⟨x, y, hx, hy⟩ := blow_not_zero hq h
    exact hy (hh x y hx).2

theorem family_winding (hp : starts P k) (hq : starts Q k)
    (hne : homogeneousComponent k P ≠ 0 ∨ homogeneousComponent k Q ≠ 0)
    (N : ℕ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ d, Winds (fun t => (family P Q k N u).eval (turn t)) d →
      ((N - k : ℕ) : ℤ) ≤ d ∧ d ≤ ((N - k : ℕ) : ℤ) + (↑(2 * k : ℕ) : ℤ) := by
  apply annulus _ (family P Q k k 0) _ (family_zero hp hq N) (family_ne hp hq hne)
  · exact Polynomial.natDegree_add_le_of_degree_le (clear_deg hp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (clear_deg hq))
  · simp only [family_eval]
    exact (clear_cont P k N).add (continuous_const.mul (clear_cont Q k N))

end ForgetDB.Harmonics.Signed.Gichev
