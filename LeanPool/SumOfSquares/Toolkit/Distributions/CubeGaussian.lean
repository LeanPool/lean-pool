/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The invariance principle

A multilinear function with indeterminate coefficients `f̂_S = X S`, `S ⊆ ι`, `n = |ι|`, is
`f(x) = ∑_S f̂_S χ_S(x)` on the hypercube `ι → Bool` (`SoS.Cube.chi`) and the same multilinear
polynomial `f(g) = ∑_S f̂_S ∏_{i ∈ S} g_i = ∑_S f̂_S H_{1_S}(g)` on Gaussian space `ℝ^ι`. `E_x` is
the average over the `2^n` points and `E_g` the Gaussian expectation (`SoS.Gaussian.expect`).

* **Gaussian moments dominate cube moments** (`SoS.Derives.cube_moment_le_gaussian`):
  `E_x f(x)^{2t} ≤ E_g f(g)^{2t}`: from no hypotheses (`q = 0`), in degree `2t` and size
  `4^{tn} (((2t - 1)!!)^n + 1)`. For linear `f` it is Khintchine's inequality with its sharp
  constant, as `E_g (∑ᵢ aᵢ gᵢ)^{2t} = (2t - 1)!! (∑ᵢ aᵢ²)^t`.
* **The invariance principle for the fourth moment** (`SoS.Derives.fourth_moment_invariance`):
  for `f` of degree at most `d`, `E_g f(g)⁴ ≤ E_x f(x)⁴ + 2 · 9^{d-1} ∑ᵢ Inf_i[f]²` with the
  influences `Inf_i[f] = ∑_{S ∋ i} f̂_S²`: from no hypotheses (`q = 0`), in degree `4` and size
  `(2n + 2) 48ⁿ + 4n 81^{d-1} (4ⁿ + ((2(d - 1))!)² (1 + 10n)^{4(d-1)})`.

**Proof.** The coordinates are replaced one at a time, by induction on a set `D` of coordinates
with arbitrary polynomial coefficients. Adding `e ∉ D`, `f = A + z_e B` with `A`, `B` multilinear
in `D`; the points `x_e = ±1` give the functions `A ± B` on `D`, covered by the induction
hypothesis, and what remains is one coordinate: for `P`, `Q` not depending on `g_e`,
`2 E_g[(P + g_e Q)^{2t}] - E_g[(P + Q)^{2t}] - E_g[(P - Q)^{2t}]
= 2 ∑_k C(2t, 2k) ((2k - 1)!! - 1) E_g[(P^{t-k} Q^k)²]`, since `E_g[g_e^m W] = E[g^m] E_g[W]` for
`W` not depending on `g_e` (`SoS.Gaussian.expect_X_pow_mul`). This is a sum of squares, as
`E_g[W²]` is one for every polynomial `W` (`SoS.Gaussian.isSumSq_expect_sq`). For the fourth
moment the step is exactly `4 E_g[B⁴]`, with `B = ∂_e f`, and the induction (comparing the
derivatives `∂ᵢ (A ± B)` by the same step) gives `E_g f⁴ ≤ E_x f⁴ + 2 ∑ᵢ E_g[(∂ᵢ f)⁴]`. Bonami's
lemma (`SoS.Derives.gaussian_bonami`, `s = 2`) bounds `E_g[(∂ᵢ f)⁴] ≤ 9^{d-1} Inf_i[f]²`, as
`∂ᵢ f = ∑_{S ∋ i} f̂_S H_{1_{S ∖ i}}` has degree at most `d - 1`.

## References

* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

namespace Gaussian

variable {ι : Type*}

/-! ### One coordinate -/

section Expect

variable {R : Type*} [CommRing R] [Algebra ℝ R] {e : ι} {P Q : MvPolynomial ι R}

/-- One coordinate, Gaussian against uniform `±1`: for `P`, `Q` not depending on `g_e`,
`2 E[(P + g_e Q)ⁿ] - E[(P + Q)ⁿ] - E[(P - Q)ⁿ]` is
`∑_m (2 E[g^m] - 1 - (-1)^m) C(n, m) E[Q^m P^{n-m}]`. -/
private theorem expect_step (hP : pderiv e P = 0) (hQ : pderiv e Q = 0) (n : ℕ) :
    2 * expect ((P + X e * Q) ^ n) - expect ((P + Q) ^ n) - expect ((P - Q) ^ n) =
      ∑ m ∈ range (n + 1),
        ((2 * moment1 m - 1 - (-1) ^ m) * n.choose m) • expect (Q ^ m * P ^ (n - m)) := by
  have hW : ∀ m k, pderiv e (Q ^ m * P ^ k) = 0 := fun m k ↦ by
    simp [hP, hQ]
  have h1 : (P + X e * Q) ^ n =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) • (X e ^ m * (Q ^ m * P ^ (n - m))) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    ring
  have h2 : (P + Q) ^ n = ∑ m ∈ range (n + 1), (n.choose m : ℝ) • (Q ^ m * P ^ (n - m)) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    ring
  have h3 : (P - Q) ^ n =
      ∑ m ∈ range (n + 1), ((-1) ^ m * n.choose m : ℝ) • (Q ^ m * P ^ (n - m)) := by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, neg_pow, Algebra.smul_def, map_pow,
      map_neg, map_one]
    ring
  rw [h1, h2, h3, expect_sum, expect_sum, expect_sum, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [expect_smul, expect_smul, expect_smul, expect_X_pow_mul (hW _ _)]
  simp only [Algebra.smul_def, map_mul, map_sub, map_pow, map_neg, map_one, map_natCast,
    map_ofNat]
  ring

/-- **One coordinate**: `2 E[(P + g_e Q)^{2t}] - E[(P + Q)^{2t}] - E[(P - Q)^{2t}]` is a sum of
squares for `P`, `Q` not depending on `g_e`. -/
private theorem isSumSq_step [Finite ι] (hP : pderiv e P = 0) (hQ : pderiv e Q = 0) (t : ℕ) :
    IsSumSq (2 * expect ((P + X e * Q) ^ (2 * t)) - expect ((P + Q) ^ (2 * t)) -
      expect ((P - Q) ^ (2 * t))) := by
  rw [expect_step hP hQ]
  refine IsSumSq.sum fun m hm ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm'
  · have hkt : k ≤ t := by
      have := mem_range.1 hm
      lia
    have hc : 0 ≤ (2 * moment1 (k + k) - 1 - (-1) ^ (k + k)) * ((2 * t).choose (k + k) : ℝ) := by
      have h1 : (1 : ℝ) ≤ moment1 (k + k) := by
        rw [moment1, ite_eq_left ⟨k, rfl⟩]
        exact_mod_cast Nat.doubleFactorial_pos _
      rw [Even.neg_one_pow ⟨k, rfl⟩]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have e : Q ^ (k + k) * P ^ (2 * t - (k + k)) = (Q ^ k * P ^ (t - k)) ^ 2 := by
      rw [show 2 * t - (k + k) = (t - k) + (t - k) by lia]
      ring
    rw [e]
    exact (Real.isSquare_iff.2 hc).isSumSq.smul (isSumSq_expect_sq _)
  · rw [show moment1 m = 0 by simp [moment1, Nat.not_even_iff_odd.2 hm'], Odd.neg_one_pow hm',
      show (2 * 0 - 1 - -1 : ℝ) = 0 by norm_num, zero_mul, zero_smul]
    exact IsSumSq.zero

/-- **The fourth moment, one coordinate**: `2 E[(P + g_e Q)⁴] = E[(P + Q)⁴] + E[(P - Q)⁴] +
4 E[Q⁴]` for `P`, `Q` not depending on `g_e`. -/
private theorem expect_step_four (hP : pderiv e P = 0) (hQ : pderiv e Q = 0) :
    2 * expect ((P + X e * Q) ^ 4) =
      expect ((P + Q) ^ 4) + expect ((P - Q) ^ 4) + 4 * expect (Q ^ 4) := by
  have h := expect_step hP hQ 4
  have m1 : moment1 1 = 0 := by simp [moment1]
  have m2 : moment1 2 = 1 := by rw [moment1_add_two, moment1_zero]; norm_num
  have m3 : moment1 3 = 0 := by rw [moment1_add_two, m1, mul_zero]
  have m4 : moment1 4 = 3 := by rw [moment1_add_two, m2]; norm_num
  simp only [sum_range_succ, sum_range_zero, moment1_zero, m1, m2, m3, m4] at h
  norm_num at h
  rw [Algebra.smul_def, map_ofNat] at h
  linear_combination h

end Expect

end Gaussian

/-! ### Multilinear functions on mixed spaces -/

namespace Invariance

variable {ι R : Type*} [CommRing R]

/-- The multilinear polynomial `f(g) = ∑_{S ⊆ D} a_S ∏_{i ∈ S} g_i`. -/
private noncomputable def gauss (D : Finset ι) (a : Finset ι → R) : MvPolynomial ι R :=
  ∑ S ∈ D.powerset, C (a S) * ∏ i ∈ S, X i

private theorem pderiv_gauss {e : ι} {D : Finset ι} (he : e ∉ D) (a : Finset ι → R) :
    pderiv e (gauss D a) = 0 := by
  classical
  rw [gauss, map_sum]
  exact sum_eq_zero fun S hS ↦ by
    rw [pderiv_C_mul, pderiv_prod_X, ite_eq_right fun h ↦ he (mem_powerset.1 hS h), mul_zero]

private theorem gauss_add (D : Finset ι) (a b : Finset ι → R) :
    gauss D (fun S ↦ a S + b S) = gauss D a + gauss D b := by
  simp only [gauss, map_add, add_mul, sum_add_distrib]

private theorem gauss_sub (D : Finset ι) (a b : Finset ι → R) :
    gauss D (fun S ↦ a S - b S) = gauss D a - gauss D b := by
  simp only [gauss, map_sub, sub_mul, sum_sub_distrib]

private theorem gauss_empty (a : Finset ι → R) : gauss ∅ a = C (a ∅) := by
  simp [gauss]

variable [DecidableEq ι]

/-- The value `f(x) = ∑_{S ⊆ D} (-1)^{|S ∩ U|} a_S` at the point `x ∈ {±1}^D` that is `-1` exactly
on `U`. -/
private noncomputable def cube (D : Finset ι) (a : Finset ι → R) (U : Finset ι) : R :=
  ∑ S ∈ D.powerset, (-1) ^ (S ∩ U).card * a S

/-- Adding a coordinate `e`: `f = A + g_e B` for functions `A`, `B` of the other coordinates. -/
private theorem gauss_insert {e : ι} {D : Finset ι} (he : e ∉ D) (a : Finset ι → R) :
    gauss (insert e D) a = gauss D a + X e * gauss D fun S ↦ a (insert e S) := by
  rw [gauss, sum_powerset_insert he, gauss, gauss, mul_sum]
  congr 1
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_insert fun h ↦ he (mem_powerset.1 hS h)]
  ring

private theorem cube_add (D : Finset ι) (a b : Finset ι → R) (U : Finset ι) :
    cube D (fun S ↦ a S + b S) U = cube D a U + cube D b U := by
  simp only [cube, mul_add, sum_add_distrib]

private theorem cube_sub (D : Finset ι) (a b : Finset ι → R) (U : Finset ι) :
    cube D (fun S ↦ a S - b S) U = cube D a U - cube D b U := by
  simp only [cube, mul_sub, sum_sub_distrib]

/-- Adding a coordinate `e`: `f(x) = A(x) ± B(x)` at `xₑ = ±1`. -/
private theorem cube_insert {e : ι} {D : Finset ι} (he : e ∉ D) (a : Finset ι → R)
    {V : Finset ι} (hV : V ⊆ D) :
    cube (insert e D) a V = cube D a V + cube D (fun S ↦ a (insert e S)) V ∧
      cube (insert e D) a (insert e V) = cube D a V - cube D (fun S ↦ a (insert e S)) V := by
  have hS : ∀ S ∈ D.powerset, e ∉ S := fun S hS h ↦ he (mem_powerset.1 hS h)
  have heV : e ∉ V := fun h ↦ he (hV h)
  constructor
  · rw [cube, sum_powerset_insert he, cube, cube]
    congr 1
    exact sum_congr rfl fun S _ ↦ by rw [insert_inter_of_notMem heV]
  · rw [cube, sum_powerset_insert he, sub_eq_add_neg, cube, cube, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun S hS' ↦ by rw [inter_insert_of_notMem (hS S hS')]
    · refine sum_congr rfl fun S hS' ↦ ?_
      rw [← insert_inter_distrib, card_insert_of_notMem fun h ↦ hS S hS' (mem_inter.1 h).1,
        pow_succ]
      ring

/-- The points of `{±1}^{insert e D}`, in pairs `xₑ = ±1`. -/
private theorem sum_cube_insert {e : ι} {D : Finset ι} (he : e ∉ D) (a : Finset ι → R) (n : ℕ) :
    ∑ U ∈ (insert e D).powerset, cube (insert e D) a U ^ n =
      ∑ V ∈ D.powerset, ((cube D a V + cube D (fun S ↦ a (insert e S)) V) ^ n +
        (cube D a V - cube D (fun S ↦ a (insert e S)) V) ^ n) := by
  rw [sum_powerset_insert he, ← sum_add_distrib]
  refine sum_congr rfl fun V hV ↦ ?_
  rw [(cube_insert he a (mem_powerset.1 hV)).1, (cube_insert he a (mem_powerset.1 hV)).2]

private theorem cube_empty (a : Finset ι → R) : cube ∅ a ∅ = a ∅ := by
  simp [cube]

/-- `∂_e (A + g_e B) = B` and `∂_i (A + g_e B) = ∂_i A + g_e ∂_i B` for `i ≠ e`. -/
private theorem sum_pderiv_gauss_insert {e : ι} {D : Finset ι} (he : e ∉ D) (a : Finset ι → R)
    (F : MvPolynomial ι R → R) :
    ∑ i ∈ insert e D, F (pderiv i (gauss (insert e D) a)) =
      F (gauss D fun S ↦ a (insert e S)) + ∑ i ∈ D, F (pderiv i (gauss D a) +
        X e * pderiv i (gauss D fun S ↦ a (insert e S))) := by
  rw [sum_insert he, gauss_insert he]
  congr 1
  · rw [map_add, pderiv_mul, pderiv_gauss he, pderiv_gauss he, pderiv_X_self, one_mul, mul_zero,
      zero_add, add_zero]
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [map_add, pderiv_mul, pderiv_X_of_ne (ne_of_mem_of_not_mem hi he).symm, zero_mul,
      zero_add]

variable [Algebra ℝ R]

/-- **Gaussian moments dominate cube moments**: `2^{|D|} E_g[f(g)^{2t}] - ∑_x f(x)^{2t}` is a sum
of squares, for arbitrary coefficients. -/
private theorem isSumSq_core [Finite ι] (t : ℕ) (D : Finset ι) : ∀ a : Finset ι → R,
    IsSumSq (2 ^ D.card * Gaussian.expect (gauss D a ^ (2 * t)) -
      ∑ U ∈ D.powerset, cube D a U ^ (2 * t)) := by
  induction D using Finset.induction_on with
  | empty =>
    intro a
    rw [gauss_empty, ← map_pow, Gaussian.expect_C, card_empty, pow_zero, one_mul, powerset_empty,
      sum_singleton, cube_empty, sub_self]
    exact IsSumSq.zero
  | insert e D he ih =>
    intro a
    have key : 2 ^ (insert e D).card * Gaussian.expect (gauss (insert e D) a ^ (2 * t)) -
        ∑ U ∈ (insert e D).powerset, cube (insert e D) a U ^ (2 * t) =
        2 ^ D.card * (2 * Gaussian.expect ((gauss D a + X e * gauss D fun S ↦ a (insert e S)) ^
            (2 * t)) - Gaussian.expect ((gauss D a + gauss D fun S ↦ a (insert e S)) ^ (2 * t)) -
          Gaussian.expect ((gauss D a - gauss D fun S ↦ a (insert e S)) ^ (2 * t))) +
        (2 ^ D.card * Gaussian.expect (gauss D (fun S ↦ a S + a (insert e S)) ^ (2 * t)) -
          ∑ U ∈ D.powerset, cube D (fun S ↦ a S + a (insert e S)) U ^ (2 * t)) +
        (2 ^ D.card * Gaussian.expect (gauss D (fun S ↦ a S - a (insert e S)) ^ (2 * t)) -
          ∑ U ∈ D.powerset, cube D (fun S ↦ a S - a (insert e S)) U ^ (2 * t)) := by
      rw [sum_cube_insert he, gauss_add, gauss_sub, card_insert_of_notMem he, gauss_insert he]
      simp only [cube_add, cube_sub, sum_add_distrib]
      ring
    rw [key]
    exact ((((IsSumSq.ofNat 2).pow _).mul (Gaussian.isSumSq_step (pderiv_gauss he a)
      (pderiv_gauss he _) t)).add (ih _)).add (ih _)

/-- **The fourth moment with influences**: `2^{|D|} (2 ∑_{i ∈ D} E_g[(∂_i f)⁴] + E_x f⁴ - E_g f⁴)`
is a sum of squares, for arbitrary coefficients. -/
private theorem isSumSq_core_four [Finite ι] (D : Finset ι) : ∀ a : Finset ι → R,
    IsSumSq (2 ^ D.card * (2 * ∑ i ∈ D, Gaussian.expect (pderiv i (gauss D a) ^ 4)) +
      ∑ U ∈ D.powerset, cube D a U ^ 4 - 2 ^ D.card * Gaussian.expect (gauss D a ^ 4)) := by
  induction D using Finset.induction_on with
  | empty =>
    intro a
    rw [gauss_empty, ← map_pow, Gaussian.expect_C, card_empty, pow_zero, one_mul, one_mul,
      powerset_empty, sum_singleton, cube_empty, sum_empty, mul_zero, zero_add, sub_self]
    exact IsSumSq.zero
  | insert e D he ih =>
    intro a
    have hA := pderiv_gauss he a
    have hB := pderiv_gauss he fun S ↦ a (insert e S)
    have hfree : ∀ i, ∀ F : MvPolynomial ι R, pderiv e F = 0 → pderiv e (pderiv i F) = 0 :=
      fun i F hF ↦ by rw [pderiv_comm, hF, map_zero]
    have h4 := Gaussian.expect_step_four hA hB
    have key : 2 ^ (insert e D).card * (2 * ∑ i ∈ insert e D,
          Gaussian.expect (pderiv i (gauss (insert e D) a) ^ 4)) +
        ∑ U ∈ (insert e D).powerset, cube (insert e D) a U ^ 4 -
        2 ^ (insert e D).card * Gaussian.expect (gauss (insert e D) a ^ 4) =
        (2 ^ D.card * (2 * ∑ i ∈ D, Gaussian.expect (pderiv i
            (gauss D fun S ↦ a S + a (insert e S)) ^ 4)) +
          ∑ U ∈ D.powerset, cube D (fun S ↦ a S + a (insert e S)) U ^ 4 -
          2 ^ D.card * Gaussian.expect (gauss D (fun S ↦ a S + a (insert e S)) ^ 4)) +
        (2 ^ D.card * (2 * ∑ i ∈ D, Gaussian.expect (pderiv i
            (gauss D fun S ↦ a S - a (insert e S)) ^ 4)) +
          ∑ U ∈ D.powerset, cube D (fun S ↦ a S - a (insert e S)) U ^ 4 -
          2 ^ D.card * Gaussian.expect (gauss D (fun S ↦ a S - a (insert e S)) ^ 4)) +
        2 ^ D.card * (2 * (2 * ∑ i ∈ D, Gaussian.expect ((pderiv i (gauss D a) +
            X e * pderiv i (gauss D fun S ↦ a (insert e S))) ^ 4) -
          ∑ i ∈ D, Gaussian.expect ((pderiv i (gauss D a) +
            pderiv i (gauss D fun S ↦ a (insert e S))) ^ 4) -
          ∑ i ∈ D, Gaussian.expect ((pderiv i (gauss D a) -
            pderiv i (gauss D fun S ↦ a (insert e S))) ^ 4))) := by
      rw [sum_pderiv_gauss_insert he a fun F ↦ Gaussian.expect (F ^ 4), sum_cube_insert he,
        gauss_add, gauss_sub, card_insert_of_notMem he, gauss_insert he]
      simp only [map_add, map_sub, cube_add, cube_sub, sum_add_distrib]
      linear_combination (-(2 : R) ^ D.card) * h4
    rw [key]
    refine ((ih _).add (ih _)).add (((IsSumSq.ofNat 2).pow _).mul ?_)
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine (IsSumSq.ofNat 2).mul (IsSumSq.sum fun i _ ↦ ?_)
    exact Gaussian.isSumSq_step (hfree i _ hA) (hfree i _ hB) 2

/-! ### Degrees and sizes -/

section Bounds

variable {ι σ : Type*}

/-- The moments of a power of a multilinear polynomial:
`E_g[(∑_k c_k ∏_{i ∈ m_k} g_i)^N] = ∑_p E[g^{1_{m_{p_1}} + ⋯ + 1_{m_{p_N}}}] c_{p_1} ⋯ c_{p_N}`.
-/
private theorem expect_sum_pow {R κ : Type*} [CommRing R] [Algebra ℝ R] (K : Finset κ)
    (c : κ → R) (m : κ → Finset ι) (N : ℕ) :
    Gaussian.expect ((∑ k ∈ K, C (c k) * ∏ i ∈ m k, X i) ^ N) =
      ∑ p ∈ Fintype.piFinset fun _ : Fin N ↦ K,
        Gaussian.moment (∑ l, ∑ i ∈ m (p l), Finsupp.single i 1) • ∏ l, c (p l) := by
  rw [← Fin.prod_const, prod_univ_sum, Gaussian.expect_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [prod_mul_distrib, ← map_prod, prod_congr rfl fun l _ ↦ prod_X_eq_monomial (m (p l)) fun i ↦ i,
    ← monomial_sum_one, Gaussian.expect_C_mul, Gaussian.expect_monomial, mul_smul_comm, mul_one]

/-- The degree and size of `E_g[f(g)^{2t}]` for a multilinear `f = ∑_k c_k ∏_{i ∈ m_k} g_i` with
coefficients of degree `≤ 1` and `‖·‖₁ ≤ 1`. -/
private theorem expect_sum_pow_le [Fintype ι] {κ : Type*} (K : Finset κ)
    (c : κ → MvPolynomial σ ℝ) (m : κ → Finset ι) (t : ℕ)
    (hd : ∀ k ∈ K, (c k).totalDegree ≤ 1) (hn : ∀ k ∈ K, coeffNorm1 (c k) ≤ 1) :
    (Gaussian.expect ((∑ k ∈ K, C (c k) * ∏ i ∈ m k, X i) ^ (2 * t))).totalDegree ≤ 2 * t ∧
      coeffNorm1 (Gaussian.expect ((∑ k ∈ K, C (c k) * ∏ i ∈ m k, X i) ^ (2 * t))) ≤
        (K.card : ℝ) ^ (2 * t) * ((2 * t - 1)‼ : ℝ) ^ Fintype.card ι := by
  rw [expect_sum_pow]
  have hp : ∀ p ∈ Fintype.piFinset fun _ : Fin (2 * t) ↦ K, ∀ l, p l ∈ K :=
    fun p hp l ↦ Fintype.mem_piFinset.1 hp l
  have hβ : ∀ (p : Fin (2 * t) → κ) (c' : ι),
      (∑ l, ∑ i ∈ m (p l), Finsupp.single i 1 : ι →₀ ℕ) c' ≤ 2 * t := fun p c' ↦ by
    classical
    simp only [Finset.sum_apply', Finsupp.single_apply, sum_ite_eq']
    calc ∑ l, (if c' ∈ m (p l) then 1 else 0) ≤ ∑ _l : Fin (2 * t), 1 :=
          sum_le_sum fun l _ ↦ by split_ifs <;> simp
      _ = 2 * t := by simp
  constructor
  · refine totalDegree_finsetSum_le fun p hp' ↦ ?_
    rw [smul_eq_C_mul]
    exact (totalDegree_C_mul_le _ _).trans ((totalDegree_prod_le_of_le _ fun l _ ↦
      hd _ (hp p hp' l)).trans_eq (by rw [card_univ, Fintype.card_fin, mul_one]))
  · refine (coeffNorm1_sum_le_card_mul _ _ (b := ((2 * t - 1)‼ : ℝ) ^ Fintype.card ι)
      fun p hp' ↦ ?_).trans_eq ?_
    · have h1 : coeffNorm1 (∏ l, c (p l)) ≤ 1 := (coeffNorm1_prod_le _ _).trans
        (prod_le_one₀ (fun _ _ ↦ coeffNorm1_nonneg _) fun l _ ↦ hn _ (hp p hp' l))
      rw [coeffNorm1_smul]
      exact (mul_le_mul (Gaussian.abs_moment_le (hβ p)) h1 (coeffNorm1_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]

/-- The degree and size of `E_x[f(x)^N]` for `f(x) = ∑_{S ∈ K} f̂_S χ_S(x)`. -/
private theorem cube_sum_pow_le [Fintype ι] [DecidableEq ι] (K : Finset (Finset ι)) (N : ℕ) :
    (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, (∑ S ∈ K, C (Cube.chi S x) * X S) ^ N :
        MvPolynomial (Finset ι) ℝ).totalDegree ≤ N ∧
      coeffNorm1 (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool,
        (∑ S ∈ K, C (Cube.chi S x) * X S) ^ N : MvPolynomial (Finset ι) ℝ) ≤ (K.card : ℝ) ^ N := by
  have hL : ∀ x : ι → Bool, coeffNorm1 (∑ S ∈ K, C (Cube.chi S x) * X S :
      MvPolynomial (Finset ι) ℝ) ≤ K.card := fun x ↦ by
    refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ ?_).trans_eq (mul_one _)
    rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, Cube.abs_chi]
  constructor
  · exact (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun x _ ↦
      (totalDegree_pow_le_of_le _ (totalDegree_finsetSum_le fun S _ ↦
        (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le)).trans_eq (mul_one _))
  · rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (coeffNorm1_sum_le_card_mul _ _
      fun x _ ↦ coeffNorm1_pow_le_of_le (hL x) N) (by positivity)).trans_eq ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel_left₀ (by positivity)]

end Bounds

section Ind

variable {ι : Type*}

/-- `H_{1_T}(g) = ∏_{j ∈ T} g_j` for the indicator exponent `1_T = ∑_{j ∈ T} eⱼ`. -/
private theorem hermiteMv_sum_single_one (T : Finset ι) :
    Gaussian.hermiteMv (∑ j ∈ T, Finsupp.single j 1) = ∏ j ∈ T, X j := by
  classical
  rw [Gaussian.hermiteMv, Finsupp.prod, Finsupp.support_sum_single_one]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Finsupp.finset_sum_single_one_apply, ite_eq_left hj]
  simp [Gaussian.hermite]

end Ind

/-! ### On the hypercube `ι → Bool` and Gaussian space `ℝ^ι` -/

section Univ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A multilinear function on the cube with coefficients `a_S`, `f(x) = ∑_S a_S χ_S(x)`. -/
private theorem cube_univ (a : Finset ι → MvPolynomial (Finset ι) ℝ) (x : ι → Bool) :
    cube univ a (Cube.equivFinset x) = ∑ S, C (Cube.chi S x) * a S := by
  rw [cube, powerset_univ]
  exact sum_congr rfl fun S _ ↦ by rw [Cube.neg_one_pow_card_inter_equivFinset]

variable (d : ℕ)

omit [DecidableEq ι] in
/-- The coefficients `f̂_S [|S| ≤ d]` of a function of degree at most `d`. -/
private theorem gauss_univ_le :
    gauss univ (fun S : Finset ι ↦ if S.card ≤ d then (X S : MvPolynomial (Finset ι) ℝ) else 0) =
      ∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i := by
  rw [gauss, powerset_univ, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> simp

private theorem cube_univ_le (x : ι → Bool) :
    cube univ (fun S : Finset ι ↦ if S.card ≤ d then (X S : MvPolynomial (Finset ι) ℝ) else 0)
      (Cube.equivFinset x) = ∑ S with S.card ≤ d, C (Cube.chi S x) * X S := by
  rw [cube_univ, sum_filter]
  simp only [mul_ite, mul_zero]

/-- `∂_i f = ∑_{S ∋ i} f̂_S ∏_{j ∈ S ∖ i} g_j` for `f` of degree at most `d`. -/
private theorem pderiv_sum_le (i : ι) :
    pderiv i (∑ S with S.card ≤ d,
        C (X S) * ∏ j ∈ S, (X j : MvPolynomial ι (MvPolynomial (Finset ι) ℝ))) =
      ∑ S with i ∈ S ∧ S.card ≤ d, C (X S) * ∏ j ∈ S.erase i, X j := by
  rw [map_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h1 : S.card ≤ d <;> by_cases h2 : i ∈ S <;> simp [h1, h2, pderiv_prod_X]

/-- **Bonami's lemma for a derivative**: `E_g[(∂_i f)⁴] ≤ 9^{d-1} Inf_i[f]²` for `f` of degree at
most `d`, `∂_i f = ∑_{S ∋ i} f̂_S ∏_{j ∈ S ∖ i} g_j`, and `Inf_i[f] = ∑_{S ∋ i} f̂_S²`. -/
private theorem bonami_pderiv (i : ι) :
    Derives (∅ : System (Finset ι)) 4 0
      (2 * 81 ^ (d - 1) * (4 ^ Fintype.card ι +
        ((2 * (d - 1))! : ℝ) ^ 2 * (1 + 10 * Fintype.card ι) ^ (4 * (d - 1))))
      (C (9 ^ (d - 1) : ℝ) * (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2) ^ 2 -
        Gaussian.expect ((∑ S with i ∈ S ∧ S.card ≤ d,
          MvPolynomial.C (X S) * ∏ j ∈ S.erase i, X j) ^ 4)) := by
  set K := univ.filter fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d
  set A := K.image fun S : Finset ι ↦ ∑ j ∈ S.erase i, Finsupp.single j 1
  have hinj : Set.InjOn (fun S : Finset ι ↦ ∑ j ∈ S.erase i, Finsupp.single j 1) K :=
      fun S hS S' hS' h ↦ by
    have h' := congrArg Finsupp.support h
    simp only [Finsupp.support_sum_single_one] at h'
    rw [← insert_erase (mem_filter.1 hS).2.1, h', insert_erase (mem_filter.1 hS').2.1]
  have hA : A.filter (fun α ↦ α.degree ≤ d - 1) = A := filter_true_of_mem fun α hα ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hα
    rw [Finsupp.degree_sum_single_one, card_erase_of_mem (mem_filter.1 hS).2.1]
    exact Nat.sub_le_sub_right (mem_filter.1 hS).2.2 1
  have hcard : (A.card : ℝ) ^ 2 ≤ 4 ^ Fintype.card ι := by
    have h1 : A.card ≤ 2 ^ Fintype.card ι := (card_image_le.trans (card_filter_le _ _)).trans_eq
      (by rw [card_univ, Fintype.card_finset])
    calc (A.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ Fintype.card ι) ^ 2 := by gcongr; exact_mod_cast h1
      _ = 4 ^ Fintype.card ι := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set ψ : Fin 2 × (ι →₀ ℕ) → MvPolynomial (Finset ι) ℝ := fun j ↦ X (insert i j.2.support)
  have h := (Derives.gaussian_bonami (ι := ι) 2 (fun _ ↦ d - 1) A).subst ψ (e := 1)
    (fun _ ↦ (totalDegree_X _).le) le_rfl (fun _ ↦ (coeffNorm1_X _).le)
  rw [System.map_empty] at h
  have e2 : ∑ _j : Fin 2, (d - 1) = 2 * (d - 1) := by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine (h.mono (by norm_num) ?_).congr ?_
  · have e3 : ((2 : ℝ) * (2 : ℕ) - 1) ^ (2 * (2 * (d - 1))) = 81 ^ (d - 1) := by
      rw [show 2 * (2 * (d - 1)) = 4 * (d - 1) by ring, pow_mul]
      norm_num
    have e4 : (1 + (Fintype.card ι : ℝ) * (2 : ℕ) * (2 * (2 : ℕ) + 1)) =
        1 + 10 * Fintype.card ι := by
      push_cast
      ring
    rw [e2, one_pow, one_mul, e3, e4, show 2 * (2 * (d - 1)) = 4 * (d - 1) by ring]
    gcongr
  · have e5 : ((2 : ℝ) * (2 : ℕ) - 1) ^ (2 * (d - 1)) = 9 ^ (d - 1) := by
      rw [pow_mul]
      norm_num
    rw [hA, e2, e5, map_sub, map_mul, aeval_C, algebraMap_eq, ← Gaussian.expect_map_algHom,
      map_prod, map_prod]
    simp only [map_sum, map_pow, aeval_X, map_mul, map_C, MvPolynomial.map_map,
      AlgHom.comp_algebraMap, RingHom.coe_coe, ψ, Fin.prod_const]
    rw [sum_image hinj, sum_image hinj, ← pow_mul]
    congr 3
    · refine sum_congr rfl fun S hS ↦ ?_
      rw [Finsupp.support_sum_single_one, insert_erase (mem_filter.1 hS).2.1]
    · refine sum_congr rfl fun S hS ↦ ?_
      rw [Finsupp.support_sum_single_one, insert_erase (mem_filter.1 hS).2.1,
        hermiteMv_sum_single_one, map_prod]
      simp only [map_X]

omit [DecidableEq ι] in
/-- The degree and size of `E_g[f(g)⁴]` for a multilinear `f = ∑_{S ∈ K} f̂_S ∏_{j ∈ m_S} g_j`. -/
private theorem expect_pow_four_le (K : Finset (Finset ι)) (m : Finset ι → Finset ι) :
    (Gaussian.expect ((∑ S ∈ K, MvPolynomial.C (X S : MvPolynomial (Finset ι) ℝ) *
        ∏ j ∈ m S, X j) ^ 4)).totalDegree ≤ 4 ∧
      coeffNorm1 (Gaussian.expect ((∑ S ∈ K, MvPolynomial.C (X S : MvPolynomial (Finset ι) ℝ) *
        ∏ j ∈ m S, X j) ^ 4)) ≤ 48 ^ Fintype.card ι := by
  have h := expect_sum_pow_le K X m 2 (fun S _ ↦ (totalDegree_X S).le)
    (fun S _ ↦ (coeffNorm1_X S).le)
  have h1 : (K.card : ℝ) ≤ 2 ^ Fintype.card ι := by
    exact_mod_cast (card_le_univ K).trans_eq Fintype.card_finset
  have h3 : ((2 * 2 - 1)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
  have hK : (K.card : ℝ) ^ (2 * 2) * ((2 * 2 - 1)‼ : ℝ) ^ Fintype.card ι ≤
      48 ^ Fintype.card ι :=
    calc _ ≤ ((2 : ℝ) ^ Fintype.card ι) ^ (2 * 2) * 3 ^ Fintype.card ι := by
          rw [h3]
          gcongr
      _ = 48 ^ Fintype.card ι := by
          rw [← pow_mul, mul_comm (Fintype.card ι), pow_mul, ← mul_pow]
          norm_num
  exact ⟨h.1, h.2.trans hK⟩

/-- **The invariance principle with derivatives**: `E_g f⁴ ≤ E_x f⁴ + 2 ∑_i E_g[(∂_i f)⁴]` for `f`
of degree at most `d`: from no hypotheses, in degree `4` and size `2 n 48ⁿ + 16ⁿ + 48ⁿ`. -/
private theorem fourth_moment_le_add_pderiv :
    Derives (∅ : System (Finset ι)) 4 0
      (2 * (Fintype.card ι * 48 ^ Fintype.card ι) + 16 ^ Fintype.card ι + 48 ^ Fintype.card ι)
      (2 * ∑ i, Gaussian.expect ((∑ S with i ∈ S ∧ S.card ≤ d,
          MvPolynomial.C (X S) * ∏ j ∈ S.erase i, X j) ^ 4) +
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
          ∑ x : ι → Bool, (∑ S with S.card ≤ d, C (Cube.chi S x) * X S) ^ 4 -
        Gaussian.expect ((∑ S with S.card ≤ d, MvPolynomial.C (X S) * ∏ i ∈ S, X i) ^ 4)) := by
  have h := isSumSq_core_four (univ : Finset ι)
    fun S : Finset ι ↦ if S.card ≤ d then (X S : MvPolynomial (Finset ι) ℝ) else 0
  rw [Cube.sum_powerset_univ, gauss_univ_le, card_univ] at h
  simp only [cube_univ_le, pderiv_sum_le] at h
  have hc : C ((2 ^ Fintype.card ι : ℝ)⁻¹) * (2 : MvPolynomial (Finset ι) ℝ) ^ Fintype.card ι =
      1 := by
    rw [← map_ofNat C 2, ← map_pow, ← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  have hE := fun i : ι ↦ expect_pow_four_le (univ.filter fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d)
    fun S ↦ S.erase i
  have hf := expect_pow_four_le (univ.filter fun S : Finset ι ↦ S.card ≤ d) fun S ↦ S
  have hx := cube_sum_pow_le (univ.filter fun S : Finset ι ↦ S.card ≤ d) 4
  have h16 : ((univ.filter fun S : Finset ι ↦ S.card ≤ d).card : ℝ) ^ 4 ≤ 16 ^ Fintype.card ι := by
    have h1 : ((univ.filter fun S : Finset ι ↦ S.card ≤ d).card : ℝ) ≤ 2 ^ Fintype.card ι := by
      exact_mod_cast (card_le_univ _).trans_eq Fintype.card_finset
    calc _ ≤ ((2 : ℝ) ^ Fintype.card ι) ^ 4 := by gcongr
      _ = 16 ^ Fintype.card ι := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
  have h2 : ((2 : MvPolynomial (Finset ι) ℝ) * ∑ i, Gaussian.expect ((∑ S with i ∈ S ∧ S.card ≤ d,
      MvPolynomial.C (X S) * ∏ j ∈ S.erase i, X j) ^ 4)).totalDegree ≤ 4 ∧
      coeffNorm1 ((2 : MvPolynomial (Finset ι) ℝ) * ∑ i, Gaussian.expect
        ((∑ S with i ∈ S ∧ S.card ≤ d, MvPolynomial.C (X S) * ∏ j ∈ S.erase i, X j) ^ 4)) ≤
        2 * (Fintype.card ι * 48 ^ Fintype.card ι) := by
    rw [← map_ofNat C 2]
    refine ⟨(totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun i _ ↦ (hE i).1), ?_⟩
    rw [coeffNorm1_C_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((coeffNorm1_sum_le_card_mul _ _ fun i _ ↦ (hE i).2).trans_eq
      (by rw [card_univ])) zero_le_two
  have e : 2 * ∑ i, Gaussian.expect ((∑ S with i ∈ S ∧ S.card ≤ d,
        MvPolynomial.C (X S) * ∏ j ∈ S.erase i, X j) ^ 4) +
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
        ∑ x : ι → Bool, (∑ S with S.card ≤ d, C (Cube.chi S x) * X S) ^ 4 -
      Gaussian.expect ((∑ S with S.card ≤ d, MvPolynomial.C (X S) * ∏ i ∈ S, X i) ^ 4) =
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) * (2 ^ Fintype.card ι * (2 * ∑ i, Gaussian.expect
          ((∑ S with i ∈ S ∧ S.card ≤ d, MvPolynomial.C (X S) * ∏ j ∈ S.erase i, X j) ^ 4)) +
        ∑ x : ι → Bool, (∑ S with S.card ≤ d, C (Cube.chi S x) * X S) ^ 4 -
        2 ^ Fintype.card ι *
          Gaussian.expect ((∑ S with S.card ≤ d, MvPolynomial.C (X S) * ∏ i ∈ S, X i) ^ 4)) := by
    have expand (x y z : MvPolynomial (Finset ι) ℝ) :
        x + C ((2 ^ Fintype.card ι : ℝ)⁻¹) * y - z =
          C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
            (2 ^ Fintype.card ι * x + y - 2 ^ Fintype.card ι * z) := by
      rw [mul_sub, mul_add, ← mul_assoc, hc, one_mul, ← mul_assoc, hc, one_mul]
    exact expand _ _ _
  refine Derives.of_isSumSq ∅ (e ▸ (isSumSq_C (by positivity)).mul h) ?_ ?_
  · exact (totalDegree_sub_le_of_le ((totalDegree_add_le_of_le h2.1 hx.1).trans (max_self _).le)
      hf.1).trans (max_self _).le
  · exact coeffNorm1_sub_le_of_le (coeffNorm1_add_le_of_le h2.2 (hx.2.trans h16)) hf.2

end Univ

end Invariance

namespace Derives

/-- **Gaussian moments dominate cube moments**: for a multilinear function
`f = ∑_S f̂_S χ_S` on the cube `ι → Bool` with indeterminate coefficients `f̂_S = X S`, and the
same multilinear polynomial `f(g) = ∑_S f̂_S ∏_{i ∈ S} g_i` on Gaussian space,
`E_x f(x)^{2t} ≤ E_g f(g)^{2t}`, `E_x` the average over the `2^n` points, `n = |ι|`: from no
hypotheses, in degree `2t` and size `4^{tn} (((2t - 1)!!)^n + 1)`.

Extends the upper bound of [OZ13, Theorem 7.1] (linear forms, signs against Gaussians, under `∑ᵢ aᵢ²
≤ 1`, in degree `4t`): multilinear polynomials of any degree, from no hypotheses, in degree `2t`. -/
theorem cube_moment_le_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) :
    Derives (∅ : System (Finset ι)) (2 * t) 0
      (4 ^ (t * Fintype.card ι) * (((2 * t - 1)‼ : ℝ) ^ Fintype.card ι + 1))
      (Gaussian.expect ((∑ S : Finset ι, MvPolynomial.C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
          ∑ x : ι → Bool, (∑ S, C (Cube.chi S x) * X S) ^ (2 * t)) := by
  have h := Invariance.isSumSq_core t (univ : Finset ι) (X : Finset ι → MvPolynomial (Finset ι) ℝ)
  rw [Cube.sum_powerset_univ, Invariance.gauss, powerset_univ, card_univ] at h
  simp only [Invariance.cube_univ] at h
  have hc : C ((2 ^ Fintype.card ι : ℝ)⁻¹) * (2 : MvPolynomial (Finset ι) ℝ) ^ Fintype.card ι =
      1 := by
    rw [← map_ofNat C 2, ← map_pow, ← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  have e : Gaussian.expect ((∑ S : Finset ι, MvPolynomial.C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) -
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, (∑ S, C (Cube.chi S x) * X S) ^ (2 * t) =
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) * (2 ^ Fintype.card ι *
        Gaussian.expect ((∑ S : Finset ι, MvPolynomial.C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) -
        ∑ x : ι → Bool, (∑ S, C (Cube.chi S x) * X S) ^ (2 * t)) := by
    rw [mul_sub, ← mul_assoc, hc, one_mul]
  have hg := Invariance.expect_sum_pow_le (univ : Finset (Finset ι)) X (fun S ↦ S) t
    (fun S _ ↦ (totalDegree_X S).le) (fun S _ ↦ (coeffNorm1_X S).le)
  have hx := Invariance.cube_sum_pow_le (univ : Finset (Finset ι)) (2 * t)
  have h4 : ((univ : Finset (Finset ι)).card : ℝ) ^ (2 * t) = 4 ^ (t * Fintype.card ι) := by
    rw [card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      show Fintype.card ι * (2 * t) = 2 * (t * Fintype.card ι) by ring, pow_mul]
    norm_num
  rw [h4] at hg hx
  refine of_isSumSq ∅ (e ▸ (isSumSq_C (by positivity)).mul h)
    ((totalDegree_sub_le_of_le hg.1 hx.1).trans (max_self _).le) ?_
  exact (coeffNorm1_sub_le_of_le hg.2 hx.2).trans_eq (by ring)

/-- **The invariance principle for the fourth moment**: for a function `f = ∑_{|S| ≤ d} f̂_S χ_S`
of degree at most `d` on the cube `ι → Bool`, with indeterminate coefficients `f̂_S = X S`, and the
same multilinear polynomial `f(g) = ∑_{|S| ≤ d} f̂_S ∏_{i ∈ S} g_i` on Gaussian space,
`E_g f(g)⁴ ≤ E_x f(x)⁴ + 2 · 9^{d-1} ∑_i Inf_i[f]²` with the influences
`Inf_i[f] = ∑_{S ∋ i} f̂_S²`, `E_x` the average over the `2^n` points, `n = |ι|`: from no
hypotheses, in degree `4` and size
`(2n + 2) 48ⁿ + 4n 81^{d-1} (4ⁿ + ((2(d - 1))!)² (1 + 10n)^{4(d-1)})`.

Extends, for the fourth moment, the lower bound of [OZ13, Theorem 7.1] (linear forms, signs against
Gaussians, under `∑ᵢ aᵢ² ≤ 1`, with error a constant times `∑ᵢ aᵢ⁴`, in degree `8`): degree `d`, the
error `2 · 9^{d-1} ∑ᵢ Infᵢ²`, from no hypotheses, in degree `4`. -/
theorem fourth_moment_invariance {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) :
    Derives (∅ : System (Finset ι)) 4 0
      ((2 * Fintype.card ι + 2) * 48 ^ Fintype.card ι + 4 * Fintype.card ι * 81 ^ (d - 1) *
        (4 ^ Fintype.card ι + ((2 * (d - 1))! : ℝ) ^ 2 * (1 + 10 * Fintype.card ι) ^ (4 * (d - 1))))
      (C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
          ∑ x : ι → Bool, (∑ S with S.card ≤ d, C (Cube.chi S x) * X S) ^ 4 +
          C (2 * 9 ^ (d - 1) : ℝ) * ∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2) ^ 2 -
        Gaussian.expect ((∑ S with S.card ≤ d, MvPolynomial.C (X S) * ∏ i ∈ S, X i) ^ 4)) := by
  have h1 := Invariance.fourth_moment_le_add_pderiv (ι := ι) d
  have h2 := (Derives.sum (univ : Finset ι) fun i _ ↦ Invariance.bonami_pderiv d i).C_mul
    zero_le_two
  refine ((h1.add h2).mono_size ?_).congr ?_
  · have h16 : (16 : ℝ) ^ Fintype.card ι ≤ 48 ^ Fintype.card ι := by gcongr; norm_num
    rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
  · rw [sum_sub_distrib, ← mul_sum, map_mul, map_ofNat]
    ring

end Derives

end SoS
