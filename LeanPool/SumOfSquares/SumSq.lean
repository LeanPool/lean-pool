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

public import LeanPool.SumOfSquares.Finset
public import Mathlib.Algebra.CharZero.Infinite
public import LeanPool.SumOfSquares.Norms
public import Mathlib.Tactic.LinearCombination

/-!
# Sums of squares and their degrees

Over `ℝ`, the leading terms of squares cannot cancel: if `h = ∑ qᵢ²`, then `2 deg qᵢ ≤ deg h` for
every `i`. So a sum of squares of degree at most `ℓ` is a sum of squares of polynomials of degree
at most `ℓ / 2`, which is what makes a degree-`ℓ` pseudo-expectation nonnegative on it.

* `SoS.two_mul_totalDegree_le`: for polynomials over a formally real domain such as `ℝ` or
  `ℝ[a]`, `2 deg q ≤ deg (∑ q ∈ L, q * q)` for every `q ∈ L`, and
  `SoS.IsSumSq.exists_list_of_totalDegree_le`: a sum of squares of degree at most `ℓ` is
  `∑ q ∈ L, q * q` for polynomials `q` of degree at most `ℓ / 2`.
* Some sums of squares: nonnegative constants, products and powers of bounds
  (`SoS.isSumSq_prod_sub_prod`, `SoS.isSumSq_pow_sub_pow`), `(x - y)(x^{2k+1} - y^{2k+1})`
  (`SoS.isSumSq_sub_mul_pow_sub_pow`), and from Lagrange's identity
  (`Finset.two_mul_lagrange`), `(∑ uᵢ²)(∑ vᵢ²) - (∑ uᵢ vᵢ)²` (`SoS.isSumSq_lagrange`) and
  `N ∑ aᵢ² - (∑ aᵢ)²` for `N` terms (`SoS.isSumSq_card_mul_sum_sq_sub`), and the tangent line
  inequality `x^{2n} - 2n c^{2n-1} x + (2n-1) c^{2n} ≥ 0` (`SoS.isSumSq_pow_tangent`).
* **Absorption** (`SoS.isSumSq_absorb`): for sums of squares `u`, `h`,
  `(u + h)^{t-2} h² - u^{t-k} h^k` is a sum of squares for `2 ≤ k ≤ t`, and
  `(u + h)ⁿ h - uⁿ h` is one (`SoS.isSumSq_absorb_one`).
* **Two squares** (`SoS.isSumSq_smul_sq_add_smul_sq_add_smul_mul`): `α x² + β y² + γ x y` is a sum
  of squares for `α, β ≥ 0` and `γ² ≤ 4αβ`.

Facts about sums of squares in any ring (squares, powers, images under homomorphisms) are in
`SumOfSquares/SumsOfSquares.lean`; that real polynomials form a formally real ring is in
`SumOfSquares/MvPolynomial.lean`.
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*}

/-- **No cancellation of leading terms.** For polynomials over a formally real domain `R` (such
as `ℝ`, or `ℝ[a]` for polynomials with polynomial coefficients),
`2 deg q ≤ deg (∑ q ∈ L, q * q)` for every `q ∈ L`.

Known; for the degree, it follows from `N(f_j) ⊆ (1/2) N(p)` for `p = ∑ f_j²` and the Newton
polytopes `N` [Lau09, Theorem 8.1(ii)], as every point of `(1/2) N(p)` has degree at most
`deg p / 2`. -/
theorem two_mul_totalDegree_le {R : Type*} [CommRing R] [IsDomain R] [IsFormallyReal R]
    {L : List (MvPolynomial σ R)} :
    ∀ q ∈ L, 2 * q.totalDegree ≤ ((L.map fun q ↦ q * q).sum).totalDegree := by
  classical
  have : CharZero R := IsFormallyReal.charZero R
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  by_contra hcon
  push Not at hcon
  obtain ⟨q₁, hq₁, hlt⟩ := hcon
  obtain ⟨q₀, hq₀, hmax⟩ := L.toFinset.exists_max_image totalDegree ⟨q₁, List.mem_toFinset.2 hq₁⟩
  rw [List.mem_toFinset] at hq₀
  set D := q₀.totalDegree with hD
  have hle : ∀ q ∈ L, q.totalDegree ≤ D := fun q hq ↦ hmax q (List.mem_toFinset.2 hq)
  have hlt' : ((L.map fun q ↦ q * q).sum).totalDegree < 2 * D :=
    lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 (hle q₁ hq₁))
  -- The degree-`2D` part of the sum vanishes, and it is the sum of the squares of the
  -- degree-`D` parts.
  have hzero := homogeneousComponent_eq_zero (2 * D) _ hlt'
  rw [map_list_sum, List.map_map] at hzero
  have hsq : ((L.map fun q ↦ q * q).map (homogeneousComponent (2 * D))) =
      ((L.map (homogeneousComponent D)).map fun p ↦ p * p) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun q hq ↦ homogeneousComponent_mul_self (hle q hq)
  rw [← List.map_map, hsq] at hzero
  have h₀ := IsFormallyReal.eq_zero_of_list_sum_mul_self_eq_zero hzero _
    (List.mem_map.2 ⟨q₀, hq₀, rfl⟩)
  have hq₀ne : q₀ ≠ 0 := by
    rintro rfl
    simp [hD] at hlt'
  exact homogeneousComponent_totalDegree_ne_zero _ hq₀ne h₀

/-- A sum of squares of degree at most `ℓ`, over a formally real domain, is the sum of the squares
of a list of polynomials of degree at most `ℓ / 2`. -/
theorem IsSumSq.exists_list_of_totalDegree_le {R : Type*} [CommRing R] [IsDomain R]
    [IsFormallyReal R] {h : MvPolynomial σ R} (hh : IsSumSq h) {ℓ : ℕ}
    (hdeg : h.totalDegree ≤ ℓ) :
    ∃ L : List (MvPolynomial σ R), h = (L.map fun q ↦ q * q).sum ∧
      ∀ q ∈ L, 2 * q.totalDegree ≤ ℓ := by
  obtain ⟨L, rfl⟩ := IsSumSq.exists_list hh
  exact ⟨L, rfl, fun q hq ↦ (two_mul_totalDegree_le q hq).trans hdeg⟩

/-! ### Some sums of squares -/

/-- Products of bounds: if `zᵢ` and `yᵢ - zᵢ` are sums of squares for every `i ∈ s`, so is
`∏ yᵢ - ∏ zᵢ`. -/
theorem isSumSq_prod_sub_prod {R ι : Type*} [CommRing R] (s : Finset ι) {y z : ι → R}
    (hz : ∀ i ∈ s, IsSumSq (z i)) (hyz : ∀ i ∈ s, IsSumSq (y i - z i)) :
    IsSumSq (∏ i ∈ s, y i - ∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hy : IsSumSq (∏ i ∈ s, y i) := IsSumSq.prod fun i hi ↦ by
      have := (hz i (Finset.mem_insert_of_mem hi)).add (hyz i (Finset.mem_insert_of_mem hi))
      rwa [add_sub_cancel] at this
    have e : y a * ∏ i ∈ s, y i - z a * ∏ i ∈ s, z i =
        (y a - z a) * ∏ i ∈ s, y i + z a * (∏ i ∈ s, y i - ∏ i ∈ s, z i) := by ring
    rw [e]
    exact ((hyz a (Finset.mem_insert_self a s)).mul hy).add
      ((hz a (Finset.mem_insert_self a s)).mul (ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hyz i (Finset.mem_insert_of_mem hi)))

/-- Powers of a bound: if `x` and `y - x` are sums of squares, so is `y^m - x^m`. -/
theorem isSumSq_pow_sub_pow {R : Type*} [CommRing R] {x y : R} (hx : IsSumSq x)
    (hxy : IsSumSq (y - x)) (m : ℕ) : IsSumSq (y ^ m - x ^ m) := by
  have h := isSumSq_prod_sub_prod (Finset.range m) (y := fun _ ↦ y) (z := fun _ ↦ x)
    (fun _ _ ↦ hx) fun _ _ ↦ hxy
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at h

/-- A nonnegative real constant is a sum of squares. -/
theorem isSumSq_C {c : ℝ} (hc : 0 ≤ c) : IsSumSq (C c : MvPolynomial σ ℝ) := by
  have : (C c : MvPolynomial σ ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
    rw [← C_mul, Real.mul_self_sqrt hc]
  rw [this]
  exact IsSumSq.mul_self _

/-- A sum of squares times a nonnegative constant is a sum of squares. -/
theorem isSumSq_C_mul {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ} (hp : IsSumSq p) :
    IsSumSq (C c * p) :=
  (isSumSq_C hc).mul hp

/-- `C (1 / 2) * 2 = 1`. -/
theorem C_half_mul_two : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
  rw [← map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2, ← C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    C_1]

/-- `(x - y)(x^{2k+1} - y^{2k+1})` is a sum of squares: twice it is
`(x - y)² ((x^k)² + (y^k)²) + ((x - y)(x + y))² ∑_{j<k} (x^j y^{k-1-j})²`. -/
theorem isSumSq_sub_mul_pow_sub_pow (x y : MvPolynomial σ ℝ) (k : ℕ) :
    IsSumSq ((x - y) * (x ^ (2 * k + 1) - y ^ (2 * k + 1))) := by
  set G := ∑ j ∈ Finset.range k, (x ^ j * y ^ (k - 1 - j)) ^ 2 with hG
  have hgeom : G * (x ^ 2 - y ^ 2) = (x ^ 2) ^ k - (y ^ 2) ^ k := by
    rw [hG, ← geom_sum₂_mul (x ^ 2) (y ^ 2) k]
    exact congrArg (· * _) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have e : (x - y) * (x ^ (2 * k + 1) - y ^ (2 * k + 1)) =
      C (1 / 2) * ((x - y) ^ 2 * ((x ^ k) ^ 2 + (y ^ k) ^ 2) + ((x - y) * (x + y)) ^ 2 * G) := by
    linear_combination (-(C (1 / 2) * (x ^ 2 - y ^ 2))) * hgeom +
      (-((x - y) * (x ^ (2 * k + 1) - y ^ (2 * k + 1)))) * C_half_mul_two (σ := σ)
  rw [e]
  exact (isSumSq_C (by norm_num)).mul (((IsSumSq.sq _).mul ((IsSumSq.sq _).add (IsSumSq.sq _))).add
    ((IsSumSq.sq _).mul (IsSumSq.sum_sq _ _)))

open Finset in
/-- `(∑ uᵢ²)(∑ vᵢ²) - (∑ uᵢ vᵢ)²` is a sum of squares, by Lagrange's identity. -/
theorem isSumSq_lagrange {ι : Type*} (s : Finset ι) (u v : ι → MvPolynomial σ ℝ) :
    IsSumSq ((∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
  have e : (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2 =
      C (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 := by
    rw [← two_mul_lagrange, ← mul_assoc, C_half_mul_two, one_mul]
  rw [e]
  exact isSumSq_C_mul (by norm_num) (IsSumSq.sum fun i _ ↦ IsSumSq.sum_sq _ _)

open Finset in
/-- `N ∑ aᵢ² - (∑ aᵢ)²` is a sum of squares, for `N` terms. -/
theorem isSumSq_card_mul_sum_sq_sub {ι : Type*} (s : Finset ι) (a : ι → MvPolynomial σ ℝ) :
    IsSumSq (C (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
  have h := isSumSq_lagrange s (fun _ ↦ 1) a
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  rwa [map_natCast]

/-- **The tangent line inequality** for `y ↦ y^{2n}`, `n ≥ 1`: `x^{2n} - 2n c^{2n-1} x +
(2n-1) c^{2n}` is a sum of squares, `∑_{i=1}^{n-1} i c^{2i-2} (x^{n-1-i} (x² - c²))² +
n c^{2n-2} (x - c)²`. -/
theorem isSumSq_pow_tangent (x c : MvPolynomial σ ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsSumSq (x ^ (2 * n) - C (2 * n : ℝ) * c ^ (2 * n - 1) * x +
      C (2 * n - 1 : ℝ) * c ^ (2 * n)) := by
  have hcast : ∀ m : ℕ, IsSumSq (m : MvPolynomial σ ℝ) := fun m ↦ by
    rw [← map_natCast C m]
    exact isSumSq_C (Nat.cast_nonneg m)
  -- With `n = m + 1`: the sum of squares `Q` of the first `n - 1` terms, by induction on `m`.
  have key : ∀ m : ℕ, ∃ Q : MvPolynomial σ ℝ, IsSumSq Q ∧
      Q + ((m + 1 : ℕ) : MvPolynomial σ ℝ) * (c ^ m) ^ 2 * (x - c) ^ 2 =
        x ^ (2 * m + 2) - ((2 * m + 2 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * m + 1) * x +
          ((2 * m + 1 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * m + 2) := by
    intro m
    induction m with
    | zero => exact ⟨0, IsSumSq.zero, by push_cast; ring⟩
    | succ m ih =>
      obtain ⟨Q, hQ, he⟩ := ih
      refine ⟨x ^ 2 * Q + ((m + 1 : ℕ) : MvPolynomial σ ℝ) * (c ^ m) ^ 2 * (x ^ 2 - c ^ 2) ^ 2,
        ((IsSumSq.sq x).mul hQ).add (((hcast _).mul (IsSumSq.sq _)).mul (IsSumSq.sq _)), ?_⟩
      push_cast at he ⊢
      linear_combination x ^ 2 * he
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, hQ, he⟩ := key m
  have hS : IsSumSq (Q + ((m + 1 : ℕ) : MvPolynomial σ ℝ) * (c ^ m) ^ 2 * (x - c) ^ 2) :=
    hQ.add (((hcast _).mul (IsSumSq.sq _)).mul (IsSumSq.sq _))
  convert hS using 1
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one]
  push_cast at he ⊢
  linear_combination (-1 : MvPolynomial σ ℝ) * he

/-! ### Absorption and two squares -/

section Absorption

variable {R : Type*} [CommRing R] {u h : R}

/-- `(u + h)ⁿ h - uⁿ h` is a sum of squares for sums of squares `u`, `h`. -/
theorem isSumSq_absorb_one (hu : IsSumSq u) (hh : IsSumSq h) (n : ℕ) :
    IsSumSq ((u + h) ^ n * h - u ^ n * h) := by
  rw [← sub_mul]
  exact (isSumSq_pow_sub_pow hu (by rwa [add_sub_cancel_left]) n).mul hh

/-- **Absorption**: `(u + h)^{t-2} h² - u^{t-k} h^k` is a sum of squares for sums of squares `u`,
`h` and `2 ≤ k ≤ t`. -/
theorem isSumSq_absorb (hu : IsSumSq u) (hh : IsSumSq h) {k t : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) :
    IsSumSq ((u + h) ^ (t - 2) * h ^ 2 - u ^ (t - k) * h ^ k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkt
  have e : (u + h) ^ (2 + r + s - 2) * h ^ 2 - u ^ (2 + r + s - (2 + r)) * h ^ (2 + r) =
      h ^ 2 * (((u + h) ^ s - u ^ s) * (u + h) ^ r + u ^ s * ((u + h) ^ r - h ^ r)) := by
    rw [show 2 + r + s - 2 = s + r by omega, show 2 + r + s - (2 + r) = s by omega]
    ring
  rw [e]
  exact (IsSumSq.sq h).mul ((((isSumSq_pow_sub_pow hu (by rwa [add_sub_cancel_left]) s).mul
    ((hu.add hh).pow r)).add ((hu.pow s).mul
      (isSumSq_pow_sub_pow hh (by rwa [add_sub_cancel_right]) r))))

end Absorption

/-- **Two squares**: `α x² + β y² + γ x y` is a sum of squares in an `ℝ`-algebra for `α, β ≥ 0`
and `γ² ≤ 4αβ`. -/
theorem isSumSq_smul_sq_add_smul_sq_add_smul_mul {R : Type*} [CommRing R] [Algebra ℝ R]
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : γ ^ 2 ≤ 4 * α * β) (x y : R) :
    IsSumSq (α • x ^ 2 + β • y ^ 2 + γ • (x * y)) := by
  have hsq : ∀ {c : ℝ}, 0 ≤ c → ∀ u : R, IsSumSq (c • u ^ 2) := fun hc u ↦
    (Real.isSquare_iff.2 hc).isSumSq.smul (IsSumSq.sq u)
  rcases hα.eq_or_lt with rfl | hα'
  · have hγ : γ = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (le_antisymm (by simpa using h) (sq_nonneg γ))
    subst hγ
    simpa using hsq hβ y
  · set d := β - γ ^ 2 / (4 * α)
    have hd : 0 ≤ d := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have h1 : 2 * α * (γ / (2 * α)) = γ := by field_simp
    have h2 : α * (γ / (2 * α)) ^ 2 + d = β := by
      simp only [d]
      field_simp
      ring
    have e : α • x ^ 2 + β • y ^ 2 + γ • (x * y) =
        α • (x + (γ / (2 * α)) • y) ^ 2 + d • y ^ 2 := by
      have h1' := congrArg (algebraMap ℝ R) h1
      have h2' := congrArg (algebraMap ℝ R) h2
      simp only [map_mul, map_add, map_pow, map_ofNat] at h1' h2'
      simp only [Algebra.smul_def]
      linear_combination (-(x * y)) * h1' + (-y ^ 2) * h2'
    rw [e]
    exact (hsq hα'.le _).add (hsq hd y)

end SoS
