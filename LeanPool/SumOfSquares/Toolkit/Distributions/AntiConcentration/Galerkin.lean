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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.ProductStein
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Diagonal Stein pairs for Poincaré products

Let `ν` be a centered, variance-one probability measure on `ℝ` with `∫ x^{2N} dν < ∞` that
satisfies the polynomial Poincaré inequality `∫ g² dν - (∫ g dν)² ≤ P ∫ (g')² dν` for polynomials
`g` of degree at most `N ≥ 1`.

* **The marginal Galerkin kernel** (`SoS.AntiConcentration.exists_galerkin_kernel`): a polynomial
  `τ` of degree less than `N` with `∫ x g dν = ∫ τ g' dν` for polynomials `g` of degree at most
  `N`, `∫ τ dν = 1`, and `∫ τ² dν ≤ P`.
* **The product Stein pair** (`SoS.AntiConcentration.exists_steinPair_pi`): for `m ≥ 2` and
  centered, variance-one `νᵢ` with `∫ x^{2m} dνᵢ < ∞` and the Poincaré inequality through degree
  `m - 1`, the Galerkin kernels `τᵢ` (`N = m - 1`) make `H(ω) = diag(τᵢ(ωᵢ))` and `r = 0` a
  Stein pair of order `m` for `Y = id` under `∏ᵢ νᵢ` (`SoS.AntiConcentration.SteinPair`), with
  the bounds `K_s = K_h = √P`, `η = 0`, `J = P - 1`, and `α = 1`
  (`SoS.AntiConcentration.SteinBounds`), for nonempty `ι`.

**Proof sketch.** *Galerkin*: on the polynomials of degree at most `N`, the Dirichlet form
`a(u, g) = E[u' g']` is symmetric, and `ℓ(g) = E[x g]` has `ℓ(g)² ≤ P a(g, g)`, since
`0 ≤ E (ℓ(g) x - g + E g)² = Var g - ℓ(g)²` by `E x = 0`, `E x² = 1`. So `ℓ` vanishes on the
kernel of `a`, and finite-dimensional Riesz representation
(`SoS.AntiConcentration.Galerkin.exists_eq_of_forall_ker`: the range of the dual map is the
annihilator of the kernel) gives `u` with `a(u, ·) = ℓ`; put `τ = u'`. Testing `g = x` gives
`E τ = E x² = 1`, and `g = u` gives `E τ² = ℓ(u) ≤ √(P E τ²)`. *Stein pair*: the diagonal Stein
pair of a product law and its bounds (`SoS.AntiConcentration.steinPair_pi`,
`SoS.AntiConcentration.steinBounds_pi`), for the kernels `τᵢ`, polynomials of degree less than
`m`, hence square integrable.
-/

@[expose] public section

namespace SoS

open Finset MeasureTheory ProbabilityTheory AntiConcentration.ProductStein

namespace AntiConcentration

/-! ### The marginal Galerkin kernel -/

namespace Galerkin

/-- **Riesz representation** for a symmetric bilinear form `B` on a finite-dimensional space: a
linear functional `ℓ` that vanishes on the kernel of `B` is `B u` for some `u`. -/
theorem exists_eq_of_forall_ker {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ u v, B u v = B v u)
    (ℓ : V →ₗ[K] K) (hℓ : ∀ v, (∀ w, B v w = 0) → ℓ v = 0) : ∃ u, ∀ w, B u w = ℓ w := by
  have hmem : ℓ ∈ LinearMap.range B.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun v hv ↦ hℓ v fun w ↦ by rw [LinearMap.mem_ker.1 hv]; rfl
  obtain ⟨φ, hφ⟩ := hmem
  obtain ⟨u, rfl⟩ := (Module.evalEquiv K V).surjective φ
  exact ⟨u, fun w ↦ by
    rw [← hφ, LinearMap.dualMap_apply, Module.evalEquiv_apply, Module.Dual.eval_apply, hB]⟩

open Polynomial

/-- The expectation `∫ p dν` of polynomials, linear through the moments of `ν`. -/
private noncomputable def polyExpect (ν : Measure ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  lsum fun k ↦ (∫ x, x ^ k ∂ν) • LinearMap.id

variable {ν : Measure ℝ} {N : ℕ} {P : ℝ}

private theorem polyExpect_eq_integral [IsFiniteMeasure ν]
    (hmom : Integrable (fun x ↦ x ^ (2 * N)) ν) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * N) :
    polyExpect ν p = ∫ x, p.eval x ∂ν := by
  rw [polyExpect, lsum_apply, sum_over_range _ fun _ ↦ by simp]
  simp_rw [eval_eq_sum_range]
  rw [integral_finsetSum _ fun k hk ↦
    (integrable_pow_of_le hmom (by rw [Finset.mem_range] at hk; omega)).const_mul _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm]

private theorem polyExpect_C_mul (r : ℝ) (p : ℝ[X]) :
    polyExpect ν (C r * p) = r * polyExpect ν p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

variable [IsProbabilityMeasure ν]

/-- The polynomial Poincaré inequality for a variance-one measure has constant at least one. -/
theorem one_le_of_poincare (hN : 1 ≤ N) (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (hpoinc : ∀ g : ℝ[X], g.natDegree ≤ N →
      ∫ x, g.eval x ^ 2 ∂ν - (∫ x, g.eval x ∂ν) ^ 2 ≤ P * ∫ x, (derivative g).eval x ^ 2 ∂ν) :
    1 ≤ P := by
  have h := hpoinc X (natDegree_X_le.trans hN)
  simpa [hmean, hvar] using h

/-- `E[x g]² ≤ P E[(g')²]` for `g` of degree at most `N ≥ 1`, in moment form. -/
private theorem polyExpect_X_mul_sq_le (hN : 1 ≤ N) (hmom : Integrable (fun x ↦ x ^ (2 * N)) ν)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (hpoinc : ∀ g : ℝ[X], g.natDegree ≤ N →
      ∫ x, g.eval x ^ 2 ∂ν - (∫ x, g.eval x ∂ν) ^ 2 ≤ P * ∫ x, (derivative g).eval x ^ 2 ∂ν)
    {g : ℝ[X]} (hg : g.natDegree ≤ N) :
    polyExpect ν (X * g) ^ 2 ≤ P * polyExpect ν (derivative g ^ 2) := by
  have he : ∀ p : ℝ[X], p.natDegree ≤ 2 * N → polyExpect ν p = ∫ x, p.eval x ∂ν :=
    fun p hp ↦ polyExpect_eq_integral hmom hp
  set s := polyExpect ν (X * g)
  set a := polyExpect ν g
  set q : ℝ[X] := C s * X - g + C a
  have hq : q.natDegree ≤ N := by
    refine natDegree_add_le_of_degree_le ?_ (by rw [natDegree_C]; omega)
    exact (natDegree_sub_le_of_le ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans hN))
      hg).trans (by rw [max_self])
  have h0 : 0 ≤ polyExpect ν (q ^ 2) := by
    rw [he _ (natDegree_pow_le.trans (by omega))]
    exact integral_nonneg fun x ↦ by rw [eval_pow]; positivity
  have hexp : q ^ 2 = C (s ^ 2) * X ^ 2 - C (2 * s) * (X * g) + C (2 * s * a) * X + g ^ 2 -
      C (2 * a) * g + C (a ^ 2) * 1 := by
    simp only [q, C_mul, C_pow, map_ofNat]
    ring
  have hX2 : polyExpect ν (X ^ 2) = 1 := by
    rw [he _ (natDegree_pow_le.trans (by rw [natDegree_X]; omega))]
    simpa using hvar
  have hX : polyExpect ν X = 0 := by
    rw [he _ (natDegree_X_le.trans (by omega))]
    simpa using hmean
  have h1 : polyExpect ν 1 = 1 := by
    rw [he _ (by simp)]
    simp
  have hP := hpoinc g hg
  simp only [← eval_pow] at hP
  rw [← he (g ^ 2) (natDegree_pow_le.trans (by omega)), ← he g (hg.trans (by omega)),
    ← he (derivative g ^ 2) (natDegree_pow_le.trans
      (by have := natDegree_derivative_le g; omega))] at hP
  simp only [hexp, map_add, map_sub, polyExpect_C_mul, hX2, hX, h1] at h0
  nlinarith

/-- The **Galerkin solution**: some `u` of degree at most `N` has `E[u' g'] = E[x g]` for all `g`
of degree at most `N`. -/
private theorem exists_riesz (hN : 1 ≤ N) (hmom : Integrable (fun x ↦ x ^ (2 * N)) ν)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (hpoinc : ∀ g : ℝ[X], g.natDegree ≤ N →
      ∫ x, g.eval x ^ 2 ∂ν - (∫ x, g.eval x ∂ν) ^ 2 ≤ P * ∫ x, (derivative g).eval x ^ 2 ∂ν) :
    ∃ u : ℝ[X], u.natDegree ≤ N ∧ ∀ g : ℝ[X], g.natDegree ≤ N →
      polyExpect ν (derivative u * derivative g) = polyExpect ν (X * g) := by
  have hV : ∀ p : ℝ[X], p ∈ degreeLE ℝ N ↔ p.natDegree ≤ N := fun p ↦ by
    rw [mem_degreeLE, natDegree_le_iff_degree_le]
  have : FiniteDimensional ℝ (degreeLE ℝ N) := by
    have h := LinearEquiv.finiteDimensional (degreeLTEquiv ℝ (N + 1)).symm
    rwa [degreeLT_succ_eq_degreeLE] at h
  let B : degreeLE ℝ N →ₗ[ℝ] degreeLE ℝ N →ₗ[ℝ] ℝ :=
    ((((LinearMap.mul ℝ ℝ[X]).compl₁₂ derivative derivative).compr₂ (polyExpect ν))).compl₁₂
      (degreeLE ℝ N).subtype (degreeLE ℝ N).subtype
  let ℓ : degreeLE ℝ N →ₗ[ℝ] ℝ :=
    polyExpect ν ∘ₗ LinearMap.mulLeft ℝ X ∘ₗ (degreeLE ℝ N).subtype
  obtain ⟨u, hu⟩ := exists_eq_of_forall_ker B (fun u v ↦ by simp [B, mul_comm]) ℓ fun v hv ↦ by
    have h0 : polyExpect ν (derivative v.val ^ 2) = 0 := by
      rw [sq]
      exact hv v
    have h := polyExpect_X_mul_sq_le hN hmom hmean hvar hpoinc ((hV v.val).1 v.property)
    rw [h0, mul_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
  exact ⟨u.val, (hV u.val).1 u.property, fun g hg ↦ hu ⟨g, (hV g).2 hg⟩⟩

end Galerkin

section Marginal

open Polynomial Galerkin

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {N : ℕ} {P : ℝ}

/-- **The marginal Galerkin kernel**: a centered, variance-one probability measure `ν` on `ℝ` with
`∫ x^{2N} dν < ∞` and the polynomial Poincaré inequality
`∫ g² dν - (∫ g dν)² ≤ P ∫ (g')² dν` for polynomials `g` of degree at most `N ≥ 1` has a
polynomial Stein kernel `τ` of degree less than `N`: `∫ x g dν = ∫ τ g' dν` for polynomials `g`
of degree at most `N`, with `∫ τ dν = 1` and `∫ τ² dν ≤ P`. -/
theorem exists_galerkin_kernel (hN : 1 ≤ N) (hmom : Integrable (fun x ↦ x ^ (2 * N)) ν)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (hpoinc : ∀ g : ℝ[X], g.natDegree ≤ N →
      ∫ x, g.eval x ^ 2 ∂ν - (∫ x, g.eval x ∂ν) ^ 2 ≤ P * ∫ x, (derivative g).eval x ^ 2 ∂ν) :
    ∃ τ : ℝ[X], τ.natDegree < N ∧
      (∀ g : ℝ[X], g.natDegree ≤ N →
        ∫ x, x * g.eval x ∂ν = ∫ x, τ.eval x * (derivative g).eval x ∂ν) ∧
      ∫ x, τ.eval x ∂ν = 1 ∧ ∫ x, τ.eval x ^ 2 ∂ν ≤ P := by
  have he : ∀ p : ℝ[X], p.natDegree ≤ 2 * N → polyExpect ν p = ∫ x, p.eval x ∂ν :=
    fun p hp ↦ polyExpect_eq_integral hmom hp
  obtain ⟨u, hu, hB⟩ := exists_riesz hN hmom hmean hvar hpoinc
  have hτ : (derivative u).natDegree + 1 ≤ N := by
    have := natDegree_derivative_le u
    omega
  have hmul : ∀ g : ℝ[X], g.natDegree ≤ N → (derivative u * derivative g).natDegree ≤ 2 * N :=
    fun g hg ↦ natDegree_mul_le.trans (by have := natDegree_derivative_le g; omega)
  have hX : ∀ g : ℝ[X], g.natDegree ≤ N → (X * g).natDegree ≤ 2 * N :=
    fun g hg ↦ natDegree_mul_le.trans (by have := natDegree_X_le (R := ℝ); omega)
  refine ⟨derivative u, by omega, fun g hg ↦ ?_, ?_, ?_⟩
  · have h := hB g hg
    rw [he _ (hmul g hg), he _ (hX g hg)] at h
    simpa using h.symm
  · have h := hB X (natDegree_X_le.trans hN)
    rw [he _ (hmul X (natDegree_X_le.trans hN)), he _ (hX X (natDegree_X_le.trans hN))] at h
    simp only [derivative_X, mul_one, eval_mul, eval_X] at h
    rw [h]
    simpa [sq] using hvar
  · have h1 := hB u hu
    have h2 := polyExpect_X_mul_sq_le hN hmom hmean hvar hpoinc hu
    have hP := one_le_of_poincare hN hmean hvar hpoinc
    have hs : polyExpect ν (derivative u ^ 2) = ∫ x, (derivative u).eval x ^ 2 ∂ν := by
      rw [he _ (natDegree_pow_le.trans (by omega))]
      simp
    have hs0 : 0 ≤ polyExpect ν (derivative u ^ 2) := by
      rw [hs]
      exact integral_nonneg fun x ↦ sq_nonneg _
    rw [← h1, ← sq] at h2
    rw [← hs]
    nlinarith

end Marginal

/-! ### The product Stein pair -/

section Product

variable {ι : Type*} {ν : ι → Measure ℝ} [Fintype ι] [∀ i, IsProbabilityMeasure (ν i)]

/-- **The diagonal Stein pair of a Poincaré product**: for centered, variance-one probability
measures `νᵢ` on `ℝ` with `∫ x^{2m} dνᵢ < ∞`, `m ≥ 2`, that satisfy the polynomial Poincaré
inequality with constant `P` through degree `m - 1`, the Galerkin kernels `τᵢ`
(`SoS.AntiConcentration.exists_galerkin_kernel`, `N = m - 1`) give a Stein pair of order `m` for
`Y = id` under `∏ᵢ νᵢ`, with `H(ω) = diag(τᵢ(ωᵢ))`, `r = 0`, and the bounds `K_s = K_h = √P`,
`η = 0`, `J = P - 1`, `α = 1`. -/
theorem exists_steinPair_pi [DecidableEq ι] [Nonempty ι] {P : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hmom : ∀ i, Integrable (fun x ↦ x ^ (2 * m)) (ν i))
    (hmean : ∀ i, ∫ x, x ∂ν i = 0) (hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = 1)
    (hpoinc : ∀ i, ∀ g : Polynomial ℝ, g.natDegree + 1 ≤ m →
      ∫ x, g.eval x ^ 2 ∂ν i - (∫ x, g.eval x ∂ν i) ^ 2 ≤
        P * ∫ x, (Polynomial.derivative g).eval x ^ 2 ∂ν i) :
    ∃ τ : ι → Polynomial ℝ,
      SteinPair (Measure.pi ν) id (fun ω ↦ Matrix.diagonal fun i ↦ (τ i).eval (ω i)) 0 m ∧
      SteinBounds (Measure.pi ν) (fun ω ↦ Matrix.diagonal fun i ↦ (τ i).eval (ω i)) 0 √P √P 0
        (P - 1) 1 := by
  have hmom' : ∀ i, Integrable (fun x ↦ x ^ (2 * (m - 1))) (ν i) := fun i ↦
    integrable_pow_of_le (hmom i) (by omega)
  choose τ hdeg hstein h1 h2 using fun i ↦ exists_galerkin_kernel (ν := ν i) (N := m - 1)
    (by omega) (hmom' i) (hmean i) (hvar i) fun g hg ↦ hpoinc i g (by omega)
  have hτ : ∀ i, MemLp (fun x ↦ (τ i).eval x) 2 (ν i) := fun i ↦
    memLp_eval_of_natDegree_le (hmom i) ((hdeg i).le.trans (by omega))
  exact ⟨τ, steinPair_pi hmom hmean hvar hτ fun i g hg ↦ hstein i g (by omega),
    steinBounds_pi hτ h1 h2⟩

end Product

end AntiConcentration

end SoS
