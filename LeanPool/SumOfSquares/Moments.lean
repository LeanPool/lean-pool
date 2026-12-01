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

public import LeanPool.SumOfSquares.SumSq
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Linear functionals on polynomials and their moments

* **Moments.** A linear functional `Λ` on real polynomials is determined by its *moments*
  `Λ (xᵐ)` (`SoS.apply_eq_sum_coeff_mul`), and every sequence `y` indexed by monomials is the
  moments of exactly one functional, its *Riesz functional* `SoS.riesz y`: `SoS.riesz` is a linear
  equivalence.
* **Positive semidefinite functionals.** `SoS.IsPosSemidef Λ D`: `Λ (g * g) ≥ 0` for every `g` of
  degree at most `D / 2`. Equivalently, the bilinear form `(f, g) ↦ Λ (f g)` on the polynomials of
  degree at most `D / 2` (`SoS.momentForm`) is positive semidefinite
  (`SoS.isPosSemidef_iff_momentForm`); for `Λ = riesz y`, its matrix in the basis of monomials
  is the moment matrix `(y (α + β))_{α, β}`. Such a functional is nonnegative on sums of squares
  of degree at most `D`, and satisfies the Cauchy–Schwarz inequality `Λ (f g)² ≤ Λ (f f) Λ (g g)`
  (`SoS.IsPosSemidef.sq_apply_mul_le`). A degree-`ℓ` pseudo-expectation is a positive
  semidefinite functional of degree `ℓ` with `𝔼 1 = 1`.
* `SoS.monomialsLE σ D`: the monomials of degree at most `D`, in finitely many variables.
* **Expectations from moments.** `SoS.momentExpect M F` replaces each monomial `x^β` of `F` by
  `M β`, for polynomials `F` with coefficients in any `ℝ`-algebra; it is additive, linear over the
  coefficients (`SoS.momentExpect_C_mul`), and commutes with `ℝ`-algebra maps of the coefficients
  (`SoS.momentExpect_map_algHom`).

## References

* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*}

/-! ### Monomials of bounded degree -/

/-- The monomials of degree at most `D` in finitely many variables. -/
noncomputable def monomialsLE (σ : Type*) [Finite σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le D).toFinset

@[simp] theorem mem_monomialsLE [Finite σ] {D : ℕ} {m : σ →₀ ℕ} :
    m ∈ monomialsLE σ D ↔ m.degree ≤ D := by
  simp [monomialsLE]

/-- In `n` variables there are at most `(n + 1)^D` monomials of degree at most `D`. -/
theorem card_monomialsLE_le [Fintype σ] (D : ℕ) :
    (monomialsLE σ D).card ≤ (Fintype.card σ + 1) ^ D :=
  Finsupp.card_le_of_degree_le _ fun _ hm ↦ mem_monomialsLE.1 hm

theorem support_subset_monomialsLE [Finite σ] {R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {D : ℕ} (h : p.totalDegree ≤ D) : p.support ⊆ monomialsLE σ D :=
  fun _ hm ↦ mem_monomialsLE.2 ((le_totalDegree hm).trans h)

/-! ### Linear functionals and their moments -/

/-- A linear functional on polynomials is determined by its moments, its values on monomials. -/
theorem apply_eq_sum_coeff_mul (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (f : MvPolynomial σ ℝ) :
    Λ f = ∑ m ∈ f.support, f.coeff m * Λ (monomial m 1) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show monomial m (f.coeff m) = f.coeff m • monomial m (1 : ℝ) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- The Riesz functional of a sequence `y` indexed by monomials: the linear functional with
moments `y`. As a map from sequences to functionals, a linear equivalence, whose inverse takes a
functional to its moments (`SoS.riesz_symm_apply`). -/
noncomputable def riesz : ((σ →₀ ℕ) → ℝ) ≃ₗ[ℝ] (MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :=
  (basisMonomials σ ℝ).constr ℝ

@[simp] theorem riesz_monomial (y : (σ →₀ ℕ) → ℝ) (m : σ →₀ ℕ) (c : ℝ) :
    riesz y (monomial m c) = c * y m := by
  have h := (basisMonomials σ ℝ).constr_basis ℝ y m
  simp only [coe_basisMonomials] at h
  rw [show monomial m c = c • monomial m (1 : ℝ) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, smul_eq_mul, riesz, h]

theorem riesz_apply (y : (σ →₀ ℕ) → ℝ) (f : MvPolynomial σ ℝ) :
    riesz y f = ∑ m ∈ f.support, f.coeff m * y m := by
  rw [apply_eq_sum_coeff_mul]
  simp

/-- The moments of a functional. -/
@[simp] theorem riesz_symm_apply (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (m : σ →₀ ℕ) :
    riesz.symm Λ m = Λ (monomial m 1) := by
  conv_rhs => rw [← riesz.apply_symm_apply Λ]
  rw [riesz_monomial, one_mul]

/-- Every linear functional is the Riesz functional of its moments. -/
@[simp] theorem riesz_moments (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    riesz (fun m ↦ Λ (monomial m 1)) = Λ := by
  rw [← riesz.apply_symm_apply Λ]
  congr 1
  ext m
  simp

/-- The Riesz functional only reads the moments on the support. -/
theorem riesz_congr {y y' : (σ →₀ ℕ) → ℝ} {h : MvPolynomial σ ℝ}
    (hy : ∀ m ∈ h.support, y m = y' m) : riesz y h = riesz y' h := by
  rw [riesz_apply, riesz_apply]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [hy m hm]

/-- `|riesz y h - riesz y' h| ≤ ρ ‖h‖₁` when the moments differ by at most `ρ` on the support. -/
theorem abs_riesz_sub_le {y y' : (σ →₀ ℕ) → ℝ} {h : MvPolynomial σ ℝ} {ρ : ℝ}
    (hy : ∀ m ∈ h.support, |y m - y' m| ≤ ρ) : |riesz y h - riesz y' h| ≤ ρ * coeffNorm1 h := by
  rw [riesz_apply, riesz_apply, ← Finset.sum_sub_distrib, coeffNorm1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hy m hm) (abs_nonneg _)

/-- `|riesz y h| ≤ B ‖h‖₁` when the moments are at most `B` on the support. -/
theorem abs_riesz_le {y : (σ →₀ ℕ) → ℝ} {h : MvPolynomial σ ℝ} {B : ℝ}
    (hy : ∀ m ∈ h.support, |y m| ≤ B) : |riesz y h| ≤ B * coeffNorm1 h := by
  have := abs_riesz_sub_le (y' := 0) (h := h) (ρ := B) fun m hm ↦ by simpa using hy m hm
  simpa [riesz_apply] using this

/-! ### Positive semidefinite functionals -/

/-- `Λ` is positive semidefinite in degree `D`: `Λ (g * g) ≥ 0` for every polynomial `g` of degree
at most `D / 2`: the bilinear form `(f, g) ↦ Λ (f g)` on the polynomials of degree at most `D / 2`
is positive semidefinite (`SoS.isPosSemidef_iff_momentForm`). For `Λ = riesz y`, its matrix in the
basis of monomials is the moment matrix `(y (α + β))_{α, β}`. -/
def IsPosSemidef (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ) : Prop :=
  ∀ g : MvPolynomial σ ℝ, 2 * g.totalDegree ≤ D → 0 ≤ Λ (g * g)

/-- The moment form `(f, g) ↦ Λ (f g)` of `Λ`, on the polynomials of degree at most `D / 2`. -/
noncomputable def momentForm (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ) :
    LinearMap.BilinForm ℝ (restrictTotalDegree σ ℝ (D / 2)) :=
  ((LinearMap.mul ℝ (MvPolynomial σ ℝ)).compl₁₂ (restrictTotalDegree σ ℝ (D / 2)).subtype
    (restrictTotalDegree σ ℝ (D / 2)).subtype).compr₂ Λ

@[simp] theorem momentForm_apply (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ)
    (f g : restrictTotalDegree σ ℝ (D / 2)) : momentForm Λ D f g = Λ (f * g) :=
  rfl

theorem momentForm_isSymm (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ) :
    LinearMap.IsSymm (momentForm Λ D) :=
  ⟨fun f g ↦ by simp [mul_comm]⟩

private theorem two_mul_totalDegree_le_iff {g : MvPolynomial σ ℝ} {D : ℕ} :
    2 * g.totalDegree ≤ D ↔ g ∈ restrictTotalDegree σ ℝ (D / 2) := by
  rw [mem_restrictTotalDegree]
  omega

/-- A functional is positive semidefinite in degree `D` exactly when its moment form is. -/
theorem isPosSemidef_iff_momentForm {Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} :
    IsPosSemidef Λ D ↔ (momentForm Λ D).IsPosSemidef := by
  refine ⟨fun h ↦ ⟨⟨fun f g ↦ by simp [mul_comm]⟩, ⟨fun f ↦ ?_⟩⟩, fun h g hg ↦ ?_⟩
  · simpa using h f.val (two_mul_totalDegree_le_iff.2 f.property)
  · simpa using h.isNonneg.nonneg ⟨g, two_mul_totalDegree_le_iff.1 hg⟩

namespace IsPosSemidef

variable {Λ Λ' : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ}

/-- A functional that is positive semidefinite in degree `D` is nonnegative on sums of squares of
degree at most `D`. -/
theorem nonneg_of_isSumSq (hΛ : IsPosSemidef Λ D) {h : MvPolynomial σ ℝ} (hh : IsSumSq h)
    (hdeg : h.totalDegree ≤ D) : 0 ≤ Λ h := by
  obtain ⟨L, rfl, hL⟩ := IsSumSq.exists_list_of_totalDegree_le hh hdeg
  rw [map_list_sum, List.map_map]
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact hΛ q (hL q hq)

/-- **The Cauchy–Schwarz inequality** `Λ (f g)² ≤ Λ (f f) Λ (g g)` for `f`, `g` of degree at most
`D / 2`.

Known; for pseudo-expectations in [BBHKSZ12, Lemma 3.5]. -/
theorem sq_apply_mul_le (hΛ : IsPosSemidef Λ D) {f g : MvPolynomial σ ℝ}
    (hf : 2 * f.totalDegree ≤ D) (hg : 2 * g.totalDegree ≤ D) :
    Λ (f * g) ^ 2 ≤ Λ (f * f) * Λ (g * g) := by
  have h := isPosSemidef_iff_momentForm.1 hΛ
  simpa using (momentForm Λ D).apply_sq_le_of_symm h.isNonneg.nonneg (momentForm_isSymm Λ D)
    ⟨f, two_mul_totalDegree_le_iff.1 hf⟩ ⟨g, two_mul_totalDegree_le_iff.1 hg⟩

theorem mono (hΛ : IsPosSemidef Λ D) {D' : ℕ} (h : D' ≤ D) : IsPosSemidef Λ D' :=
  fun g hg ↦ hΛ g (hg.trans h)

theorem add (hΛ : IsPosSemidef Λ D) (hΛ' : IsPosSemidef Λ' D) : IsPosSemidef (Λ + Λ') D :=
  fun g hg ↦ add_nonneg (hΛ g hg) (hΛ' g hg)

theorem smul (hΛ : IsPosSemidef Λ D) {c : ℝ} (hc : 0 ≤ c) : IsPosSemidef (c • Λ) D :=
  fun g hg ↦ mul_nonneg hc (hΛ g hg)

/-- Localizing at a sum of squares `p` of degree at most `e`: `h ↦ Λ (p h)` is positive
semidefinite in every degree `D'` with `e + D' ≤ D`.

No SoS source found; for positive semidefinite functionals, `Λ (p g²) ≥ 0` as `p g²` is a sum of
squares of degree at most `D`. -/
theorem comp_mulLeft (hΛ : IsPosSemidef Λ D) {p : MvPolynomial σ ℝ} (hp : IsSumSq p) {e D' : ℕ}
    (hpe : p.totalDegree ≤ e) (hD : e + D' ≤ D) :
    IsPosSemidef (Λ ∘ₗ LinearMap.mulLeft ℝ p) D' := by
  intro g hg
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  refine hΛ.nonneg_of_isSumSq (hp.mul (IsSumSq.mul_self g)) ?_
  have := totalDegree_mul p (g * g)
  have := totalDegree_mul g g
  omega

end IsPosSemidef

/-! ### Expectations from moments -/

/-- The **expectation from moments** `E[F(X)]` of a polynomial `F` in a random vector
`X = (Xᵢ)_{i ∈ ι}` with moments `E[X^β] = M β`: each monomial `x^β` is replaced by `M β`. The
coefficients of `F` may lie in any `ℝ`-algebra. -/
noncomputable def momentExpect {ι R : Type*} [CommRing R] [Algebra ℝ R] (M : (ι →₀ ℕ) → ℝ)
    (F : MvPolynomial ι R) : R :=
  ∑ β ∈ F.support, M β • F.coeff β

section MomentExpect

variable {ι R : Type*} [CommRing R] [Algebra ℝ R] (M : (ι →₀ ℕ) → ℝ)

private theorem momentExpect_eq_sum (F : MvPolynomial ι R) :
    momentExpect M F = F.coeff.sum fun β r ↦ M β • r := rfl

/-- `E[F + G] = E[F] + E[G]`. -/
theorem momentExpect_add (F G : MvPolynomial ι R) :
    momentExpect M (F + G) = momentExpect M F + momentExpect M G := by
  rw [momentExpect_eq_sum, momentExpect_eq_sum, momentExpect_eq_sum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ smul_zero _) fun _ _ _ ↦ smul_add _ _ _

/-- `E[∑ₖ Fₖ] = ∑ₖ E[Fₖ]`. -/
theorem momentExpect_sum {κ : Type*} (s : Finset κ) (F : κ → MvPolynomial ι R) :
    momentExpect M (∑ k ∈ s, F k) = ∑ k ∈ s, momentExpect M (F k) :=
  map_sum (AddMonoidHom.mk' (momentExpect M) (momentExpect_add M)) F s

/-- `E[0] = 0`. -/
@[simp] theorem momentExpect_zero : momentExpect M (0 : MvPolynomial ι R) = 0 :=
  map_zero (AddMonoidHom.mk' (momentExpect (R := R) M) (momentExpect_add M))

/-- `E[-F] = -E[F]`. -/
theorem momentExpect_neg (F : MvPolynomial ι R) : momentExpect M (-F) = -momentExpect M F :=
  map_neg (AddMonoidHom.mk' (momentExpect M) (momentExpect_add M)) F

/-- `E[F - G] = E[F] - E[G]`. -/
theorem momentExpect_sub (F G : MvPolynomial ι R) :
    momentExpect M (F - G) = momentExpect M F - momentExpect M G :=
  map_sub (AddMonoidHom.mk' (momentExpect M) (momentExpect_add M)) F G

/-- `E[r F] = r E[F]` for a coefficient `r ∈ R`. -/
theorem momentExpect_C_mul (r : R) (F : MvPolynomial ι R) :
    momentExpect M (C r * F) = r * momentExpect M F := by
  rw [momentExpect_eq_sum, momentExpect_eq_sum, C_mul', AddMonoidAlgebra.coeff_smul,
    Finsupp.mul_sum, Finsupp.sum_smul_index' fun _ ↦ smul_zero _]
  simp only [smul_eq_mul, mul_smul_comm]

/-- `E[r F] = r E[F]` for a real `r`. -/
theorem momentExpect_smul (r : ℝ) (F : MvPolynomial ι R) :
    momentExpect M (r • F) = r • momentExpect M F := by
  rw [momentExpect_eq_sum, momentExpect_eq_sum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_sum,
    Finsupp.sum_smul_index' fun _ ↦ smul_zero _]
  simp only [smul_comm r]

/-- `E[r x^β] = M β r`. -/
theorem momentExpect_monomial (β : ι →₀ ℕ) (r : R) :
    momentExpect M (monomial β r) = M β • r := by
  rw [momentExpect_eq_sum]
  exact sum_monomial_eq (smul_zero _)

/-- `E[r] = M 0 r` for a constant `r`. -/
theorem momentExpect_C (r : R) : momentExpect M (C r : MvPolynomial ι R) = M 0 • r := by
  rw [← monomial_zero', momentExpect_monomial]

/-- `E[1] = M 0`. -/
theorem momentExpect_one : momentExpect M (1 : MvPolynomial ι R) = algebraMap ℝ R (M 0) := by
  rw [← C_1, momentExpect_C, Algebra.algebraMap_eq_smul_one]

/-- The expectation of a real polynomial, with its coefficients seen in `R`. -/
theorem momentExpect_map (F : MvPolynomial ι ℝ) :
    momentExpect M (F.map (algebraMap ℝ R)) = algebraMap ℝ R (momentExpect M F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [map_monomial, momentExpect_monomial, momentExpect_monomial, smul_eq_mul, map_mul,
      Algebra.smul_def]
  | add F G hF hG => rw [map_add, momentExpect_add, momentExpect_add, hF, hG, map_add]

/-- Expectations commute with `ℝ`-algebra maps of the coefficients. -/
theorem momentExpect_map_algHom {R' : Type*} [CommRing R'] [Algebra ℝ R'] (f : R →ₐ[ℝ] R')
    (F : MvPolynomial ι R) : momentExpect M (F.map (f : R →+* R')) = f (momentExpect M F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [map_monomial, momentExpect_monomial, momentExpect_monomial, map_smul]
    rfl
  | add F G hF hG => rw [map_add, momentExpect_add, momentExpect_add, hF, hG, map_add]

/-- On real polynomials, the expectation from moments `M` is the Riesz functional of `M`. -/
theorem momentExpect_eq_riesz (M : (ι →₀ ℕ) → ℝ) (f : MvPolynomial ι ℝ) :
    momentExpect M f = riesz M f := by
  rw [momentExpect, riesz_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_eq_mul, mul_comm]

end MomentExpect

end SoS
