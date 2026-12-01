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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Positivity
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Moment
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Sphere

/-!
# Reznick's uniform denominators

Let `p` be a form of degree `d` in `n = |ι| ≥ 1` variables with `0 < λ ≤ p ≤ Λ` on the unit
sphere.

* **Reznick's theorem** (`SoS.Derives.reznick`): if `r ≥ n d (d - 1) Λ/(4 log 2 · λ) - (n + d)/2`,
  then `(∑ᵢ xᵢ²)^r p` is a sum of squares, so it is `≥ 0` from no hypotheses, in degree `2r + d`
  and size `n^r ‖p‖₁`.
* **With the coefficient norm** (`SoS.Derives.reznick_of_coeffNorm1`): the same if
  `r ≥ d (d - 1) ‖p‖₁/(4 log 2 · λ) - (n + d)/2`, with no upper bound `Λ`.
* **On the sphere** (`SoS.Derives.reznick_sphere`, `SoS.Derives.reznick_sphere_of_sphereNorm`):
  for a polynomial `g` whose monomials all have even degree, at most `2t`, such as a form of degree
  `2t`, under either condition with `d = 2t` and `‖p‖₁` replaced by `SoS.sphereNorm t g`, `g ≥ 0`
  from `‖x‖² = 1`, in degree `2(r + t)` and size `(r + t + 1) sphereNorm (r + t) g`. Pad `g` to
  the form `G` of degree `2t` with the values of `g` on the sphere (`SoS.Duality.homogenize`): then
  `(∑ᵢ xᵢ²)^r G` is the padding of `g` to degree `2(r + t)`, and `g` minus it is a multiple of
  `‖x‖² - 1`.

**Proof.** Reznick's inverse form `F = ∑_{ℓ ≤ d/2} (-1)^ℓ |x|^{2ℓ} Δ^ℓ p / (4^ℓ ℓ! (n/2 + r + d -
1)_ℓ)` (`SoS.Reznick.invForm`) has `E_g[F(g) ⟨g, x⟩^{2r + d}] = (2r + d)!/(2^r r!) |x|^{2r} p(x)`
for a standard Gaussian `g` (`SoS.Reznick.expect_invForm`, by Hobson's formula), and `F ≥ 0`
everywhere under either condition (`SoS.Reznick.eval_invForm_nonneg`, by Kellogg's inequality, and
`SoS.Reznick.eval_invForm_nonneg_of_coeffNorm1`). For `F ≥ 0` and `d` even,
`E_g[F(g) ⟨g, x⟩^{2r + d}]` is a sum of squares in `x` (`SoS.Reznick.isSumSq_expect_mul_sq`: a
positive semidefinite moment matrix). For odd `d`, `p(-u) = -p(u)` contradicts `p ≥ λ > 0`.

## References

* [B. Reznick, *Uniform denominators in Hilbert's seventeenth problem*][Rez95]
* [B. Reznick, *On the absence of uniform denominators in Hilbert's 17th problem*][Rez05]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Reznick

open scoped Nat

variable {ι : Type*} [Fintype ι]

/-- A form with `p ≥ λ > 0` on the unit sphere has even degree, since `p(-u) = (-1)^d p(u)`. -/
private theorem even_of_le_eval [Nonempty ι] {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) {lam : ℝ} (hlam : 0 < lam)
    (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p) : Even d := by
  obtain ⟨u, hu⟩ := exists_sum_sq_eq_one (ι := ι)
  by_contra h
  have h1 := hlo u hu
  have h2 := hlo ((-1 : ℝ) • u) (by simpa using hu)
  rw [hp.eval_smul, (Nat.not_even_iff_odd.1 h).neg_one_pow] at h2
  linarith

/-- If Reznick's inverse form of a form `p` of even degree `d` is `≥ 0` everywhere, then
`(∑ᵢ xᵢ²)^r p` is a sum of squares, so it is `≥ 0` in degree `2r + d` and size `n^r ‖p‖₁`. -/
private theorem derives_of_eval_invForm_nonneg {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (hd : Even d) {r : ℕ} (hF : ∀ y, 0 ≤ eval y (invForm p d r)) :
    Derives (∅ : System ι) (2 * r + d) 0 ((Fintype.card ι : ℝ) ^ r * coeffNorm1 p)
      ((∑ i, X i ^ 2) ^ r * p) := by
  obtain ⟨m, rfl⟩ := hd
  have hS := isSumSq_expect_mul_sq (σ := ι) hF (pairing ^ (r + m))
  rw [← pow_mul, show (r + m) * 2 = 2 * r + (m + m) by ring, expect_invForm hp r] at hS
  have hC : 0 < ((2 * r + (m + m))! : ℝ) / (2 ^ r * r !) := by positivity
  have hsos : IsSumSq ((∑ i, X i ^ 2) ^ r * p) := by
    have := IsSumSq.smul (Real.isSquare_iff.2 (inv_nonneg.2 hC.le)).isSumSq hS
    rwa [smul_smul, inv_mul_cancel₀ hC.ne', one_smul] at this
  exact Derives.of_isSumSq _ hsos ((isHomogeneous_sum_X_sq.pow r).mul hp).totalDegree_le
    (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le coeffNorm1_sum_X_sq.le r) le_rfl)

/-- If `(∑ᵢ xᵢ²)^r G ≥ 0` from no hypotheses, in degree `2r + 2t` and size `n^r ‖G‖₁`, for the
padding `G` of `g` to a form of degree `2t`, then `g ≥ 0` from `‖x‖² = 1`, in degree `2(r + t)` and
size `(r + t + 1) sphereNorm (r + t) g`. -/
private theorem derives_sphere {g : MvPolynomial ι ℝ} {r t : ℕ} (hg : g.totalDegree ≤ 2 * t)
    (heven : ∀ m ∈ g.support, Even m.degree)
    (h : Derives (∅ : System ι) (2 * r + 2 * t) 0
      ((Fintype.card ι : ℝ) ^ r * coeffNorm1 (Duality.homogenize t g))
      ((∑ i, X i ^ 2) ^ r * Duality.homogenize t g)) :
    Derives (sphereSystem ι) (2 * (r + t)) 0 ((r + t + 1) * sphereNorm (r + t) g) g := by
  rw [← Duality.homogenize_add_eq_sum_X_sq_pow_mul r hg, ← mul_add] at h
  refine (Duality.derives_sphere_of_homogenize heven h).mono_size ?_
  have h1 : (Fintype.card ι : ℝ) ^ r * coeffNorm1 (Duality.homogenize t g) ≤
      sphereNorm (r + t) g := by
    rw [sphereNorm_add_eq_pow_mul r hg]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r)
      Duality.coeffNorm1_homogenize_le (coeffNorm1_nonneg _) (by positivity)
  push_cast
  linarith

end Reznick

namespace Derives

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Reznick's uniform denominators**: let `p` be a form of degree `d` with `0 < λ ≤ p ≤ Λ` on
the unit sphere. If `r ≥ n d (d - 1) Λ/(4 log 2 · λ) - (n + d)/2`, `n = |ι|`, then
`(∑ᵢ xᵢ²)^r p` is a sum of squares, so it is `≥ 0` from no hypotheses, in degree `2r + d` and size
`n^r ‖p‖₁`.

Known; for the condition with `n Λ`, SoS proof in [Rez95, Theorem 3.12] (there even a sum of even
powers of linear forms; the bound is restated in [Rez05, §2]). -/
theorem reznick {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) {lam Lam : ℝ}
    (hlam : 0 < lam) (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p)
    (hhi : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → eval u p ≤ Lam) {r : ℕ}
    (hr : (Fintype.card ι : ℝ) * ((d * (d - 1) : ℕ) : ℝ) * Lam ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + d)) :
    Derives (∅ : System ι) (2 * r + d) 0 ((Fintype.card ι : ℝ) ^ r * coeffNorm1 p)
      ((∑ i, X i ^ 2) ^ r * p) :=
  Reznick.derives_of_eval_invForm_nonneg hp (Reznick.even_of_le_eval hp hlam hlo)
    (Reznick.eval_invForm_nonneg hp hlam hlo hhi hr)

/-- **Reznick's uniform denominators with the coefficient norm**: let `p` be a form of degree `d`
with `p ≥ λ > 0` on the unit sphere. If `r ≥ d (d - 1) ‖p‖₁/(4 log 2 · λ) - (n + d)/2`,
`n = |ι|`, then `(∑ᵢ xᵢ²)^r p` is a sum of squares, so it is `≥ 0` from no hypotheses, in degree
`2r + d` and size `n^r ‖p‖₁`.

No SoS source found; for the condition with `‖p‖₁`, which is incomparable with that of [Rez95,
Theorem 3.12], a variant of its proof. -/
theorem reznick_of_coeffNorm1 {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) {lam : ℝ}
    (hlam : 0 < lam) (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p) {r : ℕ}
    (hr : ((d * (d - 1) : ℕ) : ℝ) * coeffNorm1 p ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + d)) :
    Derives (∅ : System ι) (2 * r + d) 0 ((Fintype.card ι : ℝ) ^ r * coeffNorm1 p)
      ((∑ i, X i ^ 2) ^ r * p) :=
  Reznick.derives_of_eval_invForm_nonneg hp (Reznick.even_of_le_eval hp hlam hlo)
    (Reznick.eval_invForm_nonneg_of_coeffNorm1 hp hlam hlo hr)

/-- **Reznick's uniform denominators on the sphere**: let `g` be a polynomial whose monomials all
have even degree, at most `2t`, such as a form of degree `2t`, with `0 < λ ≤ g ≤ Λ` on the unit
sphere. If `r ≥ n 2t (2t - 1) Λ/(4 log 2 · λ) - (n + 2t)/2`, `n = |ι|`, then `g ≥ 0` from
`‖x‖² = 1`, in degree `2(r + t)` and size `(r + t + 1) ∑_m |g_m| (n + 1)^{r + t - deg m/2}`
(`SoS.sphereNorm`), which is `(r + t + 1) (n + 1)^r ‖g‖₁` for a form.

Extends, for the proof on the sphere, [Rez95, Theorem 3.12] (forms, under the condition with `n Λ`:
`(∑ᵢ xᵢ²)^r p` is a sum of squares, which gives the proof from `‖x‖² = 1`): polynomials whose
monomials all have even degree, padded to forms. -/
theorem reznick_sphere {g : MvPolynomial ι ℝ} {t : ℕ} (hg : g.totalDegree ≤ 2 * t)
    (heven : ∀ m ∈ g.support, Even m.degree) {lam Lam : ℝ} (hlam : 0 < lam)
    (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u g)
    (hhi : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → eval u g ≤ Lam) {r : ℕ}
    (hr : (Fintype.card ι : ℝ) * ((2 * t * (2 * t - 1) : ℕ) : ℝ) * Lam ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + 2 * t)) :
    Derives (sphereSystem ι) (2 * (r + t)) 0 ((r + t + 1) * sphereNorm (r + t) g) g :=
  Reznick.derives_sphere hg heven <| reznick (Duality.isHomogeneous_homogenize hg) hlam
    (fun u hu ↦ by rw [Duality.eval_homogenize heven hu]; exact hlo u hu)
    (fun u hu ↦ by rw [Duality.eval_homogenize heven hu]; exact hhi u hu) (by exact_mod_cast hr)

/-- **Reznick's uniform denominators on the sphere with the coefficient norm**: let `g` be a
polynomial whose monomials all have even degree, at most `2t`, with `g ≥ λ > 0` on the unit
sphere. If `r ≥ 2t (2t - 1) sphereNorm t g/(4 log 2 · λ) - (n + 2t)/2`, `n = |ι|`, where
`SoS.sphereNorm t g = ‖g‖₁` for a form of degree `2t`, then `g ≥ 0` from `‖x‖² = 1`, in degree
`2(r + t)` and size `(r + t + 1) sphereNorm (r + t) g`.

No SoS source found; for the condition with `‖p‖₁`, which is incomparable with that of [Rez95,
Theorem 3.12], a variant of its proof. -/
theorem reznick_sphere_of_sphereNorm {g : MvPolynomial ι ℝ} {t : ℕ}
    (hg : g.totalDegree ≤ 2 * t) (heven : ∀ m ∈ g.support, Even m.degree) {lam : ℝ}
    (hlam : 0 < lam) (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u g) {r : ℕ}
    (hr : ((2 * t * (2 * t - 1) : ℕ) : ℝ) * sphereNorm t g ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + 2 * t)) :
    Derives (sphereSystem ι) (2 * (r + t)) 0 ((r + t + 1) * sphereNorm (r + t) g) g :=
  Reznick.derives_sphere hg heven <| reznick_of_coeffNorm1
    (Duality.isHomogeneous_homogenize hg) hlam
    (fun u hu ↦ by rw [Duality.eval_homogenize heven hu]; exact hlo u hu)
    ((mul_le_mul_of_nonneg_left Duality.coeffNorm1_homogenize_le
      (Nat.cast_nonneg _)).trans (by exact_mod_cast hr))

end Derives

end SoS
