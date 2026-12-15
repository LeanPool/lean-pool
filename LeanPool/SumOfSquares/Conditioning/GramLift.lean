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

public import LeanPool.SumOfSquares.Conditioning.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The local Gram lift

For a random symmetric matrix `B` with square-integrable entries on a measure space `(Ω, P)`
(`SoS.Conditioning.IsSqIntegrableSymm`), let `Γ = E B²` (`SoS.Conditioning.sqMean`) and

  `g(x) = xᵀ Γ x - E (xᵀ B x)² = E [xᵀ B² x - (xᵀ B x)²]`,

as a polynomial (`SoS.Conditioning.gPoly = quadForm Γ - quartMean`, with
`quartMean = E (zᵀ B z)²`) and as a function (`SoS.Conditioning.gFun`; they agree,
`SoS.Conditioning.eval_gPoly`). The bound `E B² ≤ K² I` is stated as
`E ‖B c‖² ≤ K² ‖c‖²` (`SoS.Conditioning.SqMeanLE`).

* `0 ≤ g(u) ≤ K²` for unit `u` (`gFun_nonneg`, `gFun_le`), and `0 ≤ L g ≤ K²` for sphere
  pseudo-expectations of degree `≥ 4` (`apply_gPoly_nonneg`, `apply_gPoly_le`), where
  `L g = E L (zᵀ B² z - (zᵀ B z)²)` (`integral_apply_eq_apply_gPoly`).
* **The Gram lift** (`SoS.Conditioning.exists_isSumSq_two_mul_gPoly_sub`): if `uᵀ J u ≤ g(u)` for
  every unit `u`, then `2 g(z) - zᵀ J z = σ + (‖z‖² - 1)(2 W - (‖z‖² + 1) Q)` with `σ` a sum of
  squares of degree `6`, `Q = zᵀ (2Γ - J) z`, and `W = E (zᵀ B z)²`; so every sphere
  pseudo-expectation of degree `≥ 6` has `L (zᵀ J z) ≤ 2 L g`
  (`SoS.PseudoExpectation.apply_quadForm_le_two_mul_gPoly`).

Helpers in `SoS.Conditioning.GramLift`: the unit sphere is compact (`isCompact_sphere`), linear
functionals commute with the expectation at `zᵀ B² z` and `(zᵀ B z)²`
(`integral_linear_quadForm_mul`, `integral_linear_quadForm_sq`), `xᵀ Γ x = E ‖B x‖²`
(`dotProduct_sqMean_mulVec`), and `L ‖z‖² = 1` on the sphere (`apply_sum_X_sq`).

**Proof sketch.** Replace `J` by its symmetric part. On `(ℝ^κ)^{⊗3}` let
`O = I ⊗ I ⊗ (2Γ - J) - 2 E (I ⊗ B ⊗ B)` and `A = P O P`, with `P` the average of the six
permutations of the factors. Then `(z^{⊗3})ᵀ A z^{⊗3} = s² Q - 2 s W` for `s = ‖z‖²`, which gives
the identity, and `σ` is the Gram factorization of `A` (`SoS.isSumSq_kernel`) once `A ≥ 0`, that
is, once `⟨T, O T⟩ ≥ 0` for every symmetric tensor `T`. Otherwise a unit symmetric `T` minimizing
`⟨T, O T⟩ = λ < 0` has `⟨Y, O T⟩ = λ ⟨Y, T⟩` for every symmetric `Y`. The cubic
`p(x) = ⟨T, x^{⊗3}⟩` is nonzero (polarization) and odd, so its maximum on the sphere is some
`a = p(u) > 0`. Then `p(u + t y)² ≤ a² ‖u + t y‖⁶` for every real `t`; the coefficients of `t` and
`t²` give `T(u, u, y) = a ⟨u, y⟩` and `2 T(u, y, y) ≤ a (‖y‖² + ⟨u, y⟩²)`. With `y = B u`,
`λ a = ⟨u^{⊗3}, O T⟩ = a uᵀ (2Γ - J) u - 2 E T(u, B u, B u) ≥ a (g(u) - uᵀ J u) ≥ 0`, a
contradiction. The bounds on `g` are the Cauchy–Schwarz inequality `(zᵀ B z)² ≤ ‖z‖² ‖B z‖²`
(Lagrange's identity in the pseudo-expectation case) and `E ‖B u‖² ≤ K²`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory

namespace Conditioning

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ]

/-- `B` is a random symmetric matrix with square-integrable entries. -/
structure IsSqIntegrableSymm (B : Ω → Matrix κ κ ℝ) (P : Measure Ω) : Prop where
  /-- `B ω` is symmetric for every `ω`. -/
  isSymm : ∀ ω, (B ω).IsSymm
  /-- The entries are square integrable. -/
  memLp : ∀ a b, MemLp (fun ω ↦ B ω a b) 2 P

/-- `E Bᵀ B ≤ K² I`, in the form `E ‖B c‖² ≤ K² ‖c‖²` for every `c`; for symmetric `B`, this is
`E B² ≤ K² I`. -/
def SqMeanLE (B : Ω → Matrix κ κ ℝ) (P : Measure Ω) (K : ℝ) : Prop :=
  ∀ c : κ → ℝ, ∫ ω, ∑ a, (B ω *ᵥ c) a ^ 2 ∂P ≤ K ^ 2 * ∑ a, c a ^ 2

/-- The matrix `Γ = E B²`. -/
noncomputable def sqMean (B : Ω → Matrix κ κ ℝ) (P : Measure Ω) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦ ∫ ω, (B ω * B ω) a b ∂P

/-- The quartic `E (zᵀ B z)² = ∑ E[B_{ab} B_{cd}] z_a z_b z_c z_d`. -/
noncomputable def quartMean (B : Ω → Matrix κ κ ℝ) (P : Measure Ω) : MvPolynomial κ ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, C (∫ ω, B ω a b * B ω c d ∂P) * X a * X b * X c * X d

/-- The polynomial `g(z) = zᵀ (E B²) z - E (zᵀ B z)²`. -/
noncomputable def gPoly (B : Ω → Matrix κ κ ℝ) (P : Measure Ω) : MvPolynomial κ ℝ :=
  quadForm (sqMean B P) - quartMean B P

/-- The function `g(x) = E [xᵀ B² x - (xᵀ B x)²]`. -/
noncomputable def gFun (B : Ω → Matrix κ κ ℝ) (P : Measure Ω) (x : κ → ℝ) : ℝ :=
  ∫ ω, (x ⬝ᵥ ((B ω * B ω) *ᵥ x) - (x ⬝ᵥ (B ω *ᵥ x)) ^ 2) ∂P


namespace GramLift

/-! ### Real-variable facts -/

/-- A continuous function that is nonnegative for `t > 0` is nonnegative at `0`. -/
theorem nonneg_at_zero {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, 0 < t → 0 ≤ f t) :
    0 ≤ f 0 := by
  have hsub : closure (Set.Ioi (0 : ℝ)) ⊆ {t | 0 ≤ f t} :=
    (isClosed_le continuous_const hf).closure_subset_iff.2 fun t ht ↦ h t ht
  exact hsub (by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl)

/-- If `e₁ t + e₂ t² + t³ g(t) ≥ 0` for every `t`, with `g` continuous, then `e₁ = 0` and
`e₂ ≥ 0`. -/
theorem coeff_eq_zero_and_nonneg {e₁ e₂ : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t, 0 ≤ e₁ * t + e₂ * t ^ 2 + t ^ 3 * g t) : e₁ = 0 ∧ 0 ≤ e₂ := by
  have hpos : 0 ≤ e₁ + e₂ * 0 + 0 ^ 2 * g 0 :=
    nonneg_at_zero (f := fun t ↦ e₁ + e₂ * t + t ^ 2 * g t) (by fun_prop) fun t ht ↦ by
      have e : e₁ * t + e₂ * t ^ 2 + t ^ 3 * g t = t * (e₁ + e₂ * t + t ^ 2 * g t) := by ring
      exact (mul_nonneg_iff_of_pos_left ht).1 (e ▸ h t)
  have hneg : 0 ≤ -(e₁ + e₂ * (-0) + (-0) ^ 2 * g (-0)) :=
    nonneg_at_zero (f := fun t ↦ -(e₁ + e₂ * (-t) + (-t) ^ 2 * g (-t))) (by fun_prop)
      fun t ht ↦ by
        have e : e₁ * -t + e₂ * (-t) ^ 2 + (-t) ^ 3 * g (-t) =
            t * -(e₁ + e₂ * (-t) + (-t) ^ 2 * g (-t)) := by ring
        exact (mul_nonneg_iff_of_pos_left ht).1 (e ▸ h (-t))
  have he₁ : e₁ = 0 := by
    simp only [mul_zero, add_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at hpos hneg
    linarith
  refine ⟨he₁, ?_⟩
  have h2 : 0 ≤ e₂ + 0 * g 0 := nonneg_at_zero (f := fun t ↦ e₂ + t * g t) (by fun_prop)
    fun t ht ↦ by
      have e : e₁ * t + e₂ * t ^ 2 + t ^ 3 * g t = t ^ 2 * (e₂ + t * g t) := by rw [he₁]; ring
      exact (mul_nonneg_iff_of_pos_left (pow_pos ht 2)).1 (e ▸ h t)
  simpa using h2

/-- **The optimality conditions for a cubic**: if `(a + 3 T₁ t + 3 T₂ t² + R t³)² ≤
a² (1 + 2 β t + c t²)³` for every `t`, with `a > 0`, then `T₁ = a β` and `2 T₂ ≤ a (c + β²)`. -/
theorem cubic_max_conditions {a T₁ T₂ R β c : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, (a + 3 * T₁ * t + 3 * T₂ * t ^ 2 + R * t ^ 3) ^ 2 ≤
      a ^ 2 * (1 + 2 * β * t + c * t ^ 2) ^ 3) : T₁ = a * β ∧ 2 * T₂ ≤ a * (c + β ^ 2) := by
  obtain ⟨h₁, h₂⟩ := coeff_eq_zero_and_nonneg (e₁ := 6 * a * (a * β - T₁))
    (e₂ := 3 * (4 * a ^ 2 * β ^ 2 + a ^ 2 * c - 3 * T₁ ^ 2 - 2 * a * T₂))
    (g := fun t ↦ 2 * (4 * a ^ 2 * β ^ 3 + 6 * a ^ 2 * β * c - R * a - 9 * T₁ * T₂) +
      3 * (4 * a ^ 2 * β ^ 2 * c + a ^ 2 * c ^ 2 - 2 * R * T₁ - 3 * T₂ ^ 2) * t +
      6 * (a ^ 2 * β * c ^ 2 - R * T₂) * t ^ 2 + (a ^ 2 * c ^ 3 - R ^ 2) * t ^ 3)
    (by fun_prop) fun t ↦ by
      have e : 6 * a * (a * β - T₁) * t +
          3 * (4 * a ^ 2 * β ^ 2 + a ^ 2 * c - 3 * T₁ ^ 2 - 2 * a * T₂) * t ^ 2 +
          t ^ 3 * (2 * (4 * a ^ 2 * β ^ 3 + 6 * a ^ 2 * β * c - R * a - 9 * T₁ * T₂) +
            3 * (4 * a ^ 2 * β ^ 2 * c + a ^ 2 * c ^ 2 - 2 * R * T₁ - 3 * T₂ ^ 2) * t +
            6 * (a ^ 2 * β * c ^ 2 - R * T₂) * t ^ 2 + (a ^ 2 * c ^ 3 - R ^ 2) * t ^ 3) =
          a ^ 2 * (1 + 2 * β * t + c * t ^ 2) ^ 3 -
            (a + 3 * T₁ * t + 3 * T₂ * t ^ 2 + R * t ^ 3) ^ 2 := by ring
      rw [e]
      linarith [h t]
  have hT₁ : T₁ = a * β := by
    have h6a : 6 * a ≠ 0 := by positivity
    have := (mul_eq_zero.1 h₁).resolve_left h6a
    linarith
  refine ⟨hT₁, ?_⟩
  rw [hT₁] at h₂
  have : 0 ≤ a * (a * (c + β ^ 2) - 2 * T₂) := by nlinarith
  nlinarith [(mul_nonneg_iff_of_pos_left ha).1 this]

/-! ### The unit sphere -/

/-- The unit sphere `{x | ∑ xᵢ² = 1}` of `ℝ^τ` is compact. -/
theorem isCompact_sphere (τ : Type*) [Fintype τ] :
    IsCompact {x : τ → ℝ | ∑ i, x i ^ 2 = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : τ → ℝ)) (r := 1)).subset fun x hx ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, ← abs_one, ← sq_le_sq, one_pow, ← hx]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

/-- Normalizing a nonzero vector: `∑ (xᵢ / ‖x‖)² = 1`. -/
theorem sum_sq_normalize {τ : Type*} [Fintype τ] {x : τ → ℝ} (hx : ∑ i, x i ^ 2 ≠ 0) :
    ∑ i, ((√(∑ j, x j ^ 2))⁻¹ * x i) ^ 2 = 1 := by
  simp only [mul_pow, ← Finset.mul_sum, inv_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j))]
  exact inv_mul_cancel₀ hx

/-- A vector with `∑ xᵢ² = 0` is zero. -/
theorem eq_zero_of_sum_sq_eq_zero {τ : Type*} [Fintype τ] {x : τ → ℝ}
    (hx : ∑ i, x i ^ 2 = 0) (i : τ) : x i = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).1 hx i (Finset.mem_univ i)

/-- `√(∑ xᵢ²) > 0` for a nonzero vector. -/
theorem sqrt_sum_sq_pos {τ : Type*} [Fintype τ] {x : τ → ℝ} (hx : ∑ i, x i ^ 2 ≠ 0) :
    0 < √(∑ i, x i ^ 2) :=
  Real.sqrt_pos.2 <| (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)).lt_of_ne' hx

/-! ### Symmetric tensors and their cubic forms -/

/-- A tensor on `(ℝ^κ)^{⊗3}`, indexed by triples, is symmetric. -/
private def IsSymm3 (T : κ × κ × κ → ℝ) : Prop :=
  ∀ a b c, T (a, b, c) = T (b, a, c) ∧ T (a, b, c) = T (a, c, b)

/-- The trilinear form `T(x, y, w) = ∑ T_{abc} xₐ y_b w_c`. -/
private def tri (T : κ × κ × κ → ℝ) (x y w : κ → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, T (a, b, c) * x a * y b * w c

/-- The tensor `u ⊗ u ⊗ u`. -/
private def cube (u : κ → ℝ) (s : κ × κ × κ) : ℝ := u s.1 * u s.2.1 * u s.2.2

variable {T : κ × κ × κ → ℝ}

private theorem tri_swap₁₂ (hT : IsSymm3 T) (x y w : κ → ℝ) : tri T x y w = tri T y x w := by
  unfold tri
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  rw [(hT j i c).1]
  ring

private theorem tri_swap₂₃ (hT : IsSymm3 T) (x y w : κ → ℝ) : tri T x y w = tri T x w y := by
  unfold tri
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hT a j i).2]
  ring

/-- `p(x + t y) = p(x) + 3 T(x, x, y) t + 3 T(x, y, y) t² + p(y) t³` for `p(x) = T(x, x, x)`. -/
private theorem tri_add_mul (hT : IsSymm3 T) (x y : κ → ℝ) (t : ℝ) :
    tri T (fun i ↦ x i + t * y i) (fun i ↦ x i + t * y i) (fun i ↦ x i + t * y i) =
      tri T x x x + 3 * tri T x x y * t + 3 * tri T x y y * t ^ 2 + tri T y y y * t ^ 3 := by
  have e : tri T (fun i ↦ x i + t * y i) (fun i ↦ x i + t * y i) (fun i ↦ x i + t * y i) =
      tri T x x x + (tri T y x x + tri T x y x + tri T x x y) * t +
        (tri T x y y + tri T y x y + tri T y y x) * t ^ 2 + tri T y y y * t ^ 3 := by
    simp only [tri, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  rw [e, tri_swap₁₂ hT y x x, tri_swap₂₃ hT x y x, tri_swap₁₂ hT y x y, tri_swap₂₃ hT y y x,
    tri_swap₁₂ hT y x y]
  ring

/-- `p(r x) = r³ p(x)`. -/
private theorem tri_mul (x : κ → ℝ) (r : ℝ) :
    tri T (fun i ↦ r * x i) (fun i ↦ r * x i) (fun i ↦ r * x i) = r ^ 3 * tri T x x x := by
  simp only [tri, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Polarization**: a symmetric tensor with `T(x, x, x) = 0` for every `x` is zero. -/
private theorem eq_zero_of_tri_eq_zero (hT : IsSymm3 T) (h : ∀ x, tri T x x x = 0)
    (s : κ × κ × κ) : T s = 0 := by
  classical
  have h1 : ∀ x y, tri T x y y = 0 := fun x y ↦ by
    have e1 := tri_add_mul hT x y 1
    have e2 := tri_add_mul hT x y (-1)
    simp only [h] at e1 e2
    linarith
  have h2 : ∀ x y w, tri T x y w = 0 := fun x y w ↦ by
    have e : tri T x (fun i ↦ y i + w i) (fun i ↦ y i + w i) =
        tri T x y y + tri T x y w + tri T x w y + tri T x w w := by
      simp only [tri, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ by ring
    rw [tri_swap₂₃ hT x w y] at e
    simp only [h1] at e
    linarith
  obtain ⟨a, b, c⟩ := s
  have e : tri T (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = T (a, b, c) := by
    simp [tri, Pi.single_apply]
  rw [← e, h2]


/-- `⟨T, u ⊗ u ⊗ u⟩ = T(u, u, u)`. -/
private theorem sum_mul_cube (T : κ × κ × κ → ℝ) (u : κ → ℝ) :
    ∑ s, T s * cube u s = tri T u u u := by
  simp only [Fintype.sum_prod_type, cube, tri]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

omit [Fintype κ] in
private theorem isSymm3_cube (u : κ → ℝ) : IsSymm3 (cube u) := fun a b c ↦
  ⟨by simp only [cube]; ring, by simp only [cube]; ring⟩

/-- **The maximum of a cubic form on the sphere**: a nonzero symmetric tensor `T` has a unit
vector `u` with `p(u) > 0` and `p(x)² ≤ p(u)² ‖x‖⁶` for every `x`, where `p(x) = T(x, x, x)`. -/
private theorem exists_max_tri (hT : IsSymm3 T) {s₀ : κ × κ × κ} (hs₀ : T s₀ ≠ 0) :
    ∃ u : κ → ℝ, ∑ i, u i ^ 2 = 1 ∧ 0 < tri T u u u ∧
      ∀ x, tri T x x x ^ 2 ≤ tri T u u u ^ 2 * (∑ i, x i ^ 2) ^ 3 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, tri T x x x ≠ 0 := by
    by_contra! h
    exact hs₀ (eq_zero_of_tri_eq_zero hT h s₀)
  have hzero : ∀ x : κ → ℝ, ∑ i, x i ^ 2 = 0 → tri T x x x = 0 := fun x hx ↦ by
    have : x = 0 := funext (eq_zero_of_sum_sq_eq_zero hx)
    simp [this, tri]
  have hx₀' : ∑ i, x₀ i ^ 2 ≠ 0 := fun h ↦ hx₀ (hzero x₀ h)
  have hcont : Continuous fun x : κ → ℝ ↦ tri T x x x := by unfold tri; fun_prop
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere κ).exists_isMaxOn ⟨_, sum_sq_normalize hx₀'⟩
    hcont.continuousOn
  have hunit : ∀ x : κ → ℝ, ∑ i, x i ^ 2 = 1 → |tri T x x x| ≤ tri T u u u := fun x hx ↦ by
    have h1 : tri T x x x ≤ tri T u u u := hmax hx
    have h2 : tri T (fun i ↦ -1 * x i) (fun i ↦ -1 * x i) (fun i ↦ -1 * x i) ≤ tri T u u u :=
      hmax (show ∑ i, (-1 * x i) ^ 2 = 1 by simpa using hx)
    rw [tri_mul] at h2
    rw [abs_le]
    constructor <;> linarith
  -- the normalized vector `x / ‖x‖`
  have hnorm : ∀ x : κ → ℝ, ∑ i, x i ^ 2 ≠ 0 → tri T x x x =
      √(∑ i, x i ^ 2) ^ 3 * tri T (fun i ↦ (√(∑ j, x j ^ 2))⁻¹ * x i)
        (fun i ↦ (√(∑ j, x j ^ 2))⁻¹ * x i) (fun i ↦ (√(∑ j, x j ^ 2))⁻¹ * x i) := by
    intro x hx
    rw [tri_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (sqrt_sum_sq_pos hx).ne', one_pow,
      one_mul]
  refine ⟨u, hu, ?_, fun x ↦ ?_⟩
  · have h := hunit _ (sum_sq_normalize hx₀')
    have hne : tri T (fun i ↦ (√(∑ j, x₀ j ^ 2))⁻¹ * x₀ i) (fun i ↦ (√(∑ j, x₀ j ^ 2))⁻¹ * x₀ i)
        (fun i ↦ (√(∑ j, x₀ j ^ 2))⁻¹ * x₀ i) ≠ 0 := by
      intro h0
      exact hx₀ (by rw [hnorm x₀ hx₀', h0, mul_zero])
    exact (abs_pos.2 hne).trans_le h
  · by_cases hx : ∑ i, x i ^ 2 = 0
    · rw [hzero x hx, hx]
      norm_num
    · have h := hunit _ (sum_sq_normalize hx)
      have hsq : √(∑ i, x i ^ 2) ^ 2 = ∑ i, x i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      rw [hnorm x hx]
      generalize tri T (fun i ↦ (√(∑ j, x j ^ 2))⁻¹ * x i) (fun i ↦ (√(∑ j, x j ^ 2))⁻¹ * x i)
        (fun i ↦ (√(∑ j, x j ^ 2))⁻¹ * x i) = p at h ⊢
      generalize √(∑ i, x i ^ 2) = r at hsq ⊢
      rw [← hsq]
      have hp : p ^ 2 ≤ tri T u u u ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      calc (r ^ 3 * p) ^ 2 = (r ^ 2) ^ 3 * p ^ 2 := by ring
        _ ≤ (r ^ 2) ^ 3 * tri T u u u ^ 2 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by ring

/-- **Optimality conditions at the maximum of a cubic form**: if `p(x)² ≤ a² ‖x‖⁶` for every `x`,
with `a = p(u) > 0` at a unit `u`, then `T(u, u, y) = a ⟨u, y⟩` and
`2 T(u, y, y) ≤ a (‖y‖² + ⟨u, y⟩²)`. -/
private theorem tri_max_conditions (hT : IsSymm3 T) {u : κ → ℝ} (hu : ∑ i, u i ^ 2 = 1)
    (ha : 0 < tri T u u u)
    (hmax : ∀ x, tri T x x x ^ 2 ≤ tri T u u u ^ 2 * (∑ i, x i ^ 2) ^ 3) (y : κ → ℝ) :
    tri T u u y = tri T u u u * (u ⬝ᵥ y) ∧
      2 * tri T u y y ≤ tri T u u u * (∑ i, y i ^ 2 + (u ⬝ᵥ y) ^ 2) := by
  refine cubic_max_conditions (R := tri T y y y) ha fun t ↦ ?_
  have h := hmax (fun i ↦ u i + t * y i)
  have e : ∑ i, (u i + t * y i) ^ 2 = 1 + 2 * (u ⬝ᵥ y) * t + (∑ i, y i ^ 2) * t ^ 2 := by
    have : ∀ i, (u i + t * y i) ^ 2 = u i ^ 2 + 2 * t * (u i * y i) + t ^ 2 * y i ^ 2 :=
      fun i ↦ by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hu, dotProduct]
    ring
  rwa [tri_add_mul hT, e] at h

/-! ### Kernels and their minimal eigenvectors on symmetric tensors -/

/-- The bilinear form `∑_{s, s'} O_{s s'} T_s Y_{s'}` of a kernel `O`. -/
private def kq {τ : Type*} [Fintype τ] (O : τ → τ → ℝ) (T Y : τ → ℝ) : ℝ :=
  ∑ s, ∑ s', O s s' * (T s * Y s')

section Kernel

variable {τ : Type*} [Fintype τ] {O : τ → τ → ℝ}

private theorem kq_comm (hO : ∀ s s', O s s' = O s' s) (T Y : τ → ℝ) : kq O T Y = kq O Y T := by
  unfold kq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hO]; ring

private theorem kq_add_mul (hO : ∀ s s', O s s' = O s' s) (T Y : τ → ℝ) (t : ℝ) :
    kq O (fun s ↦ T s + t * Y s) (fun s ↦ T s + t * Y s) =
      kq O T T + 2 * kq O T Y * t + kq O Y Y * t ^ 2 := by
  have e : kq O (fun s ↦ T s + t * Y s) (fun s ↦ T s + t * Y s) =
      kq O T T + (kq O T Y + kq O Y T) * t + kq O Y Y * t ^ 2 := by
    simp only [kq, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e, kq_comm hO Y T]
  ring

private theorem kq_mul (T : τ → ℝ) (r : ℝ) :
    kq O (fun s ↦ r * T s) (fun s ↦ r * T s) = r ^ 2 * kq O T T := by
  simp only [kq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Kernel

omit [Fintype κ] in
private theorem isClosed_isSymm3 : IsClosed {T : κ × κ × κ → ℝ | IsSymm3 T} := by
  simp only [IsSymm3, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun c ↦
    (isClosed_eq (continuous_apply (a, b, c)) (continuous_apply (b, a, c))).inter
      (isClosed_eq (continuous_apply (a, b, c)) (continuous_apply (a, c, b)))

omit [Fintype κ] in
private theorem IsSymm3.add_mul {Y : κ × κ × κ → ℝ} (hT : IsSymm3 T) (hY : IsSymm3 Y) (t : ℝ) :
    IsSymm3 fun s ↦ T s + t * Y s := fun a b c ↦
  ⟨by simp only [(hT a b c).1, (hY a b c).1], by simp only [(hT a b c).2, (hY a b c).2]⟩

omit [Fintype κ] in
private theorem IsSymm3.mul (hT : IsSymm3 T) (r : ℝ) : IsSymm3 fun s ↦ r * T s := fun a b c ↦
  ⟨by simp only [(hT a b c).1], by simp only [(hT a b c).2]⟩

/-- **A minimal eigenvector on symmetric tensors**: if a symmetric kernel is negative at some
symmetric tensor, a unit symmetric tensor `T₀` and `l < 0` have `⟨O T₀, Y⟩ = l ⟨T₀, Y⟩` for
every symmetric `Y`. -/
private theorem exists_min_eigen {O : κ × κ × κ → κ × κ × κ → ℝ} (hO : ∀ s s', O s s' = O s' s)
    {T₁ : κ × κ × κ → ℝ} (hT₁ : IsSymm3 T₁) (hneg : kq O T₁ T₁ < 0) :
    ∃ T₀, IsSymm3 T₀ ∧ ∑ s, T₀ s ^ 2 = 1 ∧ ∃ l < 0, ∀ Y, IsSymm3 Y →
      kq O T₀ Y = l * ∑ s, T₀ s * Y s := by
  have hT₁0 : ∑ s, T₁ s ^ 2 ≠ 0 := fun h ↦ by
    have : T₁ = 0 := funext (eq_zero_of_sum_sq_eq_zero h)
    simp [this, kq] at hneg
  have hcont : Continuous fun T : κ × κ × κ → ℝ ↦ kq O T T := by unfold kq; fun_prop
  obtain ⟨T₀, ⟨hT₀, hT₀1⟩, hmin⟩ :=
    ((isCompact_sphere _).inter_left isClosed_isSymm3).exists_isMinOn
      ⟨_, hT₁.mul _, sum_sq_normalize hT₁0⟩ hcont.continuousOn
  have hT₀1 : ∑ s, T₀ s ^ 2 = 1 := hT₀1
  -- `l ‖T‖² ≤ ⟨O T, T⟩` for every symmetric `T`
  have hge : ∀ T, IsSymm3 T → kq O T₀ T₀ * ∑ s, T s ^ 2 ≤ kq O T T := fun T hT ↦ by
    by_cases h0 : ∑ s, T s ^ 2 = 0
    · have : T = 0 := funext (eq_zero_of_sum_sq_eq_zero h0)
      simp [this, kq]
    · have h : kq O T₀ T₀ ≤ kq O (fun s ↦ (√(∑ j, T j ^ 2))⁻¹ * T s)
          (fun s ↦ (√(∑ j, T j ^ 2))⁻¹ * T s) := hmin ⟨hT.mul _, sum_sq_normalize h0⟩
      rw [kq_mul, inv_pow, Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _),
        le_inv_mul_iff₀ (lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
        (Ne.symm h0))] at h
      linarith
  refine ⟨T₀, hT₀, hT₀1, kq O T₀ T₀, ?_, fun Y hY ↦ ?_⟩
  · have h := hge T₁ hT₁
    have hpos : 0 < ∑ s, T₁ s ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ sq_nonneg _) (Ne.symm hT₁0)
    nlinarith
  · obtain ⟨h₁, -⟩ := coeff_eq_zero_and_nonneg (g := fun _ ↦ 0) continuous_const
      (e₁ := 2 * (kq O T₀ Y - kq O T₀ T₀ * ∑ s, T₀ s * Y s))
      (e₂ := kq O Y Y - kq O T₀ T₀ * ∑ s, Y s ^ 2) fun t ↦ by
        have h := hge _ (hT₀.add_mul hY t)
        have e : ∑ s, (T₀ s + t * Y s) ^ 2 =
            1 + 2 * (∑ s, T₀ s * Y s) * t + (∑ s, Y s ^ 2) * t ^ 2 := by
          have : ∀ s, (T₀ s + t * Y s) ^ 2 = T₀ s ^ 2 + 2 * t * (T₀ s * Y s) + t ^ 2 * Y s ^ 2 :=
            fun s ↦ by ring
          simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hT₀1]
          ring
        rw [e, kq_add_mul hO] at h
        nlinarith
    linarith

/-- **Positivity of a kernel on symmetric tensors from the cubic maximum**: a symmetric kernel `O`
is nonnegative on symmetric tensors if `⟨O T, u ⊗ u ⊗ u⟩ ≥ 0` whenever `T` is symmetric and `u`
is a unit vector satisfying the optimality conditions of `tri_max_conditions` with
`T(u, u, u) > 0`. -/
private theorem kq_nonneg_of_max {O : κ × κ × κ → κ × κ × κ → ℝ} (hO : ∀ s s', O s s' = O s' s)
    (hpos : ∀ T, IsSymm3 T → ∀ u : κ → ℝ, ∑ i, u i ^ 2 = 1 → 0 < tri T u u u →
      (∀ y, tri T u u y = tri T u u u * (u ⬝ᵥ y)) →
      (∀ y, 2 * tri T u y y ≤ tri T u u u * (∑ i, y i ^ 2 + (u ⬝ᵥ y) ^ 2)) →
      0 ≤ kq O T (cube u))
    (hT : IsSymm3 T) : 0 ≤ kq O T T := by
  by_contra hneg
  obtain ⟨T₀, hT₀, hT₀1, l, hl, hfirst⟩ := exists_min_eigen hO hT (not_le.1 hneg)
  obtain ⟨s₀, hs₀⟩ : ∃ s, T₀ s ≠ 0 := by
    by_contra! h
    simp [h] at hT₀1
  obtain ⟨u, hu, ha, hmax⟩ := exists_max_tri hT₀ hs₀
  have h := hpos T₀ hT₀ u hu ha (fun y ↦ (tri_max_conditions hT₀ hu ha hmax y).1)
    (fun y ↦ (tri_max_conditions hT₀ hu ha hmax y).2)
  rw [hfirst _ (isSymm3_cube u), sum_mul_cube] at h
  nlinarith

/-! ### The kernel of the lift -/

variable [DecidableEq κ]

/-- The kernel of `I ⊗ I ⊗ N - 2 (I ⊗ B ⊗ B)` on triples, with `M4 b b' c c'` in place of
`B_{b b'} B_{c c'}`. -/
private def opO (N : Matrix κ κ ℝ) (M4 : κ → κ → κ → κ → ℝ) (s s' : κ × κ × κ) : ℝ :=
  if s.1 = s'.1 then (if s.2.1 = s'.2.1 then N s.2.2 s'.2.2 else 0) -
    2 * M4 s.2.1 s'.2.1 s.2.2 s'.2.2 else 0

omit [Fintype κ] in
private theorem opO_symm {N : Matrix κ κ ℝ} (hN : N.IsSymm) {M4 : κ → κ → κ → κ → ℝ}
    (hM4 : ∀ b b' c c', M4 b' b c' c = M4 b b' c c') (s s' : κ × κ × κ) :
    opO N M4 s s' = opO N M4 s' s := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := s'
  simp only [opO]
  by_cases h₁ : a = a'
  · subst h₁
    by_cases h₂ : b = b'
    · subst h₂
      simp only [ite_true, hN.apply c c', hM4]
    · simp only [ite_true, h₂, Ne.symm h₂, ite_false, hM4]
  · simp only [h₁, Ne.symm h₁, ite_false]

/-- The bilinear form of `opO` at tensors with values in a commutative ring. -/
private theorem sum_opO {R : Type*} [CommRing R] (φ : ℝ →+* R) (N : Matrix κ κ ℝ)
    (M4 : κ → κ → κ → κ → ℝ) (T Y : κ × κ × κ → R) :
    ∑ s, ∑ s', φ (opO N M4 s s') * (T s * Y s') =
      ∑ a, ∑ b, ∑ c, ∑ c', φ (N c c') * (T (a, b, c) * Y (a, b, c')) -
        2 * ∑ a, ∑ b, ∑ c, ∑ b', ∑ c', φ (M4 b b' c c') * (T (a, b, c) * Y (a, b', c')) := by
  have h : ∀ a b c, ∑ s', φ (opO N M4 (a, b, c) s') * (T (a, b, c) * Y s') =
      ∑ c', φ (N c c') * (T (a, b, c) * Y (a, b, c')) -
        2 * ∑ b', ∑ c', φ (M4 b b' c c') * (T (a, b, c) * Y (a, b', c')) := by
    intro a b c
    simp only [opO, Fintype.sum_prod_type, apply_ite φ, map_zero, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      map_sub, map_mul, map_ofNat, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [Fintype.sum_prod_type, h, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The six permutations of a triple. -/
private def perms (s : κ × κ × κ) : Fin 6 → κ × κ × κ :=
  ![(s.1, s.2.1, s.2.2), (s.1, s.2.2, s.2.1), (s.2.1, s.1, s.2.2), (s.2.1, s.2.2, s.1),
    (s.2.2, s.1, s.2.1), (s.2.2, s.2.1, s.1)]

/-- The symmetrizer `P_sym = (1/6) ∑_π U_π` as a kernel on triples. -/
private noncomputable def symKer (s t : κ × κ × κ) : ℝ := 6⁻¹ * ∑ i, if perms s i = t then 1 else 0

private theorem sum_symKer {R : Type*} [CommRing R] (φ : ℝ →+* R) (v : κ × κ × κ → R)
    (s : κ × κ × κ) : ∑ t, φ (symKer s t) * v t = φ 6⁻¹ * ∑ i, v (perms s i) := by
  simp only [symKer, map_mul, map_sum, apply_ite φ, map_one, map_zero, mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The symmetrization of a tensor is symmetric. -/
private theorem isSymm3_sum_symKer (x : κ × κ × κ → ℝ) :
    IsSymm3 fun s ↦ ∑ t, symKer s t * x t := fun a b c ↦ by
  have h := sum_symKer (RingHom.id ℝ) x
  simp only [RingHom.id_apply] at h
  simp only [h, Fin.sum_univ_six, perms, Matrix.cons_val]
  constructor <;> ring

/-- The monomial `z_a z_b z_c` of a triple. -/
private noncomputable def mono (s : κ × κ × κ) : MvPolynomial κ ℝ := X s.1 * X s.2.1 * X s.2.2

private theorem sum_symKer_mono (s : κ × κ × κ) : ∑ t, C (symKer s t) * mono t = mono s := by
  rw [sum_symKer C mono s]
  simp only [Fin.sum_univ_six, perms, Matrix.cons_val, mono]
  have h6 : (C (6⁻¹ : ℝ) : MvPolynomial κ ℝ) * 6 = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial κ ℝ) 6, ← C_mul, inv_mul_cancel₀ (by norm_num),
      C_1]
  linear_combination (X s.1 * X s.2.1 * X s.2.2) * h6

/-- The kernel `P_sym O P_sym`. -/
private noncomputable def liftKer (O : κ × κ × κ → κ × κ × κ → ℝ) (t t' : κ × κ × κ) : ℝ :=
  ∑ s, ∑ s', symKer s t * O s s' * symKer s' t'

private theorem sum_liftKer {R : Type*} [CommRing R] (φ : ℝ →+* R) (O : κ × κ × κ → κ × κ × κ → ℝ)
    (v : κ × κ × κ → R) :
    ∑ t, ∑ t', φ (liftKer O t t') * (v t * v t') =
      ∑ s, ∑ s', φ (O s s') * ((∑ t, φ (symKer s t) * v t) * ∑ t', φ (symKer s' t') * v t') := by
  have e : ∀ f : κ × κ × κ → κ × κ × κ → κ × κ × κ → κ × κ × κ → R,
      ∑ t, ∑ t', ∑ s, ∑ s', f t t' s s' = ∑ s, ∑ s', ∑ t, ∑ t', f t t' s s' := fun f ↦
    calc ∑ t, ∑ t', ∑ s, ∑ s', f t t' s s' = ∑ t, ∑ s, ∑ t', ∑ s', f t t' s s' :=
          Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
      _ = ∑ s, ∑ t, ∑ t', ∑ s', f t t' s s' := Finset.sum_comm
      _ = ∑ s, ∑ t, ∑ s', ∑ t', f t t' s s' :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  have hL : ∀ t t', φ (liftKer O t t') * (v t * v t') =
      ∑ s, ∑ s', φ (symKer s t) * φ (O s s') * φ (symKer s' t') * (v t * v t') := fun t t' ↦ by
    simp only [liftKer, map_sum, map_mul, Finset.sum_mul]
  have hR : ∀ s s', φ (O s s') * ((∑ t, φ (symKer s t) * v t) * ∑ t', φ (symKer s' t') * v t') =
      ∑ t, ∑ t', φ (symKer s t) * φ (O s s') * φ (symKer s' t') * (v t * v t') := fun s s' ↦ by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ ↦ by ring
  simp only [hL, hR]
  exact e fun t t' s s' ↦ φ (symKer s t) * φ (O s s') * φ (symKer s' t') * (v t * v t')

private theorem liftKer_symm {O : κ × κ × κ → κ × κ × κ → ℝ} (hO : ∀ s s', O s s' = O s' s)
    (t t' : κ × κ × κ) : liftKer O t t' = liftKer O t' t := by
  unfold liftKer
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by rw [hO]; ring

/-- `P_sym O P_sym ≥ 0` when `O` is nonnegative on symmetric tensors. -/
private theorem sum_liftKer_nonneg {O : κ × κ × κ → κ × κ × κ → ℝ}
    (hO : ∀ T, IsSymm3 T → 0 ≤ kq O T T) (x : κ × κ × κ → ℝ) :
    0 ≤ ∑ t, ∑ t', liftKer O t t' * (x t * x t') := by
  have h := sum_liftKer (RingHom.id ℝ) O x
  simp only [RingHom.id_apply] at h
  rw [h]
  exact hO _ (isSymm3_sum_symKer x)

/-- The quadratic form of `opO` at `z^{⊗3}`: `s² zᵀ N z - 2 s ∑ M4 z z z z`. -/
private theorem sum_opO_mono (N : Matrix κ κ ℝ) (M4 : κ → κ → κ → κ → ℝ) :
    ∑ s, ∑ s', C (opO N M4 s s') * (mono s * mono s') =
      (∑ i, X i ^ 2) ^ 2 * quadForm N - 2 * (∑ i, X i ^ 2) *
        ∑ a, ∑ b, ∑ c, ∑ d, C (M4 a b c d) * X a * X b * X c * X d := by
  rw [sum_opO C]
  congr 1
  · have e : (∑ i, X i ^ 2) ^ 2 * quadForm N =
        ∑ a, ∑ b, ∑ c, ∑ c', X a ^ 2 * X b ^ 2 * (C (N c c') * X c * X c') := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [quadForm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
    rw [e]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ by simp only [mono]; ring
  · rw [mul_assoc]
    congr 1
    have e : (∑ i, X i ^ 2) * ∑ a, ∑ b, ∑ c, ∑ d, C (M4 a b c d) * X a * X b * X c * X d =
        ∑ a, ∑ b, ∑ b', ∑ c, ∑ c', X a ^ 2 * (C (M4 b b' c c') * X b * X b' * X c * X c') := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
    rw [e]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun c' _ ↦ by simp only [mono]; ring

end GramLift

variable {B : Ω → Matrix κ κ ℝ} {P : Measure Ω}

/-! ### Integrability -/

namespace GramLift

section Integrability

variable (hB : IsSqIntegrableSymm B P)
include hB

omit [Fintype κ] in
/-- Products of two entries are integrable. -/
theorem integrable_mul_entry (a b c d : κ) : Integrable (fun ω ↦ B ω a b * B ω c d) P :=
  (hB.memLp a b).integrable_mul (hB.memLp c d)

/-- The coordinates of `B x` are square integrable. -/
theorem memLp_mulVec (x : κ → ℝ) (a : κ) : MemLp (fun ω ↦ (B ω *ᵥ x) a) 2 P :=
  memLp_finsetSum _ fun b _ ↦ (hB.memLp a b).mul_const (x b)

/-- `⟨y, B x⟩` is square integrable. -/
theorem memLp_dotProduct_mulVec (x y : κ → ℝ) : MemLp (fun ω ↦ y ⬝ᵥ (B ω *ᵥ x)) 2 P :=
  memLp_finsetSum _ fun a _ ↦ (memLp_mulVec hB x a).const_mul (y a)

/-- `∫ ∑ f a b c d Bₐ_b B_cd = ∑ f a b c d E[Bₐ_b B_cd]`. -/
theorem integral_sum_mul_entry (f : κ → κ → κ → κ → ℝ) :
    ∫ ω, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d * (B ω a b * B ω c d) ∂P =
      ∑ a, ∑ b, ∑ c, ∑ d, f a b c d * ∫ ω, B ω a b * B ω c d ∂P := by
  have h4 : ∀ a b c d, Integrable (fun ω ↦ f a b c d * (B ω a b * B ω c d)) P :=
    fun a b c d ↦ (integrable_mul_entry hB a b c d).const_mul _
  have h3 : ∀ a b c, Integrable (fun ω ↦ ∑ d, f a b c d * (B ω a b * B ω c d)) P :=
    fun a b c ↦ integrable_finsetSum _ fun d _ ↦ h4 a b c d
  have h2 : ∀ a b, Integrable (fun ω ↦ ∑ c, ∑ d, f a b c d * (B ω a b * B ω c d)) P :=
    fun a b ↦ integrable_finsetSum _ fun c _ ↦ h3 a b c
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ h2 a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ h2 a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦ h3 a b c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_finsetSum _ fun d _ ↦ h4 a b c d]
  exact Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _

omit hB in
/-- For symmetric `M`, `xᵀ M² x = ‖M x‖²`. -/
theorem dotProduct_mul_mulVec {M : Matrix κ κ ℝ} (hM : M.IsSymm) (x : κ → ℝ) :
    x ⬝ᵥ ((M * M) *ᵥ x) = ∑ a, (M *ᵥ x) a ^ 2 := by
  have h : x ᵥ* M = M *ᵥ x := by
    conv_lhs => rw [← hM.eq]
    exact vecMul_transpose M x
  rw [← mulVec_mulVec, dotProduct_mulVec, h, dotProduct]
  exact Finset.sum_congr rfl fun a _ ↦ (sq _).symm

/-- `‖B x‖²` is integrable. -/
theorem integrable_sq_norm_mulVec (x : κ → ℝ) :
    Integrable (fun ω ↦ ∑ a, (B ω *ᵥ x) a ^ 2) P :=
  integrable_finsetSum _ fun a _ ↦ by
    simp only [sq]
    exact (memLp_mulVec hB x a).integrable_mul (memLp_mulVec hB x a)

/-- `⟨x, B x⟩²` is integrable. -/
theorem integrable_dotProduct_mulVec_sq (x : κ → ℝ) :
    Integrable (fun ω ↦ (x ⬝ᵥ (B ω *ᵥ x)) ^ 2) P := by
  simp only [sq]
  exact (memLp_dotProduct_mulVec hB x x).integrable_mul (memLp_dotProduct_mulVec hB x x)

/-- The integrand of `g` is `‖B x‖² - ⟨x, B x⟩²`. -/
theorem gFun_eq (x : κ → ℝ) :
    gFun B P x = ∫ ω, ((∑ a, (B ω *ᵥ x) a ^ 2) - (x ⬝ᵥ (B ω *ᵥ x)) ^ 2) ∂P := by
  simp only [gFun, dotProduct_mul_mulVec (hB.isSymm _)]

/-- `g(x) = E ‖B x‖² - E ⟨x, B x⟩²`. -/
theorem gFun_eq_sub (x : κ → ℝ) :
    gFun B P x = ∫ ω, ∑ a, (B ω *ᵥ x) a ^ 2 ∂P - ∫ ω, (x ⬝ᵥ (B ω *ᵥ x)) ^ 2 ∂P := by
  rw [gFun_eq hB, integral_sub (integrable_sq_norm_mulVec hB x)
    (integrable_dotProduct_mulVec_sq hB x)]

end Integrability

/-! ### Linear functionals at quadratic forms -/

omit [Fintype κ] in
/-- `Λ (C r p) = r Λ p` for a linear `Λ`. -/
theorem linear_C_mul (Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) (r : ℝ) (p : MvPolynomial κ ℝ) :
    Λ (C r * p) = r * Λ p := by
  rw [C_mul', map_smul, smul_eq_mul]

/-- `Λ (zᵀ M z) = ∑ M_{ab} Λ (z_a z_b)`. -/
theorem linear_quadForm (Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) (M : Matrix κ κ ℝ) :
    Λ (quadForm M) = ∑ a, ∑ b, M a b * Λ (X a * X b) := by
  simp only [quadForm, map_sum, mul_assoc, linear_C_mul]

/-- `Λ ((zᵀ M z)²) = ∑ M_{ab} M_{cd} Λ (z_a z_b z_c z_d)`. -/
theorem linear_quadForm_sq (Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) (M : Matrix κ κ ℝ) :
    Λ (quadForm M ^ 2) = ∑ a, ∑ b, ∑ c, ∑ d, Λ (X a * X b * X c * X d) * (M a b * M c d) := by
  have e : quadForm M ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ d, C (M a b * M c d) * (X a * X b * X c * X d) := by
    rw [sq, quadForm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun d _ ↦ by rw [C_mul]; ring
  rw [e]
  simp only [map_sum, linear_C_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ mul_comm _ _

/-- `Λ (E (zᵀ B z)²) = ∑ E[B_{ab} B_{cd}] Λ (z_a z_b z_c z_d)`. -/
theorem linear_quartMean (Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) (B : Ω → Matrix κ κ ℝ)
    (P : Measure Ω) : Λ (quartMean B P) =
      ∑ a, ∑ b, ∑ c, ∑ d, Λ (X a * X b * X c * X d) * ∫ ω, B ω a b * B ω c d ∂P := by
  simp only [quartMean, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show ∀ r : ℝ, C r * X a * X b * X c * X d = C r * (X a * X b * X c * X d) by
    intro r; ring, linear_C_mul, mul_comm]

/-- For symmetric `M`, `zᵀ M² z = ∑_c ⟨M_c, z⟩²`. -/
theorem quadForm_mul_self {M : Matrix κ κ ℝ} (hM : M.IsSymm) :
    quadForm (M * M) = ∑ c, linForm (M c) ^ 2 := by
  have e : ∀ c, linForm (M c) ^ 2 = ∑ a, ∑ b, C (M c a) * X a * (C (M c b) * X b) :=
    fun c ↦ by rw [sq, linForm, Finset.sum_mul_sum]
  unfold quadForm
  rw [Finset.sum_congr rfl fun c _ ↦ e c]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hM.apply a c, C_mul]
  ring

/-- `zᵀ M z = ∑_c z_c ⟨M_c, z⟩`. -/
theorem quadForm_eq_sum_mul_linForm (M : Matrix κ κ ℝ) :
    quadForm M = ∑ c, X c * linForm (M c) := by
  simp only [quadForm, linForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Lagrange's identity**: `‖z‖² zᵀ M² z - (zᵀ M z)²` is a sum of squares for symmetric `M`. -/
theorem isSumSq_sum_X_sq_mul_sub {M : Matrix κ κ ℝ} (hM : M.IsSymm) :
    IsSumSq ((∑ i, X i ^ 2) * quadForm (M * M) - quadForm M ^ 2) := by
  rw [quadForm_mul_self hM, quadForm_eq_sum_mul_linForm]
  exact isSumSq_lagrange Finset.univ X fun c ↦ linForm (M c)

/-- `E (zᵀ B z)²` has degree at most `4`. -/
theorem totalDegree_quartMean_le (B : Ω → Matrix κ κ ℝ) (P : Measure Ω) :
    (quartMean B P).totalDegree ≤ 4 :=
  totalDegree_finsetSum_le fun a _ ↦ totalDegree_finsetSum_le fun b _ ↦
    totalDegree_finsetSum_le fun c _ ↦ totalDegree_finsetSum_le fun d _ ↦
      totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le
        (totalDegree_mul_le_of_le (totalDegree_C _).le (totalDegree_X a).le)
        (totalDegree_X b).le) (totalDegree_X c).le) (totalDegree_X d).le

/-- On the sphere, `L (zᵀ M² z - (zᵀ M z)²) ≥ 0` for symmetric `M`, in degree at least `4`. -/
theorem apply_quadForm_mul_self_sub_nonneg {ℓ : ℕ} {L : PseudoExpectation κ ℓ}
    (hL : L.Satisfies (sphereSystem κ)) (hℓ : 4 ≤ ℓ) {M : Matrix κ κ ℝ} (hM : M.IsSymm) :
    0 ≤ L (quadForm (M * M) - quadForm M ^ 2) := by
  have h0 : L (quadForm (M * M) * (∑ i, X i ^ 2 - 1)) = 0 :=
    PseudoExpectation.apply_mul_sum_X_sq_sub_one hL
      (by have := totalDegree_quadForm_le (M * M); omega)
  have hdeg : ((∑ i, X i ^ 2) * quadForm (M * M) - quadForm M ^ 2).totalDegree ≤ ℓ :=
    (totalDegree_sub_le_of_le (totalDegree_mul_le_of_le totalDegree_sum_X_sq_le
      (totalDegree_quadForm_le _)) (totalDegree_pow_le_of_le 2 (totalDegree_quadForm_le _))).trans
      (by omega)
  have hpos := L.nonneg_of_isSumSq (isSumSq_sum_X_sq_mul_sub hM) hdeg
  have e : quadForm (M * M) - quadForm M ^ 2 =
      ((∑ i, X i ^ 2) * quadForm (M * M) - quadForm M ^ 2) -
        quadForm (M * M) * (∑ i, X i ^ 2 - 1) := by ring
  rw [e, map_sub, h0, sub_zero]
  exact hpos

/-- `L (‖z‖²) = 1` on the sphere, in degree at least `2`. -/
theorem apply_sum_X_sq {ℓ : ℕ} {L : PseudoExpectation κ ℓ} (hL : L.Satisfies (sphereSystem κ))
    (hℓ : 2 ≤ ℓ) : L (∑ i, X i ^ 2) = 1 := by
  have h := PseudoExpectation.apply_mul_sum_X_sq_sub_one hL (r := 1) (by simpa using hℓ)
  rw [one_mul, map_sub, PseudoExpectation.map_one, sub_eq_zero] at h
  exact h

omit [Fintype κ] in
/-- Evaluation at `x`, as a linear map. -/
theorem aeval_toLinearMap_apply (x : κ → ℝ) (p : MvPolynomial κ ℝ) :
    (aeval x).toLinearMap p = eval x p := rfl

/-! ### Expectations -/

section Expectation

variable (hB : IsSqIntegrableSymm B P)
include hB

/-- The entries of `B²` are integrable. -/
theorem integrable_mul_apply (a b : κ) : Integrable (fun ω ↦ (B ω * B ω) a b) P := by
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun c _ ↦ integrable_mul_entry hB a c c b

/-- `E Λ (zᵀ B² z) = Λ (zᵀ Γ z)` for a linear `Λ`. -/
theorem integral_linear_quadForm_mul (Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) :
    ∫ ω, Λ (quadForm (B ω * B ω)) ∂P = Λ (quadForm (sqMean B P)) := by
  simp only [linear_quadForm]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (integrable_mul_apply hB a b).mul_const _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ (integrable_mul_apply hB a b).mul_const _]
  exact Finset.sum_congr rfl fun b _ ↦ integral_mul_const _ _

/-- `Λ (zᵀ B² z)` is integrable for a linear `Λ`. -/
theorem integrable_linear_quadForm_mul (Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) :
    Integrable (fun ω ↦ Λ (quadForm (B ω * B ω))) P := by
  simp only [linear_quadForm]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (integrable_mul_apply hB a b).mul_const _

/-- `E Λ ((zᵀ B z)²) = Λ (E (zᵀ B z)²)` for a linear `Λ`. -/
theorem integral_linear_quadForm_sq (Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) :
    ∫ ω, Λ (quadForm (B ω) ^ 2) ∂P = Λ (quartMean B P) := by
  simp only [linear_quadForm_sq, linear_quartMean]
  exact integral_sum_mul_entry hB _

/-- `Λ ((zᵀ B z)²)` is integrable for a linear `Λ`. -/
theorem integrable_linear_quadForm_sq (Λ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) :
    Integrable (fun ω ↦ Λ (quadForm (B ω) ^ 2)) P := by
  simp only [linear_quadForm_sq]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
      (integrable_mul_entry hB a b c d).const_mul _

/-- `Γ = E B²` is symmetric. -/
theorem isSymm_sqMean : (sqMean B P).IsSymm := Matrix.IsSymm.ext fun a b ↦ by
  change ∫ ω, (B ω * B ω) b a ∂P = ∫ ω, (B ω * B ω) a b ∂P
  congr 1
  funext ω
  rw [← Matrix.transpose_apply (B ω * B ω) a b, Matrix.transpose_mul, (hB.isSymm ω).eq]

/-- `xᵀ Γ x = E ‖B x‖²`. -/
theorem dotProduct_sqMean_mulVec (x : κ → ℝ) :
    x ⬝ᵥ (sqMean B P *ᵥ x) = ∫ ω, ∑ a, (B ω *ᵥ x) a ^ 2 ∂P := by
  have h := integral_linear_quadForm_mul hB (aeval x).toLinearMap
  simp only [aeval_toLinearMap_apply, eval_quadForm] at h
  rw [← h]
  congr 1
  funext ω
  exact dotProduct_mul_mulVec (hB.isSymm ω) x

/-- `(B u)_b (B u)_c` is integrable. -/
theorem integrable_mulVec_mul (u : κ → ℝ) (b c : κ) :
    Integrable (fun ω ↦ (B ω *ᵥ u) b * (B ω *ᵥ u) c) P :=
  (memLp_mulVec hB u b).integrable_mul (memLp_mulVec hB u c)

/-- `E (B u)_b (B u)_c = ∑ E[B_{b b'} B_{c c'}] u_{b'} u_{c'}`. -/
theorem integral_mulVec_mul (u : κ → ℝ) (b c : κ) :
    ∫ ω, (B ω *ᵥ u) b * (B ω *ᵥ u) c ∂P =
      ∑ b', ∑ c', (∫ ω, B ω b b' * B ω c c' ∂P) * (u b' * u c') := by
  have e : ∀ ω, (B ω *ᵥ u) b * (B ω *ᵥ u) c =
      ∑ b', ∑ c', (B ω b b' * B ω c c') * (u b' * u c') := fun ω ↦ by
    simp only [mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun b' _ ↦ integrable_finsetSum _ fun c' _ ↦
    (integrable_mul_entry hB _ _ _ _).mul_const _]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [integral_finsetSum _ fun c' _ ↦ (integrable_mul_entry hB _ _ _ _).mul_const _]
  exact Finset.sum_congr rfl fun c' _ ↦ integral_mul_const _ _

omit hB in
private theorem tri_eq_sum (T : κ × κ × κ → ℝ) (u y : κ → ℝ) :
    tri T u y y = ∑ a, ∑ b, ∑ c, T (a, b, c) * u a * (y b * y c) := by
  simp only [tri, mul_assoc]

private theorem integrable_tri (T : κ × κ × κ → ℝ) (u : κ → ℝ) :
    Integrable (fun ω ↦ tri T u (B ω *ᵥ u) (B ω *ᵥ u)) P := by
  simp only [tri_eq_sum]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ (integrable_mulVec_mul hB u b c).const_mul _

/-- `E T(u, B u, B u) = ∑ T_{abc} u_a E (B u)_b (B u)_c`. -/
private theorem integral_tri (T : κ × κ × κ → ℝ) (u : κ → ℝ) :
    ∫ ω, tri T u (B ω *ᵥ u) (B ω *ᵥ u) ∂P =
      ∑ a, ∑ b, ∑ c, T (a, b, c) * u a * ∫ ω, (B ω *ᵥ u) b * (B ω *ᵥ u) c ∂P := by
  simp only [tri_eq_sum]
  have h3 : ∀ a b c, Integrable
      (fun ω ↦ T (a, b, c) * u a * ((B ω *ᵥ u) b * (B ω *ᵥ u) c)) P :=
    fun a b c ↦ (integrable_mulVec_mul hB u b c).const_mul _
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ h3 a b c]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦ h3 a b c]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦ h3 a b c]
  exact Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _

section Decidable

variable [DecidableEq κ]

/-- `⟨O T, u ⊗ u ⊗ u⟩ = T(u, u, N u) - 2 E T(u, B u, B u)` for the kernel of the lift. -/
private theorem kq_opO_cube (N : Matrix κ κ ℝ) (T : κ × κ × κ → ℝ) (u : κ → ℝ) :
    kq (opO N fun a b c d ↦ ∫ ω, B ω a b * B ω c d ∂P) T (cube u) =
      tri T u u (N *ᵥ u) - 2 * ∫ ω, tri T u (B ω *ᵥ u) (B ω *ᵥ u) ∂P := by
  have h := sum_opO (RingHom.id ℝ) N (fun a b c d ↦ ∫ ω, B ω a b * B ω c d ∂P) T (cube u)
  simp only [RingHom.id_apply] at h
  rw [kq, h, integral_tri hB]
  congr 1
  · simp only [tri, cube, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring
  · congr 1
    simp only [integral_mulVec_mul hB, Finset.mul_sum, cube]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b' _ ↦
        Finset.sum_congr rfl fun c' _ ↦ by ring

/-- **The key inequality**: at a maximizer `u` of the cubic form of `T`,
`⟨O T, u ⊗ u ⊗ u⟩ ≥ T(u, u, u) (g(u) - uᵀ J u) ≥ 0`. -/
private theorem kq_opO_cube_nonneg {J : Matrix κ κ ℝ}
    (hJ : ∀ u : κ → ℝ, ∑ a, u a ^ 2 = 1 → u ⬝ᵥ (J *ᵥ u) ≤ gFun B P u)
    {T : κ × κ × κ → ℝ} {u : κ → ℝ} (hu : ∑ i, u i ^ 2 = 1) (ha : 0 < tri T u u u)
    (h₁ : ∀ y, tri T u u y = tri T u u u * (u ⬝ᵥ y))
    (h₂ : ∀ y, 2 * tri T u y y ≤ tri T u u u * (∑ i, y i ^ 2 + (u ⬝ᵥ y) ^ 2)) :
    0 ≤ kq (opO ((2 : ℝ) • sqMean B P - J) fun a b c d ↦ ∫ ω, B ω a b * B ω c d ∂P)
      T (cube u) := by
  rw [kq_opO_cube hB, h₁, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_sqMean_mulVec hB]
  have hint : 2 * ∫ ω, tri T u (B ω *ᵥ u) (B ω *ᵥ u) ∂P ≤ tri T u u u *
      (∫ ω, ∑ i, (B ω *ᵥ u) i ^ 2 ∂P + ∫ ω, (u ⬝ᵥ (B ω *ᵥ u)) ^ 2 ∂P) := by
    rw [← integral_const_mul, ← integral_add (integrable_sq_norm_mulVec hB u)
      (integrable_dotProduct_mulVec_sq hB u), ← integral_const_mul]
    exact integral_mono ((integrable_tri hB T u).const_mul 2)
      (((integrable_sq_norm_mulVec hB u).add (integrable_dotProduct_mulVec_sq hB u)).const_mul _)
      fun ω ↦ h₂ _
  have hg := gFun_eq_sub hB u
  have hJu := hJ u hu
  nlinarith [mul_nonneg ha.le (sub_nonneg.2 hJu)]

end Decidable

/-- **The Gram lift for symmetric `J`**: the sum of squares
`σ = (z^{⊗3})ᵀ P_sym O P_sym z^{⊗3} = ‖z‖⁴ zᵀ (2Γ - J) z - 2 ‖z‖² E (zᵀ B z)²`. -/
theorem exists_isSumSq_eq {J : Matrix κ κ ℝ} (hJs : J.IsSymm)
    (hJ : ∀ u : κ → ℝ, ∑ a, u a ^ 2 = 1 → u ⬝ᵥ (J *ᵥ u) ≤ gFun B P u) :
    ∃ σ : MvPolynomial κ ℝ, IsSumSq σ ∧ σ.totalDegree ≤ 6 ∧
      σ = (∑ i, X i ^ 2) ^ 2 * quadForm ((2 : ℝ) • sqMean B P - J) -
        2 * (∑ i, X i ^ 2) * quartMean B P := by
  classical
  set O := opO ((2 : ℝ) • sqMean B P - J) fun a b c d ↦ ∫ ω, B ω a b * B ω c d ∂P
  have hO : ∀ s s', O s s' = O s' s := opO_symm (((isSymm_sqMean hB).smul 2).sub hJs)
    fun b b' c c' ↦ by
      congr 1
      funext ω
      rw [(hB.isSymm ω).apply b b', (hB.isSymm ω).apply c c']
  have hpos : ∀ T, IsSymm3 T → 0 ≤ kq O T T := fun T hT ↦
    kq_nonneg_of_max hO (fun _ _ _ hu ha h₁ h₂ ↦ kq_opO_cube_nonneg hB hJ hu ha h₁ h₂) hT
  have hmono : ∀ t : κ × κ × κ, (mono t).totalDegree ≤ 3 := fun t ↦
    totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_X _).le
      (totalDegree_X _).le) (totalDegree_X _).le
  refine ⟨∑ t, ∑ t', C (liftKer O t t') * (mono t * mono t'),
    isSumSq_kernel (liftKer_symm hO) (sum_liftKer_nonneg hpos) mono,
    totalDegree_finsetSum_le fun t _ ↦ totalDegree_finsetSum_le fun t' _ ↦
      (totalDegree_C_mul_le _ _).trans (totalDegree_mul_le_of_le (hmono t) (hmono t')), ?_⟩
  rw [sum_liftKer C]
  simp only [sum_symKer_mono]
  exact sum_opO_mono _ _

end Expectation

end GramLift

open GramLift

omit [Fintype κ] in
/-- The symmetric part of a random matrix with square-integrable entries. -/
theorem isSqIntegrableSymm_symmPart {H : Ω → Matrix κ κ ℝ}
    (hH : ∀ a b, MemLp (fun ω ↦ H ω a b) 2 P) :
    IsSqIntegrableSymm (fun ω ↦ symmPart (H ω)) P := by
  refine ⟨fun ω ↦ isSymm_symmPart _, fun a b ↦ ?_⟩
  simp only [symmPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  exact ((hH a b).add (hH b a)).const_mul _

/-- `g` has degree at most `4`. -/
theorem totalDegree_gPoly_le (B : Ω → Matrix κ κ ℝ) (P : Measure Ω) :
    (gPoly B P).totalDegree ≤ 4 :=
  (totalDegree_sub_le_of_le (m := 4) ((totalDegree_quadForm_le _).trans (by norm_num))
    (totalDegree_quartMean_le B P)).trans (by norm_num)

/-- The polynomial `g` evaluates to the function `g`. -/
theorem eval_gPoly (hB : IsSqIntegrableSymm B P) (x : κ → ℝ) : eval x (gPoly B P) = gFun B P x := by
  have h1 := integral_linear_quadForm_mul hB (aeval x).toLinearMap
  have h2 := integral_linear_quadForm_sq hB (aeval x).toLinearMap
  have i1 := integrable_linear_quadForm_mul hB (aeval x).toLinearMap
  have i2 := integrable_linear_quadForm_sq hB (aeval x).toLinearMap
  simp only [aeval_toLinearMap_apply, eval_pow, eval_quadForm] at h1 h2 i1 i2
  rw [gPoly, map_sub, eval_quadForm, ← h1, ← h2, gFun, integral_sub i1 i2]

/-- `0 ≤ g(u)` for unit `u`. -/
theorem gFun_nonneg (hB : IsSqIntegrableSymm B P) {u : κ → ℝ} (hu : ∑ a, u a ^ 2 = 1) :
    0 ≤ gFun B P u := by
  rw [gFun_eq hB]
  refine integral_nonneg fun ω ↦ sub_nonneg.2 ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (B ω *ᵥ u)
  rwa [hu, one_mul] at h

/-- `g(u) ≤ K²` for unit `u`, when `E B² ≤ K² I`. -/
theorem gFun_le (hB : IsSqIntegrableSymm B P) {K : ℝ} (hK : SqMeanLE B P K) {u : κ → ℝ}
    (hu : ∑ a, u a ^ 2 = 1) : gFun B P u ≤ K ^ 2 := by
  rw [gFun_eq_sub hB]
  have h1 := hK u
  rw [hu, mul_one] at h1
  have h2 : 0 ≤ ∫ ω, (u ⬝ᵥ (B ω *ᵥ u)) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- **The local Gram lift**: if `uᵀ J u ≤ g(u)` for every unit `u`, then
`2 g - zᵀ J z = σ + (‖z‖² - 1)(2 E (zᵀ B z)² - (‖z‖² + 1) zᵀ (2 E B² - J) z)` for a sum of squares
`σ` of degree at most `6`. -/
theorem exists_isSumSq_two_mul_gPoly_sub (hB : IsSqIntegrableSymm B P) {J : Matrix κ κ ℝ}
    (hJ : ∀ u : κ → ℝ, ∑ a, u a ^ 2 = 1 → u ⬝ᵥ (J *ᵥ u) ≤ gFun B P u) :
    ∃ σ : MvPolynomial κ ℝ, IsSumSq σ ∧ σ.totalDegree ≤ 6 ∧
      C 2 * gPoly B P - quadForm J = σ + (∑ a, X a ^ 2 - 1) *
        (C 2 * quartMean B P - (∑ a, X a ^ 2 + 1) * quadForm ((2 : ℝ) • sqMean B P - J)) := by
  classical
  have hJs : ∀ u : κ → ℝ, ∑ a, u a ^ 2 = 1 → u ⬝ᵥ (symmPart J *ᵥ u) ≤ gFun B P u :=
    fun u hu ↦ by
      rw [← eval_quadForm, quadForm_symmPart, eval_quadForm]
      exact hJ u hu
  obtain ⟨σ, hσ, hdeg, he⟩ := exists_isSumSq_eq hB (isSymm_symmPart J) hJs
  refine ⟨σ, hσ, hdeg, ?_⟩
  rw [he, quadForm_sub, quadForm_sub, quadForm_smul, quadForm_symmPart, gPoly,
    show (C 2 : MvPolynomial κ ℝ) = 2 from map_ofNat C 2]
  ring

end Conditioning

namespace PseudoExpectation

open Conditioning Conditioning.GramLift

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ] {B : Ω → Matrix κ κ ℝ}
  {P : Measure Ω} {ℓ : ℕ} (L : PseudoExpectation κ ℓ)

/-- Exchanging `L` with the expectation: `E L (zᵀ B² z - (zᵀ B z)²) = L g`. -/
theorem integral_apply_eq_apply_gPoly (hB : IsSqIntegrableSymm B P) :
    ∫ ω, L (quadForm (B ω * B ω) - quadForm (B ω) ^ 2) ∂P = L (gPoly B P) := by
  have h1 := integral_linear_quadForm_mul hB L.toLinearMap
  have h2 := integral_linear_quadForm_sq hB L.toLinearMap
  have i1 := integrable_linear_quadForm_mul hB L.toLinearMap
  have i2 := integrable_linear_quadForm_sq hB L.toLinearMap
  simp only [coe_toLinearMap] at h1 h2 i1 i2
  simp only [map_sub]
  rw [integral_sub i1 i2, h1, h2, gPoly, map_sub]

/-- `L g ≥ 0` on the sphere, in degree at least `4`. -/
theorem apply_gPoly_nonneg (hB : IsSqIntegrableSymm B P) (hℓ : 4 ≤ ℓ)
    (hL : L.Satisfies (sphereSystem κ)) : 0 ≤ L (gPoly B P) := by
  rw [← integral_apply_eq_apply_gPoly L hB]
  exact integral_nonneg fun ω ↦ apply_quadForm_mul_self_sub_nonneg hL hℓ (hB.isSymm ω)

/-- `L g ≤ K²` on the sphere, in degree at least `4`, when `E B² ≤ K² I`. -/
theorem apply_gPoly_le (hB : IsSqIntegrableSymm B P) {K : ℝ} (hK : SqMeanLE B P K) (hℓ : 4 ≤ ℓ)
    (hL : L.Satisfies (sphereSystem κ)) : L (gPoly B P) ≤ K ^ 2 := by
  classical
  -- `L (E (zᵀ B z)²) ≥ 0`
  have hW : 0 ≤ L (quartMean B P) := by
    have h := integral_linear_quadForm_sq hB L.toLinearMap
    simp only [coe_toLinearMap] at h
    rw [← h]
    refine integral_nonneg fun ω ↦ ?_
    rw [sq]
    exact L.map_mul_self_nonneg (by have := totalDegree_quadForm_le (B ω); omega)
  -- `K² I - Γ ≥ 0`
  have hpsd : (K ^ 2 • (1 : Matrix κ κ ℝ) - sqMean B P).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun a b ↦ ?_) fun x ↦ ?_
    · have h := (isSymm_sqMean hB).apply a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab, h]
    · rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_sqMean_mulVec hB, smul_eq_mul, sub_nonneg]
      simpa [dotProduct, ← sq] using hK x
  have h1 := L.nonneg_of_isSumSq (isSumSq_quadForm hpsd)
    ((totalDegree_quadForm_le _).trans (by omega))
  rw [quadForm_sub, quadForm_smul, quadForm_one, map_sub, map_C_mul,
    apply_sum_X_sq hL (by omega), mul_one] at h1
  rw [gPoly, map_sub]
  linarith

/-- **The local Gram lift**: if `uᵀ J u ≤ g(u)` for every unit `u`, every sphere
pseudo-expectation of degree at least `6` has `L (zᵀ J z) ≤ 2 L g`. -/
theorem apply_quadForm_le_two_mul_gPoly (hB : IsSqIntegrableSymm B P) {J : Matrix κ κ ℝ}
    (hJ : ∀ u : κ → ℝ, ∑ a, u a ^ 2 = 1 → u ⬝ᵥ (J *ᵥ u) ≤ gFun B P u) (hℓ : 6 ≤ ℓ)
    (hL : L.Satisfies (sphereSystem κ)) : L (quadForm J) ≤ 2 * L (gPoly B P) := by
  obtain ⟨σ, hσ, hdeg, he⟩ := exists_isSumSq_two_mul_gPoly_sub hB hJ
  have h1 : 0 ≤ L σ := L.nonneg_of_isSumSq hσ (hdeg.trans hℓ)
  have hR : (C 2 * quartMean B P - (∑ a, X a ^ 2 + 1) *
      quadForm ((2 : ℝ) • sqMean B P - J)).totalDegree + 2 ≤ ℓ := by
    have h := (totalDegree_sub_le_of_le ((totalDegree_C_mul_le (2 : ℝ) _).trans
      (totalDegree_quartMean_le B P)) (totalDegree_mul_le_of_le
        (totalDegree_add_le_of_le totalDegree_sum_X_sq_le (totalDegree_one.le))
        (totalDegree_quadForm_le ((2 : ℝ) • sqMean B P - J)))).trans
      (show max 4 (max 2 0 + 2) ≤ 4 by norm_num)
    omega
  have h2 := apply_mul_sum_X_sq_sub_one hL hR
  have h3 := congrArg L he
  rw [map_sub, map_C_mul, map_add, mul_comm (∑ a, X a ^ 2 - 1), h2] at h3
  linarith

end PseudoExpectation

end SoS
