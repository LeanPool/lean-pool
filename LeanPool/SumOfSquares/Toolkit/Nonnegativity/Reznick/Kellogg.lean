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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.ComputeDegree

/-!
# Derivatives of forms on the unit sphere

* **Szegő's inequality for binary forms** (`SoS.Reznick.szego`): if a binary form `φ` of degree
  `k` has `|φ(cos θ, sin θ)| ≤ M` for every `θ`, then `k² φ(1, 0)² + (∂₂φ(1, 0))² ≤ k² M²`.
* **Kellogg's inequality** (`SoS.Reznick.abs_eval_pderiv_le`): a form `f` of degree `k` with
  `|f| ≤ M` on the unit sphere has `|∂ᵢ f| ≤ k M` there.
* **Iterated Laplacians** (`SoS.Reznick.abs_eval_lap_pow_le`): then `|Δ^ℓ f| ≤ n^ℓ (k)_{2ℓ} M` on
  the unit sphere, `n = |ι|`.

**Proof.** Szegő: we may assume `b = ∂₂φ(1, 0) > 0` (replace `φ` by `-φ`; `b = 0` is clear), and
suppose `R² = φ(1, 0)² + (b/k)² > M²`. For `M < R' < R` choose `c ∈ (-π, 0)` with
`S(θ) = R' cos(kθ + c)` equal to `φ(cos θ, sin θ)` at `θ = 0` and `S'(0) < b`. `S` is the
restriction of a binary form of degree `k`, and `D = S - φ` alternates in sign at the extrema
`τₘ = (mπ - c)/k` of `S`, so it has a zero in each of the `2k - 1` arcs between
`τ₀ < ⋯ < τ_{2k-1} = τ₋₁ + 2π`; it also vanishes at `0 ∈ (τ₋₁, τ₀)` with `D'(0) < 0 < D(τ₀)`,
hence once more in `(0, τ₀)`. But `e^{ikθ} D(cos θ, sin θ)` is a polynomial of degree at most
`2k` in `e^{iθ}`, not zero as `D(τ₋₁) < 0`, so `D` has at most `2k` zeros in
`(τ₋₁, τ₋₁ + 2π)`. Kellogg: restrict `f` to the plane of `u` and the tangential part `w` of `eᵢ`;
by Euler's identity `∂ᵢ f(u) = k f(u) (u·eᵢ) + ∂_w f(u) |w|`, and Szegő and Cauchy–Schwarz bound
it by `k M`. The Laplacians follow by applying Kellogg twice to each `∂ᵢ²`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Reznick

namespace Kellogg

open Real Filter Topology

/-! ### Derivatives along curves -/

/-- The chain rule for a polynomial along a differentiable curve. -/
private theorem hasDerivAt_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ)
    {γ : ℝ → σ → ℝ} {γ' : σ → ℝ} {t : ℝ} (hγ : ∀ j, HasDerivAt (fun s ↦ γ s j) (γ' j) t) :
    HasDerivAt (fun s ↦ eval (γ s) p) (∑ j, eval (γ t) (pderiv j p) * γ' j) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext s
      simp
    · simp [add_mul, sum_add_distrib]
  | mul_X p j hp =>
    convert hp.mul (hγ j) using 1
    · ext s
      simp
    · simp only [pderiv_mul, eval_add, eval_mul, eval_X, add_mul, sum_add_distrib, sum_mul]
      congr 1
      · exact sum_congr rfl fun _ _ ↦ by ring
      · rw [sum_eq_single j (fun b _ hb ↦ by simp [pderiv_X_of_ne hb.symm]) (by simp)]
        simp

/-- The derivative of `θ ↦ ψ(cos θ, sin θ)`. -/
private theorem hasDerivAt_eval_cos_sin (ψ : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    HasDerivAt (fun s ↦ eval ![cos s, sin s] ψ)
      (eval ![cos θ, sin θ] (pderiv 0 ψ) * -sin θ + eval ![cos θ, sin θ] (pderiv 1 ψ) * cos θ)
      θ := by
  have := hasDerivAt_eval ψ (γ := fun s ↦ ![cos s, sin s]) (γ' := ![-sin θ, cos θ]) (t := θ)
    (fun j ↦ by fin_cases j <;> simp [hasDerivAt_cos, hasDerivAt_sin])
  simpa [Fin.sum_univ_two] using this

private theorem hasDerivAt_eval_cos_sin_zero (ψ : MvPolynomial (Fin 2) ℝ) :
    HasDerivAt (fun s ↦ eval ![cos s, sin s] ψ) (eval ![1, 0] (pderiv 1 ψ)) 0 := by
  simpa using hasDerivAt_eval_cos_sin ψ 0

private theorem continuous_eval_cos_sin (ψ : MvPolynomial (Fin 2) ℝ) :
    Continuous fun s ↦ eval ![cos s, sin s] ψ :=
  continuous_iff_continuousAt.2 fun θ ↦ (hasDerivAt_eval_cos_sin ψ θ).continuousAt

/-! ### At most `2k` zeros in a period -/

private theorem sum_eq_of_isHomogeneous {σ : Type*} [Fintype σ] {ψ : MvPolynomial σ ℝ} {k : ℕ}
    (hψ : ψ.IsHomogeneous k) {d : σ →₀ ℕ} (hd : d ∈ ψ.support) : ∑ i, d i = k := by
  rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply, ← hψ.degree_eq_sum_deg_support hd]

private theorem eval₂_mul_of_isHomogeneous {σ S : Type*} [Finite σ] [CommSemiring S]
    (f : ℝ →+* S) {ψ : MvPolynomial σ ℝ} {k : ℕ} (hψ : ψ.IsHomogeneous k) (z : S) (x : σ → S) :
    eval₂ f (fun j ↦ z * x j) ψ = z ^ k * eval₂ f x ψ := by
  have := Fintype.ofFinite σ
  simp only [eval₂_eq', mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [sum_eq_of_isHomogeneous hψ hd]
  ring

/-- The substitution `x₀ = (z² + 1)/2`, `x₁ = (z² - 1)/(2i)`, which is `(z cos θ, z sin θ)` at
`z = e^{iθ}`. -/
private noncomputable def circleSub : Fin 2 → Polynomial ℂ :=
  ![Polynomial.C (1 / 2) * (Polynomial.X ^ 2 + 1),
    Polynomial.C (-Complex.I / 2) * (Polynomial.X ^ 2 - 1)]

/-- The polynomial `P` with `P(e^{iθ}) = e^{ikθ} ψ(cos θ, sin θ)` for a binary form `ψ` of
degree `k`. -/
private noncomputable def circlePoly (ψ : MvPolynomial (Fin 2) ℝ) : Polynomial ℂ :=
  eval₂ (Polynomial.C.comp Complex.ofRealHom) circleSub ψ

private theorem natDegree_circleSub_le (i : Fin 2) : (circleSub i).natDegree ≤ 2 := by
  fin_cases i
  · change (Polynomial.C (1 / 2) * (Polynomial.X ^ 2 + 1) : Polynomial ℂ).natDegree ≤ 2
    compute_degree!
  · change (Polynomial.C (-Complex.I / 2) * (Polynomial.X ^ 2 - 1) : Polynomial ℂ).natDegree ≤ 2
    compute_degree!

private theorem natDegree_circlePoly_le {ψ : MvPolynomial (Fin 2) ℝ} {k : ℕ}
    (hψ : ψ.IsHomogeneous k) : (circlePoly ψ).natDegree ≤ 2 * k := by
  rw [circlePoly, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (circleSub i ^ d i).natDegree ≤ ∑ i, d i * 2 :=
        sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le.trans
          (Nat.mul_le_mul_left _ (natDegree_circleSub_le i))
    _ = 2 * k := by rw [← sum_mul, sum_eq_of_isHomogeneous hψ hd, mul_comm]

private theorem eval_circlePoly {ψ : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hψ : ψ.IsHomogeneous k)
    (θ : ℝ) : (circlePoly ψ).eval (Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) ^ k * (eval ![cos θ, sin θ] ψ : ℂ) := by
  set z := Complex.exp (θ * Complex.I)
  have h1 : (Polynomial.evalRingHom z).comp (Polynomial.C.comp Complex.ofRealHom) =
      Complex.ofRealHom.comp (RingHom.id ℝ) := RingHom.ext fun r ↦ by simp
  have hcs := Complex.cos_sq_add_sin_sq (θ : ℂ)
  have h2 : ⇑(Polynomial.evalRingHom z) ∘ circleSub =
      fun j ↦ z * (Complex.ofRealHom ∘ ![cos θ, sin θ]) j := by
    funext j
    fin_cases j
    · simp only [z, Complex.exp_mul_I]
      simp [circleSub]
      linear_combination (Complex.sin θ ^ 2 / 2) * Complex.I_sq + (-1 / 2 : ℂ) * hcs
    · simp only [z, Complex.exp_mul_I]
      simp [circleSub]
      linear_combination (-Complex.cos θ * Complex.sin θ - Complex.sin θ ^ 2 / 2 * Complex.I) *
        Complex.I_sq + (-Complex.I / 2) * hcs
  rw [circlePoly, ← Polynomial.coe_evalRingHom, eval₂_comp_left, h1, h2,
    eval₂_mul_of_isHomogeneous _ hψ, ← eval₂_comp_left]
  rfl

/-- A binary form of degree `k` not vanishing at the angle `a` vanishes at no more than `2k` angles
in `(a, a + 2π)`. -/
private theorem card_le_of_eval_eq_zero {ψ : MvPolynomial (Fin 2) ℝ} {k : ℕ}
    (hψ : ψ.IsHomogeneous k) {a : ℝ} (ha : eval ![cos a, sin a] ψ ≠ 0) {Z : Finset ℝ}
    (hZ : ∀ z ∈ Z, a < z ∧ z < a + 2 * π ∧ eval ![cos z, sin z] ψ = 0) : Z.card ≤ 2 * k := by
  set e : ℝ → ℂ := fun θ ↦ Complex.exp (θ * Complex.I)
  have hP : circlePoly ψ ≠ 0 := by
    intro h
    have := eval_circlePoly hψ a
    rw [h, Polynomial.eval_zero] at this
    exact ha (by simpa [Complex.exp_ne_zero] using this.symm)
  have hinj : Set.InjOn e Z := by
    intro x hx y hy hxy
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
    have h' : x = y + n * (2 * π) := by simpa using congrArg Complex.im hn
    have hx := hZ x hx
    have hy := hZ y hy
    have h1 : (n : ℝ) < 1 := by nlinarith [pi_pos]
    have h2 : (-1 : ℝ) < n := by nlinarith [pi_pos]
    have hn0 : n = 0 := by
      have : n < 1 := by exact_mod_cast h1
      have : -1 < n := by exact_mod_cast h2
      omega
    simpa [hn0] using h'
  rw [← card_image_of_injOn hinj]
  refine (Polynomial.card_le_degree_of_subset_roots fun w hw ↦ ?_).trans
    (natDegree_circlePoly_le hψ)
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
  rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def, eval_circlePoly hψ, (hZ z hz).2.2]
  simp

/-! ### The comparison form `R cos(kθ + c)` -/

/-- A binary form of degree `k` with `cosForm k c (cos θ, sin θ) = cos (k θ + c)`. -/
private noncomputable def cosForm : ℕ → ℝ → MvPolynomial (Fin 2) ℝ
  | 0, c => C (cos c)
  | k + 1, c => X 0 * cosForm k c + X 1 * cosForm k (c + π / 2)

private theorem isHomogeneous_cosForm (k : ℕ) (c : ℝ) : (cosForm k c).IsHomogeneous k := by
  induction k generalizing c with
  | zero => exact isHomogeneous_C _ _
  | succ k ih =>
    rw [cosForm, add_comm k]
    exact ((isHomogeneous_X ℝ 0).mul (ih c)).add ((isHomogeneous_X ℝ 1).mul (ih _))

private theorem eval_cosForm (k : ℕ) (c θ : ℝ) :
    eval ![cos θ, sin θ] (cosForm k c) = cos (k * θ + c) := by
  induction k generalizing c with
  | zero => simp [cosForm]
  | succ k ih =>
    simp only [cosForm, eval_add, eval_mul, eval_X, ih, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show (k : ℝ) * θ + (c + π / 2) = k * θ + c + π / 2 by ring, cos_add_pi_div_two,
      show ((k + 1 : ℕ) : ℝ) * θ + c = k * θ + c + θ by push_cast; ring, cos_add (k * θ + c) θ]
    ring

/-! ### Real analysis -/

private theorem exists_zero_of_mul_neg {D : ℝ → ℝ} (hD : Continuous D) {a b : ℝ} (hab : a < b)
    (h : D a * D b < 0) : ∃ z, a < z ∧ z < b ∧ D z = 0 := by
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hab.le hD.continuousOn ⟨hb, ha⟩
    exact ⟨z, hz.1, hz.2, hz0⟩
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hab.le hD.continuousOn ⟨ha, hb⟩
    exact ⟨z, hz.1, hz.2, hz0⟩

/-- A continuous function changing sign on each of `N` consecutive intervals has `N` zeros. -/
private theorem exists_finset_zeros {D : ℝ → ℝ} (hD : Continuous D) {β : ℕ → ℝ}
    (hβ : ∀ m, β m < β (m + 1)) (hβD : ∀ m, D (β m) * D (β (m + 1)) < 0) (N : ℕ) :
    ∃ Z : Finset ℝ, Z.card = N ∧ ∀ z ∈ Z, β 0 < z ∧ z < β N ∧ D z = 0 := by
  choose z hz₁ hz₂ hz₃ using fun m ↦ exists_zero_of_mul_neg hD (hβ m) (hβD m)
  have hβm : Monotone β := (strictMono_nat_of_lt_succ hβ).monotone
  have hz : StrictMono z := strictMono_nat_of_lt_succ fun m ↦ (hz₂ m).trans (hz₁ (m + 1))
  refine ⟨(range N).image z, by rw [card_image_of_injective _ hz.injective, card_range], ?_⟩
  simp only [mem_image, mem_range]
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨(hβm m.zero_le).trans_lt (hz₁ m), (hz₂ m).trans_le (hβm hm), hz₃ m⟩

private theorem exists_neg_of_hasDerivAt {D : ℝ → ℝ} {d t : ℝ} (hD : HasDerivAt D d 0)
    (h0 : D 0 = 0) (hd : d < 0) (ht : 0 < t) : ∃ ε, 0 < ε ∧ ε < t ∧ D ε < 0 := by
  have h1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), slope D 0 y < 0 :=
    ((hasDerivAt_iff_tendsto_slope.1 hD).mono_left (nhdsGT_le_nhdsNE 0)).eventually_lt_const hd
  obtain ⟨ε, hε, hεt⟩ := (h1.and (Ioo_mem_nhdsGT ht)).exists
  refine ⟨ε, hεt.1, hεt.2, ?_⟩
  rw [slope_def_field, h0, sub_zero, sub_zero] at hε
  have := mul_neg_of_neg_of_pos hε hεt.1
  rwa [div_mul_cancel₀ _ hεt.1.ne'] at this

/-- The radius `R > M` and phase `c` of the comparison function `R cos(kθ + c)`. -/
private theorem exists_radius_angle {k a b M : ℝ} (hk : 0 < k) (ha : |a| ≤ M) (hb : 0 < b)
    (h : k ^ 2 * M ^ 2 < k ^ 2 * a ^ 2 + b ^ 2) :
    ∃ R c, M < R ∧ -π < c ∧ c < 0 ∧ R * cos c = a ∧ -(R * sin c * k) < b := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have h1 : M < √(a ^ 2 + (b / k) ^ 2) := by
    rw [Real.lt_sqrt hM, div_pow, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨R, hMR, hR⟩ := exists_between h1
  have hR0 : 0 < R := hM.trans_lt hMR
  have hR2 : R ^ 2 < a ^ 2 + (b / k) ^ 2 := (Real.lt_sqrt hR0.le).1 hR
  obtain ⟨haR₁, haR₂⟩ := abs_lt.1 (ha.trans_lt hMR)
  have h₁ : -1 < a / R := by rw [lt_div_iff₀ hR0]; linarith
  have h₂ : a / R < 1 := by rw [div_lt_one hR0]; linarith
  refine ⟨R, -arccos (a / R), hMR, neg_lt_neg (arccos_lt_pi.2 h₁),
    neg_neg_of_pos (arccos_pos.2 h₂), ?_, ?_⟩
  · rw [cos_neg, cos_arccos h₁.le h₂.le]
    field_simp
  · rw [sin_neg, sin_arccos]
    have hx := Real.sqrt_nonneg (1 - (a / R) ^ 2)
    have hx2 := Real.sq_sqrt (show 0 ≤ 1 - (a / R) ^ 2 by nlinarith)
    have : (R * √(1 - (a / R) ^ 2) * k) ^ 2 < b ^ 2 := by
      calc (R * √(1 - (a / R) ^ 2) * k) ^ 2 = k ^ 2 * (R ^ 2 - a ^ 2) := by
            rw [mul_pow, mul_pow, hx2]
            field_simp
        _ < k ^ 2 * (b / k) ^ 2 := by gcongr; linarith
        _ = b ^ 2 := by field_simp
    have := lt_of_pow_lt_pow_left₀ 2 hb.le this
    linarith

/-- With `K = k + 1`, `D(θ) = R cos(Kθ + c) - F(θ)` with `|F| ≤ M < R`, `D(0) = 0`, and
`D'(0) < 0` has `2K + 1` zeros in `(τ, τ + 2π)`, `τ = (-π - c)/K`: one between any two consecutive
extrema `τₘ = (mπ - c)/K < τₘ₊₁` of the cosine, `0 ≤ m < 2K - 1`, and `0` and one more in
`(0, τ₀)`. -/
private theorem exists_many_zeros {k : ℕ} {R M c d : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (hFM : ∀ θ, |F θ| ≤ M) (hMR : M < R) (hc : -π < c) (hc' : c < 0) (h0 : F 0 = R * cos c)
    (hD : HasDerivAt (fun θ ↦ R * cos ((k + 1) * θ + c) - F θ) d 0) (hd : d < 0) :
    ∃ Z : Finset ℝ, Z.card = 2 * (k + 1) + 1 ∧ ∀ z ∈ Z, (-π - c) / (k + 1) < z ∧
      z < (-π - c) / (k + 1) + 2 * π ∧ R * cos ((k + 1) * z + c) - F z = 0 := by
  set D : ℝ → ℝ := fun θ ↦ R * cos ((k + 1) * θ + c) - F θ with hD_def
  have hk : (0 : ℝ) < k + 1 := by positivity
  set τ : ℕ → ℝ := fun m ↦ (m * π - c) / (k + 1) with hτ_def
  have hDτ : ∀ m, D (τ m) = R * (-1) ^ m - F (τ m) := fun m ↦ by
    simp only [hD_def, hτ_def]
    rw [mul_div_cancel₀ _ hk.ne', sub_add_cancel, cos_nat_mul_pi]
  have hτD : ∀ m, D (τ m) * D (τ (m + 1)) < 0 := fun m ↦ by
    rw [hDτ, hDτ, pow_succ]
    obtain ⟨h1, h2⟩ := abs_le.1 (hFM (τ m))
    obtain ⟨h3, h4⟩ := abs_le.1 (hFM (τ (m + 1)))
    rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h]
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hτ0 : 0 < τ 0 := div_pos (by simp only [CharP.cast_eq_zero, zero_mul]; linarith) hk
  have hDτ0 : 0 < D (τ 0) := by
    rw [hDτ, pow_zero, mul_one]
    linarith [(abs_le.1 (hFM (τ 0))).2]
  obtain ⟨ε, hε, hετ, hDε⟩ := exists_neg_of_hasDerivAt hD (by simp [hD_def, h0]) hd hτ0
  obtain ⟨β, hβ0, hβs⟩ : ∃ β : ℕ → ℝ, β 0 = ε ∧ ∀ m, β (m + 1) = τ m :=
    ⟨fun m ↦ Nat.casesOn m ε τ, rfl, fun _ ↦ rfl⟩
  have hβ : ∀ m, β m < β (m + 1) := by
    rintro (_ | m)
    · rwa [hβ0, hβs]
    · rw [hβs, hβs]
      exact div_lt_div_of_pos_right (by push_cast; linarith [pi_pos]) hk
  have hβD : ∀ m, D (β m) * D (β (m + 1)) < 0 := by
    rintro (_ | m)
    · rw [hβ0, hβs]
      exact mul_neg_of_neg_of_pos hDε hDτ0
    · rw [hβs, hβs]
      exact hτD m
  obtain ⟨Z, hZ, hZD⟩ := exists_finset_zeros (by rw [hD_def]; fun_prop) hβ hβD (2 * (k + 1))
  have hβN : β (2 * (k + 1)) = (-π - c) / (k + 1) + 2 * π := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hβs]
    simp only [hτ_def]
    field_simp
    push_cast
    ring
  have hα : (-π - c) / (k + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hk
  have hα' : 0 < (-π - c) / (k + 1) + 2 * π := by
    rw [← hβN]
    exact hε.trans (hβ0 ▸ strictMono_nat_of_lt_succ hβ (show 0 < 2 * (k + 1) by omega))
  have h0Z : (0 : ℝ) ∉ Z := fun h ↦ by linarith [hβ0 ▸ (hZD 0 h).1]
  refine ⟨insert 0 Z, by rw [card_insert_of_notMem h0Z, hZ], fun z hz ↦ ?_⟩
  rcases mem_insert.1 hz with rfl | hz
  · exact ⟨hα, hα', by simp [h0]⟩
  · obtain ⟨h1, h2, h3⟩ := hZD z hz
    exact ⟨by linarith [hβ0 ▸ h1], hβN ▸ h2, h3⟩

/-! ### Szegő's inequality -/

/-- **Szegő's inequality** when `∂₂ψ(1, 0) = b > 0`. -/
private theorem szego_of_pos {ψ : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hψ : ψ.IsHomogeneous (k + 1))
    {M b : ℝ} (hM : ∀ θ, |eval ![cos θ, sin θ] ψ| ≤ M) (hb : 0 < b)
    (hd : HasDerivAt (fun θ ↦ eval ![cos θ, sin θ] ψ) b 0) :
    ((k : ℝ) + 1) ^ 2 * eval ![1, 0] ψ ^ 2 + b ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * M ^ 2 := by
  by_contra! h
  have ha : |eval ![1, 0] ψ| ≤ M := by simpa using hM 0
  obtain ⟨R, c, hMR, hc, hc', hRc, hcb⟩ := exists_radius_angle (by positivity) ha hb h
  have hσ : (C R * cosForm (k + 1) c - ψ).IsHomogeneous (k + 1) :=
    ((isHomogeneous_cosForm _ c).C_mul R).sub hψ
  have hσθ : ∀ θ, eval ![cos θ, sin θ] (C R * cosForm (k + 1) c - ψ) =
      R * cos ((k + 1) * θ + c) - eval ![cos θ, sin θ] ψ := fun θ ↦ by
    simp [eval_cosForm]
  have hD : HasDerivAt (fun θ ↦ R * cos ((k + 1) * θ + c) - eval ![cos θ, sin θ] ψ)
      (-(R * sin c * (k + 1)) - b) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ (k + 1) * θ + c) (k + 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((k : ℝ) + 1)).add_const c
    rw [show -(R * sin c * (k + 1)) - b = R * (-sin ((k + 1) * 0 + c) * (k + 1)) - b by
      rw [mul_zero, zero_add]; ring]
    exact (h1.cos.const_mul R).sub hd
  obtain ⟨Z, hZ, hZD⟩ := exists_many_zeros (continuous_eval_cos_sin ψ) hM hMR hc hc'
    (by simpa using hRc.symm) hD (by linarith)
  have := card_le_of_eval_eq_zero hσ (a := (-π - c) / (k + 1)) ?_ (Z := Z) fun z hz ↦ ?_
  · omega
  · rw [hσθ, show ((k : ℝ) + 1) * ((-π - c) / (k + 1)) + c = -π by field_simp; ring, cos_neg,
      cos_pi]
    exact ne_of_lt (by linarith [(abs_le.1 (hM ((-π - c) / (k + 1)))).1])
  · obtain ⟨h1, h2, h3⟩ := hZD z hz
    exact ⟨h1, h2, by rw [hσθ]; exact h3⟩

private theorem descFactorial_two_mul_succ (k l : ℕ) :
    k.descFactorial (2 * (l + 1)) = k * (k - 1) * (k - 2).descFactorial (2 * l) := by
  rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring]
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    simp [mul_assoc]

end Kellogg

open Kellogg

/-- **Szegő's inequality** for binary forms: if `|φ(cos θ, sin θ)| ≤ M` for every `θ`, then
`k² φ(1, 0)² + (∂₂φ(1, 0))² ≤ k² M²`. -/
theorem szego {φ : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hφ : φ.IsHomogeneous k) {M : ℝ}
    (hM : ∀ θ : ℝ, |eval ![Real.cos θ, Real.sin θ] φ| ≤ M) :
    (k : ℝ) ^ 2 * eval ![1, 0] φ ^ 2 + eval ![1, 0] (pderiv 1 φ) ^ 2 ≤ (k : ℝ) ^ 2 * M ^ 2 := by
  obtain _ | k := k
  · have h0 : pderiv 1 φ = 0 := by
      rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hφ), pderiv_C]
    simp [h0]
  · have ha : |eval ![1, 0] φ| ≤ M := by simpa using hM 0
    have hd := hasDerivAt_eval_cos_sin_zero φ
    push_cast
    rcases lt_trichotomy (eval ![1, 0] (pderiv 1 φ)) 0 with hb | hb | hb
    · have := szego_of_pos hφ.neg (fun θ ↦ by simpa using hM θ) (neg_pos.2 hb)
        (by convert hd.neg using 1; ext θ; simp)
      simpa [neg_sq] using this
    · rw [hb]
      have := sq_le_sq.2 (ha.trans (le_abs_self M))
      nlinarith
    · exact szego_of_pos hφ hM hb hd

namespace Kellogg

open Real

/-! ### Kellogg -/

/-- Szegő in the plane of orthonormal `u, w`: `k² f(u)² + (∂_w f(u))² ≤ k² M²`. -/
private theorem sq_add_sq_le {ι : Type*} [Fintype ι] {f : MvPolynomial ι ℝ} {k : ℕ}
    (hf : f.IsHomogeneous k) {M : ℝ} (hM : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → |eval u f| ≤ M)
    {u w : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1) (huw : ∑ i, u i * w i = 0) :
    (k : ℝ) ^ 2 * eval u f ^ 2 + (∑ j, eval u (pderiv j f) * w j) ^ 2 ≤ (k : ℝ) ^ 2 * M ^ 2 := by
  set φ : MvPolynomial (Fin 2) ℝ := aeval (fun j ↦ C (u j) * X 0 + C (w j) * X 1) f with hφ_def
  have hφx : ∀ x : Fin 2 → ℝ, eval x φ = eval (fun j ↦ x 0 * u j + x 1 * w j) f := fun x ↦ by
    rw [hφ_def, aeval_def, eval₂_comp_left]
    congr 1
    · ext
      simp
    · funext j
      simp [mul_comm]
  have hφ : φ.IsHomogeneous k := by
    simpa only [hφ_def, one_mul] using
      hf.aeval (fun j ↦ C (u j) * X (0 : Fin 2) + C (w j) * X 1) fun j ↦
        (isHomogeneous_C_mul_X (u j) 0).add (isHomogeneous_C_mul_X (w j) 1)
  have hcurve : (fun θ ↦ eval ![cos θ, sin θ] φ) =
      fun θ ↦ eval (fun j ↦ cos θ * u j + sin θ * w j) f := by
    funext θ
    simp [hφx]
  have hMφ : ∀ θ, |eval ![cos θ, sin θ] φ| ≤ M := fun θ ↦ by
    rw [show eval ![cos θ, sin θ] φ = _ from congrFun hcurve θ]
    refine hM _ ?_
    have hj : ∀ j, (cos θ * u j + sin θ * w j) ^ 2 = cos θ ^ 2 * u j ^ 2 +
        2 * (cos θ * sin θ) * (u j * w j) + sin θ ^ 2 * w j ^ 2 := fun j ↦ by ring
    simp only [hj, sum_add_distrib, ← mul_sum, hu, hw, huw]
    linarith [sin_sq_add_cos_sq θ]
  have h1 : eval ![1, 0] φ = eval u f := by simp [hφx]
  have h2 : eval ![1, 0] (pderiv 1 φ) = ∑ j, eval u (pderiv j f) * w j := by
    have hd := hasDerivAt_eval_cos_sin_zero φ
    rw [hcurve] at hd
    refine hd.unique ?_
    simpa using hasDerivAt_eval f (γ := fun θ j ↦ cos θ * u j + sin θ * w j) (γ' := w) (t := 0)
      fun j ↦ (((hasDerivAt_cos 0).mul_const (u j)).add
        ((hasDerivAt_sin 0).mul_const (w j))).congr_deriv (by simp)
  simpa [h1, h2] using szego hφ hMφ

end Kellogg

variable {ι : Type*} [Fintype ι]

/-- **Kellogg's inequality**: a form `f` of degree `k` with `|f| ≤ M` on the unit sphere has
`|∂ᵢ f| ≤ k M` on the unit sphere. -/
theorem abs_eval_pderiv_le {f : MvPolynomial ι ℝ} {k : ℕ} (hf : f.IsHomogeneous k) {M : ℝ}
    (hM : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → |eval u f| ≤ M) (i : ι) {u : ι → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) : |eval u (pderiv i f)| ≤ k * M := by
  classical
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM u hu)
  have hfu := abs_le.1 (hM u hu)
  set g : ι → ℝ := fun j ↦ eval u (pderiv j f) with hg
  have heuler : ∑ j, u j * g j = k * eval u f := by
    simpa [hg] using congrArg (eval u) hf.sum_X_mul_pderiv
  set w₀ : ι → ℝ := fun j ↦ (if j = i then 1 else 0) - u i * u j with hw₀_def
  have hw₀u : ∑ j, u j * w₀ j = 0 := by
    simp only [hw₀_def, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, ite_true]
    rw [show ∑ j, u j * (u i * u j) = u i * ∑ j, u j ^ 2 by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hu]
    ring
  have hw₀ : ∑ j, w₀ j ^ 2 = 1 - u i ^ 2 := by
    have : ∀ j, w₀ j ^ 2 = (if j = i then 1 - 2 * u i * u j else 0) + u i ^ 2 * u j ^ 2 :=
      fun j ↦ by simp only [hw₀_def]; split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, hu]
    ring
  have hw₀g : ∑ j, g j * w₀ j = g i - u i * (k * eval u f) := by
    simp only [hw₀_def, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, ite_true]
    rw [← heuler, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ ↦ by ring
  have hfM : (k * eval u f) ^ 2 ≤ (k * M) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' hfu.1 hfu.2) (by positivity)
  have key : g i ^ 2 ≤ (k * M) ^ 2 := by
    rcases (show 0 ≤ 1 - u i ^ 2 by rw [← hw₀]; positivity).eq_or_lt with hs | hs
    · have h0 : ∑ j, g j * w₀ j = 0 := by
        have := sum_mul_sq_le_sq_mul_sq univ g w₀
        rw [hw₀, ← hs, mul_zero] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
      rw [hw₀g] at h0
      rw [show g i = u i * (k * eval u f) by linarith, mul_pow, show u i ^ 2 = 1 by linarith,
        one_mul]
      exact hfM
    · set r := √(1 - u i ^ 2)
      have hr : 0 < r := Real.sqrt_pos.2 hs
      have hr2 : r ^ 2 = 1 - u i ^ 2 := Real.sq_sqrt hs.le
      have := sq_add_sq_le hf hM hu (w := fun j ↦ w₀ j / r) (by
        simp only [div_pow, ← sum_div, hw₀, hr2]; exact div_self hs.ne') (by
        simp only [mul_div_assoc', ← sum_div, hw₀u, zero_div])
      have hsum : ∑ j, eval u (pderiv j f) * (w₀ j / r) = (g i - u i * (k * eval u f)) / r := by
        rw [← hw₀g, sum_div]
        exact sum_congr rfl fun _ _ ↦ by rw [mul_div_assoc]
      rw [hsum, div_pow, hr2] at this
      have hE : (g i - u i * (k * eval u f)) ^ 2 ≤
          ((k : ℝ) ^ 2 * M ^ 2 - k ^ 2 * eval u f ^ 2) * (1 - u i ^ 2) :=
        (div_le_iff₀ hs).1 (by linarith)
      have : (1 - u i ^ 2) * g i ^ 2 ≤ (1 - u i ^ 2) * (k * M) ^ 2 := by
        nlinarith [sq_nonneg (u i * (g i - u i * (k * eval u f)) - (1 - u i ^ 2) * (k * eval u f))]
      exact le_of_mul_le_mul_left this hs
  exact abs_le_of_sq_le_sq key (mul_nonneg (Nat.cast_nonneg k) hM0)

/-- A form `f` of degree `k` with `|f| ≤ M` on the unit sphere has `|Δ^ℓ f| ≤ n^ℓ (k)_{2ℓ} M` on
the unit sphere. -/
theorem abs_eval_lap_pow_le {f : MvPolynomial ι ℝ} {k : ℕ} (hf : f.IsHomogeneous k) {M : ℝ}
    (hM : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → |eval u f| ≤ M) (l : ℕ) {u : ι → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) :
    |eval u ((lap ^ l) f)| ≤ (Fintype.card ι : ℝ) ^ l * k.descFactorial (2 * l) * M := by
  induction l generalizing f k M with
  | zero => simpa using hM u hu
  | succ l ih =>
    have hlap : ∀ v : ι → ℝ, ∑ i, v i ^ 2 = 1 →
        |eval v (lap f)| ≤ Fintype.card ι * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * M := fun v hv ↦ by
      rw [lap_apply, map_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |eval v (pderiv i (pderiv i f))| ≤ ∑ _i : ι, ((k - 1 : ℕ) : ℝ) * (k * M) :=
            sum_le_sum fun i _ ↦
              abs_eval_pderiv_le hf.pderiv (fun w hw ↦ abs_eval_pderiv_le hf hM i hw) i hv
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    have := ih (isHomogeneous_lap hf) hlap
    rw [pow_succ (lap : Module.End ℝ (MvPolynomial ι ℝ)) l, mul_apply_eq_comp,
      descFactorial_two_mul_succ]
    refine this.trans_eq ?_
    push_cast
    ring

end Reznick

end SoS
