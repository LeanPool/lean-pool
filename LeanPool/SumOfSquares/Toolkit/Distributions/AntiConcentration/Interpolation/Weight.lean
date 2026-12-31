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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.CauchySchwarz

/-!
# The weight of `q''(W)` in the interpolation derivative

Let `(H, r)` be a Stein pair of order `m ≥ 2` for `Y` with bounds `K_s, K_h, η, J, α`, and `L` a
sphere pseudo-expectation of degree `ℓ ≥ 4` with mean `μ = L v`, covariance `Σ ≤ ζ I`, `ζ ≥ 0`,
and `v_bar = v - μ`.

* **The weight** (`SoS.AntiConcentration.Interp.sqrt_integral_weight_sq_le`): for `0 ≤ c ≤ 1`,
  `A = c (v_barᵀ H v_bar - (1 - ‖μ‖²)) + v_barᵀ H μ` has
  `√(E L A²) ≤ √V + (2 K_s + K_h) √ζ + √J ζ^{α/2} + η`, `V = E Var_L (vᵀ H v)`.
* **The residual** (`SoS.AntiConcentration.Interp.integral_apply_centerSubst_linForm_sq_le_trace`):
  `E L ⟨r, v_bar⟩² ≤ η² Tr Σ`.
* Along the way: `L (v_barᵀ B v_bar) = ∑_{ab} B_{ab} Σ_{ab}`
  (`SoS.AntiConcentration.Interp.apply_centerSubst_quadForm`), `E L ⟨B μ, v_bar⟩² ≤ ζ K²` when
  `E ‖B c‖² ≤ K² ‖c‖²` (`SoS.AntiConcentration.Interp.integral_apply_centerSubst_linForm_sq_le`),
  `E L ⟨Y, v_bar⟩² = Tr Σ` (`SoS.AntiConcentration.Interp.integral_apply_centerSubst_linForm_Y_sq`),
  and for `κ = Tr (Σ H) - Tr Σ`, `|E κ| ≤ η` (`SoS.AntiConcentration.Interp.abs_integral_kappa_le`)
  and `√Var κ ≤ √J ζ^{α/2}` (`SoS.AntiConcentration.Interp.sqrt_integral_kappa_sub_sq_le`).

**Proof sketch.** As `Tr Σ = 1 - ‖μ‖²` on the sphere,
`A = c [(vᵀ H v - L (vᵀ H v)) - 2 ⟨S μ, v_bar⟩ + (κ - E κ) + E κ] + ⟨H μ, v_bar⟩`
(`SoS.AntiConcentration.Interp.weight_eq_pieces`), and Minkowski bounds `√(E L A²)` by the sum
of the norms of the pieces. `L ⟨B μ, v_bar⟩² ≤ ζ ‖B μ‖²` as `Σ ≤ ζ I`, `Var κ ≤ J ζ^α` is the bound
for `B = Σ`, and by the Stein identity for linear tests, `E H = I - E [r Yᵀ]`, and isotropy,
`E κ = -E L (⟨r, v_bar⟩ ⟨Y, v_bar⟩)`; Cauchy–Schwarz with `‖⟨Y, v_bar⟩‖² = Tr Σ ≤ 1` and the
residual bound
gives `|E κ| ≤ η`. The residual bound holds as `v_barᵀ (η² I - E r rᵀ) v_bar` is a sum of squares.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration.Interp

open Conditioning

section Moments

variable {ι : Type*} [Fintype ι] {ℓ : ℕ} (L : PseudoExpectation ι ℓ)

omit [Fintype ι] in
/-- `L ((f - L f)²) = Var_L f`. -/
theorem apply_sub_C_sq (f : MvPolynomial ι ℝ) : L ((f - C (L f)) ^ 2) = L.var f := by
  have : (f - C (L f)) ^ 2 = f ^ 2 - C (2 * L f) * f + C (L f ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [this, map_add, map_sub, PseudoExpectation.map_C_mul, PseudoExpectation.map_C,
    PseudoExpectation.var]
  ring

omit [Fintype ι] in
/-- `L ((vₐ - μₐ)(v_b - μ_b)) = Σ_{ab}`. -/
theorem apply_centered_mul (a b : ι) :
    L ((X a - C (L.mean a)) * (X b - C (L.mean b))) = L.cov a b := by
  have : (X a - C (L.mean a)) * (X b - C (L.mean b)) =
      X a * X b - C (L.mean b) * X a - C (L.mean a) * X b + C (L.mean a * L.mean b) := by
    rw [map_mul]; ring
  rw [this, map_add, map_sub, map_sub, PseudoExpectation.map_C_mul, PseudoExpectation.map_C_mul,
    PseudoExpectation.map_C]
  simp [PseudoExpectation.cov, PseudoExpectation.secondMoment, PseudoExpectation.mean,
    vecMulVec_apply]
  ring

omit [Fintype ι] in
theorem cov_comm (a b : ι) : L.cov a b = L.cov b a := by
  simp only [PseudoExpectation.cov, PseudoExpectation.secondMoment, Matrix.sub_apply,
    Matrix.of_apply, vecMulVec_apply]
  rw [mul_comm (X a), mul_comm (L.mean a)]

/-- `L (v_barᵀ B v_bar) = ∑ B_{ab} Σ_{ab}`. -/
theorem apply_centerSubst_quadForm (B : Matrix ι ι ℝ) :
    L (centerSubst L.mean (quadForm B)) = ∑ a, ∑ b, B a b * L.cov a b := by
  rw [centerSubst_quadForm, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, PseudoExpectation.map_C_mul, apply_centered_mul]

/-- `L (⟨c, v_bar⟩ ⟨d, v_bar⟩) = ∑ c_a d_b Σ_{ab}`. -/
theorem apply_centerSubst_linForm_mul (c d : ι → ℝ) :
    L (centerSubst L.mean (linForm c) * centerSubst L.mean (linForm d)) =
      ∑ a, ∑ b, c a * d b * L.cov a b := by
  rw [centerSubst_linForm, centerSubst_linForm, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show C (c a) * (X a - C (L.mean a)) * (C (d b) * (X b - C (L.mean b))) =
    C (c a * d b) * ((X a - C (L.mean a)) * (X b - C (L.mean b))) by rw [map_mul]; ring,
    PseudoExpectation.map_C_mul, apply_centered_mul]

/-- `cᵀ Σ c ≤ ζ ‖c‖²` for `Σ ≤ ζ I`. -/
theorem sum_mul_cov_le [DecidableEq ι] {ζ : ℝ}
    (hcov : (ζ • (1 : Matrix ι ι ℝ) - L.cov).PosSemidef) (c : ι → ℝ) :
    ∑ a, ∑ b, c a * c b * L.cov a b ≤ ζ * ∑ a, c a ^ 2 := by
  have h := hcov.dotProduct_mulVec_nonneg c
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, star_trivial,
    smul_eq_mul] at h
  have e1 : c ⬝ᵥ c = ∑ a, c a ^ 2 := by simp [dotProduct, sq]
  have e2 : c ⬝ᵥ (L.cov *ᵥ c) = ∑ a, ∑ b, c a * c b * L.cov a b := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [e1, e2] at h
  linarith

omit [Fintype ι] in
theorem centerSubst_linForm' [Fintype ι] (μ c : ι → ℝ) :
    centerSubst μ (linForm c) = linForm c - C (c ⬝ᵥ μ) := by
  rw [centerSubst_linForm, linForm, dotProduct, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul]; ring

omit [Fintype ι] in
/-- `v_barᵀ B v_bar = vᵀ B v - 2 ⟨S μ, v⟩ + μᵀ B μ`, `S = (B + Bᵀ)/2`. -/
theorem centerSubst_quadForm_eq [Fintype ι] (μ : ι → ℝ) (B : Matrix ι ι ℝ) :
    centerSubst μ (quadForm B) =
      quadForm B - C 2 * linForm (symmPart B *ᵥ μ) + C (μ ⬝ᵥ (B *ᵥ μ)) := by
  have h2 : C 2 * linForm (symmPart B *ᵥ μ) =
      ∑ a, ∑ b, C (B a b * μ b) * X a + ∑ a, ∑ b, C (B a b * μ a) * X b := by
    rw [Finset.sum_comm (f := fun a b ↦ C (B a b * μ a) * X b), ← Finset.sum_add_distrib,
      linForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, ← map_mul, ← Finset.sum_add_distrib]
    simp_rw [← add_mul, ← map_add]
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    simp only [symmPart, mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have h3 : (C (μ ⬝ᵥ (B *ᵥ μ)) : MvPolynomial ι ℝ) = ∑ a, ∑ b, C (B a b * μ a * μ b) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring_nf
  rw [centerSubst_quadForm, h2, h3, quadForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [map_mul]
  ring

/-- Centering `v_barᵀ B v_bar`: `v_barᵀ B v_bar - L(v_barᵀ B v_bar) = (vᵀ B v - L(vᵀ B v)) - 2 ⟨S
μ, v_bar⟩`. -/
theorem centerSubst_quadForm_sub_apply (B : Matrix ι ι ℝ) :
    centerSubst L.mean (quadForm B) - C (L (centerSubst L.mean (quadForm B))) =
      (quadForm B - C (L (quadForm B))) -
        C 2 * centerSubst L.mean (linForm (symmPart B *ᵥ L.mean)) := by
  rw [centerSubst_linForm', centerSubst_quadForm_eq, map_add, map_sub,
    PseudoExpectation.map_C_mul, PseudoExpectation.map_C, PseudoExpectation.apply_linForm]
  simp only [map_add, map_sub, map_mul]
  ring

end Moments

section Estimates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : ℕ}

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem memLp_mulVec {B : Ω → Matrix ι ι ℝ} (hB : ∀ a b, MemLp (fun ω ↦ B ω a b) 2 P)
    (μ : ι → ℝ) (a : ι) : MemLp (fun ω ↦ (B ω *ᵥ μ) a) 2 P := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun b _ ↦ (hB a b).mul_const _

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] in
theorem memLp_symmPart {B : Ω → Matrix ι ι ℝ} (hB : ∀ a b, MemLp (fun ω ↦ B ω a b) 2 P)
    (a b : ι) : MemLp (fun ω ↦ symmPart (B ω) a b) 2 P := by
  simp only [symmPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  exact ((hB a b).add (hB b a)).const_mul _

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem isL2_centerSubst_linForm {c : Ω → ι → ℝ} (hc : ∀ a, MemLp (fun ω ↦ c ω a) 2 P)
    (μ : ι → ℝ) : IsL2 P fun ω ↦ centerSubst μ (linForm (c ω)) := by
  simp_rw [centerSubst_linForm]
  exact IsL2.sum _ fun a _ ↦ isL2_C_mul (hc a) _

omit [DecidableEq ι] in
theorem totalDegree_centerSubst_linForm_le (μ c : ι → ℝ) :
    (centerSubst μ (linForm c)).totalDegree ≤ 1 := by
  rw [centerSubst_linForm']
  exact (totalDegree_sub_le_of_le (totalDegree_linForm_le c) (totalDegree_C _).le).trans
    (by simp)

omit [DecidableEq ι] in
theorem totalDegree_centerSubst_quadForm_le (μ : ι → ℝ) (B : Matrix ι ι ℝ) :
    (centerSubst μ (quadForm B)).totalDegree ≤ 2 := by
  refine (totalDegree_aeval_le (D := 1) _ fun a _ ↦ (totalDegree_sub_le_of_le
    (totalDegree_X _).le (totalDegree_C _).le).trans (by simp)).trans ?_
  simpa using totalDegree_quadForm_le B

omit [IsProbabilityMeasure P] in
/-- `E L ⟨B μ, v_bar⟩² ≤ ζ K²` for `Σ ≤ ζ I` and `E ‖B c‖² ≤ K² ‖c‖²`. -/
theorem integral_apply_centerSubst_linForm_sq_le (L : PseudoExpectation ι ℓ) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hcov : (ζ • (1 : Matrix ι ι ℝ) - L.cov).PosSemidef)
    (hμ : ∑ i, L.mean i ^ 2 ≤ 1) {B : Ω → Matrix ι ι ℝ}
    (hB : ∀ a b, MemLp (fun ω ↦ B ω a b) 2 P) {K : ℝ} (hK : SqMeanLE B P K) :
    ∫ ω, L (centerSubst L.mean (linForm (B ω *ᵥ L.mean)) ^ 2) ∂P ≤ ζ * K ^ 2 := by
  have h1 : ∀ ω, L (centerSubst L.mean (linForm (B ω *ᵥ L.mean)) ^ 2) ≤
      ζ * ∑ a, (B ω *ᵥ L.mean) a ^ 2 := fun ω ↦ by
    rw [sq, apply_centerSubst_linForm_mul]
    exact sum_mul_cov_le L hcov _
  have hi : Integrable (fun ω ↦ ∑ a, (B ω *ᵥ L.mean) a ^ 2) P :=
    integrable_finsetSum _ fun a _ ↦ (memLp_mulVec hB _ a).integrable_sq
  calc _ ≤ ∫ ω, ζ * ∑ a, (B ω *ᵥ L.mean) a ^ 2 ∂P :=
        integral_mono ((isL2_centerSubst_linForm (memLp_mulVec hB _) _).integrable_apply_sq L)
          (hi.const_mul ζ) h1
    _ = ζ * ∫ ω, ∑ a, (B ω *ᵥ L.mean) a ^ 2 ∂P := integral_const_mul _ _
    _ ≤ ζ * (K ^ 2 * ∑ a, L.mean a ^ 2) := mul_le_mul_of_nonneg_left (hK _) hζ
    _ ≤ ζ * K ^ 2 := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (sq_nonneg K) hμ) hζ

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem integral_sum_sum_mul {f g : ι → Ω → ℝ} (hf : ∀ a, MemLp (f a) 2 P)
    (hg : ∀ b, MemLp (g b) 2 P) (w : ι → ι → ℝ) :
    ∫ ω, ∑ a, ∑ b, f a ω * g b ω * w a b ∂P = ∑ a, ∑ b, (∫ ω, f a ω * g b ω ∂P) * w a b := by
  have hi : ∀ a b, Integrable (fun ω ↦ f a ω * g b ω) P := fun a b ↦
    (hf a).integrable_mul (hg b)
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hi a b).mul_const _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ (hi a b).mul_const _]
  exact Finset.sum_congr rfl fun b _ ↦ integral_mul_const _ _

omit [DecidableEq ι] in
theorem sum_mul_cov_eq_trace (L : PseudoExpectation ι ℓ) (B : Matrix ι ι ℝ) :
    ∑ a, ∑ b, B a b * L.cov a b = (L.cov * B).trace := by
  rw [Matrix.trace, Finset.sum_comm]
  simp only [Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [cov_comm L b a, mul_comm]

omit [DecidableEq ι] [IsProbabilityMeasure P] in
/-- `E L ⟨r, v_bar⟩² ≤ η² Tr Σ` for `E r rᵀ ≤ η² I`. -/
theorem integral_apply_centerSubst_linForm_sq_le_trace (L : PseudoExpectation ι ℓ) (hℓ : 2 ≤ ℓ)
    {r : Ω → ι → ℝ} (hr : ∀ a, MemLp (fun ω ↦ r ω a) 2 P) {η : ℝ}
    (hres : ∀ c : ι → ℝ, ∫ ω, (r ω ⬝ᵥ c) ^ 2 ∂P ≤ η ^ 2 * ∑ i, c i ^ 2) :
    ∫ ω, L (centerSubst L.mean (linForm (r ω)) ^ 2) ∂P ≤ η ^ 2 * L.cov.trace := by
  classical
  set R : Matrix ι ι ℝ := Matrix.of fun a b ↦ ∫ ω, r ω a * r ω b ∂P
  have hlhs : ∫ ω, L (centerSubst L.mean (linForm (r ω)) ^ 2) ∂P =
      ∑ a, ∑ b, R a b * L.cov a b := by
    simp_rw [sq, apply_centerSubst_linForm_mul]
    exact integral_sum_sum_mul (f := fun a ω ↦ r ω a) (g := fun a ω ↦ r ω a) hr hr _
  have hR : ∀ c : ι → ℝ, c ⬝ᵥ (R *ᵥ c) = ∫ ω, (r ω ⬝ᵥ c) ^ 2 ∂P := by
    intro c
    have : ∀ ω, (r ω ⬝ᵥ c) ^ 2 = ∑ a, ∑ b, r ω a * r ω b * (c a * c b) := fun ω ↦ by
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [this]
    rw [integral_sum_sum_mul (f := fun a ω ↦ r ω a) (g := fun a ω ↦ r ω a) hr hr]
    simp only [dotProduct, mulVec, R, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hB : (η ^ 2 • (1 : Matrix ι ι ℝ) - R).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · ext a b
      simp [R, Matrix.one_apply, eq_comm, mul_comm]
    · rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, star_trivial,
        smul_eq_mul, hR]
      have := hres c
      have e : c ⬝ᵥ c = ∑ i, c i ^ 2 := by simp [dotProduct, sq]
      rw [e]
      linarith
  have hpos := L.nonneg_of_isSumSq ((isSumSq_quadForm hB).map (centerSubst L.mean))
    ((totalDegree_centerSubst_quadForm_le _ _).trans hℓ)
  rw [apply_centerSubst_quadForm, sum_mul_cov_eq_trace, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, smul_eq_mul, ← sum_mul_cov_eq_trace] at hpos
  rw [hlhs]
  linarith

variable {Y : Ω → ι → ℝ} {H : Ω → Matrix ι ι ℝ} {r : Ω → ι → ℝ} {m : ℕ}

theorem memLp_Y (hY : SteinPair P Y H r m) (hm : 1 ≤ m) (a : ι) :
    MemLp (fun ω ↦ Y ω a) 2 P := by
  simpa using memLp_eval_of_le hY (f := X a) (by rw [totalDegree_X]; exact hm)

/-- `E L ⟨Y, v_bar⟩² = Tr Σ`. -/
theorem integral_apply_centerSubst_linForm_Y_sq (hY : SteinPair P Y H r m) (hm : 1 ≤ m)
    (L : PseudoExpectation ι ℓ) :
    ∫ ω, L (centerSubst L.mean (linForm (Y ω)) ^ 2) ∂P = L.cov.trace := by
  simp_rw [sq, apply_centerSubst_linForm_mul]
  rw [integral_sum_sum_mul (f := fun a ω ↦ Y ω a) (g := fun a ω ↦ Y ω a) (memLp_Y hY hm)
    (memLp_Y hY hm) L.cov]
  simp [hY.isotropic, Matrix.trace]

omit [IsProbabilityMeasure P] in
/-- The Stein identity for linear tests: `E H = I - E [r Yᵀ]`. -/
theorem integral_H_eq (hY : SteinPair P Y H r m) (hm : 2 ≤ m) (a b : ι) :
    ∫ ω, H ω a b ∂P = (if a = b then 1 else 0) - ∫ ω, r ω a * Y ω b ∂P := by
  have h := hY.stein (X b) (by rw [totalDegree_X]; omega) a
  simp only [eval_X, pderiv_X, hY.isotropic] at h
  have e : ∀ ω, ∑ j, H ω a j * eval (Y ω) (Pi.single (M := fun _ ↦ MvPolynomial ι ℝ) j 1 b) =
      H ω a b := fun ω ↦ by
    simp [Pi.single_apply]
  simp_rw [e] at h
  linarith

/-- The mean of `κ = Tr (Σ H) - Tr Σ` is `-E L(⟨r, v_bar⟩ ⟨Y, v_bar⟩)`. -/
theorem integral_kappa_eq (hY : SteinPair P Y H r m) (hm : 2 ≤ m) (L : PseudoExpectation ι ℓ) :
    ∫ ω, (∑ a, ∑ b, H ω a b * L.cov a b - L.cov.trace) ∂P =
      -∫ ω, L (centerSubst L.mean (linForm (r ω)) * centerSubst L.mean (linForm (Y ω))) ∂P := by
  have hHi : ∀ a b, Integrable (fun ω ↦ H ω a b * L.cov a b) P := fun a b ↦
    ((hY.memLp_H a b).integrable one_le_two).mul_const _
  have hS : Integrable (fun ω ↦ ∑ a, ∑ b, H ω a b * L.cov a b) P :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hHi a b
  simp_rw [apply_centerSubst_linForm_mul]
  rw [integral_sum_sum_mul (f := fun a ω ↦ r ω a) (g := fun a ω ↦ Y ω a) hY.memLp_r
    (memLp_Y hY (by omega)) L.cov, integral_sub hS (integrable_const _), integral_const,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hHi a b]
  have e : ∀ a, ∫ ω, ∑ b, H ω a b * L.cov a b ∂P =
      ∑ b, ((if a = b then 1 else 0) - ∫ ω, r ω a * Y ω b ∂P) * L.cov a b := fun a ↦ by
    rw [integral_finsetSum _ fun b _ ↦ hHi a b]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_mul_const, integral_H_eq hY hm]
  simp_rw [e, sub_mul, Finset.sum_sub_distrib]
  simp [Matrix.trace]

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] in
theorem sqrt_integral_apply_C_sq (L : PseudoExpectation ι ℓ) (h : Ω → ℝ) :
    √(∫ ω, L (C (h ω) ^ 2) ∂P) = √(∫ ω, h ω ^ 2 ∂P) := by
  simp_rw [← map_pow, PseudoExpectation.map_C]

/-- `|E κ| ≤ η`, from the Stein identity for linear tests. -/
theorem abs_integral_kappa_le (hY : SteinPair P Y H r m) (hm : 2 ≤ m) {Ks Kh η J α : ℝ}
    (hb : SteinBounds P H r Ks Kh η J α) (L : PseudoExpectation ι ℓ)
    (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    |∫ ω, (∑ a, ∑ b, H ω a b * L.cov a b - L.cov.trace) ∂P| ≤ η := by
  have hT1 := L.trace_cov_le_one hL hℓ
  have hT0 : 0 ≤ L.cov.trace := by
    rw [L.trace_cov hL hℓ]; linarith [L.sum_mean_sq_le_one hL hℓ]
  rw [integral_kappa_eq hY hm L, abs_neg]
  refine (abs_integral_apply_mul_le L (isL2_centerSubst_linForm hY.memLp_r _)
    (isL2_centerSubst_linForm (memLp_Y hY (by omega)) _) (d := 1)
    (fun ω ↦ totalDegree_centerSubst_linForm_le _ _)
    (fun ω ↦ totalDegree_centerSubst_linForm_le _ _) hℓ).trans ?_
  rw [integral_apply_centerSubst_linForm_Y_sq hY (by omega)]
  calc _ ≤ √(η ^ 2 * L.cov.trace) * √L.cov.trace := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (integral_apply_centerSubst_linForm_sq_le_trace L hℓ hY.memLp_r
          hb.residual_le)) (Real.sqrt_nonneg _)
    _ = η * L.cov.trace := by
        rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hb.η_nonneg, mul_assoc,
          Real.mul_self_sqrt hT0]
    _ ≤ η := mul_le_of_le_one_right hb.η_nonneg hT1

/-- `√(Var κ) ≤ √J ζ^{α/2}`. -/
theorem sqrt_integral_kappa_sub_sq_le (hY : SteinPair P Y H r m) {Ks Kh η J α : ℝ}
    (hb : SteinBounds P H r Ks Kh η J α) (L : PseudoExpectation ι ℓ)
    (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hcov : (ζ • (1 : Matrix ι ι ℝ) - L.cov).PosSemidef) :
    √(∫ ω, ((∑ a, ∑ b, H ω a b * L.cov a b - L.cov.trace) -
      ∫ ω, (∑ a, ∑ b, H ω a b * L.cov a b - L.cov.trace) ∂P) ^ 2 ∂P) ≤ √J * ζ ^ (α / 2) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (L.cov * H ω).trace) P := by
    have : (fun ω ↦ (L.cov * H ω).trace) = fun ω ↦ ∑ a, ∑ b, H ω a b * L.cov a b := by
      funext ω; rw [sum_mul_cov_eq_trace]
    rw [this]
    exact (memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun b _ ↦
      (hY.memLp_H a b).mul_const _).aestronglyMeasurable
  have hvar : ∫ ω, ((∑ a, ∑ b, H ω a b * L.cov a b - L.cov.trace) -
      ∫ ω, (∑ a, ∑ b, H ω a b * L.cov a b - L.cov.trace) ∂P) ^ 2 ∂P =
      variance (fun ω ↦ (L.cov * H ω).trace) P := by
    simp_rw [sum_mul_cov_eq_trace]
    rw [← variance_sub_const hmeas L.cov.trace, variance_eq_integral
      (X := fun ω ↦ (L.cov * H ω).trace - L.cov.trace) (hmeas.aemeasurable.sub_const _)]
  rw [hvar]
  have hv := hb.variance_trace_le L.cov ζ (L.posSemidef_cov hℓ) (L.trace_cov_le_one hL hℓ) hζ
    hcov
  calc _ ≤ √(J * ζ ^ α) := Real.sqrt_le_sqrt hv
    _ = √J * ζ ^ (α / 2) := by
      rw [Real.sqrt_mul' J (Real.rpow_nonneg hζ α), Real.sqrt_eq_rpow (ζ ^ α),
        ← Real.rpow_mul hζ]
      ring_nf

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem isL2_quadForm {B : Ω → Matrix ι ι ℝ} (hB : ∀ a b, MemLp (fun ω ↦ B ω a b) 2 P) :
    IsL2 P fun ω ↦ quadForm (B ω) :=
  (IsL2.sum Finset.univ fun a _ ↦ IsL2.sum Finset.univ fun b _ ↦
    isL2_C_mul (hB a b) (X a * X b)).congr fun ω ↦ by simp only [quadForm, mul_assoc]

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem isL2_C_apply_quadForm {B : Ω → Matrix ι ι ℝ} (hB : ∀ a b, MemLp (fun ω ↦ B ω a b) 2 P)
    (L : PseudoExpectation ι ℓ) :
    IsL2 P fun ω ↦ (C (L (quadForm (B ω))) : MvPolynomial ι ℝ) :=
  (isL2_C_mul (memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦
    (hB a b).mul_const (L (X a * X b))) 1).congr fun ω ↦ by
      simp [quadForm, map_sum, mul_assoc]

omit [DecidableEq ι] in
/-- The weight of `q''(W)`, written through its centered pieces. -/
theorem weight_eq_pieces (L : PseudoExpectation ι ℓ) (hL : L.Satisfies (sphereSystem ι))
    (hℓ : 2 ≤ ℓ) (c : ℝ) (B : Matrix ι ι ℝ) (E : ℝ) :
    C c * (centerSubst L.mean (quadForm B) - C (1 - ∑ i, L.mean i ^ 2)) +
        centerSubst L.mean (linForm (B *ᵥ L.mean)) =
      C c * ((quadForm B - C (L (quadForm B)) +
          C (-2) * centerSubst L.mean (linForm (symmPart B *ᵥ L.mean))) +
        (C ((∑ a, ∑ b, B a b * L.cov a b - L.cov.trace) - E) + C E)) +
      centerSubst L.mean (linForm (B *ᵥ L.mean)) := by
  have h := centerSubst_quadForm_sub_apply L B
  rw [apply_centerSubst_quadForm] at h
  rw [L.trace_cov hL hℓ]
  have e : centerSubst L.mean (quadForm B) = quadForm B - C (L (quadForm B)) +
      C (-2) * centerSubst L.mean (linForm (symmPart B *ᵥ L.mean)) +
        C (∑ a, ∑ b, B a b * L.cov a b) := by
    simp only [map_neg, map_ofNat] at h ⊢
    linear_combination h
  rw [e]
  simp only [map_sub]
  ring

/-- **The norm of the weight of `q''(W)`**:
`√(E L A²) ≤ √V + (2 K_s + K_h) √ζ + √J ζ^{α/2} + η`. -/
theorem sqrt_integral_weight_sq_le (hY : SteinPair P Y H r m) (hm : 2 ≤ m)
    {Ks Kh η J α : ℝ} (hb : SteinBounds P H r Ks Kh η J α) (L : PseudoExpectation ι ℓ)
    (hL : L.Satisfies (sphereSystem ι)) (hℓ : 4 ≤ ℓ) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hcov : (ζ • (1 : Matrix ι ι ℝ) - L.cov).PosSemidef) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    √(∫ ω, L ((C c * (centerSubst L.mean (quadForm (H ω)) - C (1 - ∑ i, L.mean i ^ 2)) +
        centerSubst L.mean (linForm (H ω *ᵥ L.mean))) ^ 2) ∂P) ≤
      √(∫ ω, L.var (quadForm (H ω)) ∂P) + (2 * Ks + Kh) * √ζ + √J * ζ ^ (α / 2) + η := by
  have hℓ2 : 2 ≤ ℓ := by omega
  have hμ := L.sum_mean_sq_le_one hL hℓ2
  set κ : Ω → ℝ := fun ω ↦ ∑ a, ∑ b, H ω a b * L.cov a b - L.cov.trace
  set E := ∫ ω, κ ω ∂P
  set D₁ : Ω → MvPolynomial ι ℝ := fun ω ↦ quadForm (H ω) - C (L (quadForm (H ω)))
  set D₂ : Ω → MvPolynomial ι ℝ := fun ω ↦
    C (-2) * centerSubst L.mean (linForm (symmPart (H ω) *ᵥ L.mean))
  set D₃ : Ω → MvPolynomial ι ℝ := fun ω ↦ C (κ ω - E)
  set D₃' : Ω → MvPolynomial ι ℝ := fun _ ↦ C E
  set D₄ : Ω → MvPolynomial ι ℝ := fun ω ↦ centerSubst L.mean (linForm (H ω *ᵥ L.mean))
  have hX : ∀ ω, (C c * (centerSubst L.mean (quadForm (H ω)) - C (1 - ∑ i, L.mean i ^ 2)) +
      centerSubst L.mean (linForm (H ω *ᵥ L.mean))) =
        C c * ((D₁ ω + D₂ ω) + (D₃ ω + D₃' ω)) + D₄ ω :=
    fun ω ↦ weight_eq_pieces L hL hℓ2 c (H ω) E
  simp_rw [hX]
  -- square integrability and degrees
  have hκ : MemLp κ 2 P := (memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun b _ ↦
    (hY.memLp_H a b).mul_const _).sub (memLp_const _)
  have i₁ : IsL2 P D₁ := (isL2_quadForm hY.memLp_H).sub (isL2_C_apply_quadForm hY.memLp_H L)
  have i₂ : IsL2 P D₂ :=
    (isL2_centerSubst_linForm (memLp_mulVec (memLp_symmPart hY.memLp_H) _) _).C_mul _
  have i₃ : IsL2 P D₃ := (isL2_C_mul (hκ.sub (memLp_const E)) 1).congr fun ω ↦ mul_one _
  have i₃' : IsL2 P D₃' := isL2_const _
  have i₄ : IsL2 P D₄ := isL2_centerSubst_linForm (memLp_mulVec hY.memLp_H _) _
  have d₁ : ∀ ω, (D₁ ω).totalDegree ≤ 2 := fun ω ↦ (totalDegree_sub_le_of_le
    (totalDegree_quadForm_le _) (totalDegree_C _).le).trans (by simp)
  have d₂ : ∀ ω, (D₂ ω).totalDegree ≤ 2 := fun ω ↦
    ((totalDegree_C_mul_le _ _).trans (totalDegree_centerSubst_linForm_le _ _)).trans (by simp)
  have d₃ : ∀ ω, (D₃ ω).totalDegree ≤ 2 := fun ω ↦ by
    simp only [D₃, totalDegree_C, zero_le]
  have d₃' : ∀ ω, (D₃' ω).totalDegree ≤ 2 := fun ω ↦ by simp [D₃']
  have d₄ : ∀ ω, (D₄ ω).totalDegree ≤ 2 := fun ω ↦
    (totalDegree_centerSubst_linForm_le _ _).trans (by simp)
  have d₁₂ : ∀ ω, (D₁ ω + D₂ ω).totalDegree ≤ 2 := fun ω ↦
    (totalDegree_add_le_of_le (d₁ ω) (d₂ ω)).trans (max_self 2).le
  have d₃₃ : ∀ ω, (D₃ ω + D₃' ω).totalDegree ≤ 2 := fun ω ↦
    (totalDegree_add_le_of_le (d₃ ω) (d₃' ω)).trans (max_self 2).le
  have dX : ∀ ω, (C c * ((D₁ ω + D₂ ω) + (D₃ ω + D₃' ω))).totalDegree ≤ 2 := fun ω ↦
    (totalDegree_C_mul_le _ _).trans ((totalDegree_add_le_of_le (d₁₂ ω) (d₃₃ ω)).trans
      (max_self 2).le)
  have iX : IsL2 P fun ω ↦ C c * ((D₁ ω + D₂ ω) + (D₃ ω + D₃' ω)) :=
    ((i₁.add i₂).add (i₃.add i₃')).C_mul c
  -- the pieces
  have n₁ : √(∫ ω, L (D₁ ω ^ 2) ∂P) = √(∫ ω, L.var (quadForm (H ω)) ∂P) := by
    simp_rw [D₁, apply_sub_C_sq]
  have n₂ : √(∫ ω, L (D₂ ω ^ 2) ∂P) ≤ 2 * Ks * √ζ := by
    simp only [D₂]
    rw [sqrt_integral_apply_C_mul_sq, abs_neg, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc _ ≤ √(ζ * Ks ^ 2) := Real.sqrt_le_sqrt (integral_apply_centerSubst_linForm_sq_le L hζ
          hcov hμ (memLp_symmPart hY.memLp_H) hb.sqMeanLE_symmPart)
      _ = Ks * √ζ := by rw [Real.sqrt_mul hζ, Real.sqrt_sq hb.Ks_nonneg, mul_comm]
  have n₃ : √(∫ ω, L (D₃ ω ^ 2) ∂P) ≤ √J * ζ ^ (α / 2) := by
    simp only [D₃]
    rw [sqrt_integral_apply_C_sq]
    exact sqrt_integral_kappa_sub_sq_le hY hb L hL hℓ2 hζ hcov
  have n₃' : √(∫ ω, L (D₃' ω ^ 2) ∂P) ≤ η := by
    simp only [D₃']
    rw [sqrt_integral_apply_C_sq, integral_const, probReal_univ, one_smul, Real.sqrt_sq_eq_abs]
    exact abs_integral_kappa_le hY hm hb L hL hℓ2
  have n₄ : √(∫ ω, L (D₄ ω ^ 2) ∂P) ≤ Kh * √ζ := by
    calc _ ≤ √(ζ * Kh ^ 2) := Real.sqrt_le_sqrt (integral_apply_centerSubst_linForm_sq_le L hζ
          hcov hμ hY.memLp_H hb.sqMeanLE)
      _ = Kh * √ζ := by rw [Real.sqrt_mul hζ, Real.sqrt_sq hb.Kh_nonneg, mul_comm]
  have hcabs : |c| ≤ 1 := by rw [abs_of_nonneg hc0]; exact hc1
  calc _ ≤ √(∫ ω, L ((C c * ((D₁ ω + D₂ ω) + (D₃ ω + D₃' ω))) ^ 2) ∂P) +
        √(∫ ω, L (D₄ ω ^ 2) ∂P) := sqrt_integral_apply_add_sq_le L iX i₄ dX d₄ (by omega)
    _ ≤ √(∫ ω, L (((D₁ ω + D₂ ω) + (D₃ ω + D₃' ω)) ^ 2) ∂P) + √(∫ ω, L (D₄ ω ^ 2) ∂P) := by
        rw [sqrt_integral_apply_C_mul_sq]
        gcongr
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hcabs
    _ ≤ (√(∫ ω, L ((D₁ ω + D₂ ω) ^ 2) ∂P) + √(∫ ω, L ((D₃ ω + D₃' ω) ^ 2) ∂P)) +
        √(∫ ω, L (D₄ ω ^ 2) ∂P) := by
        gcongr
        exact sqrt_integral_apply_add_sq_le L (i₁.add i₂) (i₃.add i₃') d₁₂ d₃₃ (by omega)
    _ ≤ ((√(∫ ω, L (D₁ ω ^ 2) ∂P) + √(∫ ω, L (D₂ ω ^ 2) ∂P)) +
        (√(∫ ω, L (D₃ ω ^ 2) ∂P) + √(∫ ω, L (D₃' ω ^ 2) ∂P))) +
          √(∫ ω, L (D₄ ω ^ 2) ∂P) := by
        gcongr
        · exact sqrt_integral_apply_add_sq_le L i₁ i₂ d₁ d₂ (by omega)
        · exact sqrt_integral_apply_add_sq_le L i₃ i₃' d₃ d₃' (by omega)
    _ ≤ _ := by
        rw [n₁]
        nlinarith [n₂, n₃, n₃', n₄]

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem isL2_centerSubst_quadForm {B : Ω → Matrix ι ι ℝ}
    (hB : ∀ a b, MemLp (fun ω ↦ B ω a b) 2 P) (μ : ι → ℝ) :
    IsL2 P fun ω ↦ centerSubst μ (quadForm (B ω)) :=
  (IsL2.sum Finset.univ fun a _ ↦ IsL2.sum Finset.univ fun b _ ↦
    isL2_C_mul (hB a b) ((X a - C (μ a)) * (X b - C (μ b)))).congr fun ω ↦ by
      simp only [centerSubst_quadForm, mul_assoc]

theorem isL2_weight (hY : SteinPair P Y H r m) (μ : ι → ℝ) (c : ℝ) :
    IsL2 P fun ω ↦ C c * (centerSubst μ (quadForm (H ω)) - C (1 - ∑ i, μ i ^ 2)) +
      centerSubst μ (linForm (H ω *ᵥ μ)) :=
  (((isL2_centerSubst_quadForm hY.memLp_H μ).sub (isL2_const _)).C_mul c).add
    (isL2_centerSubst_linForm (memLp_mulVec hY.memLp_H μ) μ)

omit [DecidableEq ι] in
theorem totalDegree_weight_le (μ : ι → ℝ) (c : ℝ) (B : Matrix ι ι ℝ) :
    (C c * (centerSubst μ (quadForm B) - C (1 - ∑ i, μ i ^ 2)) +
      centerSubst μ (linForm (B *ᵥ μ))).totalDegree ≤ 2 :=
  (totalDegree_add_le_of_le ((totalDegree_C_mul_le _ _).trans (totalDegree_sub_le_of_le
    (totalDegree_centerSubst_quadForm_le μ B) (totalDegree_C _).le))
    ((totalDegree_centerSubst_linForm_le _ _).trans one_le_two)).trans (by simp)

end Estimates

end AntiConcentration.Interp

end SoS
