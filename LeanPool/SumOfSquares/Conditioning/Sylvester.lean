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

public import LeanPool.SumOfSquares.Conditioning.Matching
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Algebra.Order.Star.Real

/-!
# Conditioning on quadratic weights: the Sylvester bound

Let `L` be a sphere pseudo-expectation in `z = (z_a)_{a ∈ κ}` with second moment `M = L z zᵀ`,
and `M = ∑ᵢ wᵢ uᵢ uᵢᵀ` an atomic decomposition with `wᵢ ≥ 0` and unit `uᵢ`. With the
pseudo-inverse square root `M^{-1/2}` (`SoS.Conditioning.invSqrt`, `0` on the kernel), the
**conditioning weights** (`SoS.Conditioning.sylvWeight`) are

* `r (some i) = wᵢ ⟨M^{-1/2} uᵢ, z⟩²`, of value `L r = wᵢ`
  (`SoS.PseudoExpectation.apply_sylvWeight_some`), and
* the kernel term `r none = zᵀ (I - M^{-1/2} M M^{-1/2}) z`, of value `0`
  (`SoS.PseudoExpectation.apply_sylvWeight_none`);

sums of squares of degree `2` (`SoS.Conditioning.isSumSq_sylvWeight`,
`SoS.Conditioning.totalDegree_sylvWeight_le`) with `∑ r = ‖z‖²` exactly
(`SoS.Conditioning.sum_sylvWeight`). For a symmetric `B`, `b = zᵀ B z`, and `L` of degree at
least `6`, the weighted variances (`SoS.PseudoExpectation.weightedVar`) obey

  `∑_{L r > 0} (L (r b²) - L (r b)² / L r) ≤ 2 L (zᵀ B² z - b²) + 2 ∑ᵢ wᵢ g_B(uᵢ)`,

`g_B(x) = xᵀ B² x - (xᵀ B x)²` (`SoS.PseudoExpectation.sum_weightedVar_sylvWeight_le`). With the
matching atoms (`SoS.PseudoExpectation.exists_atoms_sum_gFun_le`) and a random `B` with
`E B² ≤ K² I`, the expected weighted variance is at most `6 L g`
(`SoS.PseudoExpectation.exists_sylvWeight_integral_le`).

**Proof sketch.** Write `M = U diag(λ) Uᵀ`, `U` orthogonal, `λ ≥ 0`; a function of `M` is
`U diag(f(λ)) Uᵀ`. So `Q = I - M^{-1/2} M M^{-1/2}` projects on the kernel, `M Q = 0`, and
`M^{-1/2} M = M^{1/2}`. As `∑ᵢ wᵢ uᵢᵀ Q uᵢ = Tr (Q M) = 0`, `Q uᵢ = 0` when `wᵢ > 0`, whence
`L ⟨M^{-1/2} uᵢ, z⟩² = uᵢᵀ (I - Q) uᵢ = 1`; the kernel term has value `Tr (Q M) = 0`. Put
`aᵢ = ⟨M^{-1/2} uᵢ, z⟩`, `cᵢ = uᵢᵀ B uᵢ`, `hᵢ = ⟨S uᵢ, z⟩` with `S = U (2 B_tildeᵢⱼ/(√λᵢ + √λⱼ))
Uᵀ`,
`B_tilde = Uᵀ B U` (and `0/0 = 0`), so that `M^{1/2} S + S M^{1/2} = 2 (B - Q B Q)`. Each
coordinate of
`Q z` has `L ((Q z)ₐ²) = 0`, so by zero factors `L ((zᵀ Q B Q z) f) = 0` and `L ((zᵀ Q z) f) = 0`.
With `𝒯 = Tr (S M S M)` this gives `∑ᵢ wᵢ L ((aᵢ b - hᵢ)²) = 𝒯 - L (b²)` (by
`∑ᵢ wᵢ aᵢ² = ‖z‖² - zᵀ Q z` and `∑ᵢ wᵢ aᵢ hᵢ = zᵀ M^{1/2} S z = b - zᵀ Q B Q z`) and
`∑ᵢ wᵢ L ((cᵢ aᵢ - hᵢ)²) = 𝒯 - ∑ᵢ wᵢ cᵢ²` (by `L (aᵢ hᵢ) = uᵢᵀ M^{1/2} S uᵢ = cᵢ`), using
`∑ᵢ wᵢ hᵢ² = zᵀ S M S z`. Entrywise `4 λᵢ λⱼ/(√λᵢ + √λⱼ)² ≤ (λᵢ + λⱼ)/2`, so
`𝒯 ≤ Tr (M B²) = L (zᵀ B² z) = ∑ᵢ wᵢ uᵢᵀ B² uᵢ`. Finally the weighted variance of the atom `i`
is `wᵢ` times the variance of `b` under `f ↦ L (aᵢ² f)`, at most `wᵢ L (aᵢ² (b - cᵢ)²)`, and
`2 (a b - h)² + 2 (c a - h)² = a² (b - c)² + (a (b + c) - 2 h)²`. Integrating over `B` and the
matching bound `∑ᵢ wᵢ g(uᵢ) ≤ 2 L g` give `2 L g + 4 L g`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory

namespace Conditioning

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- The pseudo-inverse square root `M^{-1/2}` of a symmetric matrix: `λ ↦ λ^{-1/2}` on the
eigenvalues `λ > 0` and `0` on the others (with `0⁻¹ = 0`). -/
noncomputable def invSqrt (M : Matrix κ κ ℝ) : Matrix κ κ ℝ := cfc (fun x : ℝ ↦ (√x)⁻¹) M

/-- The conditioning weights of an atomic decomposition `M = ∑ᵢ wᵢ uᵢ uᵢᵀ`: the atom terms
`wᵢ ⟨M^{-1/2} uᵢ, z⟩²` and the kernel term `zᵀ (I - M^{-1/2} M M^{-1/2}) z`. -/
noncomputable def sylvWeight (M : Matrix κ κ ℝ) (w : Fin n → ℝ) (u : Fin n → κ → ℝ) :
    Option (Fin n) → MvPolynomial κ ℝ
  | none => quadForm (1 - invSqrt M * M * invSqrt M)
  | some i => C (w i) * linForm (invSqrt M *ᵥ u i) ^ 2

/-! ### The functional calculus in an eigenbasis -/

/-- An orthonormal eigenbasis `U` of a symmetric matrix computes its functional calculus:
`f(M) = U diag(f(λ)) Uᵀ`. -/
private theorem exists_eig {M : Matrix κ κ ℝ} (hM : M.IsHermitian) :
    ∃ U : Matrix κ κ ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * diagonal hM.eigenvalues * Uᵀ ∧
      ∀ f : ℝ → ℝ, cfc f M = U * diagonal (fun i ↦ f (hM.eigenvalues i)) * Uᵀ := by
  have hcfc : ∀ f : ℝ → ℝ, cfc f M = (hM.eigenvectorUnitary : Matrix κ κ ℝ) *
      diagonal (fun i ↦ f (hM.eigenvalues i)) * (hM.eigenvectorUnitary : Matrix κ κ ℝ)ᵀ := by
    intro f
    rw [hM.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id]
    rfl
  refine ⟨hM.eigenvectorUnitary, ?_, ?_, ?_, hcfc⟩
  · have := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · conv_lhs => rw [← cfc_id ℝ M hM.isSelfAdjoint, hcfc]
    rfl

/-- `U A Uᵀ · U B Uᵀ = U (A B) Uᵀ` for orthogonal `U`. -/
private theorem conj_mul_conj {U : Matrix κ κ ℝ} (hU : Uᵀ * U = 1) (A B : Matrix κ κ ℝ) :
    U * A * Uᵀ * (U * B * Uᵀ) = U * (A * B) * Uᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

omit [DecidableEq κ] in
private theorem transpose_conj (U A : Matrix κ κ ℝ) : (U * A * Uᵀ)ᵀ = U * Aᵀ * Uᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

private theorem trace_conj {U : Matrix κ κ ℝ} (hU : Uᵀ * U = 1) (A : Matrix κ κ ℝ) :
    (U * A * Uᵀ).trace = A.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- `M^{-1/2}` is symmetric. -/
private theorem transpose_invSqrt (M : Matrix κ κ ℝ) : (invSqrt M)ᵀ = invSqrt M := by
  have h : IsSelfAdjoint (invSqrt M) := cfc_predicate _ M
  rwa [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

/-- The kernel projection `I - M^{-1/2} M M^{-1/2}`. -/
private noncomputable def kerProj (M : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  1 - invSqrt M * M * invSqrt M

private theorem inv_sqrt_mul_mul_inv_sqrt (x : ℝ) :
    (√x)⁻¹ * x * (√x)⁻¹ = if 0 < x then 1 else 0 := by
  split_ifs with h
  · have h1 : √x ≠ 0 := Real.sqrt_ne_zero'.2 h
    have h2 := Real.mul_self_sqrt h.le
    field_simp
    linarith
  · rw [Real.sqrt_eq_zero'.2 (not_lt.1 h)]
    simp

private theorem inv_sqrt_mul (x : ℝ) : (√x)⁻¹ * x = √x := by
  rcases le_or_gt x 0 with h | h
  · simp [Real.sqrt_eq_zero'.2 h]
  · rw [inv_mul_eq_div, Real.div_sqrt]

/-- The kernel projection in an eigenbasis. -/
private theorem kerProj_eq {M U : Matrix κ κ ℝ} {d : κ → ℝ} (hU₁ : Uᵀ * U = 1)
    (hU₂ : U * Uᵀ = 1) (hMd : M = U * diagonal d * Uᵀ)
    (hcfc : ∀ f : ℝ → ℝ, cfc f M = U * diagonal (fun i ↦ f (d i)) * Uᵀ) :
    kerProj M = U * diagonal (fun i ↦ if 0 < d i then 0 else 1) * Uᵀ := by
  rw [kerProj, invSqrt, hcfc, hMd]
  rw [conj_mul_conj hU₁, conj_mul_conj hU₁, diagonal_mul_diagonal, diagonal_mul_diagonal]
  have h1 : (1 : Matrix κ κ ℝ) = U * diagonal (fun _ ↦ 1) * Uᵀ := by
    rw [diagonal_one, Matrix.mul_one, hU₂]
  rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  congr 3
  funext i
  rw [inv_sqrt_mul_mul_inv_sqrt]
  split_ifs <;> norm_num

/-- The kernel projection is positive semidefinite. -/
private theorem posSemidef_kerProj (M : Matrix κ κ ℝ) : (kerProj M).PosSemidef := by
  by_cases hM : M.IsHermitian
  · obtain ⟨U, hU₁, hU₂, hMd, hcfc⟩ := exists_eig hM
    rw [kerProj_eq hU₁ hU₂ hMd hcfc]
    have h := (PosSemidef.diagonal (d := fun i ↦ if 0 < hM.eigenvalues i then (0 : ℝ) else 1)
      fun i ↦ by dsimp; split_ifs <;> norm_num).mul_mul_conjTranspose_same U
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · have h0 : invSqrt M = 0 :=
      cfc_apply_of_not_predicate M (by rwa [← isHermitian_iff_isSelfAdjoint])
    rw [kerProj, h0, Matrix.mul_zero, sub_zero]
    exact PosSemidef.one

/-- The entrywise bound behind `Tr (S M S M) ≤ Tr (B² M)`:
`(2β/(x+y))² x² y² ≤ β² (x² + y²)/2` for `x, y ≥ 0`. -/
private theorem sylv_entry_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (β : ℝ) :
    (2 * β / (x + y)) ^ 2 * (x ^ 2 * y ^ 2) ≤ β ^ 2 * ((x ^ 2 + y ^ 2) / 2) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · rw [← h, div_zero, sq, zero_mul, zero_mul]
    positivity
  · have key := mul_nonneg (sq_nonneg β)
      (mul_nonneg (sq_nonneg (x - y)) (by positivity : 0 ≤ x ^ 2 + 4 * x * y + y ^ 2))
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [key]

/-- **The Sylvester solution** in an eigenbasis `M = U diag(d) Uᵀ`, `d ≥ 0`:
`S = U (2 B_tildeᵢⱼ / (√dᵢ + √dⱼ)) Uᵀ` with `B_tilde = Uᵀ B U` solves
`M^{1/2} S + S M^{1/2} = 2 (B - Q B Q)` for the kernel projection `Q`, and
`Tr (S M S M) ≤ Tr (B² M)`. -/
private theorem exists_sylvester {M U : Matrix κ κ ℝ} {d : κ → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hU₁ : Uᵀ * U = 1) (hU₂ : U * Uᵀ = 1) (hMd : M = U * diagonal d * Uᵀ)
    (hNM : invSqrt M * M = U * diagonal (fun i ↦ √(d i)) * Uᵀ)
    (hQ : kerProj M = U * diagonal (fun i ↦ if 0 < d i then 0 else 1) * Uᵀ)
    {B : Matrix κ κ ℝ} (hB : B.IsSymm) : ∃ S : Matrix κ κ ℝ, Sᵀ = S ∧
      invSqrt M * M * S + S * (invSqrt M * M) = (2 : ℝ) • (B - kerProj M * B * kerProj M) ∧
      (S * M * S * M).trace ≤ (B * B * M).trace := by
  set B' := Uᵀ * B * U with hB'
  have hBB : B = U * B' * Uᵀ := by
    rw [hB', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₂, Matrix.one_mul, Matrix.mul_assoc,
      hU₂, Matrix.mul_one]
  have hB's : ∀ i j, B' j i = B' i j := fun i j ↦ by
    have h : B'ᵀ = B' := by
      rw [hB', transpose_mul, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
    exact congrFun (congrFun h i) j
  set S' : Matrix κ κ ℝ := of fun i j ↦ 2 * B' i j / (√(d i) + √(d j)) with hS'
  have hS's : ∀ i j, S' j i = S' i j := fun i j ↦ by
    simp only [hS', of_apply, hB's i j, add_comm]
  refine ⟨U * S' * Uᵀ, ?_, ?_, ?_⟩
  · rw [transpose_conj]
    congr 2
    ext i j
    rw [transpose_apply]
    exact hS's i j
  · rw [hNM, conj_mul_conj hU₁, conj_mul_conj hU₁, ← Matrix.add_mul, ← Matrix.mul_add, hQ, hBB,
      conj_mul_conj hU₁, conj_mul_conj hU₁, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
      Matrix.sub_apply, hS', of_apply, smul_eq_mul]
    by_cases h : 0 < d i ∨ 0 < d j
    · have hs : 0 < √(d i) + √(d j) := by
        rcases h with h | h
        · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 h) (Real.sqrt_nonneg _)
        · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 h)
      have hq : (if 0 < d i then (0 : ℝ) else 1) * (if 0 < d j then 0 else 1) = 0 := by
        rcases h with h | h <;> simp [h]
      rw [show √(d i) * (2 * B' i j / (√(d i) + √(d j))) + 2 * B' i j / (√(d i) + √(d j)) *
          √(d j) = (√(d i) + √(d j)) * (2 * B' i j / (√(d i) + √(d j))) by ring,
        mul_div_cancel₀ _ hs.ne']
      linear_combination (2 * B' i j) * hq
    · rw [not_or, not_lt, not_lt] at h
      have hi : d i = 0 := le_antisymm h.1 (hd i)
      have hj : d j = 0 := le_antisymm h.2 (hd j)
      simp [hi, hj]
  · rw [hMd, hBB]
    simp only [conj_mul_conj hU₁, trace_conj hU₁]
    have e1 : (S' * diagonal d * S' * diagonal d).trace =
        ∑ i, ∑ j, S' i j * d j * S' j i * d i := by
      have hSD : S' * diagonal d = of fun i j ↦ S' i j * d j := by
        ext i j
        rw [mul_diagonal, of_apply]
      simp only [Matrix.trace, Matrix.diag, mul_diagonal, hSD]
      simp only [Matrix.mul_apply, of_apply, Finset.sum_mul]
    have e2 : (B' * B' * diagonal d).trace = ∑ i, ∑ j, B' i j * B' j i * d i := by
      simp only [Matrix.trace, Matrix.diag, mul_diagonal]
      simp only [Matrix.mul_apply, Finset.sum_mul]
    have hswap : ∑ i, ∑ j, B' i j * B' j i * d j = ∑ i, ∑ j, B' i j * B' j i * d i := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    have hterm : ∀ i j, S' i j * d j * S' j i * d i ≤
        B' i j * B' j i * d i / 2 + B' i j * B' j i * d j / 2 := fun i j ↦ by
      have h := sylv_entry_le (Real.sqrt_nonneg (d i)) (Real.sqrt_nonneg (d j)) (B' i j)
      rw [Real.sq_sqrt (hd i), Real.sq_sqrt (hd j)] at h
      rw [hS's i j, hB's i j]
      simp only [hS', of_apply]
      nlinarith [h]
    rw [e1, e2]
    calc ∑ i, ∑ j, S' i j * d j * S' j i * d i
        ≤ ∑ i, ∑ j, (B' i j * B' j i * d i / 2 + B' i j * B' j i * d j / 2) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
      _ = ∑ i, ∑ j, B' i j * B' j i * d i := by
        simp only [sum_add_distrib, ← sum_div, hswap]
        ring

/-- The matrix facts for a positive semidefinite `M`: the kernel projection `Q` is a symmetric
idempotent with `M Q = 0`, `M^{1/2} = M^{-1/2} M` is symmetric, and the Sylvester solution. -/
private theorem sylv_facts {M : Matrix κ κ ℝ} (hM : M.PosSemidef) :
    (kerProj M)ᵀ = kerProj M ∧ kerProj M * kerProj M = kerProj M ∧ M * kerProj M = 0 ∧
      (invSqrt M * M)ᵀ = invSqrt M * M ∧ ∀ B : Matrix κ κ ℝ, B.IsSymm →
        ∃ S : Matrix κ κ ℝ, Sᵀ = S ∧
          invSqrt M * M * S + S * (invSqrt M * M) = (2 : ℝ) • (B - kerProj M * B * kerProj M) ∧
          (S * M * S * M).trace ≤ (B * B * M).trace := by
  obtain ⟨U, hU₁, hU₂, hMd, hcfc⟩ := exists_eig hM.1
  have hd := hM.eigenvalues_nonneg
  generalize hM.1.eigenvalues = d at hd hMd hcfc
  have hQ := kerProj_eq hU₁ hU₂ hMd hcfc
  have hNM : invSqrt M * M = U * diagonal (fun i ↦ √(d i)) * Uᵀ := by
    rw [invSqrt, hcfc, hMd, conj_mul_conj hU₁, diagonal_mul_diagonal]
    simp only [inv_sqrt_mul]
  refine ⟨?_, ?_, ?_, ?_, fun B hB ↦ exists_sylvester hd hU₁ hU₂ hMd hNM hQ hB⟩
  · rw [hQ, transpose_conj, diagonal_transpose]
  · rw [hQ, conj_mul_conj hU₁, diagonal_mul_diagonal]
    congr 3
    funext i
    split_ifs <;> norm_num
  · rw [hQ, hMd, conj_mul_conj hU₁, diagonal_mul_diagonal]
    have h0 : (fun i ↦ d i * if 0 < d i then (0 : ℝ) else 1) = 0 := by
      funext i
      split_ifs with h
      · simp
      · simp [le_antisymm (not_lt.1 h) (hd i)]
    rw [h0]
    simp
  · rw [hNM, transpose_conj, diagonal_transpose]

omit [Fintype κ] [DecidableEq κ] in
/-- `M = ∑ᵢ wᵢ uᵢ uᵢᵀ` with `wᵢ ≥ 0` is positive semidefinite. -/
private theorem posSemidef_of_sum {M : Matrix κ κ ℝ} {w : Fin n → ℝ} {u : Fin n → κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hM : ∑ i, w i • vecMulVec (u i) (u i) = M) : M.PosSemidef := by
  rw [← hM]
  refine posSemidef_sum _ fun i _ ↦ ?_
  have h := (posSemidef_vecMulVec_self_star (u i)).smul (hw i)
  rwa [star_trivial] at h

omit [DecidableEq κ] in
/-- An atom of positive weight is orthogonal to the kernel: `Q uᵢ = 0`. -/
private theorem mulVec_eq_zero_of_pos {M Q : Matrix κ κ ℝ} {w : Fin n → ℝ}
    {u : Fin n → κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hM : ∑ i, w i • vecMulVec (u i) (u i) = M)
    (hQt : Qᵀ = Q) (hQQ : Q * Q = Q) (hMQ : M * Q = 0) {i : Fin n} (hi : 0 < w i) :
    Q *ᵥ u i = 0 := by
  have hsq : ∀ j, u j ⬝ᵥ (Q *ᵥ u j) = (Q *ᵥ u j) ⬝ᵥ (Q *ᵥ u j) := fun j ↦ by
    rw [dotProduct_mulVec (Q *ᵥ u j), ← mulVec_transpose, hQt, mulVec_mulVec, hQQ,
      dotProduct_comm]
  have hsum : ∑ j, w j * (u j ⬝ᵥ (Q *ᵥ u j)) = 0 := by
    have h0 : (Q * M).trace = 0 := by rw [trace_mul_comm, hMQ, trace_zero]
    rw [← hM, Matrix.mul_sum, trace_sum] at h0
    rw [← h0]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, mul_vecMulVec, trace_vecMulVec, smul_eq_mul,
      dotProduct_comm]
  have hnn : ∀ j ∈ univ, 0 ≤ w j * (u j ⬝ᵥ (Q *ᵥ u j)) := fun j _ ↦
    mul_nonneg (hw j) (by rw [hsq]; exact Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _)
  have h := (sum_eq_zero_iff_of_nonneg hnn).1 hsum i (mem_univ i)
  rw [hsq] at h
  exact dotProduct_self_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hi.ne')

/-- The conditioning weights are sums of squares. -/
theorem isSumSq_sylvWeight (M : Matrix κ κ ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u : Fin n → κ → ℝ) (o : Option (Fin n)) : IsSumSq (sylvWeight M w u o) := by
  cases o with
  | none => exact isSumSq_quadForm (posSemidef_kerProj M)
  | some i =>
    have h : (C (w i) : MvPolynomial κ ℝ) = C (√(w i)) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt (hw i)]
    rw [sylvWeight, h, ← mul_pow]
    exact IsSumSq.sq _

/-- The conditioning weights have degree at most `2`. -/
theorem totalDegree_sylvWeight_le (M : Matrix κ κ ℝ) (w : Fin n → ℝ) (u : Fin n → κ → ℝ)
    (o : Option (Fin n)) : (sylvWeight M w u o).totalDegree ≤ 2 := by
  cases o with
  | none => exact totalDegree_quadForm_le _
  | some i =>
    refine (totalDegree_C_mul_le _ _).trans ?_
    simpa using totalDegree_pow_le_of_le 2 (totalDegree_linForm_le (invSqrt M *ᵥ u i))

omit [DecidableEq κ] in
/-- The quadratic form of a finite sum. -/
private theorem quadForm_sum {α : Type*} (s : Finset α) (A : α → Matrix κ κ ℝ) :
    quadForm (∑ j ∈ s, A j) = ∑ j ∈ s, quadForm (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadForm]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, quadForm_add, ih]

omit [DecidableEq κ] in
/-- `⟨x, z⟩ ⟨y, z⟩ = zᵀ (x yᵀ) z`. -/
private theorem linForm_mul_linForm (x y : κ → ℝ) :
    linForm x * linForm y = quadForm (vecMulVec x y) := by
  simp only [linForm, quadForm, sum_mul_sum, vecMulVec_apply, C_mul]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

omit [DecidableEq κ] in
/-- `∑ᵢ wᵢ ⟨A uᵢ, z⟩ ⟨A' uᵢ, z⟩ = zᵀ (A M A'ᵀ) z` for `M = ∑ᵢ wᵢ uᵢ uᵢᵀ`. -/
private theorem sum_C_mul_linForm_mul {M : Matrix κ κ ℝ} {w : Fin n → ℝ} {u : Fin n → κ → ℝ}
    (hM : ∑ i, w i • vecMulVec (u i) (u i) = M) (A A' : Matrix κ κ ℝ) :
    ∑ i, C (w i) * (linForm (A *ᵥ u i) * linForm (A' *ᵥ u i)) = quadForm (A * M * A'ᵀ) := by
  simp only [linForm_mul_linForm, ← quadForm_smul, ← quadForm_sum]
  congr 1
  rw [← hM, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- The conditioning weights sum to `‖z‖²`. -/
theorem sum_sylvWeight {M : Matrix κ κ ℝ} {w : Fin n → ℝ} {u : Fin n → κ → ℝ}
    (hM : ∑ i, w i • vecMulVec (u i) (u i) = M) : ∑ o, sylvWeight M w u o = ∑ a, X a ^ 2 := by
  rw [Fintype.sum_option]
  simp only [sylvWeight, sq (linForm _)]
  rw [sum_C_mul_linForm_mul hM, transpose_invSqrt, ← quadForm_add, sub_add_cancel, quadForm_one]

end Conditioning

namespace PseudoExpectation

open Conditioning

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} {ℓ : ℕ} (L : PseudoExpectation κ ℓ)
  {w : Fin n → ℝ} {u : Fin n → κ → ℝ}

omit [DecidableEq κ] in
/-- `L (⟨x, z⟩ ⟨y, z⟩) = xᵀ M y`. -/
private theorem apply_linForm_mul_linForm (x y : κ → ℝ) :
    L (linForm x * linForm y) = x ⬝ᵥ (L.secondMoment *ᵥ y) := by
  rw [linForm, linForm, sum_mul_sum]
  simp only [map_sum, dotProduct, mulVec, Finset.mul_sum, secondMoment, of_apply]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [show C (x a) * X a * (C (y b) * X b) = C (x a * y b) * (X a * X b) by rw [C_mul]; ring,
    map_C_mul]
  ring

omit [DecidableEq κ] in
/-- `(A x) ⬝ y = x ⬝ (Aᵀ y)`. -/
private theorem mulVec_dotProduct_eq (A : Matrix κ κ ℝ) (x y : κ → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- The atom weight `wᵢ ⟨M^{-1/2} uᵢ, z⟩²` has value `wᵢ`. -/
theorem apply_sylvWeight_some (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hM : ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment) (i : Fin n) :
    L (sylvWeight L.secondMoment w u (some i)) = w i := by
  rw [sylvWeight, map_C_mul, sq, apply_linForm_mul_linForm]
  rcases (hw i).eq_or_lt with h | h
  · rw [← h, zero_mul]
  obtain ⟨hQt, hQQ, hMQ, -, -⟩ := sylv_facts (posSemidef_of_sum hw hM)
  have hQu := mulVec_eq_zero_of_pos hw hM hQt hQQ hMQ h
  have hNMN : invSqrt L.secondMoment * L.secondMoment * invSqrt L.secondMoment =
      1 - kerProj L.secondMoment := by rw [kerProj, sub_sub_cancel]
  rw [mulVec_dotProduct_eq, transpose_invSqrt, mulVec_mulVec, mulVec_mulVec, hNMN, sub_mulVec,
    one_mulVec, hQu, sub_zero]
  have h1 : u i ⬝ᵥ u i = 1 := by simpa [dotProduct, sq] using hu i
  rw [h1, mul_one]

/-- The kernel weight has value `0`. -/
theorem apply_sylvWeight_none (hw : ∀ i, 0 ≤ w i)
    (hM : ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment) :
    L (sylvWeight L.secondMoment w u none) = 0 := by
  obtain ⟨-, -, hMQ, -, -⟩ := sylv_facts (posSemidef_of_sum hw hM)
  change L (quadForm (kerProj L.secondMoment)) = 0
  rw [apply_quadForm, trace_mul_comm, hMQ, trace_zero]

variable {L}

omit [DecidableEq κ] in
/-- **Kernel directions**: if `M Q = 0`, then `L ((zᵀ Q B Q z) f) = 0` for `deg f ≤ 2`. -/
private theorem apply_quadForm_mul_eq_zero (hL : L.Satisfies (sphereSystem κ)) (hℓ : 6 ≤ ℓ)
    {Q : Matrix κ κ ℝ} (hMQ : L.secondMoment * Q = 0) (B : Matrix κ κ ℝ)
    {f : MvPolynomial κ ℝ} (hf : f.totalDegree ≤ 2) : L (quadForm (Q * B * Q) * f) = 0 := by
  have hsum : quadForm (Q * (B * Q)) = ∑ a, linForm (Qᵀ a) * linForm ((B * Q) a) := by
    simp only [linForm_mul_linForm, ← quadForm_sum]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  rw [Matrix.mul_assoc, hsum, Finset.sum_mul, map_sum]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [mul_assoc]
  refine apply_mul_eq_zero_of_apply_sq_eq_zero hL (totalDegree_linForm_le _) ?_ ?_
  · have h0 : L.secondMoment *ᵥ Qᵀ a = 0 := by
      ext i
      have := congrFun (congrFun hMQ i) a
      simpa [mulVec, dotProduct, Matrix.mul_apply] using this
    rw [sq, apply_linForm_mul_linForm, h0, dotProduct_zero]
  · have := totalDegree_mul_le_of_le (totalDegree_linForm_le ((B * Q) a)) hf
    omega

omit [Fintype κ] [DecidableEq κ] in
private theorem apply_sq_nonneg' {p : MvPolynomial κ ℝ} (hp : 2 * p.totalDegree ≤ ℓ) :
    0 ≤ L (p ^ 2) := by
  rw [sq]
  exact L.map_mul_self_nonneg hp

omit [Fintype κ] [DecidableEq κ] in
private theorem totalDegree_mul_sub_le {a b h : MvPolynomial κ ℝ} (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 2) (hh : h.totalDegree ≤ 1) : (a * b - h).totalDegree ≤ 3 :=
  (totalDegree_sub_le_of_le (totalDegree_mul_le_of_le ha hb) hh).trans (by norm_num)

omit [Fintype κ] [DecidableEq κ] in
private theorem totalDegree_C_mul_sub_le {a h : MvPolynomial κ ℝ} (ha : a.totalDegree ≤ 1)
    (hh : h.totalDegree ≤ 1) (c : ℝ) : (C c * a - h).totalDegree ≤ 1 :=
  (totalDegree_sub_le_of_le ((totalDegree_C_mul_le c a).trans ha) hh).trans (by norm_num)

omit [Fintype κ] [DecidableEq κ] in
/-- The weighted variance under one weight `w a²` with `L (a²) = 1` is at most
`w (2 L ((a b - h)²) + 2 L ((c a - h)²))`: it is `w Var_{L_a} b ≤ w L (a² (b - c)²)`, and
`2 (a b - h)² + 2 (c a - h)² = a² (b - c)² + (a (b + c) - 2 h)²`. -/
private theorem weightedVar_le (hℓ : 6 ≤ ℓ) {a b h : MvPolynomial κ ℝ} (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 2) (hh : h.totalDegree ≤ 1) (ha1 : L (a ^ 2) = 1) {w : ℝ}
    (hw : 0 < w) (c : ℝ) :
    L.weightedVar (C w * a ^ 2) b ≤ w * (2 * L ((a * b - h) ^ 2) + 2 * L ((C c * a - h) ^ 2)) := by
  have hR : 0 ≤ L ((a * b + C c * a - C 2 * h) ^ 2) := by
    refine apply_sq_nonneg' ?_
    have := (totalDegree_sub_le_of_le (totalDegree_add_le_of_le (totalDegree_mul_le_of_le ha hb)
      ((totalDegree_C_mul_le c a).trans ha)) ((totalDegree_C_mul_le 2 h).trans hh)).trans
      (by norm_num : max (max (1 + 2) 1) 1 ≤ 3)
    omega
  have e : 2 * L ((a * b - h) ^ 2) + 2 * L ((C c * a - h) ^ 2) =
      L (a ^ 2 * b ^ 2) - 2 * c * L (a ^ 2 * b) + c ^ 2 + L ((a * b + C c * a - C 2 * h) ^ 2) := by
    have h1 : (a * b - h) ^ 2 + (a * b - h) ^ 2 + ((C c * a - h) ^ 2 + (C c * a - h) ^ 2) =
        a ^ 2 * b ^ 2 - C (2 * c) * (a ^ 2 * b) + C (c ^ 2) * a ^ 2 +
          (a * b + C c * a - C 2 * h) ^ 2 := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    have h2 := congrArg L h1
    simp only [map_add, map_sub, map_C_mul, ha1] at h2
    linarith
  have e1 : L (C w * a ^ 2 * b ^ 2) = w * L (a ^ 2 * b ^ 2) := by rw [mul_assoc, map_C_mul]
  have e2 : L (C w * a ^ 2 * b) = w * L (a ^ 2 * b) := by rw [mul_assoc, map_C_mul]
  have e3 : L (C w * a ^ 2) = w := by rw [map_C_mul, ha1, mul_one]
  have hY : (w * L (a ^ 2 * b)) ^ 2 / w = w * L (a ^ 2 * b) ^ 2 := by
    field_simp
  rw [weightedVar, e1, e2, e3, hY, e]
  nlinarith [mul_nonneg hw.le (add_nonneg (sq_nonneg (L (a ^ 2 * b) - c)) hR)]

/-- The weighted variances of `b = zᵀ B z` over the weights of positive value are at most
`∑ᵢ wᵢ (2 L ((aᵢ b - hᵢ)²) + 2 L ((cᵢ aᵢ - hᵢ)²))` for `aᵢ = ⟨M^{-1/2} uᵢ, z⟩` and any linear
`hᵢ` and reals `cᵢ`. -/
private theorem sum_weightedVar_le (hℓ : 6 ≤ ℓ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, ∑ a, u i a ^ 2 = 1) (hM : ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment)
    (B : Matrix κ κ ℝ) (h : Fin n → MvPolynomial κ ℝ) (hh : ∀ i, (h i).totalDegree ≤ 1)
    (c : Fin n → ℝ) :
    ∑ o ∈ univ.filter (fun o ↦ 0 < L (sylvWeight L.secondMoment w u o)),
        L.weightedVar (sylvWeight L.secondMoment w u o) (quadForm B) ≤
      ∑ i, w i * (2 * L ((linForm (invSqrt L.secondMoment *ᵥ u i) * quadForm B - h i) ^ 2) +
        2 * L ((C (c i) * linForm (invSqrt L.secondMoment *ᵥ u i) - h i) ^ 2)) := by
  rw [Finset.sum_filter, Fintype.sum_option, L.apply_sylvWeight_none hw hM]
  simp only [lt_irrefl, ite_false, zero_add]
  refine sum_le_sum fun i _ ↦ ?_
  have ha := totalDegree_linForm_le (invSqrt L.secondMoment *ᵥ u i)
  have hb := totalDegree_quadForm_le B
  rw [L.apply_sylvWeight_some hw hu hM i]
  split_ifs with hi
  · have ha1 : L (linForm (invSqrt L.secondMoment *ᵥ u i) ^ 2) = 1 := by
      have := L.apply_sylvWeight_some hw hu hM i
      rwa [sylvWeight, map_C_mul, mul_eq_left₀ hi.ne'] at this
    exact weightedVar_le hℓ ha hb (hh i) ha1 hi (c i)
  · have h1 := totalDegree_mul_sub_le ha hb (hh i)
    have h2 := totalDegree_C_mul_sub_le ha (hh i) (c i)
    exact mul_nonneg (hw i) (add_nonneg (mul_nonneg zero_le_two (apply_sq_nonneg' (by omega)))
      (mul_nonneg zero_le_two (apply_sq_nonneg' (by omega))))

/-- `∑ᵢ wᵢ L ((aᵢ b - hᵢ)²) = Tr (S M S M) - L (b²)` for `hᵢ = ⟨S uᵢ, z⟩` and the Sylvester
solution `S`. -/
private theorem sum_mul_apply_sq_sub (hL : L.Satisfies (sphereSystem κ)) (hℓ : 6 ≤ ℓ)
    (hw : ∀ i, 0 ≤ w i) (hM : ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment)
    {B S : Matrix κ κ ℝ} (hSt : Sᵀ = S)
    (hSyl : invSqrt L.secondMoment * L.secondMoment * S +
      S * (invSqrt L.secondMoment * L.secondMoment) =
        (2 : ℝ) • (B - kerProj L.secondMoment * B * kerProj L.secondMoment)) :
    ∑ i, w i * L ((linForm (invSqrt L.secondMoment *ᵥ u i) * quadForm B -
        linForm (S *ᵥ u i)) ^ 2) =
      (S * L.secondMoment * S * L.secondMoment).trace - L (quadForm B ^ 2) := by
  obtain ⟨-, -, hMQ, hNMt, -⟩ := sylv_facts (posSemidef_of_sum hw hM)
  have hb := totalDegree_quadForm_le B
  have hb2 : (quadForm B ^ 2).totalDegree ≤ 4 := (totalDegree_pow_le_of_le 2 hb).trans le_rfl
  have hexp : ∑ i, C (w i) * (linForm (invSqrt L.secondMoment *ᵥ u i) * quadForm B -
        linForm (S *ᵥ u i)) ^ 2 =
      quadForm (invSqrt L.secondMoment * L.secondMoment * (invSqrt L.secondMoment)ᵀ) *
          quadForm B ^ 2 -
        C 2 * (quadForm (invSqrt L.secondMoment * L.secondMoment * Sᵀ) * quadForm B) +
        quadForm (S * L.secondMoment * Sᵀ) := by
    rw [← sum_C_mul_linForm_mul hM, ← sum_C_mul_linForm_mul hM, ← sum_C_mul_linForm_mul hM]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [map_ofNat]
    ring
  have h1 : L (quadForm (invSqrt L.secondMoment * L.secondMoment * (invSqrt L.secondMoment)ᵀ) *
      quadForm B ^ 2) = L (quadForm B ^ 2) := by
    rw [transpose_invSqrt, show invSqrt L.secondMoment * L.secondMoment * invSqrt L.secondMoment =
      1 - kerProj L.secondMoment by rw [kerProj, sub_sub_cancel], quadForm_sub, quadForm_one,
      sub_mul, map_sub]
    have hs := apply_sum_X_sq_pow_mul hL 1 (f := quadForm B ^ 2) (by omega)
    have hk : L (quadForm (kerProj L.secondMoment) * quadForm B ^ 2) = 0 :=
      apply_mul_eq_zero_of_isSumSq hL (isSumSq_sylvWeight _ hw u none)
        (totalDegree_sylvWeight_le _ w u none) (L.apply_sylvWeight_none hw hM) (by omega)
    rw [pow_one] at hs
    rw [hs, hk, sub_zero]
  have h2 : L (quadForm (invSqrt L.secondMoment * L.secondMoment * Sᵀ) * quadForm B) =
      L (quadForm B ^ 2) := by
    have hsym : symmPart (invSqrt L.secondMoment * L.secondMoment * S) =
        B - kerProj L.secondMoment * B * kerProj L.secondMoment := by
      rw [symmPart, transpose_mul, hSt, hNMt, hSyl, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    rw [hSt, ← quadForm_symmPart, hsym, quadForm_sub, sub_mul, map_sub,
      apply_quadForm_mul_eq_zero hL hℓ hMQ B hb, sub_zero, sq]
  have h3 : L (quadForm (S * L.secondMoment * Sᵀ)) = (S * L.secondMoment * S * L.secondMoment).trace
      := by rw [hSt, apply_quadForm]
  calc _ = L (∑ i, C (w i) * (linForm (invSqrt L.secondMoment *ᵥ u i) * quadForm B -
        linForm (S *ᵥ u i)) ^ 2) := by simp only [map_sum, map_C_mul]
    _ = _ := by
      rw [hexp, map_add, map_sub, map_C_mul, h1, h2, h3]
      ring

/-- `L (aᵢ hᵢ) = uᵢᵀ B uᵢ` for an atom of positive weight, `aᵢ = ⟨M^{-1/2} uᵢ, z⟩`, and
`hᵢ = ⟨S uᵢ, z⟩`. -/
private theorem apply_linForm_mul_sylv (hw : ∀ i, 0 ≤ w i)
    (hM : ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment) {B S : Matrix κ κ ℝ}
    (hSt : Sᵀ = S)
    (hSyl : invSqrt L.secondMoment * L.secondMoment * S +
      S * (invSqrt L.secondMoment * L.secondMoment) =
        (2 : ℝ) • (B - kerProj L.secondMoment * B * kerProj L.secondMoment))
    {i : Fin n} (hi : 0 < w i) :
    L (linForm (invSqrt L.secondMoment *ᵥ u i) * linForm (S *ᵥ u i)) = u i ⬝ᵥ (B *ᵥ u i) := by
  obtain ⟨hQt, hQQ, hMQ, hNMt, -⟩ := sylv_facts (posSemidef_of_sum hw hM)
  have hQu := mulVec_eq_zero_of_pos hw hM hQt hQQ hMQ hi
  set T := invSqrt L.secondMoment * L.secondMoment with hT
  rw [apply_linForm_mul_linForm, mulVec_dotProduct_eq, transpose_invSqrt, mulVec_mulVec,
    mulVec_mulVec, ← hT]
  have e2 : u i ⬝ᵥ ((S * T) *ᵥ u i) = u i ⬝ᵥ ((T * S) *ᵥ u i) := by
    rw [show S * T = (T * S)ᵀ by rw [transpose_mul, hSt, hNMt], mulVec_transpose,
      dotProduct_comm, ← dotProduct_mulVec]
  have e3 : u i ⬝ᵥ ((T * S + S * T) *ᵥ u i) = 2 * (u i ⬝ᵥ (B *ᵥ u i)) := by
    rw [hSyl, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, ← mulVec_mulVec,
      ← mulVec_mulVec, hQu, mulVec_zero, mulVec_zero, dotProduct_zero, sub_zero, smul_eq_mul]
  rw [add_mulVec, dotProduct_add, e2] at e3
  linarith

/-- `∑ᵢ wᵢ L ((cᵢ aᵢ - hᵢ)²) = Tr (S M S M) - ∑ᵢ wᵢ cᵢ²` for `cᵢ = uᵢᵀ B uᵢ`. -/
private theorem sum_mul_apply_sq_sub' (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hM : ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment) {B S : Matrix κ κ ℝ}
    (hSt : Sᵀ = S)
    (hSyl : invSqrt L.secondMoment * L.secondMoment * S +
      S * (invSqrt L.secondMoment * L.secondMoment) =
        (2 : ℝ) • (B - kerProj L.secondMoment * B * kerProj L.secondMoment)) :
    ∑ i, w i * L ((C (u i ⬝ᵥ (B *ᵥ u i)) * linForm (invSqrt L.secondMoment *ᵥ u i) -
        linForm (S *ᵥ u i)) ^ 2) =
      (S * L.secondMoment * S * L.secondMoment).trace - ∑ i, w i * (u i ⬝ᵥ (B *ᵥ u i)) ^ 2 := by
  have hterm : ∀ i, w i * L ((C (u i ⬝ᵥ (B *ᵥ u i)) * linForm (invSqrt L.secondMoment *ᵥ u i) -
        linForm (S *ᵥ u i)) ^ 2) =
      w i * L (linForm (S *ᵥ u i) * linForm (S *ᵥ u i)) - w i * (u i ⬝ᵥ (B *ᵥ u i)) ^ 2 := by
    intro i
    rcases (hw i).eq_or_lt with hi | hi
    · rw [← hi]
      ring
    have ha1 : L (linForm (invSqrt L.secondMoment *ᵥ u i) *
        linForm (invSqrt L.secondMoment *ᵥ u i)) = 1 := by
      have := L.apply_sylvWeight_some hw hu hM i
      rwa [sylvWeight, map_C_mul, mul_eq_left₀ hi.ne', sq] at this
    have hah := apply_linForm_mul_sylv hw hM hSt hSyl hi
    set a := linForm (invSqrt L.secondMoment *ᵥ u i)
    set h := linForm (S *ᵥ u i)
    set c := u i ⬝ᵥ (B *ᵥ u i)
    have e : (C c * a - h) ^ 2 = C (c ^ 2) * (a * a) - C (2 * c) * (a * h) + h * h := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [e, map_add, map_sub, map_C_mul, map_C_mul, ha1, hah]
    ring
  rw [sum_congr rfl fun i _ ↦ hterm i, sum_sub_distrib]
  congr 1
  calc _ = L (∑ i, C (w i) * (linForm (S *ᵥ u i) * linForm (S *ᵥ u i))) := by
        simp only [map_sum, map_C_mul]
    _ = _ := by rw [sum_C_mul_linForm_mul hM, hSt, apply_quadForm]

/-- **The Sylvester bound**, for a fixed symmetric `B` and `b = zᵀ B z`: the weighted variances
of `b` over the conditioning weights of positive value sum to at most
`2 L (zᵀ B² z - b²) + 2 ∑ᵢ wᵢ (uᵢᵀ B² uᵢ - (uᵢᵀ B uᵢ)²)`. -/
theorem sum_weightedVar_sylvWeight_le (hL : L.Satisfies (sphereSystem κ)) (hℓ : 6 ≤ ℓ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hM : ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment) {B : Matrix κ κ ℝ}
    (hB : B.IsSymm) :
    ∑ o ∈ univ.filter (fun o ↦ 0 < L (sylvWeight L.secondMoment w u o)),
        L.weightedVar (sylvWeight L.secondMoment w u o) (quadForm B) ≤
      2 * L (quadForm (B * B) - quadForm B ^ 2) +
        2 * ∑ i, w i * (u i ⬝ᵥ ((B * B) *ᵥ u i) - (u i ⬝ᵥ (B *ᵥ u i)) ^ 2) := by
  obtain ⟨-, -, -, -, hS⟩ := sylv_facts (posSemidef_of_sum hw hM)
  obtain ⟨S, hSt, hSyl, hTr⟩ := hS B hB
  have h0 := sum_weightedVar_le hℓ hw hu hM B (fun i ↦ linForm (S *ᵥ u i))
    (fun i ↦ totalDegree_linForm_le _) (fun i ↦ u i ⬝ᵥ (B *ᵥ u i))
  have h1 := sum_mul_apply_sq_sub hL hℓ hw hM hSt hSyl
  have h2 := sum_mul_apply_sq_sub' hw hu hM hSt hSyl
  have hBB1 : (B * B * L.secondMoment).trace = L (quadForm (B * B)) := (apply_quadForm _ _).symm
  have hBB2 : (B * B * L.secondMoment).trace = ∑ i, w i * (u i ⬝ᵥ ((B * B) *ᵥ u i)) := by
    rw [← hM, Matrix.mul_sum, trace_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, mul_vecMulVec, trace_vecMulVec, smul_eq_mul,
      dotProduct_comm]
  have hsplit : ∑ i, w i * (2 * L ((linForm (invSqrt L.secondMoment *ᵥ u i) * quadForm B -
        linForm (S *ᵥ u i)) ^ 2) + 2 * L ((C (u i ⬝ᵥ (B *ᵥ u i)) *
          linForm (invSqrt L.secondMoment *ᵥ u i) - linForm (S *ᵥ u i)) ^ 2)) =
      2 * ∑ i, w i * L ((linForm (invSqrt L.secondMoment *ᵥ u i) * quadForm B -
        linForm (S *ᵥ u i)) ^ 2) + 2 * ∑ i, w i * L ((C (u i ⬝ᵥ (B *ᵥ u i)) *
          linForm (invSqrt L.secondMoment *ᵥ u i) - linForm (S *ᵥ u i)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hR : ∑ i, w i * (u i ⬝ᵥ ((B * B) *ᵥ u i) - (u i ⬝ᵥ (B *ᵥ u i)) ^ 2) =
      ∑ i, w i * (u i ⬝ᵥ ((B * B) *ᵥ u i)) - ∑ i, w i * (u i ⬝ᵥ (B *ᵥ u i)) ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [map_sub, hR]
  linarith

omit [DecidableEq κ] in
/-- `ω ↦ Φ (zᵀ B² z - (zᵀ B z)²)` is integrable for every linear functional `Φ`. -/
private theorem integrable_apply_sub {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Matrix κ κ ℝ}
    {P : Measure Ω} (hB : IsSqIntegrableSymm B P) (Φ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) :
    Integrable (fun ω ↦ Φ (quadForm (B ω * B ω) - quadForm (B ω) ^ 2)) P := by
  simp only [map_sub]
  exact (GramLift.integrable_linear_quadForm_mul hB Φ).sub
    (GramLift.integrable_linear_quadForm_sq hB Φ)

/-- **Variance conditioning in the sphere variable**: for a random symmetric `B` with
`E B² ≤ K² I` and a sphere pseudo-expectation of degree at least `6`, some atomic decomposition
of `L z zᵀ` has conditioning weights whose expected weighted variances of `zᵀ B z` sum to at most
`6 L g`. -/
theorem exists_sylvWeight_integral_le {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Matrix κ κ ℝ}
    {P : Measure Ω} (hB : IsSqIntegrableSymm B P) {K : ℝ} (hK : SqMeanLE B P K)
    (hL : L.Satisfies (sphereSystem κ)) (hℓ : 6 ≤ ℓ) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → κ → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ i, ∑ a, u i a ^ 2 = 1) ∧ ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment ∧
      ∫ ω, ∑ o ∈ univ.filter (fun o ↦ 0 < L (sylvWeight L.secondMoment w u o)),
          L.weightedVar (sylvWeight L.secondMoment w u o) (quadForm (B ω)) ∂P ≤
        6 * L (gPoly B P) := by
  obtain ⟨n, w, u, hw, -, hu, hM, hg⟩ := L.exists_atoms_sum_gFun_le hB hK hℓ hL
  refine ⟨n, w, u, hw, hu, hM, ?_⟩
  have hLg := L.apply_gPoly_nonneg hB (by omega) hL
  have hI1 : Integrable (fun ω ↦ L (quadForm (B ω * B ω) - quadForm (B ω) ^ 2)) P :=
    integrable_apply_sub hB L.toLinearMap
  have hI2 : ∀ i, Integrable (fun ω ↦ u i ⬝ᵥ ((B ω * B ω) *ᵥ u i) - (u i ⬝ᵥ (B ω *ᵥ u i)) ^ 2)
      P := fun i ↦ by
    have h := integrable_apply_sub hB (aeval (u i)).toLinearMap
    simpa [eval_quadForm] using h
  have hG : Integrable (fun ω ↦ 2 * L (quadForm (B ω * B ω) - quadForm (B ω) ^ 2) +
      2 * ∑ i, w i * (u i ⬝ᵥ ((B ω * B ω) *ᵥ u i) - (u i ⬝ᵥ (B ω *ᵥ u i)) ^ 2)) P :=
    (hI1.const_mul 2).add ((integrable_finsetSum _ fun i _ ↦ (hI2 i).const_mul (w i)).const_mul 2)
  have hGval : ∫ ω, (2 * L (quadForm (B ω * B ω) - quadForm (B ω) ^ 2) +
      2 * ∑ i, w i * (u i ⬝ᵥ ((B ω * B ω) *ᵥ u i) - (u i ⬝ᵥ (B ω *ᵥ u i)) ^ 2)) ∂P =
        2 * L (gPoly B P) + 2 * ∑ i, w i * gFun B P (u i) := by
    rw [integral_add (hI1.const_mul 2)
        ((integrable_finsetSum _ fun i _ ↦ (hI2 i).const_mul (w i)).const_mul 2),
      integral_const_mul, integral_const_mul, integral_apply_eq_apply_gPoly L hB,
      integral_finsetSum _ fun i _ ↦ (hI2 i).const_mul (w i)]
    simp only [integral_const_mul, gFun]
  by_cases hF : Integrable (fun ω ↦ ∑ o ∈ univ.filter (fun o ↦ 0 < L (sylvWeight L.secondMoment
      w u o)), L.weightedVar (sylvWeight L.secondMoment w u o) (quadForm (B ω))) P
  · calc _ ≤ _ := integral_mono hF hG fun ω ↦
          L.sum_weightedVar_sylvWeight_le hL hℓ hw hu hM (hB.isSymm ω)
      _ = 2 * L (gPoly B P) + 2 * ∑ i, w i * gFun B P (u i) := hGval
      _ ≤ 6 * L (gPoly B P) := by linarith
  · rw [integral_undef hF]
    linarith

end PseudoExpectation

end SoS
