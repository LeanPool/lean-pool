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

public import LeanPool.SumOfSquares.Conditioning.GramLift

/-!
# The tensor-power pullback

The tensor power `z = v^{⊗k}` has coordinates `z_w = ∏ⱼ v_{w j}` indexed by words
`w : Fin k → ι`. The substitution `z_w ↦ ∏ⱼ v_{w j}` is an algebra map
(`SoS.Conditioning.tensorSubst k`) that multiplies degrees by at most `k`
(`SoS.Conditioning.totalDegree_tensorSubst_le`), preserves sums of squares
(`SoS.Conditioning.isSumSq_tensorSubst`), and maps `‖z‖²` to `‖v‖^{2k}`
(`SoS.Conditioning.tensorSubst_sum_sq`). So a sphere pseudo-expectation `L` of degree `ℓ` pulls
back to a sphere pseudo-expectation `p ↦ L (p (v^{⊗k}))` of degree `⌊ℓ/k⌋` in `z`
(`SoS.PseudoExpectation.tensorPullback`, `SoS.PseudoExpectation.satisfies_tensorPullback`).

For `B` on `ℝ^ι`, the averaged operator `B^{[k]} = k⁻¹ ∑ⱼ I^{⊗(j-1)} ⊗ B ⊗ I^{⊗(k-j)}`
(`SoS.Conditioning.avgOp`, built from `SoS.Conditioning.tensorAt`) is symmetric for symmetric `B`
(`SoS.Conditioning.isSymm_avgOp`, `SoS.Conditioning.isSqIntegrableSymm_avgOp`) and satisfies,
with `s = ‖v‖²` and `k ≥ 1`:

* `zᵀ B^{[k]} z = s^{k-1} vᵀ B v` (`SoS.Conditioning.tensorSubst_quadForm_avgOp`);
* `zᵀ (B^{[k]})² z = k⁻¹ s^{k-1} vᵀ B² v + (1 - k⁻¹) s^{k-2} (vᵀ B v)²`
  (`SoS.Conditioning.tensorSubst_quadForm_avgOp_mul`);
* hence `g_{B^{[k]}}(v^{⊗k}) = k⁻¹ s^{k-1} vᵀ (E B²) v + (1 - k⁻¹) s^{k-2} W - s^{2(k-1)} W`,
  `W = E (vᵀ B v)²` (`SoS.Conditioning.tensorSubst_gPoly_avgOp`), and on the sphere, in degree
  `ℓ ≥ 4k`, `L_z g_{B^{[k]}} = k⁻¹ L g_B`
  (`SoS.PseudoExpectation.tensorPullback_apply_gPoly_avgOp`);
* `E (B^{[k]})² ≤ K² I` when `E B² ≤ K² I` (`SoS.Conditioning.sqMeanLE_avgOp`).

**Proof sketch.** `I^{⊗(j-1)} ⊗ B ⊗ I^{⊗(k-j)}` is the Kronecker product `⊗ᵢ Aᵢ` with `Aⱼ = B`
and `Aᵢ = I` otherwise; Kronecker products multiply factorwise, and the substitution maps the
quadratic form of `⊗ᵢ Aᵢ` to `∏ᵢ vᵀ Aᵢ v` (expand both products of sums). In
`(B^{[k]})² = k⁻² ∑_{j,j'} B_j B_{j'}` the `k` diagonal terms give `vᵀ B² v s^{k-1}` and the
`k (k - 1)` others `(vᵀ B v)² s^{k-2}`. The expectation is exchanged with the substitution through
the coefficients: for every linear functional `Φ`, `E Φ (zᵀ B² z) = Φ (zᵀ (E B²) z)` and
`E Φ ((zᵀ B z)²) = Φ (E (zᵀ B z)²)`, applied to point evaluations. The pullback is positive since
the substitution preserves squares and `2 k deg p ≤ ℓ`, and the sphere constraint maps to
`(s^k - 1) f = (s - 1)(∑_{j<k} s^j) f`; on the sphere `L (s^j f) = L f`. For the square mean,
`‖k⁻¹ ∑ⱼ B_j y‖² ≤ k⁻¹ ∑ⱼ ‖B_j y‖²`, and splitting words at position `j` writes `‖B_j y‖²` as
`∑_r ‖B y_r‖²` over the fibres `y_r` of `y`, each of expectation at most `K² ‖y_r‖²`.
-/
@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory

namespace Conditioning

variable {ι : Type*} (k : ℕ)

/-- The substitution `z_w ↦ ∏ⱼ v_{w j}` of the tensor power `z = v^{⊗k}`, whose coordinates are
indexed by words `w : Fin k → ι`. -/
noncomputable def tensorSubst : MvPolynomial (Fin k → ι) ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  aeval fun w ↦ ∏ j, X (w j)

private theorem tensorSubst_X (w : Fin k → ι) : tensorSubst k (X w) = ∏ j, X (w j) :=
  aeval_X _ _

private theorem tensorSubst_C (c : ℝ) : tensorSubst k (C c : MvPolynomial (Fin k → ι) ℝ) = C c :=
  (tensorSubst k).commutes c

section Operators

variable [DecidableEq ι]

/-- `I ⊗ ⋯ ⊗ B ⊗ ⋯ ⊗ I`, with `B` in the factor `j`: the entry at `(w, w')` is `B (w j) (w' j)` if
the words agree outside `j`, and `0` otherwise. -/
def tensorAt (j : Fin k) (B : Matrix ι ι ℝ) : Matrix (Fin k → ι) (Fin k → ι) ℝ :=
  Matrix.of fun w w' ↦ if ∀ j', j' ≠ j → w j' = w' j' then B (w j) (w' j) else 0

/-- The averaged operator `B^{[k]} = k⁻¹ ∑ⱼ I^{⊗(j-1)} ⊗ B ⊗ I^{⊗(k-j)}` on words of length `k`. -/
noncomputable def avgOp (B : Matrix ι ι ℝ) : Matrix (Fin k → ι) (Fin k → ι) ℝ :=
  (k : ℝ)⁻¹ • ∑ j, tensorAt k j B

/-- `B^{[k]}` is symmetric when `B` is. -/
theorem isSymm_avgOp {B : Matrix ι ι ℝ} (hB : B.IsSymm) : (avgOp k B).IsSymm := by
  have h : ∀ j, (tensorAt k j B).IsSymm := fun j ↦ by
    ext w w'
    simp only [tensorAt, transpose_apply, of_apply]
    rw [hB.apply (w j) (w' j)]
    exact if_congr (forall₂_congr fun _ _ ↦ eq_comm) rfl rfl
  unfold avgOp IsSymm
  rw [transpose_smul, transpose_sum]
  exact congrArg _ (sum_congr rfl fun j _ ↦ h j)

private theorem avgOp_apply (B : Matrix ι ι ℝ) (w w' : Fin k → ι) :
    avgOp k B w w' = (k : ℝ)⁻¹ * ∑ j, tensorAt k j B w w' := by
  rw [avgOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- `B^{[k]}` is a random symmetric matrix with square-integrable entries when `B` is. -/
theorem isSqIntegrableSymm_avgOp {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Matrix ι ι ℝ}
    {P : Measure Ω} (hB : IsSqIntegrableSymm B P) :
    IsSqIntegrableSymm (fun ω ↦ avgOp k (B ω)) P := by
  refine ⟨fun ω ↦ isSymm_avgOp k (hB.isSymm ω), fun w w' ↦ ?_⟩
  have h : ∀ j : Fin k, MemLp (fun ω ↦ if ∀ j', j' ≠ j → w j' = w' j' then
      B ω (w j) (w' j) else 0) 2 P := fun j ↦ by
    by_cases h : ∀ j', j' ≠ j → w j' = w' j'
    · simp only [ite_eq_left h]
      exact hB.memLp _ _
    · simp only [ite_eq_right h]
      exact MemLp.zero
  simp only [avgOp_apply, tensorAt, of_apply]
  exact (memLp_finsetSum univ fun j _ ↦ h j).const_mul _

end Operators

/-- The substitution at most multiplies degrees by `k`. -/
theorem totalDegree_tensorSubst_le (p : MvPolynomial (Fin k → ι) ℝ) :
    (tensorSubst k p).totalDegree ≤ k * p.totalDegree := by
  rw [mul_comm]
  refine totalDegree_aeval_le p fun w _ ↦ ?_
  rw [totalDegree_prod_X, card_univ, Fintype.card_fin]

/-- The substitution maps sums of squares to sums of squares. -/
theorem isSumSq_tensorSubst {p : MvPolynomial (Fin k → ι) ℝ} (hp : IsSumSq p) :
    IsSumSq (tensorSubst k p) :=
  hp.map (tensorSubst k)

/-- `‖v^{⊗k}‖² = ‖v‖^{2k}`. -/
theorem tensorSubst_sum_sq [Fintype ι] :
    tensorSubst k (∑ w : Fin k → ι, X w ^ 2) = (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ k := by
  rw [← Fin.prod_const, Fintype.prod_sum, map_sum]
  simp only [map_pow, tensorSubst_X, prod_pow]

/-! ### Kronecker products of words -/

/-- The Kronecker product `A 0 ⊗ ⋯ ⊗ A (k-1)` on words of length `k`. -/
private def kron (A : Fin k → Matrix ι ι ℝ) : Matrix (Fin k → ι) (Fin k → ι) ℝ :=
  Matrix.of fun w w' ↦ ∏ j, A j (w j) (w' j)

private theorem kron_mul [Fintype ι] (A A' : Fin k → Matrix ι ι ℝ) :
    kron k A * kron k A' = kron k (fun j ↦ A j * A' j) := by
  ext w w'
  simp only [kron, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun j c ↦ A j (w j) c * A' j c (w' j)).symm

private theorem tensorAt_eq_kron [DecidableEq ι] (j : Fin k) (B : Matrix ι ι ℝ) :
    tensorAt k j B = kron k (fun j' ↦ if j' = j then B else 1) := by
  ext w w'
  have h1 : ∀ j' ∈ ({j}ᶜ : Finset (Fin k)),
      (if j' = j then B else 1 : Matrix ι ι ℝ) (w j') (w' j') =
        if w j' = w' j' then 1 else 0 := fun j' hj' ↦ by
    rw [ite_eq_right (by simpa using hj'), Matrix.one_apply]
  rw [kron, of_apply, Fintype.prod_eq_mul_prod_compl j, ite_eq_left rfl, prod_congr rfl h1,
    prod_boole]
  simp only [tensorAt, of_apply, mem_compl, mem_singleton]
  by_cases h : ∀ j', j' ≠ j → w j' = w' j'
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private theorem tensorSubst_quadForm_kron [Fintype ι] (A : Fin k → Matrix ι ι ℝ) :
    tensorSubst k (quadForm (kron k A)) = ∏ j, quadForm (A j) := by
  simp only [quadForm]
  rw [Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun w' _ ↦ ?_
  simp only [kron, of_apply, map_mul, tensorSubst_C, tensorSubst_X, map_prod, prod_mul_distrib]

private theorem prod_eq_of_ne {R : Type*} [CommMonoid R] {F : Fin k → R} (j : Fin k) {y : R}
    (hF : ∀ j', j' ≠ j → F j' = y) : ∏ j', F j' = F j * y ^ (k - 1) := by
  rw [Fintype.prod_eq_mul_prod_compl j, prod_congr rfl fun j' hj' ↦ hF j' (by simpa using hj'),
    prod_const, card_compl, card_singleton, Fintype.card_fin]

private theorem prod_eq_of_ne_of_ne {R : Type*} [CommMonoid R] {F : Fin k → R} {j₁ j₂ : Fin k}
    (h : j₁ ≠ j₂) {y : R} (hF : ∀ j', j' ≠ j₁ → j' ≠ j₂ → F j' = y) :
    ∏ j', F j' = F j₁ * F j₂ * y ^ (k - 2) := by
  have hs : ({j₁}ᶜ \ {j₂} : Finset (Fin k)) = ({j₁, j₂} : Finset (Fin k))ᶜ := by
    ext j'
    simp only [mem_sdiff, mem_compl, mem_singleton, mem_insert, not_or]
  have hF' : ∀ j' ∈ ({j₁, j₂} : Finset (Fin k))ᶜ, F j' = y := fun j' hj' ↦ by
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hj'
    exact hF j' hj'.1 hj'.2
  rw [Fintype.prod_eq_mul_prod_compl j₁,
    prod_eq_mul_prod_sdiff_singleton j₂ _ fun h' ↦ absurd (by simpa using h.symm) h', hs,
    prod_congr rfl hF', prod_const, card_compl, card_pair h, Fintype.card_fin, mul_assoc]

/-! ### Splitting words at a position -/

/-- Fibres of words over the letter at position `j`. -/
private theorem sum_funSplitAt [Fintype ι] (j : Fin k) (f : (Fin k → ι) → ℝ) :
    ∑ w, f w = ∑ r : {j' // j' ≠ j} → ι, ∑ a, f ((Equiv.funSplitAt j ι).symm (a, r)) := by
  rw [← (Equiv.funSplitAt j ι).symm.sum_comp, Fintype.sum_prod_type, sum_comm]

private theorem funSplitAt_symm_ne {j j' : Fin k} (h : j' ≠ j) (a : ι)
    (r : {j' // j' ≠ j} → ι) : (Equiv.funSplitAt j ι).symm (a, r) j' = r ⟨j', h⟩ := by
  simp [Equiv.funSplitAt, Equiv.piSplitAt, h]

private theorem funSplitAt_symm_self (j : Fin k) (a : ι) (r : {j' // j' ≠ j} → ι) :
    (Equiv.funSplitAt j ι).symm (a, r) j = a := by
  simp [Equiv.funSplitAt]

private theorem tensorAt_funSplitAt [DecidableEq ι] (j : Fin k) (B : Matrix ι ι ℝ) (a b : ι)
    (r r' : {j' // j' ≠ j} → ι) :
    tensorAt k j B ((Equiv.funSplitAt j ι).symm (a, r)) ((Equiv.funSplitAt j ι).symm (b, r')) =
      if r = r' then B a b else 0 := by
  simp only [tensorAt, of_apply, funSplitAt_symm_self]
  refine if_congr ⟨fun H ↦ funext fun ⟨j', h⟩ ↦ ?_, ?_⟩ rfl rfl
  · simpa only [funSplitAt_symm_ne k h] using H j' h
  · rintro rfl j' h
    rw [funSplitAt_symm_ne k h, funSplitAt_symm_ne k h]

variable [Fintype ι] [DecidableEq ι]

private theorem tensorSubst_quadForm_tensorAt (j : Fin k) (B : Matrix ι ι ℝ) :
    tensorSubst k (quadForm (tensorAt k j B)) = quadForm B * (∑ i, X i ^ 2) ^ (k - 1) := by
  rw [tensorAt_eq_kron, tensorSubst_quadForm_kron, prod_eq_of_ne k j (y := ∑ i, X i ^ 2)
    fun j' hj' ↦ by rw [ite_eq_right hj', quadForm_one], ite_eq_left rfl]

private theorem tensorSubst_quadForm_tensorAt_mul (B : Matrix ι ι ℝ) (j j' : Fin k) :
    tensorSubst k (quadForm (tensorAt k j B * tensorAt k j' B)) =
      if j = j' then quadForm (B * B) * (∑ i, X i ^ 2) ^ (k - 1)
      else quadForm B * quadForm B * (∑ i, X i ^ 2) ^ (k - 2) := by
  rw [tensorAt_eq_kron, tensorAt_eq_kron, kron_mul, tensorSubst_quadForm_kron]
  split_ifs with h
  · subst h
    rw [prod_eq_of_ne k j (y := ∑ i, X i ^ 2) fun i hi ↦ by
      rw [ite_eq_right hi, mul_one, quadForm_one], ite_eq_left rfl]
  · rw [prod_eq_of_ne_of_ne k h (y := ∑ i, X i ^ 2) fun i hi hi' ↦ by
      rw [ite_eq_right hi, ite_eq_right hi', mul_one, quadForm_one]]
    simp [h, Ne.symm h]

/-- The quadratic form of a finite sum. -/
private theorem quadForm_sum' {κ α : Type*} [Fintype κ] (s : Finset α) (A : α → Matrix κ κ ℝ) :
    quadForm (∑ j ∈ s, A j) = ∑ j ∈ s, quadForm (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadForm]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, quadForm_add, ih]

/-- `zᵀ B^{[k]} z = ‖v‖^{2(k-1)} vᵀ B v` at `z = v^{⊗k}`. -/
theorem tensorSubst_quadForm_avgOp (hk : 1 ≤ k) (B : Matrix ι ι ℝ) :
    tensorSubst k (quadForm (avgOp k B)) = (∑ i, X i ^ 2) ^ (k - 1) * quadForm B := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have e : (C (k : ℝ)⁻¹ * C (k : ℝ) : MvPolynomial ι ℝ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hk0, C_1]
  rw [avgOp, quadForm_smul, quadForm_sum', map_mul, map_sum, tensorSubst_C]
  simp only [tensorSubst_quadForm_tensorAt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← map_natCast (C : ℝ →+* MvPolynomial ι ℝ)]
  linear_combination (quadForm B * (∑ i, X i ^ 2) ^ (k - 1)) * e

/-- `zᵀ (B^{[k]})² z = k⁻¹ ‖v‖^{2(k-1)} vᵀ B² v + (1 - k⁻¹) ‖v‖^{2(k-2)} (vᵀ B v)²` at
`z = v^{⊗k}`. -/
theorem tensorSubst_quadForm_avgOp_mul (hk : 1 ≤ k) (B : Matrix ι ι ℝ) :
    tensorSubst k (quadForm (avgOp k B * avgOp k B)) =
      C (k : ℝ)⁻¹ * (∑ i, X i ^ 2) ^ (k - 1) * quadForm (B * B) +
        C (1 - (k : ℝ)⁻¹) * (∑ i, X i ^ 2) ^ (k - 2) * quadForm B ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hj : ∀ j : Fin k, ∑ j', tensorSubst k (quadForm (tensorAt k j B * tensorAt k j' B)) =
      quadForm (B * B) * (∑ i, X i ^ 2) ^ (k - 1) + C ((k - 1 : ℕ) : ℝ) *
        (quadForm B * quadForm B * (∑ i, X i ^ 2) ^ (k - 2)) := fun j ↦ by
    have h2 : ∀ j' ∈ ({j}ᶜ : Finset (Fin k)),
        tensorSubst k (quadForm (tensorAt k j B * tensorAt k j' B)) =
          quadForm B * quadForm B * (∑ i, X i ^ 2) ^ (k - 2) := fun j' hj' ↦ by
      rw [tensorSubst_quadForm_tensorAt_mul, ite_eq_right (by simpa [eq_comm] using hj')]
    rw [Fintype.sum_eq_add_sum_compl j, sum_congr rfl h2, tensorSubst_quadForm_tensorAt_mul,
      ite_eq_left rfl, sum_const, card_compl, card_singleton, Fintype.card_fin, nsmul_eq_mul,
      ← map_natCast (C : ℝ →+* MvPolynomial ι ℝ)]
  rw [avgOp, smul_mul_smul_comm, sum_mul_sum, quadForm_smul, quadForm_sum', map_mul, map_sum,
    tensorSubst_C]
  simp only [quadForm_sum', map_sum, hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← map_natCast (C : ℝ →+* MvPolynomial ι ℝ)]
  have e1 : C ((k : ℝ)⁻¹ * (k : ℝ)⁻¹) * C (k : ℝ) = (C (k : ℝ)⁻¹ : MvPolynomial ι ℝ) := by
    rw [← C_mul]
    congr 1
    field_simp
  have e2 : C ((k : ℝ)⁻¹ * (k : ℝ)⁻¹) * C (k : ℝ) * C ((k - 1 : ℕ) : ℝ) =
      (C (1 - (k : ℝ)⁻¹) : MvPolynomial ι ℝ) := by
    rw [← C_mul, ← C_mul]
    congr 1
    rw [Nat.cast_sub hk, Nat.cast_one]
    field_simp
  linear_combination (quadForm (B * B) * (∑ i, X i ^ 2) ^ (k - 1)) * e1 +
    (quadForm B * quadForm B * (∑ i, X i ^ 2) ^ (k - 2)) * e2

/-! ### Square means -/

/-- `(B_j c)(a, r) = (B c_r)(a)`, with `c_r b = c (b, r)`, for words split at position `j`. -/
private theorem tensorAt_mulVec_funSplitAt (j : Fin k) (B : Matrix ι ι ℝ)
    (c : (Fin k → ι) → ℝ) (a : ι) (r : {j' // j' ≠ j} → ι) :
    (tensorAt k j B *ᵥ c) ((Equiv.funSplitAt j ι).symm (a, r)) =
      (B *ᵥ fun b ↦ c ((Equiv.funSplitAt j ι).symm (b, r))) a := by
  simp only [mulVec, dotProduct]
  rw [sum_funSplitAt k j, sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_eq_single r (fun r' _ hr' ↦ by rw [tensorAt_funSplitAt, ite_eq_right (Ne.symm hr'),
    zero_mul]) (by simp), tensorAt_funSplitAt, ite_eq_left rfl]

/-- `(k⁻¹ ∑ⱼ yⱼ)² ≤ k⁻¹ ∑ⱼ yⱼ²`. -/
private theorem sq_inv_mul_sum_le (y : Fin k → ℝ) :
    ((k : ℝ)⁻¹ * ∑ j, y j) ^ 2 ≤ (k : ℝ)⁻¹ * ∑ j, y j ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := y)
  rw [card_univ, Fintype.card_fin] at h
  have hk : (k : ℝ)⁻¹ * k ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [inv_mul_cancel₀ (by exact_mod_cast hk)]
  have h0 : 0 ≤ ∑ j, y j ^ 2 := by positivity
  calc ((k : ℝ)⁻¹ * ∑ j, y j) ^ 2 = (k : ℝ)⁻¹ * ((k : ℝ)⁻¹ * (∑ j, y j) ^ 2) := by ring
    _ ≤ (k : ℝ)⁻¹ * ((k : ℝ)⁻¹ * (k * ∑ j, y j ^ 2)) := by gcongr
    _ = (k : ℝ)⁻¹ * (((k : ℝ)⁻¹ * k) * ∑ j, y j ^ 2) := by ring
    _ ≤ (k : ℝ)⁻¹ * (1 * ∑ j, y j ^ 2) := by gcongr
    _ = (k : ℝ)⁻¹ * ∑ j, y j ^ 2 := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Matrix ι ι ℝ} {P : Measure Ω}

/-- `‖B c‖²` is integrable. -/
private theorem integrable_sum_mulVec_sq {κ : Type*} [Fintype κ] {B : Ω → Matrix κ κ ℝ}
    (hB : IsSqIntegrableSymm B P) (c : κ → ℝ) :
    Integrable (fun ω ↦ ∑ a, (B ω *ᵥ c) a ^ 2) P := by
  refine integrable_finsetSum _ fun a _ ↦ MemLp.integrable_sq ?_
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun b _ ↦ (hB.memLp a b).mul_const _

/-- `E (B^{[k]})² ≤ K² I` when `E B² ≤ K² I`. -/
theorem sqMeanLE_avgOp (hB : IsSqIntegrableSymm B P) {K : ℝ} (hK : SqMeanLE B P K) :
    SqMeanLE (fun ω ↦ avgOp k (B ω)) P K := by
  intro c
  set cr : ∀ j : Fin k, ({j' // j' ≠ j} → ι) → ι → ℝ :=
    fun j r b ↦ c ((Equiv.funSplitAt j ι).symm (b, r))
  have hpt : ∀ ω, ∑ w, (avgOp k (B ω) *ᵥ c) w ^ 2 ≤
      (k : ℝ)⁻¹ * ∑ j, ∑ r, ∑ a, (B ω *ᵥ cr j r) a ^ 2 := fun ω ↦ by
    have he : ∀ w, (avgOp k (B ω) *ᵥ c) w = (k : ℝ)⁻¹ * ∑ j, (tensorAt k j (B ω) *ᵥ c) w :=
      fun w ↦ by rw [avgOp, smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hf : ∀ j, ∑ w, (tensorAt k j (B ω) *ᵥ c) w ^ 2 = ∑ r, ∑ a, (B ω *ᵥ cr j r) a ^ 2 :=
      fun j ↦ by simp only [sum_funSplitAt k j, tensorAt_mulVec_funSplitAt, cr]
    calc ∑ w, (avgOp k (B ω) *ᵥ c) w ^ 2
        = ∑ w, ((k : ℝ)⁻¹ * ∑ j, (tensorAt k j (B ω) *ᵥ c) w) ^ 2 := by simp only [he]
      _ ≤ ∑ w, (k : ℝ)⁻¹ * ∑ j, (tensorAt k j (B ω) *ᵥ c) w ^ 2 :=
        sum_le_sum fun w _ ↦ sq_inv_mul_sum_le k _
      _ = (k : ℝ)⁻¹ * ∑ j, ∑ r, ∑ a, (B ω *ᵥ cr j r) a ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [hf]
  have hint : Integrable (fun ω ↦ (k : ℝ)⁻¹ * ∑ j, ∑ r, ∑ a, (B ω *ᵥ cr j r) a ^ 2) P :=
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun r _ ↦
      integrable_sum_mulVec_sq hB _).const_mul _
  have hk : (k : ℝ)⁻¹ * k ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [inv_mul_cancel₀ (by exact_mod_cast hk)]
  have hc : 0 ≤ K ^ 2 * ∑ w, c w ^ 2 := by positivity
  calc ∫ ω, ∑ w, (avgOp k (B ω) *ᵥ c) w ^ 2 ∂P
      ≤ ∫ ω, (k : ℝ)⁻¹ * ∑ j, ∑ r, ∑ a, (B ω *ᵥ cr j r) a ^ 2 ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity) hint (ae_of_all _ hpt)
    _ = (k : ℝ)⁻¹ * ∑ j, ∑ r, ∫ ω, ∑ a, (B ω *ᵥ cr j r) a ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun r _ ↦
          integrable_sum_mulVec_sq hB _]
        simp only [integral_finsetSum _ fun r _ ↦ integrable_sum_mulVec_sq hB _]
    _ ≤ (k : ℝ)⁻¹ * ∑ j, ∑ r, K ^ 2 * ∑ b, cr j r b ^ 2 := by
        gcongr with j _ r _
        exact hK _
    _ = (k : ℝ)⁻¹ * ∑ _j : Fin k, K ^ 2 * ∑ w, c w ^ 2 := by
        congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        exact congrArg (K ^ 2 * ·) (sum_funSplitAt k j fun w ↦ c w ^ 2).symm
    _ = ((k : ℝ)⁻¹ * k) * (K ^ 2 * ∑ w, c w ^ 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ K ^ 2 * ∑ w, c w ^ 2 := by nlinarith

/-- `g_{B^{[k]}}(v^{⊗k}) = k⁻¹ s^{k-1} vᵀ (E B²) v + (1 - k⁻¹) s^{k-2} W - s^{2(k-1)} W` with
`s = ‖v‖²` and `W = E (vᵀ B v)²`. -/
theorem tensorSubst_gPoly_avgOp (hB : IsSqIntegrableSymm B P) (hk : 1 ≤ k) :
    tensorSubst k (gPoly (fun ω ↦ avgOp k (B ω)) P) =
      C (k : ℝ)⁻¹ * (∑ i, X i ^ 2) ^ (k - 1) * quadForm (sqMean B P) +
        C (1 - (k : ℝ)⁻¹) * (∑ i, X i ^ 2) ^ (k - 2) * quartMean B P -
          (∑ i, X i ^ 2) ^ (2 * (k - 1)) * quartMean B P := by
  have hB' := isSqIntegrableSymm_avgOp k hB
  refine MvPolynomial.funext fun x ↦ ?_
  change aeval x (tensorSubst k (gPoly (fun ω ↦ avgOp k (B ω)) P)) = aeval x _
  set e : MvPolynomial ι ℝ →ₗ[ℝ] ℝ := (aeval x).toLinearMap
  set Ψ : MvPolynomial (Fin k → ι) ℝ →ₗ[ℝ] ℝ := e ∘ₗ (tensorSubst k).toLinearMap
  set Ψ₁ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
    e ∘ₗ LinearMap.mulLeft ℝ (C (k : ℝ)⁻¹ * (∑ i, X i ^ 2) ^ (k - 1))
  set Ψ₂ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ := e ∘ₗ LinearMap.mulLeft ℝ
    (C (1 - (k : ℝ)⁻¹) * (∑ i, X i ^ 2) ^ (k - 2) - (∑ i, X i ^ 2) ^ (2 * (k - 1)))
  have hi₁ := GramLift.integrable_linear_quadForm_mul hB' Ψ
  have he₁ := GramLift.integral_linear_quadForm_mul hB' Ψ
  have hi₂ := GramLift.integrable_linear_quadForm_sq hB' Ψ
  have he₂ := GramLift.integral_linear_quadForm_sq hB' Ψ
  have hi₃ := GramLift.integrable_linear_quadForm_mul hB Ψ₁
  have he₃ := GramLift.integral_linear_quadForm_mul hB Ψ₁
  have hi₄ := GramLift.integrable_linear_quadForm_sq hB Ψ₂
  have he₄ := GramLift.integral_linear_quadForm_sq hB Ψ₂
  have hL : aeval x (tensorSubst k (gPoly (fun ω ↦ avgOp k (B ω)) P)) =
      Ψ (quadForm (sqMean (fun ω ↦ avgOp k (B ω)) P)) -
        Ψ (quartMean (fun ω ↦ avgOp k (B ω)) P) := by
    simp only [gPoly, map_sub, Ψ, e, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  have hR : aeval x (C (k : ℝ)⁻¹ * (∑ i, X i ^ 2) ^ (k - 1) * quadForm (sqMean B P) +
      C (1 - (k : ℝ)⁻¹) * (∑ i, X i ^ 2) ^ (k - 2) * quartMean B P -
        (∑ i, X i ^ 2) ^ (2 * (k - 1)) * quartMean B P) =
      Ψ₁ (quadForm (sqMean B P)) + Ψ₂ (quartMean B P) := by
    simp only [Ψ₁, Ψ₂, e, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, map_add, map_sub, map_mul]
    ring
  rw [hL, hR, ← he₁, ← he₂, ← he₃, ← he₄, ← integral_sub hi₁ hi₂, ← integral_add hi₃ hi₄]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Ψ, Ψ₁, Ψ₂, e, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, map_pow, tensorSubst_quadForm_avgOp_mul k hk,
    tensorSubst_quadForm_avgOp k hk, map_add, map_sub, map_mul]
  ring

end Conditioning

namespace PseudoExpectation

open Conditioning

variable {ι : Type*} (k : ℕ) {ℓ : ℕ}

/-- The **tensor-power pullback** `p ↦ L (p (v^{⊗k}))`, the substitution `z_w ↦ ∏ⱼ v_{w j}`
(`SoS.PseudoExpectation.subst`): a pseudo-expectation of degree `⌊ℓ/k⌋` in the indeterminates
`z_w`, `w : Fin k → ι`. -/
noncomputable def tensorPullback (L : PseudoExpectation ι ℓ) :
    PseudoExpectation (Fin k → ι) (ℓ / k) :=
  L.subst (fun w : Fin k → ι ↦ ∏ j, X (w j)) (e := k)
    (fun w ↦ by rw [totalDegree_prod_X, Finset.card_univ, Fintype.card_fin]) (Nat.mul_div_le ℓ k)

@[simp] theorem tensorPullback_apply (L : PseudoExpectation ι ℓ)
    (p : MvPolynomial (Fin k → ι) ℝ) : tensorPullback k L p = L (tensorSubst k p) := rfl

variable [Fintype ι] {L : PseudoExpectation ι ℓ}

/-- The pullback of a sphere pseudo-expectation lies on the sphere `‖z‖² = 1`. -/
theorem satisfies_tensorPullback (hL : L.Satisfies (sphereSystem ι)) :
    (tensorPullback k L).Satisfies (sphereSystem (Fin k → ι)) := by
  refine ⟨fun S hS s hs hdeg ↦ ?_, fun h hh r hr ↦ ?_⟩
  · obtain rfl : S = ∅ := by simpa [sphereSystem] using hS
    rw [prod_empty, mul_one, tensorPullback_apply]
    rw [sum_empty, add_zero] at hdeg
    refine L.nonneg_of_isSumSq (isSumSq_tensorSubst k hs) ?_
    have h₁ := totalDegree_tensorSubst_le k s
    have h₂ := Nat.mul_div_le ℓ k
    have h₃ : k * s.totalDegree ≤ k * (ℓ / k) := Nat.mul_le_mul_left k hdeg
    omega
  obtain rfl : h = ∑ w, X w ^ 2 - 1 := hh
  rw [tensorPullback_apply, map_mul, map_sub, _root_.map_one, tensorSubst_sum_sq, ← geom_sum_mul,
    ← mul_assoc]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have h0 := hL.2 _ rfl 1 (by simp [Finset.univ_eq_empty])
    simp [Finset.univ_eq_empty] at h0
  | inr hι =>
    have h2 := totalDegree_sum_X_sq_sub_one (σ := Fin k → ι) (R := ℝ)
    refine apply_mul_sum_X_sq_sub_one hL ?_
    have hg : (∑ j ∈ range k, (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ j).totalDegree ≤
        2 * (k - 1) :=
      totalDegree_finsetSum_le fun j hj ↦
        (totalDegree_pow_le_of_le j totalDegree_sum_X_sq_le).trans
          (by have := mem_range.1 hj; omega)
    have h₁ := totalDegree_tensorSubst_le k r
    have h₂ := Nat.mul_div_le ℓ k
    have h₃ : k * (r.totalDegree + 2) ≤ k * (ℓ / k) := Nat.mul_le_mul_left k (by omega)
    have h₄ := totalDegree_mul (tensorSubst k r) (∑ j ∈ range k, (∑ i, X i ^ 2) ^ j)
    rw [Nat.mul_add] at h₃
    omega

/-- On the sphere, `L_z g_{B^{[k]}} = k⁻¹ L g_B`, in degree `ℓ ≥ 4 k`. -/
theorem tensorPullback_apply_gPoly_avgOp [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Matrix ι ι ℝ} {P : Measure Ω} (hB : IsSqIntegrableSymm B P)
    (hL : L.Satisfies (sphereSystem ι)) (hk : 1 ≤ k) (hℓ : 4 * k ≤ ℓ) :
    tensorPullback k L (gPoly (fun ω ↦ avgOp k (B ω)) P) = (k : ℝ)⁻¹ * L (gPoly B P) := by
  have hq := totalDegree_quadForm_le (sqMean B P)
  have hW := GramLift.totalDegree_quartMean_le B P
  rw [tensorPullback_apply, tensorSubst_gPoly_avgOp k hB hk, map_sub, map_add, mul_assoc,
    mul_assoc, map_C_mul, map_C_mul, apply_sum_X_sq_pow_mul hL _ (by omega),
    apply_sum_X_sq_pow_mul hL _ (by omega), apply_sum_X_sq_pow_mul hL _ (by omega), gPoly,
    map_sub]
  ring

end PseudoExpectation

end SoS
