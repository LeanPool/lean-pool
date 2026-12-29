/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Rep.YoungSymmetrizerThm
public import LeanPool.LiebPermanentalDominance.Lieb.Basic.ImmanantAPI
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.BlockPermanent

/-!
# Schur–Weyl projectors on tensor space, Loewner monotonicity, and weighted Gram decoupling

This file develops the `S_n`-action on `(ℂ^d)^{⊗ n}` (basis `Fin n → Fin d`) and the central Young
projectors `Z_p`, and uses them to prove Loewner monotonicity of normalized
immanants and the weighted Gram decoupling inequality.

## Main definitions

* `Lieb.permTensorMat`, `Lieb.tensorAction`: the permutation matrices and the algebra map
  `ℂ[S_n] → End((ℂ^d)^{⊗ n})`; `Lieb.twistAction` is its sign twist.
* `Lieb.centralProj`: the central projector `Z_p = T(e_p)`.
* `Lieb.tensorMat`, `Lieb.tensorVec`, `Lieb.rankOne`, `Lieb.gramMat`: tensor products and Gram
  matrices.
* `Lieb.blockPerm`, `Lieb.lrCoeff`, `Lieb.lrCoeffNat`: the embedding `S_m × S_{n-m} → S_n` and the
  Littlewood–Richardson coefficients as a character inner product and as a dimension.
* `Lieb.blockDiag`, `Lieb.setEmb`, `Lieb.complEmb`: block compressions and principal submatrices.
* `Lieb.decoupleQ`, `Lieb.decoupleY`: the rescaled matrices `tilde(Q)` and `tilde(Y)`
  in `paper/paper.tex`.

## Main results

* `Lieb.centralProj_mul_self`, `Lieb.centralProj_mul_of_ne`, `Lieb.sum_centralProj`,
  `Lieb.centralProj_isHermitian`, `Lieb.centralProj_posSemidef`: the `Z_p` are complementary
  orthogonal projectors; `Lieb.spechtChar_im_eq_zero`: Specht characters are real.
* `Lieb.centralProj_eq_zero_of_lt_colLen`: height vanishing `Z_p = 0` when `d < ℓ(p)`.
* `Lieb.tensorMat_posSemidef`, `Lieb.trace_centralProj_mul_rankOneTensor`: the Gram
  projector-trace identity `Tr(Z_p ⨂ v_i v_i^*) = ((f^p)^2 / n!) I_p(A)`.
* `Lieb.normImmanant_eq_zero_of_rank_lt_colLen`: `I_p(A) = 0` for a Gram matrix of rank `< ℓ(p)`.
* `Lieb.normImmanant_im_eq_zero_of_posSemidef`, `Lieb.normImmanant_nonneg_of_posSemidef`,
  `Lieb.normImmanant_mono_of_le`: reality, nonnegativity, and Loewner monotonicity of `I_p(A)`.
* `Lieb.lrCoeff_eq_lrCoeffNat`, `Lieb.spechtChar_blockPerm_eq_sum`, `Lieb.normImmanant_blockDiag`:
  branching to `S_m × S_{n-m}` and the block decomposition of `I_p`.
* `Lieb.rowLen_le_of_lrCoeff_ne_zero`, `Lieb.colLen_le_of_lrCoeff_ne_zero` (and primed versions
  for `β`): `c^p_{αβ} ≠ 0` forces `α₁, β₁ ≤ p₁` and `ℓ(α), ℓ(β) ≤ ℓ(p)`.
* `Lieb.trace_centralProj_tensorMat_add_rankOne`: the exact block-sum identity.
* `Lieb.normImmanant_add_le_decouple`, `Lieb.normImmanant_add_le_decouple_of_shape`:
  the weighted Gram decoupling inequality.
-/

public section

namespace Lieb

open Equiv MonoidAlgebra Matrix
open scoped ComplexOrder TensorProduct

section TensorAction

variable {n d : ℕ}

/-- The permutation matrix of `σ ∈ S_n` acting on `(ℂ^d)^{⊗ n}` in the basis `Fin n → Fin d`:
`(permTensorMat σ x) f = x (f ∘ σ)`. -/
@[expose] def permTensorMat (σ : Perm (Fin n)) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun f g => if g = f ∘ σ then 1 else 0

theorem permTensorMat_apply (σ : Perm (Fin n)) (f g : Fin n → Fin d) :
    permTensorMat σ f g = if g = f ∘ σ then 1 else 0 := rfl

theorem permTensorMat_one : permTensorMat (d := d) (1 : Perm (Fin n)) = 1 := by
  ext f g
  rw [permTensorMat_apply, Matrix.one_apply, Perm.coe_one, Function.comp_id]
  simp only [eq_comm]

theorem permTensorMat_mul (σ τ : Perm (Fin n)) :
    permTensorMat (d := d) (σ * τ) = permTensorMat σ * permTensorMat τ := by
  ext f h
  rw [Matrix.mul_apply]
  simp only [permTensorMat_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (f ∘ σ), ite_eq_left (Finset.mem_univ _), Perm.coe_mul]
  rfl

theorem permTensorMat_conjTranspose (σ : Perm (Fin n)) :
    (permTensorMat (d := d) σ)ᴴ = permTensorMat σ⁻¹ := by
  ext f g
  rw [Matrix.conjTranspose_apply, permTensorMat_apply, permTensorMat_apply]
  have : (f = g ∘ σ) ↔ (g = f ∘ ⇑σ⁻¹) := by
    constructor
    · rintro rfl
      ext i
      simp
    · rintro rfl
      ext i
      simp
  by_cases h : f = g ∘ σ
  · rw [ite_eq_left h, ite_eq_left (this.1 h), star_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.2 h')), star_zero]

/-- `σ ↦ permTensorMat σ` as a monoid homomorphism. -/
@[expose] noncomputable def permTensorHom :
    Perm (Fin n) →* Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ where
  toFun := permTensorMat
  map_one' := permTensorMat_one
  map_mul' := permTensorMat_mul

/-- The action of the group algebra `ℂ[S_n]` on `(ℂ^d)^{⊗ n}`. -/
@[expose] noncomputable def tensorAction :
    MonoidAlgebra ℂ (Perm (Fin n)) →ₐ[ℂ] Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  MonoidAlgebra.lift ℂ _ (Perm (Fin n)) permTensorHom

@[simp]
theorem tensorAction_single (σ : Perm (Fin n)) (r : ℂ) :
    tensorAction (d := d) (single σ r) = r • permTensorMat σ := by
  rw [tensorAction, MonoidAlgebra.lift_single]
  rfl

/-- The central Young projector `Z_p` on `(ℂ^d)^{⊗ n}`. -/
@[expose] noncomputable def centralProj (p : Nat.Partition n) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  tensorAction (centralIdempotent p)

theorem centralProj_eq_sum (p : Nat.Partition n) :
    centralProj (d := d) p =
      ∑ σ : Perm (Fin n), (spechtChar p 1 / (n.factorial : ℂ) * spechtChar p σ) •
        permTensorMat σ := by
  rw [centralProj, centralIdempotent, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, tensorAction_single, one_smul, smul_smul]

theorem centralProj_mul_self (p : Nat.Partition n) :
    centralProj (d := d) p * centralProj p = centralProj p := by
  rw [centralProj, ← map_mul, centralIdempotent_mul_self]

theorem centralProj_mul_of_ne {p q : Nat.Partition n} (hpq : p ≠ q) :
    centralProj (d := d) p * centralProj q = 0 := by
  rw [centralProj, centralProj, ← map_mul, centralIdempotent_mul_of_ne hpq, map_zero]

theorem sum_centralProj :
    ∑ p : Nat.Partition n, centralProj (d := d) p = 1 := by
  simp_rw [centralProj]
  rw [← map_sum, sum_centralIdempotent, map_one]

/-! ### Reality of the Specht characters -/

theorem youngSymmetrizer_coeff_im (p : Nat.Partition n) (g : Perm (Fin n)) :
    ((youngSymmetrizer p).coeff g).im = 0 := by
  rw [youngSymmetrizer_eq_ysym, YoungTab.coeff_ysym, Complex.im_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  split_ifs <;> simp

theorem youngKappa_im (p : Nat.Partition n) : (youngKappa p).im = 0 := by
  rw [youngKappa_eq, spechtChar_one_eq_finrank']
  have : ((n.factorial : ℂ) / (Module.finrank ℂ (spechtSpace p) : ℂ)) =
      (((n.factorial : ℝ) / (Module.finrank ℂ (spechtSpace p) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_im]

/-- The Specht characters are real-valued. -/
theorem spechtChar_im_eq_zero (p : Nat.Partition n) (σ : Perm (Fin n)) :
    (spechtChar p σ).im = 0 := by
  have h := congrArg Complex.im (youngKappa_mul_spechtChar p σ)
  rw [Complex.im_sum, Finset.sum_eq_zero (fun μ _ => youngSymmetrizer_coeff_im p _),
    Complex.mul_im, youngKappa_im, zero_mul, add_zero] at h
  have hre : (youngKappa p).re ≠ 0 := by
    intro h0
    exact youngKappa_ne_zero p (Complex.ext h0 (youngKappa_im p))
  exact (mul_eq_zero.1 h).resolve_left hre

theorem star_spechtChar (p : Nat.Partition n) (σ : Perm (Fin n)) :
    star (spechtChar p σ) = spechtChar p σ :=
  Complex.conj_eq_iff_im.2 (spechtChar_im_eq_zero p σ)

theorem centralProj_isHermitian (p : Nat.Partition n) :
    (centralProj (d := d) p).IsHermitian := by
  rw [IsHermitian, centralProj_eq_sum, conjTranspose_sum]
  simp_rw [conjTranspose_smul, permTensorMat_conjTranspose, star_mul', star_div₀, star_natCast,
    star_spechtChar]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => by rw [Equiv.inv_apply, spechtChar_inv]

theorem centralProj_posSemidef (p : Nat.Partition n) :
    (centralProj (d := d) p).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (centralProj (d := d) p)
  rwa [(centralProj_isHermitian p).eq, centralProj_mul_self] at h

/-! ### Height vanishing -/

/-- `e_p` lies in the two-sided ideal generated by `c_p`:
`e_p = (f^p / n!)² ∑_g g c_p g⁻¹`. -/
theorem centralIdempotent_eq_sum_conj (p : Nat.Partition n) :
    centralIdempotent p = (spechtChar p 1 / (n.factorial : ℂ)) ^ 2 •
      ∑ g : Perm (Fin n), single g (1 : ℂ) * youngSymmetrizer p * single g⁻¹ 1 := by
  ext h
  rw [coeff_centralIdempotent, coeff_smul, _root_.smul_apply, smul_eq_mul, coeff_sum,
    _root_.sum_apply]
  have hsum : ∑ g : Perm (Fin n), (single g (1 : ℂ) * youngSymmetrizer p * single g⁻¹ 1).coeff h
      = youngKappa p * spechtChar p h := by
    rw [← spechtChar_inv p h, youngKappa_mul_spechtChar, inv_inv]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [coeff_mul_single_apply, coeff_single_mul_apply, inv_inv, one_mul, mul_one, mul_assoc]
  rw [hsum, youngKappa_eq]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hf := spechtChar_one_ne_zero' p
  field_simp

theorem tensorAction_youngSymmetrizer_eq_zero (p : Nat.Partition n)
    (hd : d < (YoungDiagram.ofPartition p).colLen 0) :
    tensorAction (d := d) (youngSymmetrizer p) = 0 := by
  ext f g
  rw [Matrix.zero_apply]
  let e : Fin ((YoungDiagram.ofPartition p).colLen 0) → Fin n := fun j =>
    (tabCell p).symm ⟨(j.val, 0), YoungDiagram.mem_iff_lt_colLen.2 j.isLt⟩
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (f ∘ e) (by simpa using hd)
  have hab : e j₁ ≠ e j₂ := by
    intro h
    have h' := Subtype.ext_iff.1 ((tabCell p).symm.injective h)
    simp only [Prod.mk.injEq, and_true] at h'
    exact hne (Fin.ext h')
  have hcol : YoungTab.colOf (tabCell p) (e j₁) = YoungTab.colOf (tabCell p) (e j₂) := by
    simp [YoungTab.colOf, e]
  have ht := YoungTab.swap_mem_colStab (tabCell p) hcol
  have hft : f ∘ ⇑(swap (e j₁) (e j₂)) = f := by
    ext i
    simp only [Function.comp_apply, swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact congrArg Fin.val heq.symm
    · rw [h2]; exact congrArg Fin.val heq
    · rfl
  have h1 : permTensorMat (swap (e j₁) (e j₂)) * tensorAction (d := d) (youngSymmetrizer p) =
      -tensorAction (youngSymmetrizer p) := by
    rw [← one_smul ℂ (permTensorMat _), ← tensorAction_single, ← map_mul, youngSymmetrizer_eq_ysym,
      YoungTab.single_mul_ysym _ ht, map_smul, Perm.sign_swap hab]
    simp
  have h2 := congrFun (congrFun h1 f) g
  rw [Matrix.mul_apply] at h2
  simp only [permTensorMat_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hft, Matrix.neg_apply] at h2
  exact self_eq_neg.1 h2

/-- **Height vanishing**: `Z_p = 0` on `(ℂ^d)^{⊗ n}` when `d` is less than the number of rows of
`p`. -/
theorem centralProj_eq_zero_of_lt_colLen (p : Nat.Partition n)
    (hd : d < (YoungDiagram.ofPartition p).colLen 0) :
    centralProj (d := d) p = 0 := by
  rw [centralProj, centralIdempotent_eq_sum_conj, map_smul, map_sum]
  simp [map_mul, tensorAction_youngSymmetrizer_eq_zero p hd]

end TensorAction

/-! ### Tensor products of matrices and the Gram projector-trace identity -/

section Gram

variable {n d : ℕ}

/-- The tensor product `X 0 ⊗ ⋯ ⊗ X (n - 1)` on `(ℂ^d)^{⊗ n}`. -/
@[expose] def tensorMat (X : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun f g => ∏ i : Fin n, X i (f i) (g i)

/-- The tensor product `v 0 ⊗ ⋯ ⊗ v (n - 1)` of vectors in `ℂ^d`. -/
@[expose] def tensorVec (v : Fin n → Fin d → ℂ) : (Fin n → Fin d) → ℂ :=
  fun f => ∏ i : Fin n, v i (f i)

theorem tensorMat_posSemidef {X : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ i, (X i).PosSemidef) : (tensorMat X).PosSemidef := by
  choose u hu using fun i => exists_gram_of_posSemidef (hX i)
  let U : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := Matrix.of fun f κ => ∏ i, u i (f i) (κ i)
  have h : tensorMat X = U * Uᴴ := by
    ext f g
    simp only [tensorMat, hu]
    rw [Fintype.prod_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Matrix.conjTranspose_apply]
    simp only [U, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [h]
  exact posSemidef_self_mul_conjTranspose U

theorem tensorMat_rankOne (v : Fin n → Fin d → ℂ) :
    tensorMat (fun i => (fun r s => v i r * star (v i s) : Matrix (Fin d) (Fin d) ℂ)) =
      fun f g => tensorVec v f * star (tensorVec v g) := by
  ext f g
  simp only [tensorMat, tensorVec, star_prod, Finset.prod_mul_distrib]

/-- The quadratic form of a permutation matrix on a product vector is a product of Gram entries. -/
theorem star_tensorVec_dotProduct_permTensorMat_mulVec (v : Fin n → Fin d → ℂ)
    (σ : Perm (Fin n)) :
    star (tensorVec v) ⬝ᵥ (permTensorMat σ *ᵥ tensorVec v) =
      ∏ i : Fin n, ∑ r : Fin d, v i r * star (v (σ i) r) := by
  have hmv : ∀ f, (permTensorMat σ *ᵥ tensorVec v) f = tensorVec v (f ∘ σ) := by
    intro f
    simp only [Matrix.mulVec, dotProduct, permTensorMat_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [dotProduct, hmv, Pi.star_apply, tensorVec, star_prod, Function.comp_apply]
  have hre : ∀ f : Fin n → Fin d, (∏ i, star (v i (f i))) * ∏ i, v i (f (σ i)) =
      ∏ i, (v i (f (σ i)) * star (v (σ i) (f (σ i)))) := by
    intro f
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    exact (Equiv.prod_comp σ (fun i => star (v i (f i)))).symm
  simp_rw [hre]
  rw [Fintype.prod_sum (fun i r => v i r * star (v (σ i) r))]
  exact Fintype.sum_equiv ((σ.symm).arrowCongr (Equiv.refl _)) _ _ fun f => by
    simp [Equiv.arrowCongr_apply]

/-- The scalar `(f^p)^2 / n!` relating the projector trace to the normalized immanant. -/
theorem spechtChar_one_sq_div_factorial (p : Nat.Partition n) :
    spechtChar p 1 ^ 2 / (n.factorial : ℂ) =
      (((Module.finrank ℂ (spechtSpace p) : ℝ) ^ 2 / (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [spechtChar_one_eq_finrank']
  push_cast
  rfl

theorem spechtChar_one_sq_div_factorial_pos (p : Nat.Partition n) :
    0 < (Module.finrank ℂ (spechtSpace p) : ℝ) ^ 2 / (n.factorial : ℝ) := by
  have h := spechtChar_one_ne_zero' p
  rw [spechtChar_one_eq_finrank'] at h
  have h' : (0 : ℝ) < Module.finrank ℂ (spechtSpace p) := by
    exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast h)
  positivity

/-- The quadratic form of `Z_p` on `v 0 ⊗ ⋯ ⊗ v (n - 1)` is `((f^p)^2 / n!) I_p(A)` for the Gram
matrix `A` of the `v i`. -/
theorem star_tensorVec_dotProduct_centralProj_mulVec (p : Nat.Partition n)
    (v : Fin n → Fin d → ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) :
    star (tensorVec v) ⬝ᵥ (centralProj p *ᵥ tensorVec v) =
      (spechtChar p 1 ^ 2 / (n.factorial : ℂ)) * normImmanant p A := by
  rw [centralProj_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [Matrix.smul_mulVec, dotProduct_smul, star_tensorVec_dotProduct_permTensorMat_mulVec,
    ← hA, smul_eq_mul, normImmanant]
  have hf := spechtChar_one_ne_zero' p
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  field_simp

/-- **Gram projector-trace identity**:
`Tr(Z_p (v₀ v₀^* ⊗ ⋯ ⊗ v_{n-1} v_{n-1}^*)) = ((f^p)^2 / n!) I_p(A)`. -/
theorem trace_centralProj_mul_rankOneTensor (p : Nat.Partition n) (v : Fin n → Fin d → ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) :
    Matrix.trace (centralProj p *
        tensorMat (fun i => (fun r s => v i r * star (v i s) : Matrix (Fin d) (Fin d) ℂ))) =
      (spechtChar p 1 ^ 2 / (n.factorial : ℂ)) * normImmanant p A := by
  rw [← star_tensorVec_dotProduct_centralProj_mulVec p v hA, tensorMat_rankOne]
  simp only [Matrix.trace, Matrix.diag, dotProduct, Matrix.mulVec, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  ring

/-- `I_p(A)` is a positive multiple of the quadratic form of `Z_p` on a product vector. -/
theorem normImmanant_eq_ofReal_mul (p : Nat.Partition n) (v : Fin n → Fin d → ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) :
    normImmanant p A =
      (((Module.finrank ℂ (spechtSpace p) : ℝ) ^ 2 / (n.factorial : ℝ))⁻¹ : ℝ) *
        (star (tensorVec v) ⬝ᵥ (centralProj p *ᵥ tensorVec v)) := by
  rw [star_tensorVec_dotProduct_centralProj_mulVec p v hA, spechtChar_one_sq_div_factorial,
    ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (spechtChar_one_sq_div_factorial_pos p).ne',
    Complex.ofReal_one, one_mul]

/-- **Height vanishing for low-rank PSD matrices**: if `A` is a Gram matrix of vectors in `ℂ^k`
and `k` is less than the number of rows of `p`, then `I_p(A) = 0`. -/
theorem normImmanant_eq_zero_of_rank_lt_colLen (p : Nat.Partition n) {k : ℕ}
    (v : Fin n → Fin k → ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ r : Fin k, v i r * star (v j r))
    (hk : k < (YoungDiagram.ofPartition p).colLen 0) :
    normImmanant p A = 0 := by
  rw [normImmanant_eq_ofReal_mul p v hA, centralProj_eq_zero_of_lt_colLen p hk, Matrix.zero_mulVec,
    dotProduct_zero, mul_zero]

theorem normImmanant_nonneg_of_gram (p : Nat.Partition n) (v : Fin n → Fin d → ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) :
    0 ≤ normImmanant p A := by
  rw [normImmanant_eq_ofReal_mul p v hA]
  refine mul_nonneg ?_ ((centralProj_posSemidef p).dotProduct_mulVec_nonneg _)
  exact Complex.zero_le_real.2 (inv_nonneg.2 (spechtChar_one_sq_div_factorial_pos p).le)

theorem normImmanant_nonneg (p : Nat.Partition n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : 0 ≤ normImmanant p A := by
  obtain ⟨v, hv⟩ := exists_gram_of_posSemidef hA
  exact normImmanant_nonneg_of_gram p v hv

/-- The normalized immanant of a PSD matrix is real. -/
theorem normImmanant_im_eq_zero_of_posSemidef (p : Nat.Partition n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) : (normImmanant p A).im = 0 :=
  ((Complex.nonneg_iff.1 (normImmanant_nonneg p hA)).2).symm

/-- The normalized immanant of a PSD matrix is nonnegative. -/
theorem normImmanant_nonneg_of_posSemidef (p : Nat.Partition n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) : 0 ≤ (normImmanant p A).re :=
  (Complex.nonneg_iff.1 (normImmanant_nonneg p hA)).1

/-! ### Loewner monotonicity -/

/-- `Z_p` does not mix the product indices all of whose coordinates satisfy `T` with the others. -/
theorem centralProj_apply_eq_zero_of_iff_not (p : Nat.Partition n) (T : Fin d → Prop)
    (f g : Fin n → Fin d) (h : (∀ i, T (f i)) ↔ ¬ ∀ i, T (g i)) :
    centralProj p f g = 0 := by
  rw [centralProj_eq_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Matrix.smul_apply, permTensorMat_apply]
  split_ifs with hg
  · exfalso
    subst hg
    have hσ : (∀ i, T ((f ∘ σ) i)) ↔ ∀ i, T (f i) :=
      ⟨fun H i => by simpa using H (σ⁻¹ i), fun H i => H (σ i)⟩
    exact iff_not_self (h.trans (not_congr hσ))
  · rw [smul_zero]

theorem star_dotProduct_mulVec_eq_zero_of_block {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ)
    (S : κ → Prop) (hM : ∀ f g, (S f ↔ ¬ S g) → M f g = 0) (x y : κ → ℂ)
    (hx : ∀ f, ¬ S f → x f = 0) (hy : ∀ f, S f → y f = 0) :
    star x ⬝ᵥ (M *ᵥ y) = 0 := by
  refine Finset.sum_eq_zero fun f _ => ?_
  by_cases hf : S f
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_zero, mul_zero]
    intro g _
    by_cases hg : S g
    · rw [hy g hg, mul_zero]
    · rw [hM f g ⟨fun _ => hg, fun _ => hf⟩, zero_mul]
  · rw [Pi.star_apply, hx f hf, star_zero, zero_mul]

/-- Compressing a vector to a block of a block-diagonal PSD matrix decreases its quadratic
form. -/
theorem star_dotProduct_mulVec_le_of_block {κ : Type*} [Fintype κ] {M : Matrix κ κ ℂ}
    (hM : M.PosSemidef) (S : κ → Prop) (hMS : ∀ f g, (S f ↔ ¬ S g) → M f g = 0)
    (x z : κ → ℂ) (hx : ∀ f, ¬ S f → x f = 0) (hxz : ∀ f, S f → x f = z f) :
    star x ⬝ᵥ (M *ᵥ x) ≤ star z ⬝ᵥ (M *ᵥ z) := by
  set y := z - x with hy_def
  have hy : ∀ f, S f → y f = 0 := fun f hf => by simp [y, hxz f hf]
  have hz : z = x + y := by simp [y]
  have h1 := star_dotProduct_mulVec_eq_zero_of_block M S hMS x y hx hy
  have h2 := star_dotProduct_mulVec_eq_zero_of_block M (fun f => ¬ S f)
    (fun f g h => hMS f g (by tauto)) y x (fun f hf => hy f (not_not.1 hf)) hx
  rw [hz, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2,
    add_zero, zero_add]
  exact le_add_of_nonneg_right (hM.dotProduct_mulVec_nonneg y)

theorem fin_append_eq_of_lt {α : Type*} {m k : ℕ} (a : Fin m → α) (b b' : Fin k → α)
    {r : Fin (m + k)} (h : (r : ℕ) < m) : Fin.append a b r = Fin.append a b' r := by
  induction r using Fin.addCases with
  | left r => rw [Fin.append_left, Fin.append_left]
  | right r => simp at h

theorem fin_append_zero_of_not_lt {m k : ℕ} (a : Fin m → ℂ) {r : Fin (m + k)}
    (h : ¬ (r : ℕ) < m) : Fin.append a (0 : Fin k → ℂ) r = 0 := by
  induction r using Fin.addCases with
  | left r => exact absurd (by rw [Fin.val_castAdd]; exact r.isLt) h
  | right r => rw [Fin.append_right, Pi.zero_apply]

/-- Loewner monotonicity of `I_p` in the complex order. -/
theorem normImmanant_le_of_posSemidef_sub (p : Nat.Partition n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    normImmanant p A ≤ normImmanant p B := by
  obtain ⟨v, hv⟩ := exists_gram_of_posSemidef hA
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hBA
  let u : Fin n → Fin (n + n) → ℂ := fun i => Fin.append (v i) (w i)
  let v' : Fin n → Fin (n + n) → ℂ := fun i => Fin.append (v i) 0
  have hu : ∀ i j, B i j = ∑ r, u i r * star (u j r) := by
    intro i j
    rw [Fin.sum_univ_add]
    simp only [u, Fin.append_left, Fin.append_right, ← hv, ← hw, Matrix.sub_apply]
    ring
  have hv' : ∀ i j, A i j = ∑ r, v' i r * star (v' j r) := by
    intro i j
    rw [Fin.sum_univ_add]
    simp only [v', Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, hv]
  rw [normImmanant_eq_ofReal_mul p v' hv', normImmanant_eq_ofReal_mul p u hu]
  refine mul_le_mul_of_nonneg_left ?_
    (Complex.zero_le_real.2 (inv_nonneg.2 (spechtChar_one_sq_div_factorial_pos p).le))
  refine star_dotProduct_mulVec_le_of_block (centralProj_posSemidef p)
    (fun f => ∀ i, ((f i : Fin (n + n)) : ℕ) < n)
    (fun f g h => centralProj_apply_eq_zero_of_iff_not p (fun r => (r : ℕ) < n) f g h) _ _ ?_ ?_
  · intro f hf
    obtain ⟨i, hi⟩ := not_forall.1 hf
    exact Finset.prod_eq_zero (Finset.mem_univ i) (fin_append_zero_of_not_lt _ hi)
  · intro f hf
    exact Finset.prod_congr rfl fun i _ => fin_append_eq_of_lt _ _ _ (hf i)

/-- **Loewner monotonicity**: if `0 ≼ A ≼ B`, then
`I_p(A) ≤ I_p(B)`. -/
theorem normImmanant_mono_of_le (p : Nat.Partition n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    (normImmanant p A).re ≤ (normImmanant p B).re :=
  (Complex.le_def.1 (normImmanant_le_of_posSemidef_sub p hA hBA)).1

end Gram

/-! ### Branching to `S_m × S_{n-m}` and Littlewood–Richardson coefficients -/

section Branching

variable {n m : ℕ}

/-- The identification `Fin m ⊕ Fin (n - m) ≃ Fin n`. -/
@[expose] def blockEquiv (hm : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))

/-- The embedding `S_m × S_{n-m} → S_n`, `(σ, τ) ↦ σ ⊕ τ`. -/
@[expose] def blockPerm (hm : m ≤ n) (σ : Perm (Fin m)) (τ : Perm (Fin (n - m))) :
    Perm (Fin n) :=
  (blockEquiv hm).permCongr (Perm.sumCongr σ τ)

/-- `blockPerm` as a monoid homomorphism. -/
@[expose] def blockHom (hm : m ≤ n) : Perm (Fin m) × Perm (Fin (n - m)) →* Perm (Fin n) :=
  (Equiv.permCongrHom (blockEquiv hm)).toMonoidHom.comp (Perm.sumCongrHom _ _)

theorem blockHom_apply (hm : m ≤ n) (x : Perm (Fin m) × Perm (Fin (n - m))) :
    blockHom hm x = blockPerm hm x.1 x.2 := rfl

/-- The Littlewood–Richardson coefficient `c^p_{αβ}`, the multiplicity of `V^α ⊠ V^β` in the
restriction of `V^p` to `S_m × S_{n-m}`, written as a character inner product. -/
@[expose] noncomputable def lrCoeff (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) : ℂ :=
  ((m.factorial * (n - m).factorial : ℂ))⁻¹ *
    ∑ σ : Perm (Fin m), ∑ τ : Perm (Fin (n - m)),
      spechtChar p (blockPerm hm σ τ) * spechtChar α σ⁻¹ * spechtChar β τ⁻¹

/-- The restriction of the Specht representation `V^p` to `S_m × S_{n-m}`. -/
@[expose] noncomputable def resSpechtRep (hm : m ≤ n) (p : Nat.Partition n) :
    Representation ℂ (Perm (Fin m) × Perm (Fin (n - m))) (spechtSpace p) :=
  (spechtRep p).comp (blockHom hm)

/-- The outer tensor product `V^α ⊠ V^β` as a representation of `S_m × S_l`. -/
@[expose] noncomputable def outerSpechtRep {l : ℕ} (α : Nat.Partition m) (β : Nat.Partition l) :
    Representation ℂ (Perm (Fin m) × Perm (Fin l)) (spechtSpace α ⊗[ℂ] spechtSpace β) :=
  Representation.tprod ((spechtRep α).comp (MonoidHom.fst _ _))
    ((spechtRep β).comp (MonoidHom.snd _ _))

/-- The Littlewood–Richardson coefficient as a natural number: the dimension of the space of
`S_m × S_{n-m}`-equivariant maps `V^α ⊠ V^β → Res V^p`. -/
@[expose] noncomputable def lrCoeffNat (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap (outerSpechtRep α β) (resSpechtRep hm p))

theorem lrCoeff_eq_lrCoeffNat (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) : lrCoeff hm p α β = (lrCoeffNat hm p α β : ℂ) := by
  have hcard : (Nat.card (Perm (Fin m) × Perm (Fin (n - m))) : ℂ) =
      (m.factorial * (n - m).factorial : ℂ) := by
    rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  have : Invertible (Nat.card (Perm (Fin m) × Perm (Fin (n - m))) : ℂ) :=
    invertibleOfNonzero (by
      rw [hcard]
      exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (V := spechtSpace α ⊗[ℂ] spechtSpace β) (outerSpechtRep α β)
    (resSpechtRep hm p)
  rw [hcard, Fintype.sum_prod_type] at h
  rw [lrCoeffNat, ← h, lrCoeff]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [outerSpechtRep, Representation.char_tensor, mul_assoc]
  rfl

theorem lrCoeff_im (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) : (lrCoeff hm p α β).im = 0 := by
  rw [lrCoeff_eq_lrCoeffNat, Complex.natCast_im]

theorem lrCoeff_re_nonneg (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) : 0 ≤ (lrCoeff hm p α β).re := by
  rw [lrCoeff_eq_lrCoeffNat, Complex.natCast_re]
  exact Nat.cast_nonneg _

theorem lrCoeff_nonneg (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) : 0 ≤ lrCoeff hm p α β := by
  rw [lrCoeff_eq_lrCoeffNat]
  exact Nat.cast_nonneg _

/-- Expansion of a class function in the Specht characters, with explicit coefficients. -/
theorem classFun_eq_sum_spechtChar (f : Perm (Fin n) → ℂ)
    (hf : ∀ σ τ : Perm (Fin n), f (τ * σ * τ⁻¹) = f σ) (σ : Perm (Fin n)) :
    f σ = ∑ p : Nat.Partition n,
      ((n.factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin n), f τ * spechtChar p τ⁻¹) * spechtChar p σ := by
  obtain ⟨a, ha⟩ := exists_eq_sum_spechtChar f hf
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hcoef : ∀ q, (n.factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin n), f τ * spechtChar q τ⁻¹ = a q := by
    intro q
    simp_rw [ha, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_spechtChar_mul_spechtChar_inv]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  simp_rw [hcoef]
  exact ha σ

/-- Expansion of a function on `S_m × S_l` that is a class function in each variable. -/
theorem classFun₂_eq_sum_spechtChar {l : ℕ} (F : Perm (Fin m) → Perm (Fin l) → ℂ)
    (h1 : ∀ σ τ g, F (g * σ * g⁻¹) τ = F σ τ) (h2 : ∀ σ τ g, F σ (g * τ * g⁻¹) = F σ τ)
    (σ : Perm (Fin m)) (τ : Perm (Fin l)) :
    F σ τ = ∑ α : Nat.Partition m, ∑ β : Nat.Partition l,
      (((m.factorial * l.factorial : ℂ))⁻¹ * ∑ σ' : Perm (Fin m), ∑ τ' : Perm (Fin l),
        F σ' τ' * spechtChar α σ'⁻¹ * spechtChar β τ'⁻¹) * spechtChar α σ * spechtChar β τ := by
  rw [classFun_eq_sum_spechtChar (F · τ) (fun σ g => h1 σ τ g) σ]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [classFun_eq_sum_spechtChar
    (fun τ => (m.factorial : ℂ)⁻¹ * ∑ σ' : Perm (Fin m), F σ' τ * spechtChar α σ'⁻¹)
    (fun τ g => by simp only [h2]) τ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  have : (l.factorial : ℂ)⁻¹ * ∑ τ' : Perm (Fin l),
      (m.factorial : ℂ)⁻¹ * (∑ σ' : Perm (Fin m), F σ' τ' * spechtChar α σ'⁻¹) * spechtChar β τ'⁻¹
      = ((m.factorial * l.factorial : ℂ))⁻¹ * ∑ σ' : Perm (Fin m), ∑ τ' : Perm (Fin l),
        F σ' τ' * spechtChar α σ'⁻¹ * spechtChar β τ'⁻¹ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun τ' _ => ?_
    rw [mul_inv]
    ring
  rw [this]
  ring

/-- **Branching rule for characters**: the restriction of `χ^p` to `S_m × S_{n-m}` expands in the
products `χ^α χ^β` with the Littlewood–Richardson coefficients. -/
theorem spechtChar_blockPerm_eq_sum (hm : m ≤ n) (p : Nat.Partition n) (σ : Perm (Fin m))
    (τ : Perm (Fin (n - m))) :
    spechtChar p (blockPerm hm σ τ) = ∑ α : Nat.Partition m, ∑ β : Nat.Partition (n - m),
      lrCoeff hm p α β * spechtChar α σ * spechtChar β τ := by
  refine classFun₂_eq_sum_spechtChar (fun σ τ => spechtChar p (blockPerm hm σ τ)) ?_ ?_ σ τ
  · intro σ τ g
    have : blockPerm hm (g * σ * g⁻¹) τ =
        blockHom hm (g, 1) * blockHom hm (σ, τ) * (blockHom hm (g, 1))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul, blockHom_apply]
      simp
    rw [this, spechtChar_conj, blockHom_apply]
  · intro σ τ g
    have : blockPerm hm σ (g * τ * g⁻¹) =
        blockHom hm (1, g) * blockHom hm (σ, τ) * (blockHom hm (1, g))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul, blockHom_apply]
      simp
    rw [this, spechtChar_conj, blockHom_apply]

theorem sum_comm₄ {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The character of `p` is the same on all conjugates of `S_m × S_{n-m}` inside `S_n`. -/
theorem spechtChar_permCongr_sumCongr (hm : m ≤ n) (p : Nat.Partition n)
    (e : Fin m ⊕ Fin (n - m) ≃ Fin n) (σ : Perm (Fin m)) (τ : Perm (Fin (n - m))) :
    spechtChar p (e.permCongr (Perm.sumCongr σ τ)) = spechtChar p (blockPerm hm σ τ) := by
  let g : Perm (Fin n) := (blockEquiv hm).symm.trans e
  have : e.permCongr (Perm.sumCongr σ τ) = g * blockPerm hm σ τ * g⁻¹ := by
    ext i
    simp [g, blockPerm, Equiv.permCongr_apply, Perm.mul_apply]
  rw [this, spechtChar_conj]

theorem spechtChar_one_mul_normImmanant {l : ℕ} (p : Nat.Partition l)
    (A : Matrix (Fin l) (Fin l) ℂ) :
    spechtChar p 1 * normImmanant p A =
      ∑ σ : Perm (Fin l), spechtChar p σ * ∏ i : Fin l, A i (σ i) := by
  rw [normImmanant, ← mul_assoc, mul_inv_cancel₀ (spechtChar_one_ne_zero' p), one_mul]

/-- The immanant sum of a matrix that is block diagonal with respect to `e` reduces to a sum over
`S_m × S_{n-m}`. -/
theorem sum_spechtChar_mul_prod_of_block (hm : m ≤ n) (p : Nat.Partition n)
    (e : Fin m ⊕ Fin (n - m) ≃ Fin n) (G : Matrix (Fin n) (Fin n) ℂ)
    (h12 : ∀ i j, G (e (Sum.inl i)) (e (Sum.inr j)) = 0) :
    ∑ π : Perm (Fin n), spechtChar p π * ∏ i : Fin n, G i (π i) =
      ∑ σ : Perm (Fin m), ∑ τ : Perm (Fin (n - m)), spechtChar p (blockPerm hm σ τ) *
        ((∏ i : Fin m, G (e (Sum.inl i)) (e (Sum.inl (σ i)))) *
          ∏ j : Fin (n - m), G (e (Sum.inr j)) (e (Sum.inr (τ j)))) := by
  have hre : ∀ π' : Perm (Fin m ⊕ Fin (n - m)),
      ∏ i : Fin n, G i (e.permCongr π' i) = ∏ x, G (e x) (e (π' x)) := by
    intro π'
    rw [← Equiv.prod_comp e]
    simp [Equiv.permCongr_apply]
  rw [← Fintype.sum_equiv e.permCongr
    (fun π' => spechtChar p (e.permCongr π') * ∏ x, G (e x) (e (π' x)))
    (fun π => spechtChar p π * ∏ i : Fin n, G i (π i)) (fun π' => by rw [hre])]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (Perm.sumCongrHom _ _) Perm.sumCongrHom_injective _ _ ?_ ?_
  · intro π' hπ'
    have hmaps : ¬ Set.MapsTo π' (Set.range Sum.inl) (Set.range Sum.inl) :=
      fun h => hπ' (Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h)
    simp only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      not_forall, not_exists] at hmaps
    obtain ⟨i, hi⟩ := hmaps
    obtain ⟨j, hj⟩ : ∃ j, π' (Sum.inl i) = Sum.inr j := by
      rcases h : π' (Sum.inl i) with a | b
      · exact absurd h.symm (hi a)
      · exact ⟨b, rfl⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) (by rw [hj]; exact h12 i j), mul_zero]
  · rintro ⟨σ, τ⟩
    simp only [Perm.sumCongrHom_apply, spechtChar_permCongr_sumCongr hm p e,
      Fintype.prod_sum_type, Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]

/-- **Block decomposition of the normalized immanant** through the Littlewood–Richardson
coefficients. -/
theorem normImmanant_of_block (hm : m ≤ n) (p : Nat.Partition n)
    (e : Fin m ⊕ Fin (n - m) ≃ Fin n) (G : Matrix (Fin n) (Fin n) ℂ)
    (h12 : ∀ i j, G (e (Sum.inl i)) (e (Sum.inr j)) = 0) :
    normImmanant p G = ∑ α : Nat.Partition m, ∑ β : Nat.Partition (n - m),
      lrCoeff hm p α β * (spechtChar α 1 * spechtChar β 1 / spechtChar p 1) *
        (normImmanant α (G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) *
          normImmanant β (G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))) := by
  have hp := spechtChar_one_ne_zero' p
  rw [normImmanant, sum_spechtChar_mul_prod_of_block hm p e G h12]
  simp_rw [spechtChar_blockPerm_eq_sum hm p, Finset.sum_mul]
  rw [sum_comm₄]
  have key : ∀ (α : Nat.Partition m) (β : Nat.Partition (n - m)),
      ∑ σ : Perm (Fin m), ∑ τ : Perm (Fin (n - m)),
        lrCoeff hm p α β * spechtChar α σ * spechtChar β τ *
          ((∏ i : Fin m, G (e (Sum.inl i)) (e (Sum.inl (σ i)))) *
            ∏ j : Fin (n - m), G (e (Sum.inr j)) (e (Sum.inr (τ j)))) =
        lrCoeff hm p α β * ((spechtChar α 1 *
          normImmanant α (G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))) *
          (spechtChar β 1 * normImmanant β (G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))) := by
    intro α β
    rw [spechtChar_one_mul_normImmanant, spechtChar_one_mul_normImmanant, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.submatrix_apply, Function.comp_apply]
    ring
  simp_rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  field_simp

end Branching

/-! ### Principal submatrices on a subset and its complement -/

section Subsets

variable {n : ℕ}

theorem card_le_of_finset_fin (S : Finset (Fin n)) : S.card ≤ n :=
  (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)

theorem card_compl_finset_fin (S : Finset (Fin n)) : Sᶜ.card = n - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

/-- The increasing enumeration of `S`. -/
@[expose] def setEmb (S : Finset (Fin n)) : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl

/-- The increasing enumeration of `Sᶜ`. -/
@[expose] def complEmb (S : Finset (Fin n)) : Fin (n - S.card) ↪o Fin n :=
  Sᶜ.orderEmbOfFin (card_compl_finset_fin S)

theorem setEmb_mem (S : Finset (Fin n)) (i : Fin S.card) : setEmb S i ∈ S :=
  Finset.orderEmbOfFin_mem _ _ _

theorem complEmb_notMem (S : Finset (Fin n)) (j : Fin (n - S.card)) : complEmb S j ∉ S :=
  Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ _)

/-- The identification `Fin |S| ⊕ Fin (n - |S|) ≃ Fin n` given by the increasing enumerations of
`S` and `Sᶜ`. -/
@[expose] def subsetEquiv (S : Finset (Fin n)) : Fin S.card ⊕ Fin (n - S.card) ≃ Fin n :=
  (Equiv.sumCongr (S.orderIsoOfFin rfl).toEquiv
    ((Sᶜ.orderIsoOfFin (card_compl_finset_fin S)).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans
    (Equiv.sumCompl (· ∈ S))

theorem subsetEquiv_inl (S : Finset (Fin n)) (i : Fin S.card) :
    subsetEquiv S (Sum.inl i) = setEmb S i := by
  simp [subsetEquiv, setEmb, Finset.coe_orderIsoOfFin_apply]

theorem subsetEquiv_inr (S : Finset (Fin n)) (j : Fin (n - S.card)) :
    subsetEquiv S (Sum.inr j) = complEmb S j := by
  simp [subsetEquiv, complEmb, Finset.coe_orderIsoOfFin_apply]

/-- The block compression of `X` on `S × S` and `Y` on `Sᶜ × Sᶜ`. -/
@[expose] def blockDiag (S : Finset (Fin n)) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i ∈ S then (if j ∈ S then X i j else 0) else (if j ∈ S then 0 else Y i j)

/-- **Block decomposition** of `I_p` on a block compression. -/
theorem normImmanant_blockDiag (p : Nat.Partition n) (S : Finset (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    normImmanant p (blockDiag S X Y) =
      ∑ α : Nat.Partition S.card, ∑ β : Nat.Partition (n - S.card),
        lrCoeff (card_le_of_finset_fin S) p α β *
          (spechtChar α 1 * spechtChar β 1 / spechtChar p 1) *
          (normImmanant α (X.submatrix (setEmb S) (setEmb S)) *
            normImmanant β (Y.submatrix (complEmb S) (complEmb S))) := by
  rw [normImmanant_of_block (card_le_of_finset_fin S) p (subsetEquiv S) _ ?_]
  · have h1 : (blockDiag S X Y).submatrix (subsetEquiv S ∘ Sum.inl) (subsetEquiv S ∘ Sum.inl) =
        X.submatrix (setEmb S) (setEmb S) := by
      ext i j
      simp [blockDiag, subsetEquiv_inl, setEmb_mem]
    have h2 : (blockDiag S X Y).submatrix (subsetEquiv S ∘ Sum.inr) (subsetEquiv S ∘ Sum.inr) =
        Y.submatrix (complEmb S) (complEmb S) := by
      ext i j
      simp [blockDiag, subsetEquiv_inr, complEmb_notMem]
    rw [h1, h2]
  · intro i j
    simp [blockDiag, subsetEquiv_inl, subsetEquiv_inr, setEmb_mem, complEmb_notMem]

theorem prod_blockDiag_one (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℂ)
    (σ : Perm (Fin n)) :
    (∏ i ∈ S, X i (σ i)) * ∏ i ∈ Finset.univ \ S, (1 : Matrix (Fin n) (Fin n) ℂ) i (σ i) =
      ∏ i, blockDiag S X 1 i (σ i) := by
  by_cases h : ∀ i ∉ S, σ i = i
  · have hS : ∀ i ∈ S, σ i ∈ S := by
      intro i hi
      by_contra hc
      have h' := h (σ i) hc
      exact hc (by rw [σ.injective h']; exact hi)
    rw [← Finset.prod_mul_prod_compl S, Finset.compl_eq_univ_sdiff]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [blockDiag, hi, hS i hi]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ∉ S := (Finset.mem_sdiff.1 hi).2
      rw [h i hi', Matrix.one_apply_eq]
      simp [blockDiag, hi']
  · obtain ⟨i, hi⟩ := not_forall.1 h
    obtain ⟨hiS, hσi⟩ := Classical.not_imp.1 hi
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) i (σ i) = 0 := Matrix.one_apply_ne (Ne.symm hσi)
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiS⟩) h1, mul_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [blockDiag, Matrix.of_apply, hiS, ite_false]
    split_ifs
    · rfl
    · exact h1

/-- `I_p(1 + X) = ∑_S I_p(X|_S ⊕ 1|_{Sᶜ})`. -/
theorem normImmanant_one_add (p : Nat.Partition n) (X : Matrix (Fin n) (Fin n) ℂ) :
    normImmanant p (1 + X) = ∑ S : Finset (Fin n), normImmanant p (blockDiag S X 1) := by
  simp only [normImmanant, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Matrix.add_apply]
  rw [show (∏ i, ((1 : Matrix (Fin n) (Fin n) ℂ) i (σ i) + X i (σ i))) =
      ∏ i, (X i (σ i) + (1 : Matrix (Fin n) (Fin n) ℂ) i (σ i)) by simp only [add_comm],
    Finset.prod_add, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun S _ => prod_blockDiag_one S X σ

end Subsets

/-! ### Multilinear expansion on tensor space -/

section Expansion

variable {n d : ℕ}

/-- The rank-one matrix `v v^*`. -/
@[expose] def rankOne (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r s => v r * star (v s)

/-- The Gram matrix `(⟨v_j, v_i⟩)_{ij}` of vectors `v i ∈ ℂ^d`. -/
@[expose] def gramMat (v : Fin n → Fin d → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∑ r, v i r * star (v j r)

theorem tensorMat_add (X Y : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    tensorMat (fun i => X i + Y i) =
      ∑ S : Finset (Fin n), tensorMat (fun i => if i ∈ S then X i else Y i) := by
  ext f g
  simp only [tensorMat, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have : ∀ i, (if i ∈ S then X i else Y i) (f i) (g i) =
      if i ∈ S then X i (f i) (g i) else Y i (f i) (g i) := fun i => by split_ifs <;> rfl
  simp_rw [this]
  rw [Finset.prod_ite]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not]

theorem trace_centralProj_tensorMat_rankOne (p : Nat.Partition n) (v : Fin n → Fin d → ℂ) :
    Matrix.trace (centralProj p * tensorMat (fun i => rankOne (v i))) =
      (spechtChar p 1 ^ 2 / (n.factorial : ℂ)) * normImmanant p (gramMat v) :=
  trace_centralProj_mul_rankOneTensor p v (fun _ _ => rfl)

theorem normImmanant_gramMat_nonneg (p : Nat.Partition n) (v : Fin n → Fin d → ℂ) :
    0 ≤ normImmanant p (gramMat v) :=
  normImmanant_nonneg_of_gram p v (fun _ _ => rfl)

/-- **Tensor decoupling**: if `z_i z_i^* + u_i u_i^* = x_i x_i^* + y_i y_i^*` for every `i`, then
`I_p(G(u)) ≤ ∑_S I_p(G(x|_S, y|_{Sᶜ}))`. -/
theorem normImmanant_gramMat_le_sum (p : Nat.Partition n) (u z x y : Fin n → Fin d → ℂ)
    (hB : ∀ i, rankOne (z i) + rankOne (u i) = rankOne (x i) + rankOne (y i)) :
    normImmanant p (gramMat u) ≤
      ∑ S : Finset (Fin n), normImmanant p (gramMat (fun i => if i ∈ S then x i else y i)) := by
  have hsel : ∀ (S : Finset (Fin n)) (a b : Fin n → Fin d → ℂ),
      (fun i => if i ∈ S then rankOne (a i) else rankOne (b i)) =
        fun i => rankOne ((fun i => if i ∈ S then a i else b i) i) := by
    intro S a b
    funext i
    by_cases h : i ∈ S <;> simp [h]
  have hT := congrArg (fun M => Matrix.trace (centralProj (d := d) p * M))
    (congrArg tensorMat (funext hB))
  simp only [tensorMat_add, Finset.mul_sum, Matrix.trace_sum, hsel,
    trace_centralProj_tensorMat_rankOne] at hT
  obtain ⟨r, hr, hpos⟩ : ∃ r : ℝ, spechtChar p 1 ^ 2 / (n.factorial : ℂ) = r ∧ 0 < r :=
    ⟨_, spechtChar_one_sq_div_factorial p, spechtChar_one_sq_div_factorial_pos p⟩
  rw [hr] at hT
  have hc0 : (0 : ℂ) ≤ r := Complex.zero_le_real.2 hpos.le
  have hle : (r : ℂ) * normImmanant p (gramMat u) ≤
      ∑ T : Finset (Fin n), (r : ℂ) *
        normImmanant p (gramMat (fun i => if i ∈ T then z i else u i)) := by
    have h0 : (fun i => if i ∈ (∅ : Finset (Fin n)) then z i else u i) = u := by
      funext i
      simp
    calc (r : ℂ) * normImmanant p (gramMat u) = (r : ℂ) *
        normImmanant p (gramMat (fun i => if i ∈ (∅ : Finset (Fin n)) then z i else u i)) := by
          rw [h0]
      _ ≤ _ := Finset.single_le_sum (f := fun T : Finset (Fin n) =>
            (r : ℂ) * normImmanant p (gramMat (fun i => if i ∈ T then z i else u i)))
          (fun T _ => mul_nonneg hc0 (normImmanant_gramMat_nonneg p _)) (Finset.mem_univ _)
  rw [hT, ← Finset.mul_sum] at hle
  have hcinv : (0 : ℂ) ≤ (r : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 hpos.le)
  have hcne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  have := mul_le_mul_of_nonneg_left hle hcinv
  rwa [inv_mul_cancel_left₀ hcne, inv_mul_cancel_left₀ hcne] at this

end Expansion

/-! ### Vanishing of Littlewood–Richardson coefficients: `c^p_{αβ} ≠ 0 → α₁ ≤ p₁` -/

section LRVanishing

variable {n m d : ℕ}

/-- The sign-twisted permutation action `σ ↦ sgn(σ) P_σ` on `(ℂ^d)^{⊗ n}`. -/
@[expose] noncomputable def twistTensorHom :
    Perm (Fin n) →* Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ where
  toFun σ := ((Perm.sign σ : ℤ) : ℂ) • permTensorMat σ
  map_one' := by simp [permTensorMat_one]
  map_mul' σ τ := by
    rw [permTensorMat_mul, smul_mul_smul_comm, Perm.sign_mul, Units.val_mul, Int.cast_mul]

/-- The sign-twisted action of `ℂ[S_n]` on `(ℂ^d)^{⊗ n}`. -/
@[expose] noncomputable def twistAction :
    MonoidAlgebra ℂ (Perm (Fin n)) →ₐ[ℂ] Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  MonoidAlgebra.lift ℂ _ (Perm (Fin n)) twistTensorHom

theorem twistAction_single (σ : Perm (Fin n)) (r : ℂ) :
    twistAction (d := d) (single σ r) = r • (((Perm.sign σ : ℤ) : ℂ) • permTensorMat σ) := by
  rw [twistAction, MonoidAlgebra.lift_single]
  rfl

theorem twistAction_apply (x : MonoidAlgebra ℂ (Perm (Fin n))) (f g : Fin n → Fin d) :
    twistAction x f g =
      ∑ π : Perm (Fin n), x.coeff π * ((Perm.sign π : ℤ) : ℂ) * (if g = f ∘ π then 1 else 0) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Matrix.add_apply, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [coeff_add, _root_.add_apply]
    ring
  | single σ r =>
    rw [twistAction_single, Finset.sum_eq_single σ]
    · simp [permTensorMat_apply, coeff_single]
    · intro π _ hπ
      rw [coeff_single, Finsupp.single_eq_of_ne hπ, zero_mul, zero_mul]
    · simp

theorem mul_permTensorMat_apply (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (t : Perm (Fin n)) (f g : Fin n → Fin d) :
    (M * permTensorMat (d := d) t) f g = M f (g ∘ ⇑t⁻¹) := by
  rw [Matrix.mul_apply]
  have hiff : ∀ h : Fin n → Fin d, (g = h ∘ ⇑t) ↔ (h = g ∘ ⇑t⁻¹) := by
    intro h
    constructor
    · rintro rfl
      ext i
      simp
    · rintro rfl
      ext i
      simp
  simp only [permTensorMat_apply, mul_ite, mul_one, mul_zero]
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (g ∘ ⇑t⁻¹), ite_eq_left (Finset.mem_univ _)]

/-- The column of a tableau cell lies below the length of the first row. -/
theorem colOf_tabCell_lt_rowLen (p : Nat.Partition n) (i : Fin n) :
    YoungTab.colOf (tabCell p) i < (YoungDiagram.ofPartition p).rowLen 0 := by
  have h := (tabCell p i).property
  have h0 : (0, ((tabCell p i : (YoungDiagram.ofPartition p).cells) : ℕ × ℕ).2) ∈
      YoungDiagram.ofPartition p :=
    (YoungDiagram.ofPartition p).up_left_mem (Nat.zero_le _) le_rfl h
  exact YoungDiagram.mem_iff_lt_rowLen.1 h0

/-- `Φ(c_p) ≠ 0` for the sign-twisted action when `d` is at least the length of the first row. -/
theorem twistAction_youngSymmetrizer_ne_zero (p : Nat.Partition n)
    (hd : (YoungDiagram.ofPartition p).rowLen 0 ≤ d) :
    twistAction (d := d) (youngSymmetrizer p) ≠ 0 := by
  intro h0
  let f₀ : Fin n → Fin d := fun i =>
    ⟨YoungTab.colOf (tabCell p) i, (colOf_tabCell_lt_rowLen p i).trans_le hd⟩
  have h := congrFun (congrFun h0 f₀) f₀
  rw [twistAction_apply, Matrix.zero_apply] at h
  have hiff : ∀ π : Perm (Fin n), (f₀ = f₀ ∘ ⇑π) ↔ π ∈ YoungTab.colStab (tabCell p) := by
    intro π
    rw [YoungTab.mem_colStab, funext_iff]
    simp only [Function.comp_apply, f₀, Fin.ext_iff]
    exact ⟨fun H i => (H i).symm, fun H i => (H i).symm⟩
  have hterm : ∀ π : Perm (Fin n), (youngSymmetrizer p).coeff π * ((Perm.sign π : ℤ) : ℂ) *
      (if f₀ = f₀ ∘ ⇑π then 1 else 0) =
      if π ∈ YoungTab.colStab (tabCell p) then 1 else 0 := by
    intro π
    simp only [hiff]
    split_ifs with hπ
    · have hc := YoungTab.coeff_mul_of_invariant (tabCell p) (YoungTab.invariant_ysym _) hπ
        (YoungTab.one_mem_rowStab _)
      rw [mul_one, YoungTab.coeff_one_ysym, mul_one, ← youngSymmetrizer_eq_ysym] at hc
      rw [hc, YoungTab.sign_mul_self_complex, mul_one]
    · rw [mul_zero]
  simp_rw [hterm] at h
  rw [Finset.sum_boole] at h
  have hpos : 0 < ((Finset.univ.filter fun π => π ∈ YoungTab.colStab (tabCell p)).card) :=
    Finset.card_pos.2 ⟨1, by simp [YoungTab.one_mem_colStab]⟩
  exact (Nat.cast_ne_zero.2 hpos.ne') h

/-- **Faithfulness on the `p`-isotypic block**: an algebra map that does not kill `c_p` is injective
on `e_p ℂ[S_n]`. -/
theorem centralIdempotent_mul_eq_zero_of_algHom {A : Type*} [Ring A] [Algebra ℂ A]
    (Φ : MonoidAlgebra ℂ (Perm (Fin n)) →ₐ[ℂ] A) (p : Nat.Partition n)
    (hΦ : Φ (youngSymmetrizer p) ≠ 0) (y : MonoidAlgebra ℂ (Perm (Fin n)))
    (hy : Φ (centralIdempotent p * y) = 0) : centralIdempotent p * y = 0 := by
  by_contra hz
  obtain ⟨q, v, hv, hzv⟩ : ∃ q : Nat.Partition n, ∃ v ∈ spechtSpace q,
      centralIdempotent p * y * v ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (eq_zero_of_mul_spechtSpace_eq_zero _ h)
  have hyv : y * v ∈ spechtSpace q := mul_mem_spechtSpace q y hv
  have happ := centralIdempotent_mul_apply p q ⟨y * v, hyv⟩
  simp only at happ
  rw [mul_assoc] at hzv
  have hpq : p = q := by
    by_contra hpq
    rw [happ, ite_eq_right hpq, zero_smul] at hzv
    exact hzv rfl
  subst hpq
  rw [happ, ite_eq_left rfl, one_smul] at hzv
  set w := y * v with hw_def
  have hΦw : ∀ a, Φ (a * w) = 0 := fun a => by
    have : a * (centralIdempotent p * y) * v = a * w := by
      rw [mul_assoc, mul_assoc, ← hw_def, happ, ite_eq_left rfl, one_smul]
    rw [← this, map_mul, map_mul, hy, mul_zero, zero_mul]
  let W : Subrepresentation (spechtRep p) :=
    { toSubmodule :=
        { carrier := {u | ∃ a, (u : MonoidAlgebra ℂ (Perm (Fin n))) = a * w}
          add_mem' := by
            rintro u₁ u₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
            exact ⟨a₁ + a₂, by rw [Submodule.coe_add, h₁, h₂, add_mul]⟩
          zero_mem' := ⟨0, by simp⟩
          smul_mem' := by
            rintro r u ⟨a, ha⟩
            exact ⟨r • a, by rw [Submodule.coe_smul, ha, smul_mul_assoc]⟩ }
      apply_mem_toSubmodule := by
        rintro g u ⟨a, ha⟩
        exact ⟨MonoidAlgebra.single g (1 : ℂ) * a, by rw [spechtRep_apply_coe, ha, mul_assoc]⟩ }
  have hirr := spechtRep_isIrreducible p
  rcases eq_bot_or_eq_top W with h | h
  · have hmem : (⟨w, hyv⟩ : spechtSpace p) ∈ W := ⟨1, (one_mul w).symm⟩
    rw [h] at hmem
    have h0 := (Submodule.mem_bot ℂ).1 hmem
    exact hzv (congrArg Subtype.val h0)
  · have hmem : (⟨youngSymmetrizer p, youngSymmetrizer_mem_spechtSpace p⟩ : spechtSpace p) ∈ W := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := hmem
    exact hΦ (by rw [show youngSymmetrizer p = a * w from ha]; exact hΦw a)

/-- The embedding `ℂ[S_m] → ℂ[S_n]` through the first block. -/
@[expose] noncomputable def blockLeftAlg (hm : m ≤ n) :
    MonoidAlgebra ℂ (Perm (Fin m)) →ₐ[ℂ] MonoidAlgebra ℂ (Perm (Fin n)) :=
  MonoidAlgebra.lift ℂ _ (Perm (Fin m))
    ((MonoidAlgebra.of ℂ (Perm (Fin n))).comp ((blockHom hm).comp (MonoidHom.inl _ _)))

/-- The embedding `ℂ[S_{n-m}] → ℂ[S_n]` through the second block. -/
@[expose] noncomputable def blockRightAlg (hm : m ≤ n) :
    MonoidAlgebra ℂ (Perm (Fin (n - m))) →ₐ[ℂ] MonoidAlgebra ℂ (Perm (Fin n)) :=
  MonoidAlgebra.lift ℂ _ (Perm (Fin (n - m)))
    ((MonoidAlgebra.of ℂ (Perm (Fin n))).comp ((blockHom hm).comp (MonoidHom.inr _ _)))

theorem blockLeftAlg_single (hm : m ≤ n) (σ : Perm (Fin m)) (r : ℂ) :
    blockLeftAlg hm (single σ r) = single (blockPerm hm σ 1) r := by
  rw [blockLeftAlg, MonoidAlgebra.lift_single]
  simp [MonoidAlgebra.of_apply, blockHom_apply]

theorem blockRightAlg_single (hm : m ≤ n) (τ : Perm (Fin (n - m))) (r : ℂ) :
    blockRightAlg hm (single τ r) = single (blockPerm hm 1 τ) r := by
  rw [blockRightAlg, MonoidAlgebra.lift_single]
  simp [MonoidAlgebra.of_apply, blockHom_apply]

theorem blockPerm_mul_blockPerm (hm : m ≤ n) (σ : Perm (Fin m)) (τ : Perm (Fin (n - m))) :
    blockPerm hm σ 1 * blockPerm hm 1 τ = blockPerm hm σ τ := by
  rw [← blockHom_apply hm (σ, 1), ← blockHom_apply hm (1, τ), ← map_mul, blockHom_apply]
  simp

theorem blockPerm_swap_one (hm : m ≤ n) (a b : Fin m) :
    blockPerm hm (swap a b) 1 =
      swap (blockEquiv hm (Sum.inl a)) (blockEquiv hm (Sum.inl b)) := by
  rw [blockPerm, Perm.sumCongr_swap_one, Equiv.permCongr_def, Equiv.symm_trans_swap_trans]

theorem blockPerm_one_swap (hm : m ≤ n) (a b : Fin (n - m)) :
    blockPerm hm 1 (swap a b) =
      swap (blockEquiv hm (Sum.inr a)) (blockEquiv hm (Sum.inr b)) := by
  rw [blockPerm, Perm.sumCongr_one_swap, Equiv.permCongr_def, Equiv.symm_trans_swap_trans]

/-- `(P_t M) f g = M (f ∘ t) g`. -/
theorem permTensorMat_mul_apply (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (t : Perm (Fin n)) (f g : Fin n → Fin d) :
    (permTensorMat (d := d) t * M) f g = M (f ∘ ⇑t) g := by
  rw [Matrix.mul_apply]
  simp only [permTensorMat_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (f ∘ ⇑t), ite_eq_left (Finset.mem_univ _)]

/-- The untwisted entry formula `T(x) f g = ∑_π x(π) [g = f ∘ π]`. -/
theorem tensorAction_apply (x : MonoidAlgebra ℂ (Perm (Fin n))) (f g : Fin n → Fin d) :
    tensorAction x f g = ∑ π : Perm (Fin n), x.coeff π * (if g = f ∘ π then 1 else 0) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Matrix.add_apply, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [coeff_add, _root_.add_apply]
    ring
  | single σ r =>
    rw [tensorAction_single, Finset.sum_eq_single σ]
    · simp [permTensorMat_apply, coeff_single]
    · intro π _ hπ
      rw [coeff_single, Finsupp.single_eq_of_ne hπ, zero_mul]
    · simp

/-- The row of a tableau cell lies below the length of the first column. -/
theorem rowOf_tabCell_lt_colLen (p : Nat.Partition n) (i : Fin n) :
    YoungTab.rowOf (tabCell p) i < (YoungDiagram.ofPartition p).colLen 0 := by
  have h := (tabCell p i).property
  have h0 : (((tabCell p i : (YoungDiagram.ofPartition p).cells) : ℕ × ℕ).1, 0) ∈
      YoungDiagram.ofPartition p :=
    (YoungDiagram.ofPartition p).up_left_mem le_rfl (Nat.zero_le _) h
  exact YoungDiagram.mem_iff_lt_colLen.1 h0

/-- `T(c_p) ≠ 0` for the untwisted action when `d` is at least the length of the first column. -/
theorem tensorAction_youngSymmetrizer_ne_zero (p : Nat.Partition n)
    (hd : (YoungDiagram.ofPartition p).colLen 0 ≤ d) :
    tensorAction (d := d) (youngSymmetrizer p) ≠ 0 := by
  intro h0
  let f₀ : Fin n → Fin d := fun i =>
    ⟨YoungTab.rowOf (tabCell p) i, (rowOf_tabCell_lt_colLen p i).trans_le hd⟩
  have h := congrFun (congrFun h0 f₀) f₀
  rw [tensorAction_apply, Matrix.zero_apply] at h
  have hiff : ∀ π : Perm (Fin n), (f₀ = f₀ ∘ ⇑π) ↔ π ∈ YoungTab.rowStab (tabCell p) := by
    intro π
    rw [YoungTab.mem_rowStab, funext_iff]
    simp only [Function.comp_apply, f₀, Fin.ext_iff]
    exact ⟨fun H i => (H i).symm, fun H i => (H i).symm⟩
  have hterm : ∀ π : Perm (Fin n), (youngSymmetrizer p).coeff π *
      (if f₀ = f₀ ∘ ⇑π then 1 else 0) =
      if π ∈ YoungTab.rowStab (tabCell p) then 1 else 0 := by
    intro π
    simp only [hiff]
    split_ifs with hπ
    · have hc := YoungTab.coeff_mul_of_invariant (tabCell p) (YoungTab.invariant_ysym _)
        (YoungTab.one_mem_colStab _) hπ
      rw [one_mul, YoungTab.coeff_one_ysym, mul_one, ← youngSymmetrizer_eq_ysym] at hc
      rw [hc, mul_one]
      simp
    · rw [mul_zero]
  simp_rw [hterm] at h
  rw [Finset.sum_boole] at h
  have hpos : 0 < ((Finset.univ.filter fun π => π ∈ YoungTab.rowStab (tabCell p)).card) :=
    Finset.card_pos.2 ⟨1, by simp [YoungTab.one_mem_rowStab]⟩
  exact (Nat.cast_ne_zero.2 hpos.ne') h

/-- Pigeonhole: a map `Fin n → Fin d` is invariant under a transposition of two of `L > d` given
positions. -/
theorem exists_swap_comp_eq {L : ℕ} (pos : Fin L → Fin n) (g : Fin n → Fin d) (hd : d < L) :
    ∃ a b : Fin L, a ≠ b ∧ g ∘ ⇑(swap (pos a) (pos b)) = g := by
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (g ∘ pos) (by simpa using hd)
  refine ⟨a, b, hne, ?_⟩
  ext i
  simp only [Function.comp_apply, swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; exact congrArg Fin.val heq.symm
  · rw [h2]; exact congrArg Fin.val heq
  · rfl

/-- An algebra map killing `c_α` kills `e_α`. -/
theorem algHom_centralIdempotent_eq_zero {l : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (Ψ : MonoidAlgebra ℂ (Perm (Fin l)) →ₐ[ℂ] A) (α : Nat.Partition l)
    (h : Ψ (youngSymmetrizer α) = 0) : Ψ (centralIdempotent α) = 0 := by
  rw [centralIdempotent_eq_sum_conj, map_smul, map_sum]
  simp [map_mul, h]

/-- The cell `(i, 0)` of the first column. -/
theorem firstCol_mem {l : ℕ} (α : Nat.Partition l)
    (j : Fin ((YoungDiagram.ofPartition α).colLen 0)) :
    (j.val, 0) ∈ YoungDiagram.ofPartition α :=
  YoungDiagram.mem_iff_lt_colLen.2 j.isLt

/-- The cell `(0, j)` of the first row. -/
theorem firstRow_mem {l : ℕ} (α : Nat.Partition l)
    (j : Fin ((YoungDiagram.ofPartition α).rowLen 0)) :
    (0, j.val) ∈ YoungDiagram.ofPartition α :=
  YoungDiagram.mem_iff_lt_rowLen.2 j.isLt

/-- **Width vanishing in the first block** (sign-twisted action). -/
theorem twistAction_blockLeftAlg_youngSymmetrizer (hm : m ≤ n) (α : Nat.Partition m)
    (hd : d < (YoungDiagram.ofPartition α).rowLen 0) :
    twistAction (d := d) (blockLeftAlg hm (youngSymmetrizer α)) = 0 := by
  ext f g
  rw [Matrix.zero_apply]
  let e : Fin ((YoungDiagram.ofPartition α).rowLen 0) → Fin m := fun j =>
    (tabCell α).symm ⟨(0, j.val), firstRow_mem α j⟩
  obtain ⟨j₁, j₂, hne, hgt⟩ :=
    exists_swap_comp_eq (fun j => blockEquiv hm (Sum.inl (e j))) g hd
  have hab : e j₁ ≠ e j₂ := by
    intro h
    have h' := Subtype.ext_iff.1 ((tabCell α).symm.injective h)
    simp only [Prod.mk.injEq, true_and] at h'
    exact hne (Fin.ext h')
  have hr := YoungTab.swap_mem_rowStab (tabCell α) (a := e j₁) (b := e j₂) (by
    simp [YoungTab.rowOf, e])
  have hAB : blockEquiv hm (Sum.inl (e j₁)) ≠ blockEquiv hm (Sum.inl (e j₂)) :=
    fun h => hab (Sum.inl_injective ((blockEquiv hm).injective h))
  have h1 : twistAction (d := d) (blockLeftAlg hm (youngSymmetrizer α)) *
      twistAction (blockLeftAlg hm (MonoidAlgebra.single (swap (e j₁) (e j₂)) (1 : ℂ))) =
      twistAction (d := d) (blockLeftAlg hm (youngSymmetrizer α)) := by
    rw [← map_mul, ← map_mul, youngSymmetrizer_eq_ysym, YoungTab.ysym_mul_single _ hr]
  rw [blockLeftAlg_single, twistAction_single, blockPerm_swap_one, Perm.sign_swap hAB, one_smul,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, Matrix.mul_neg] at h1
  have h2 := congrFun (congrFun h1 f) g
  rw [Matrix.neg_apply, mul_permTensorMat_apply, swap_inv, hgt] at h2
  exact neg_eq_self.1 h2

/-- **Width vanishing in the second block** (sign-twisted action). -/
theorem twistAction_blockRightAlg_youngSymmetrizer (hm : m ≤ n) (β : Nat.Partition (n - m))
    (hd : d < (YoungDiagram.ofPartition β).rowLen 0) :
    twistAction (d := d) (blockRightAlg hm (youngSymmetrizer β)) = 0 := by
  ext f g
  rw [Matrix.zero_apply]
  let e : Fin ((YoungDiagram.ofPartition β).rowLen 0) → Fin (n - m) := fun j =>
    (tabCell β).symm ⟨(0, j.val), firstRow_mem β j⟩
  obtain ⟨j₁, j₂, hne, hgt⟩ :=
    exists_swap_comp_eq (fun j => blockEquiv hm (Sum.inr (e j))) g hd
  have hab : e j₁ ≠ e j₂ := by
    intro h
    have h' := Subtype.ext_iff.1 ((tabCell β).symm.injective h)
    simp only [Prod.mk.injEq, true_and] at h'
    exact hne (Fin.ext h')
  have hr := YoungTab.swap_mem_rowStab (tabCell β) (a := e j₁) (b := e j₂) (by
    simp [YoungTab.rowOf, e])
  have hAB : blockEquiv hm (Sum.inr (e j₁)) ≠ blockEquiv hm (Sum.inr (e j₂)) :=
    fun h => hab (Sum.inr_injective ((blockEquiv hm).injective h))
  have h1 : twistAction (d := d) (blockRightAlg hm (youngSymmetrizer β)) *
      twistAction (blockRightAlg hm (MonoidAlgebra.single (swap (e j₁) (e j₂)) (1 : ℂ))) =
      twistAction (d := d) (blockRightAlg hm (youngSymmetrizer β)) := by
    rw [← map_mul, ← map_mul, youngSymmetrizer_eq_ysym, YoungTab.ysym_mul_single _ hr]
  rw [blockRightAlg_single, twistAction_single, blockPerm_one_swap, Perm.sign_swap hAB, one_smul,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, Matrix.mul_neg] at h1
  have h2 := congrFun (congrFun h1 f) g
  rw [Matrix.neg_apply, mul_permTensorMat_apply, swap_inv, hgt] at h2
  exact neg_eq_self.1 h2

/-- **Height vanishing in the first block** (untwisted action). -/
theorem tensorAction_blockLeftAlg_youngSymmetrizer (hm : m ≤ n) (α : Nat.Partition m)
    (hd : d < (YoungDiagram.ofPartition α).colLen 0) :
    tensorAction (d := d) (blockLeftAlg hm (youngSymmetrizer α)) = 0 := by
  ext f g
  rw [Matrix.zero_apply]
  let e : Fin ((YoungDiagram.ofPartition α).colLen 0) → Fin m := fun j =>
    (tabCell α).symm ⟨(j.val, 0), firstCol_mem α j⟩
  obtain ⟨j₁, j₂, hne, hft⟩ :=
    exists_swap_comp_eq (fun j => blockEquiv hm (Sum.inl (e j))) f hd
  have hab : e j₁ ≠ e j₂ := by
    intro h
    have h' := Subtype.ext_iff.1 ((tabCell α).symm.injective h)
    simp only [Prod.mk.injEq, and_true] at h'
    exact hne (Fin.ext h')
  have hq := YoungTab.swap_mem_colStab (tabCell α) (a := e j₁) (b := e j₂) (by
    simp [YoungTab.colOf, e])
  have hAB : blockEquiv hm (Sum.inl (e j₁)) ≠ blockEquiv hm (Sum.inl (e j₂)) :=
    fun h => hab (Sum.inl_injective ((blockEquiv hm).injective h))
  have h1 : tensorAction (blockLeftAlg hm (MonoidAlgebra.single (swap (e j₁) (e j₂)) (1 : ℂ))) *
      tensorAction (d := d) (blockLeftAlg hm (youngSymmetrizer α)) =
      -tensorAction (d := d) (blockLeftAlg hm (youngSymmetrizer α)) := by
    rw [← map_mul, ← map_mul, youngSymmetrizer_eq_ysym, YoungTab.single_mul_ysym _ hq,
      Perm.sign_swap hab]
    simp
  rw [blockLeftAlg_single, tensorAction_single, blockPerm_swap_one, one_smul] at h1
  have h2 := congrFun (congrFun h1 f) g
  rw [Matrix.neg_apply, permTensorMat_mul_apply, hft] at h2
  exact self_eq_neg.1 h2

/-- **Height vanishing in the second block** (untwisted action). -/
theorem tensorAction_blockRightAlg_youngSymmetrizer (hm : m ≤ n) (β : Nat.Partition (n - m))
    (hd : d < (YoungDiagram.ofPartition β).colLen 0) :
    tensorAction (d := d) (blockRightAlg hm (youngSymmetrizer β)) = 0 := by
  ext f g
  rw [Matrix.zero_apply]
  let e : Fin ((YoungDiagram.ofPartition β).colLen 0) → Fin (n - m) := fun j =>
    (tabCell β).symm ⟨(j.val, 0), firstCol_mem β j⟩
  obtain ⟨j₁, j₂, hne, hft⟩ :=
    exists_swap_comp_eq (fun j => blockEquiv hm (Sum.inr (e j))) f hd
  have hab : e j₁ ≠ e j₂ := by
    intro h
    have h' := Subtype.ext_iff.1 ((tabCell β).symm.injective h)
    simp only [Prod.mk.injEq, and_true] at h'
    exact hne (Fin.ext h')
  have hq := YoungTab.swap_mem_colStab (tabCell β) (a := e j₁) (b := e j₂) (by
    simp [YoungTab.colOf, e])
  have hAB : blockEquiv hm (Sum.inr (e j₁)) ≠ blockEquiv hm (Sum.inr (e j₂)) :=
    fun h => hab (Sum.inr_injective ((blockEquiv hm).injective h))
  have h1 : tensorAction (blockRightAlg hm (MonoidAlgebra.single (swap (e j₁) (e j₂)) (1 : ℂ))) *
      tensorAction (d := d) (blockRightAlg hm (youngSymmetrizer β)) =
      -tensorAction (d := d) (blockRightAlg hm (youngSymmetrizer β)) := by
    rw [← map_mul, ← map_mul, youngSymmetrizer_eq_ysym, YoungTab.single_mul_ysym _ hq,
      Perm.sign_swap hab]
    simp
  rw [blockRightAlg_single, tensorAction_single, blockPerm_one_swap, one_smul] at h1
  have h2 := congrFun (congrFun h1 f) g
  rw [Matrix.neg_apply, permTensorMat_mul_apply, hft] at h2
  exact self_eq_neg.1 h2

theorem blockLeftAlg_centralIdempotent (hm : m ≤ n) (α : Nat.Partition m) :
    blockLeftAlg hm (centralIdempotent α) = ∑ σ : Perm (Fin m),
      (spechtChar α 1 / (m.factorial : ℂ) * spechtChar α σ) •
        single (blockPerm hm σ 1) (1 : ℂ) := by
  rw [centralIdempotent, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, blockLeftAlg_single, smul_smul]

theorem blockRightAlg_centralIdempotent (hm : m ≤ n) (β : Nat.Partition (n - m)) :
    blockRightAlg hm (centralIdempotent β) = ∑ τ : Perm (Fin (n - m)),
      (spechtChar β 1 / ((n - m).factorial : ℂ) * spechtChar β τ) •
        single (blockPerm hm 1 τ) (1 : ℂ) := by
  rw [centralIdempotent, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul, blockRightAlg_single, smul_smul]

theorem sum_coeff_smul_single_mul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (b : ι → Perm (Fin n))
    (F : Perm (Fin n) → ℂ) :
    ∑ g : Perm (Fin n), (∑ i ∈ s, c i • single (b i) (1 : ℂ)).coeff g * F g =
      ∑ i ∈ s, c i * F (b i) := by
  simp_rw [coeff_sum, _root_.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (b i)]
  · rw [coeff_smul, _root_.smul_apply, coeff_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro g _ hg
    rw [coeff_smul, _root_.smul_apply, coeff_single, Finsupp.single_eq_of_ne hg,
      smul_zero, zero_mul]
  · simp

/-- The trace of `e_p ι₁(e_α) ι₂(e_β)` on `V^p` is `f^α f^β c^p_{αβ}`. -/
theorem trace_spechtAct_centralIdempotent_mul_block (hm : m ≤ n) (p : Nat.Partition n)
    (α : Nat.Partition m) (β : Nat.Partition (n - m)) :
    LinearMap.trace ℂ (spechtSpace p) (spechtAct p (centralIdempotent p *
        (blockLeftAlg hm (centralIdempotent α) * blockRightAlg hm (centralIdempotent β)))) =
      spechtChar α 1 * spechtChar β 1 * lrCoeff hm p α β := by
  set Y := blockLeftAlg hm (centralIdempotent α) * blockRightAlg hm (centralIdempotent β)
  have hact : spechtAct p (centralIdempotent p * Y) = spechtAct p Y := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [spechtAct_apply_coe, spechtAct_apply_coe, mul_assoc]
    have := centralIdempotent_mul_apply p p ⟨Y * v, mul_mem_spechtSpace p Y v.property⟩
    simp only [↓reduceIte, one_smul] at this
    exact this
  have hY : Y = ∑ x : Perm (Fin m) × Perm (Fin (n - m)),
      ((spechtChar α 1 / (m.factorial : ℂ) * spechtChar α x.1) *
        (spechtChar β 1 / ((n - m).factorial : ℂ) * spechtChar β x.2)) •
        single (blockPerm hm x.1 x.2) (1 : ℂ) := by
    rw [Fintype.sum_prod_type]
    simp only [Y]
    rw [blockLeftAlg_centralIdempotent, blockRightAlg_centralIdempotent, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [smul_mul_smul_comm, single_mul_single, one_mul, blockPerm_mul_blockPerm]
  rw [hact, trace_spechtAct, hY, sum_coeff_smul_single_mul, Fintype.sum_prod_type, lrCoeff]
  simp_rw [spechtChar_inv]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Vanishing criterion for Littlewood–Richardson coefficients**: if an algebra map does not
kill `c_p` but kills the embedded `e_α` or `e_β`, then `c^p_{αβ} = 0`. -/
theorem lrCoeff_eq_zero_of_algHom {A : Type*} [Ring A] [Algebra ℂ A]
    (Φ : MonoidAlgebra ℂ (Perm (Fin n)) →ₐ[ℂ] A) (hm : m ≤ n) (p : Nat.Partition n)
    (α : Nat.Partition m) (β : Nat.Partition (n - m)) (hΦ : Φ (youngSymmetrizer p) ≠ 0)
    (h0 : Φ (blockLeftAlg hm (centralIdempotent α)) = 0 ∨
      Φ (blockRightAlg hm (centralIdempotent β)) = 0) :
    lrCoeff hm p α β = 0 := by
  set Y := blockLeftAlg hm (centralIdempotent α) * blockRightAlg hm (centralIdempotent β)
  have h1 : Φ (centralIdempotent p * Y) = 0 := by
    rcases h0 with h0 | h0 <;> simp [Y, map_mul, h0]
  have h2 := centralIdempotent_mul_eq_zero_of_algHom Φ p hΦ Y h1
  have h3 := trace_spechtAct_centralIdempotent_mul_block hm p α β
  have h4 : spechtAct p (centralIdempotent p * Y) = 0 := by
    rw [h2]
    exact LinearMap.ext fun v => Subtype.ext (zero_mul _)
  rw [h4, map_zero] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left
    (mul_ne_zero (spechtChar_one_ne_zero' α) (spechtChar_one_ne_zero' β))

/-- **Row bound**: if `c^p_{αβ} ≠ 0`, then `α₁ ≤ p₁`. -/
theorem rowLen_le_of_lrCoeff_ne_zero (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) (h : lrCoeff hm p α β ≠ 0) :
    (YoungDiagram.ofPartition α).rowLen 0 ≤ (YoungDiagram.ofPartition p).rowLen 0 := by
  by_contra hlt
  push Not at hlt
  exact h (lrCoeff_eq_zero_of_algHom (twistAction (d := (YoungDiagram.ofPartition p).rowLen 0))
    hm p α β (twistAction_youngSymmetrizer_ne_zero p le_rfl) (Or.inl
      (algHom_centralIdempotent_eq_zero ((twistAction).comp (blockLeftAlg hm)) α
        (twistAction_blockLeftAlg_youngSymmetrizer hm α hlt))))

/-- **Row bound** for the second factor: if `c^p_{αβ} ≠ 0`, then `β₁ ≤ p₁`. -/
theorem rowLen_le_of_lrCoeff_ne_zero' (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) (h : lrCoeff hm p α β ≠ 0) :
    (YoungDiagram.ofPartition β).rowLen 0 ≤ (YoungDiagram.ofPartition p).rowLen 0 := by
  by_contra hlt
  push Not at hlt
  exact h (lrCoeff_eq_zero_of_algHom (twistAction (d := (YoungDiagram.ofPartition p).rowLen 0))
    hm p α β (twistAction_youngSymmetrizer_ne_zero p le_rfl) (Or.inr
      (algHom_centralIdempotent_eq_zero ((twistAction).comp (blockRightAlg hm)) β
        (twistAction_blockRightAlg_youngSymmetrizer hm β hlt))))

/-- **Column bound**: if `c^p_{αβ} ≠ 0`, then `ℓ(α) ≤ ℓ(p)`. -/
theorem colLen_le_of_lrCoeff_ne_zero (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) (h : lrCoeff hm p α β ≠ 0) :
    (YoungDiagram.ofPartition α).colLen 0 ≤ (YoungDiagram.ofPartition p).colLen 0 := by
  by_contra hlt
  push Not at hlt
  exact h (lrCoeff_eq_zero_of_algHom (tensorAction (d := (YoungDiagram.ofPartition p).colLen 0))
    hm p α β (tensorAction_youngSymmetrizer_ne_zero p le_rfl) (Or.inl
      (algHom_centralIdempotent_eq_zero ((tensorAction).comp (blockLeftAlg hm)) α
        (tensorAction_blockLeftAlg_youngSymmetrizer hm α hlt))))

/-- **Column bound** for the second factor: if `c^p_{αβ} ≠ 0`, then `ℓ(β) ≤ ℓ(p)`. -/
theorem colLen_le_of_lrCoeff_ne_zero' (hm : m ≤ n) (p : Nat.Partition n) (α : Nat.Partition m)
    (β : Nat.Partition (n - m)) (h : lrCoeff hm p α β ≠ 0) :
    (YoungDiagram.ofPartition β).colLen 0 ≤ (YoungDiagram.ofPartition p).colLen 0 := by
  by_contra hlt
  push Not at hlt
  exact h (lrCoeff_eq_zero_of_algHom (tensorAction (d := (YoungDiagram.ofPartition p).colLen 0))
    hm p α β (tensorAction_youngSymmetrizer_ne_zero p le_rfl) (Or.inr
      (algHom_centralIdempotent_eq_zero ((tensorAction).comp (blockRightAlg hm)) β
        (tensorAction_blockRightAlg_youngSymmetrizer hm β hlt))))

/-- A partition of `m` fits in the rectangle spanned by its first column and first row. -/
theorem le_colLen_mul_rowLen (α : Nat.Partition m) :
    m ≤ (YoungDiagram.ofPartition α).colLen 0 * (YoungDiagram.ofPartition α).rowLen 0 := by
  set μ := YoungDiagram.ofPartition α
  have hsub : μ.cells ⊆ Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0) := by
    rintro ⟨i, j⟩ h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le j) h),
      YoungDiagram.mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le i) le_rfl h)⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_product, Finset.card_range, Finset.card_range,
    show μ.cells.card = m from YoungDiagram.card_ofPartition α] at h

end LRVanishing

/-! ### Weighted Gram decoupling -/

section Decouple

variable {n : ℕ}

theorem normImmanant_one (p : Nat.Partition n) : normImmanant p 1 = 1 := by
  rw [normImmanant, Finset.sum_eq_single (1 : Perm (Fin n))]
  · rw [Finset.prod_eq_one (fun i _ => by rw [Perm.one_apply, Matrix.one_apply_eq]), mul_one,
      inv_mul_cancel₀ (spechtChar_one_ne_zero' p)]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    have h0 : (1 : Matrix (Fin n) (Fin n) ℂ) i (σ i) = 0 := Matrix.one_apply_ne (Ne.symm hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
  · simp

theorem submatrix_one_complEmb (S : Finset (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℂ).submatrix (complEmb S) (complEmb S) = 1 := by
  ext i j
  simp [Matrix.one_apply, (complEmb S).injective.eq_iff]

theorem nonneg_div_spechtChar_one {m l : ℕ} (α : Nat.Partition m) (β : Nat.Partition l)
    (p : Nat.Partition n) : 0 ≤ spechtChar α 1 * spechtChar β 1 / spechtChar p 1 := by
  rw [spechtChar_one_eq_finrank', spechtChar_one_eq_finrank', spechtChar_one_eq_finrank']
  have : ((Module.finrank ℂ (spechtSpace α) : ℂ) * (Module.finrank ℂ (spechtSpace β) : ℂ) /
      (Module.finrank ℂ (spechtSpace p) : ℂ)) =
      (((Module.finrank ℂ (spechtSpace α) : ℝ) * (Module.finrank ℂ (spechtSpace β) : ℝ) /
        (Module.finrank ℂ (spechtSpace p) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [this]
  exact Complex.zero_le_real.2 (by positivity)

/-- The rows of a Gram matrix with a vanishing diagonal entry vanish. -/
theorem gram_eq_zero_of_diag_eq_zero {k : ℕ} (q : Fin n → Fin k → ℂ)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : ∀ i j, Q i j = ∑ r, q i r * star (q j r)) {i : Fin n}
    (hi : Q i i = 0) (r : Fin k) : q i r = 0 := by
  have h := congrArg Complex.re (hQ i i)
  rw [hi, Complex.zero_re, Complex.re_sum] at h
  have hterm : ∀ r, (q i r * star (q i r)).re = Complex.normSq (q i r) := fun r => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hterm] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Complex.normSq_nonneg (q i r))).1 h.symm r
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.1 this

/-- The weight `(D_Q)_{ii}`: `1 + θ_i` if `Q_{ii} ≠ 0` and `0` otherwise. -/
@[expose] noncomputable def decoupleWeightQ (Q : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if Q i i = 0 then 0 else 1 + θ i

/-- The weight `(D_Y)_{ii}`: `1 + θ_i⁻¹` if `Q_{ii} ≠ 0` and `1` otherwise. -/
@[expose] noncomputable def decoupleWeightY (Q : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if Q i i = 0 then 1 else 1 + (θ i)⁻¹

/-- The rescaled spike part `tilde(Q) = D_Q^{1/2} Q D_Q^{1/2}`. -/
@[expose] noncomputable def decoupleQ (Q : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    ((√(decoupleWeightQ Q θ i) * √(decoupleWeightQ Q θ j) : ℝ) : ℂ) * Q i j

/-- The rescaled bulk part `tilde(Y) = D_Y^{1/2} P D_Y^{1/2}`. -/
@[expose] noncomputable def decoupleY (P Q : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    ((√(decoupleWeightY Q θ i) * √(decoupleWeightY Q θ j) : ℝ) : ℂ) * P i j

theorem gramMat_select_eq_blockDiag {d : ℕ} (S : Finset (Fin n)) (x y : Fin n → Fin d → ℂ)
    (horth : ∀ i j, ∑ r, x i r * star (y j r) = 0) :
    gramMat (fun i => if i ∈ S then x i else y i) = blockDiag S (gramMat x) (gramMat y) := by
  have horth' : ∀ i j, ∑ r, y i r * star (x j r) = 0 := by
    intro i j
    have h := congrArg star (horth j i)
    rw [star_sum, star_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [star_mul', star_star, mul_comm]
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [gramMat, blockDiag, Matrix.of_apply, hi, hj, ite_true, ite_false]
  · exact horth i j
  · exact horth' i j

/-- **Exact block-sum identity**: for vectors `x_i ⊥ y_j`,
the projector trace of `⨂_i (x_i x_i^* + y_i y_i^*)` expands through the Littlewood–Richardson
coefficients into products of immanants of principal submatrices. -/
theorem trace_centralProj_tensorMat_add_rankOne {d : ℕ} (p : Nat.Partition n)
    (x y : Fin n → Fin d → ℂ) (horth : ∀ i j, ∑ r, x i r * star (y j r) = 0) :
    Matrix.trace (centralProj p * tensorMat (fun i => rankOne (x i) + rankOne (y i))) =
      (spechtChar p 1 ^ 2 / (n.factorial : ℂ)) * ∑ S : Finset (Fin n),
        ∑ α : Nat.Partition S.card, ∑ β : Nat.Partition (n - S.card),
          lrCoeff (card_le_of_finset_fin S) p α β *
            (spechtChar α 1 * spechtChar β 1 / spechtChar p 1) *
            (normImmanant α ((gramMat x).submatrix (setEmb S) (setEmb S)) *
              normImmanant β ((gramMat y).submatrix (complEmb S) (complEmb S))) := by
  have hsel : ∀ S : Finset (Fin n),
      (fun i => if i ∈ S then rankOne (x i) else rankOne (y i)) =
        fun i => rankOne ((fun i => if i ∈ S then x i else y i) i) := by
    intro S
    funext i
    by_cases h : i ∈ S <;> simp [h]
  rw [tensorMat_add, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hsel, trace_centralProj_tensorMat_rankOne, gramMat_select_eq_blockDiag S x y horth,
    normImmanant_blockDiag]

/-- **Weighted Gram decoupling**, in the form used downstream: if
`Q = (⟨q_j, q_i⟩)` has rank at most `k`, `θ_i > 0` whenever `Q_{ii} ≠ 0`, and `M` bounds the bulk
immanants `I_β(tilde(Y)[Sᶜ, Sᶜ])` for every `|S| ≤ k p₁` and every `β` occurring in the
Littlewood–Richardson expansion of `p`, then `I_p(P + Q) ≤ M I_p(1 + tilde(Q))`. -/
theorem normImmanant_add_le_decouple (p : Nat.Partition n) {k : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (q : Fin n → Fin k → ℂ)
    (hQ : ∀ i j, Q i j = ∑ r, q i r * star (q j r)) (θ : Fin n → ℝ)
    (hθ : ∀ i, Q i i ≠ 0 → 0 < θ i) (M : ℝ)
    (hM : ∀ S : Finset (Fin n), S.card ≤ k * (YoungDiagram.ofPartition p).rowLen 0 →
      ∀ (α : Nat.Partition S.card) (β : Nat.Partition (n - S.card)),
        lrCoeff (card_le_of_finset_fin S) p α β ≠ 0 →
        (normImmanant β ((decoupleY P Q θ).submatrix (complEmb S) (complEmb S))).re ≤ M) :
    (normImmanant p (P + Q)).re ≤ M * (normImmanant p (1 + decoupleQ Q θ)).re := by
  obtain ⟨y, hy⟩ := exists_gram_of_posSemidef hP
  set wQ := decoupleWeightQ Q θ with hwQ
  set wY := decoupleWeightY Q θ with hwY
  let sθ : Fin n → ℝ := fun i => if Q i i = 0 then 0 else √(θ i)
  let u : Fin n → Fin (k + n) → ℂ := fun i => Fin.append (q i) (y i)
  let z : Fin n → Fin (k + n) → ℂ := fun i =>
    Fin.append (fun r => (sθ i : ℂ) * q i r) (fun r => (-((sθ i : ℂ)⁻¹)) * y i r)
  let x₁ : Fin n → Fin (k + n) → ℂ := fun i =>
    Fin.append (fun r => (√(wQ i) : ℂ) * q i r) (fun _ => 0)
  let x₀ : Fin n → Fin (k + n) → ℂ := fun i =>
    Fin.append (fun _ => 0) (fun r => (√(wY i) : ℂ) * y i r)
  -- the rank-one identity `z z^* + u u^* = x₁ x₁^* + x₀ x₀^*`
  have hB : ∀ i, rankOne (z i) + rankOne (u i) = rankOne (x₁ i) + rankOne (x₀ i) := by
    intro i
    by_cases hQi : Q i i = 0
    · have hq := gram_eq_zero_of_diag_eq_zero q hQ hQi
      have hs : sθ i = 0 := by simp [sθ, hQi]
      have hb : wY i = 1 := by simp [hwY, decoupleWeightY, hQi]
      ext a b
      induction a using Fin.addCases <;> induction b using Fin.addCases <;>
        simp [rankOne, z, u, x₁, x₀, hq, hs, hb]
    · have hθi := hθ i hQi
      have hs : sθ i = √(θ i) := by simp [sθ, hQi]
      have hss : (sθ i : ℂ) * (sθ i : ℂ) = θ i := by
        rw [hs, ← Complex.ofReal_mul, Real.mul_self_sqrt hθi.le]
      have hsne : (sθ i : ℂ) ≠ 0 := by
        rw [hs, Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.2 hθi).ne'
      have hsi : (sθ i : ℂ) * (sθ i : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsne
      have hsi2 : (sθ i : ℂ)⁻¹ * (sθ i : ℂ)⁻¹ = ((θ i)⁻¹ : ℝ) := by
        rw [← mul_inv, hss, Complex.ofReal_inv]
      have ha : (√(wQ i) : ℂ) * (√(wQ i) : ℂ) = 1 + θ i := by
        rw [← Complex.ofReal_mul,
          Real.mul_self_sqrt (by simp [hwQ, decoupleWeightQ, hQi]; linarith)]
        simp [hwQ, decoupleWeightQ, hQi]
      have hb : (√(wY i) : ℂ) * (√(wY i) : ℂ) = 1 + ((θ i)⁻¹ : ℝ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by
          simp only [hwY, decoupleWeightY, hQi, ite_false]; positivity)]
        simp [hwY, decoupleWeightY, hQi]
      ext a b
      induction a using Fin.addCases with
      | left r =>
        induction b using Fin.addCases with
        | left t =>
          simp only [rankOne, z, u, x₁, x₀, Matrix.add_apply, Matrix.of_apply, Fin.append_left,
            Complex.star_def, map_mul, Complex.conj_ofReal, map_zero, mul_zero, add_zero]
          linear_combination (q i r * (starRingEnd ℂ) (q i t)) * (hss - ha)
        | right t =>
          simp only [rankOne, z, u, x₁, x₀, Matrix.add_apply, Matrix.of_apply, Fin.append_left,
            Fin.append_right, Complex.star_def, map_mul, Complex.conj_ofReal, map_zero, mul_zero,
            zero_mul, add_zero, map_neg, map_inv₀]
          linear_combination (-(q i r * (starRingEnd ℂ) (y i t))) * hsi
      | right r =>
        induction b using Fin.addCases with
        | left t =>
          simp only [rankOne, z, u, x₁, x₀, Matrix.add_apply, Matrix.of_apply, Fin.append_left,
            Fin.append_right, Complex.star_def, map_mul, Complex.conj_ofReal, map_zero, mul_zero,
            zero_mul, add_zero]
          linear_combination (-(y i r * (starRingEnd ℂ) (q i t))) * hsi
        | right t =>
          simp only [rankOne, z, u, x₁, x₀, Matrix.add_apply, Matrix.of_apply, Fin.append_right,
            Complex.star_def, map_mul, Complex.conj_ofReal, map_zero, mul_zero, zero_add,
            map_neg, map_inv₀]
          linear_combination (y i r * (starRingEnd ℂ) (y i t)) * (hsi2 - hb)
  -- Gram matrices
  have hgu : gramMat u = P + Q := by
    ext i j
    simp only [gramMat, Matrix.of_apply, Fin.sum_univ_add, u, Fin.append_left, Fin.append_right,
      Matrix.add_apply, hy, hQ]
    ring
  have horth : ∀ i j, ∑ r, x₁ i r * star (x₀ j r) = 0 := by
    intro i j
    simp [x₁, x₀, Fin.sum_univ_add]
  have hgx₁ : gramMat x₁ = decoupleQ Q θ := by
    ext i j
    simp only [gramMat, decoupleQ, Matrix.of_apply, Fin.sum_univ_add, x₁, Fin.append_left,
      Fin.append_right, star_zero, mul_zero, Finset.sum_const_zero, add_zero, hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hgx₀ : gramMat x₀ = decoupleY P Q θ := by
    ext i j
    simp only [gramMat, decoupleY, Matrix.of_apply, Fin.sum_univ_add, x₀, Fin.append_left,
      Fin.append_right, star_zero, mul_zero, Finset.sum_const_zero, zero_add, hy,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  -- Step 1: tensor decoupling
  have h1 := normImmanant_gramMat_le_sum p u z x₁ x₀ hB
  rw [hgu] at h1
  simp_rw [gramMat_select_eq_blockDiag _ x₁ x₀ horth, hgx₁, hgx₀] at h1
  -- Step 2: bound each block term
  have h2 : ∀ S : Finset (Fin n), normImmanant p (blockDiag S (decoupleQ Q θ) (decoupleY P Q θ)) ≤
      (M : ℂ) * normImmanant p (blockDiag S (decoupleQ Q θ) 1) := by
    intro S
    rw [normImmanant_blockDiag, normImmanant_blockDiag, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [submatrix_one_complEmb, normImmanant_one, mul_one]
    set w := lrCoeff (card_le_of_finset_fin S) p α β *
      (spechtChar α 1 * spechtChar β 1 / spechtChar p 1)
    set Iα := normImmanant α ((decoupleQ Q θ).submatrix (setEmb S) (setEmb S))
    set Iβ := normImmanant β ((decoupleY P Q θ).submatrix (complEmb S) (complEmb S))
    have hw : 0 ≤ w := mul_nonneg (lrCoeff_nonneg _ p α β) (nonneg_div_spechtChar_one α β p)
    have hQS : ∀ i j, (decoupleQ Q θ).submatrix (setEmb S) (setEmb S) i j =
        ∑ r, x₁ (setEmb S i) (Fin.castAdd n r) * star (x₁ (setEmb S j) (Fin.castAdd n r)) := by
      intro i j
      rw [Matrix.submatrix_apply, ← hgx₁]
      simp [gramMat, Fin.sum_univ_add, x₁]
    have hIα : 0 ≤ Iα := normImmanant_nonneg_of_gram α _ hQS
    have hYS : ∀ i j, (decoupleY P Q θ).submatrix (complEmb S) (complEmb S) i j =
        ∑ r, x₀ (complEmb S i) r * star (x₀ (complEmb S j) r) := by
      intro i j
      rw [Matrix.submatrix_apply, ← hgx₀]
      rfl
    have hIβ : 0 ≤ Iβ := normImmanant_nonneg_of_gram β _ hYS
    by_cases hc : lrCoeff (card_le_of_finset_fin S) p α β = 0
    · simp [w, hc]
    by_cases hα : Iα = 0
    · simp [hα]
    have hlen : (YoungDiagram.ofPartition α).colLen 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      exact hα (normImmanant_eq_zero_of_rank_lt_colLen α _ hQS hlt)
    have hrow := rowLen_le_of_lrCoeff_ne_zero _ p α β hc
    have hcard : S.card ≤ k * (YoungDiagram.ofPartition p).rowLen 0 :=
      (le_colLen_mul_rowLen α).trans (Nat.mul_le_mul hlen hrow)
    have hβM : Iβ ≤ (M : ℂ) := by
      rw [Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨hM S hcard α β hc, ((Complex.nonneg_iff.1 hIβ).2).symm⟩
    calc w * (Iα * Iβ) ≤ w * (Iα * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβM hIα) hw
      _ = (M : ℂ) * (w * Iα) := by ring
  have h3 : normImmanant p (P + Q) ≤ (M : ℂ) * normImmanant p (1 + decoupleQ Q θ) := by
    rw [normImmanant_one_add, Finset.mul_sum]
    exact h1.trans (Finset.sum_le_sum fun S _ => h2 S)
  have := (Complex.le_def.1 h3).1
  rwa [Complex.re_ofReal_mul] at this

/-- **Weighted Gram decoupling** with a shape-checkable bulk hypothesis: it suffices that
`M` bounds `I_β(tilde(Y)[Sᶜ, Sᶜ])` for `|S| ≤ k p₁` and every `β` with
`β₁ ≤ p₁` and `ℓ(β) ≤ ℓ(p)`. -/
theorem normImmanant_add_le_decouple_of_shape (p : Nat.Partition n) {k : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (q : Fin n → Fin k → ℂ)
    (hQ : ∀ i j, Q i j = ∑ r, q i r * star (q j r)) (θ : Fin n → ℝ)
    (hθ : ∀ i, Q i i ≠ 0 → 0 < θ i) (M : ℝ)
    (hM : ∀ S : Finset (Fin n), S.card ≤ k * (YoungDiagram.ofPartition p).rowLen 0 →
      ∀ β : Nat.Partition (n - S.card),
        (YoungDiagram.ofPartition β).rowLen 0 ≤ (YoungDiagram.ofPartition p).rowLen 0 →
        (YoungDiagram.ofPartition β).colLen 0 ≤ (YoungDiagram.ofPartition p).colLen 0 →
        (normImmanant β ((decoupleY P Q θ).submatrix (complEmb S) (complEmb S))).re ≤ M) :
    (normImmanant p (P + Q)).re ≤ M * (normImmanant p (1 + decoupleQ Q θ)).re :=
  normImmanant_add_le_decouple p hP q hQ θ hθ M fun S hS α β hc =>
    hM S hS β (rowLen_le_of_lrCoeff_ne_zero' _ p α β hc) (colLen_le_of_lrCoeff_ne_zero' _ p α β hc)

end Decouple

end Lieb
