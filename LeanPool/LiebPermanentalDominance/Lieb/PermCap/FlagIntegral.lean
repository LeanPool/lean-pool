/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.FlagAndSquarefree
public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.SraNormalizedSchur
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import all LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurPoly
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix

/-!
# The unitary flag integral for Schur polynomials

For `p ⊢ n` with at most `d` rows and any `M ∈ M_d(ℂ)`,
`Tr(p_p M^{⊗ n}) = s_p(1^d) ∫_{U(d)} ∏_j det((U^* M U)_{[λ'_j]}) dU`, where `p_p` is the Young
idempotent acting on `(ℂ^d)^{⊗ n}` and `λ'_j` are the column lengths of `p`. For Hermitian `M`
the left side is `s_p(α)` with `α` the eigenvalues of `M`.

## Proof

Let `E = T(p_p)`, `f₀` the highest-weight filling (each position gets the row of its cell) and
`v₀ = E e_{f₀}`.

* `⟨v₀, B^{⊗ n} v₀⟩ = c ∏_j det(B_{[λ'_j]})` with `c ≠ 0`: the column antisymmetrizer factors
  over the columns, via `Matrix.BlockTriangular.det`.
* `T = ∫ (U^{⊗ n} v₀)(U^{⊗ n} v₀)^* dU` commutes with every `U^{⊗ n}` (left invariance of Haar
  measure), hence with every `M^{⊗ n}`: a polynomial of the form `∑ C_{ab} (M^{⊗ n})_{ab}`
  vanishing on `U(d)` vanishes on Hermitian matrices (spectral theorem and one variable at a
  time on the unit circle) and then on all matrices (`M = H₁ + i H₂`).
* So `T` preserves weight spaces, and since the Kostka number of the highest weight is `1`,
  `T v₀ = μ v₀`. Then `(T - μ) E U^{⊗ n} e_{f₀} = 0` for all unitary `U`, hence for all
  `M^{⊗ n}`; inclusion–exclusion polarization with matrix units turns this into
  `(T - μ) E a_p = 0`, and `E a_p = |R_p| E` gives `T E = μ E`. With `E T = T`, this yields
  `Tr(T Y) = μ Tr(E Y)` for every `Y` commuting with `E`. Taking `Y = 1` fixes `μ`.

No Lie algebra, Zariski density in general, or double-centralizer theorem is used.

## Main results

* `Lieb.schurPoly_one_mul_integral_flagMinorProd`: the general-`M` identity.
* `Lieb.schurPoly_eq_unitaryHaar_flagMinorProd`: the unitary flag integral for Hermitian `M`.
* `Lieb.spechtChar_one_mul_normImmanant_eq_sum_subset`: inclusion–exclusion extraction of the
  squarefree coefficient, `f^p I_p(V^* V) = ∑_T (-1)^{n - |T|} Tr(p_p (∑_{i ∈ T} v_i v_i^*)^{⊗ n})`.
* `Lieb.det_mul_eq_sum_det_submatrix`, `Lieb.det_mul_conjTranspose_eq_sum`: Cauchy–Binet.
* `Lieb.flag_integral_normImmanant`:
  `(f^p I_p(V^* V)).re = s_p(1^d) ∫ disjointMinorSum p d hcol (U^* V) dU`.
* `Lieb.schurPoly_mul_conjTranspose_eq_integral`: the same flag integral for `V V^*`.
-/

public section

namespace Lieb

open Equiv MonoidAlgebra Matrix Finset MeasureTheory

variable {n : ℕ}

/-- Product of leading principal minors `∏_{j < λ_1} det(B_{[λ'_j]})` for the columns of `p`. -/
@[expose] noncomputable def flagMinorProd (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (B : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∏ j : Fin ((YoungDiagram.ofPartition p).rowLen 0),
    (B.submatrix
      (Fin.castLE (le_trans
        ((YoungDiagram.ofPartition p).colLen_anti 0 j.val (Nat.zero_le j.val)) hcol))
      (Fin.castLE (le_trans
        ((YoungDiagram.ofPartition p).colLen_anti 0 j.val (Nat.zero_le j.val)) hcol))).det

/-- The sum over tuples of column subsets `S_j` of sizes `λ'_j` covering `{0, …, n - 1}` of
`∏_j |det W_{[λ'_j], S_j}|²`. -/
@[expose] noncomputable def disjointMinorSum (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (W : Matrix (Fin d) (Fin n) ℂ) : ℝ :=
  ∑ S : (j : Fin ((YoungDiagram.ofPartition p).rowLen 0)) →
      {s : Finset (Fin n) // s.card = (YoungDiagram.ofPartition p).colLen j.val},
    if (Finset.univ.biUnion fun j => (S j).val) = Finset.univ then
      ∏ j, ‖(W.submatrix
        (Fin.castLE (le_trans
        ((YoungDiagram.ofPartition p).colLen_anti 0 j.val (Nat.zero_le j.val)) hcol))
        (fun k => (S j).val.orderEmbOfFin (S j).property k)).det‖ ^ 2
    else 0

/-- The partial Gram sum `∑_{i ∈ T} v_i v_i^*` of the columns of `V`. -/
@[expose] def colGramSum {d : ℕ} (V : Matrix (Fin d) (Fin n) ℂ) (T : Finset (Fin n)) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i ∈ T, Matrix.vecMulVec (fun a => V a i) (fun a => star (V a i))


/-! ### Polynomial identities: from unitary matrices to all matrices -/

/-- A tensor polynomial restricted to an affine line `t ↦ A + t • B` is a polynomial in `t`,
so it vanishes identically on the line once it vanishes on an infinite subset. -/
theorem tensorPoly_line_eq_zero_of_infinite {d : ℕ}
    (C : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (A B : Matrix (Fin d) (Fin d) ℂ)
    {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ t ∈ S, ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => A + t • B) a b = 0) (t : ℂ) :
    ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => A + t • B) a b = 0 := by
  set P : Polynomial ℂ := ∑ a, ∑ b, Polynomial.C (C a b) *
    ∏ i, (Polynomial.C (A (a i) (b i)) + Polynomial.X * Polynomial.C (B (a i) (b i)))
  have hP : ∀ s : ℂ, P.eval s =
      ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => A + s • B) a b := by
    intro s
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, tensorMat, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (hS.mono fun s hs => ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hP]
    exact h s hs
  rw [← hP, hP0, Polynomial.eval_zero]

/-- The unit circle in `ℂ` is infinite. -/
theorem setOf_norm_eq_one_infinite : {t : ℂ | ‖t‖ = 1}.Infinite := by
  have hne : ∀ k : ℕ, ((k : ℂ) - Complex.I) ≠ 0 := by
    intro k hk
    have := congrArg Complex.im hk
    simp at this
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ((k : ℂ) + Complex.I) / ((k : ℂ) - Complex.I)) ?_ ?_
  · intro k m hkm
    simp only at hkm
    rw [div_eq_div_iff (hne k) (hne m)] at hkm
    have := congrArg Complex.im hkm
    simp at this
    exact_mod_cast (by linarith : (k : ℝ) = m)
  · intro k
    simp only [Set.mem_ofPred_eq, norm_div]
    rw [div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hne k)), ← Complex.norm_conj]
    simp [sub_eq_add_neg]

/-- A tensor polynomial vanishing on the unitary group vanishes on every matrix
`V * diagonal z * star V` with `V` unitary. -/
theorem tensorPoly_conj_diagonal_eq_zero_of_unitary {d : ℕ}
    (C : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (h : ∀ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => U) a b = 0)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (z : Fin d → ℂ) :
    ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => V * diagonal z * star V) a b = 0 := by
  suffices key : ∀ s : Finset (Fin d), ∀ z : Fin d → ℂ, (∀ j ∉ s, ‖z j‖ = 1) →
      ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => V * diagonal z * star V) a b = 0 from
    key univ z (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    apply h
    have hD : diagonal z ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hz j (Finset.notMem_empty j)]
      simp
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hV hD) (Unitary.star_mem hV)
  | insert a s ha ih =>
    intro z hz
    have hline : ∀ t : ℂ, V * diagonal (Function.update z a t) * star V =
        V * diagonal (Function.update z a 0) * star V +
          t • (V * diagonal (Pi.single a 1) * star V) := by
      intro t
      have hdiag : diagonal (Function.update z a t) =
          diagonal (Function.update z a 0) + t • diagonal (Pi.single a 1) := by
        rw [← diagonal_smul, diagonal_add]
        congr 1
        funext j
        by_cases hj : j = a
        · subst hj
          simp
        · simp [hj]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hall := tensorPoly_line_eq_zero_of_infinite C
      (V * diagonal (Function.update z a 0) * star V) (V * diagonal (Pi.single a 1) * star V)
      setOf_norm_eq_one_infinite (fun t ht => by
        rw [← hline]
        refine ih _ fun j hj => ?_
        by_cases hja : j = a
        · subst hja
          simpa using ht
        · rw [Function.update_of_ne hja]
          exact hz j (by simp [hja, hj]))
      (z a)
    rwa [← hline, Function.update_eq_self] at hall

/-- A tensor polynomial vanishing on the unitary group vanishes on Hermitian matrices. -/
theorem tensorPoly_hermitian_eq_zero_of_unitary {d : ℕ}
    (C : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (h : ∀ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => U) a b = 0)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => H) a b = 0 := by
  rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact tensorPoly_conj_diagonal_eq_zero_of_unitary C h hH.eigenvectorUnitary.property _

/-- A tensor polynomial in the entries of a matrix that vanishes on the unitary group vanishes
on all matrices. -/
theorem tensorPoly_eq_zero_of_unitary {d : ℕ} (C : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (h : ∀ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => U) a b = 0)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => M) a b = 0 := by
  set H₁ : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℂ) • (M + Mᴴ)
  set H₂ : Matrix (Fin d) (Fin d) ℂ := (1 / (2 * Complex.I)) • (M - Mᴴ)
  have hH₁ : H₁ᴴ = H₁ := by
    simp only [H₁, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    rw [add_comm]
    congr 1
    simp
  have hH₂ : H₂ᴴ = H₂ := by
    simp only [H₂, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [← neg_sub, smul_neg, ← neg_smul]
    congr 1
    simp
  have hM : H₁ + Complex.I • H₂ = M := by
    ext i j
    simp [H₁, H₂]
    field_simp
    rw [Complex.I_sq]
    ring
  clear_value H₁ H₂
  have hall := tensorPoly_line_eq_zero_of_infinite C H₁ H₂
    (Set.infinite_range_of_injective Complex.ofReal_injective) (fun t ht => by
      obtain ⟨r, rfl⟩ := ht
      refine tensorPoly_hermitian_eq_zero_of_unitary C h ?_
      change (H₁ + (r : ℂ) • H₂)ᴴ = H₁ + (r : ℂ) • H₂
      rw [conjTranspose_add, conjTranspose_smul, hH₁, hH₂, Complex.star_def, Complex.conj_ofReal])
    Complex.I
  rwa [hM] at hall

/-! ### Inclusion–exclusion polarization and the squarefree coefficient -/

theorem sum_neg_one_pow_superset (K : Finset (Fin n)) :
    ∑ S : Finset (Fin n), (if K ⊆ S then (-1 : ℂ) ^ (n - S.card) else 0) =
      if K = Finset.univ then 1 else 0 := by
  rw [← Fintype.sum_equiv
    (Function.Involutive.toPerm _ (compl_compl : ∀ S : Finset (Fin n), Sᶜᶜ = S))
    (fun S => if K ⊆ Sᶜ then (-1 : ℂ) ^ (n - Sᶜ.card) else 0) _ (fun _ => rfl)]
  have h : ∀ S : Finset (Fin n), (if K ⊆ Sᶜ then (-1 : ℂ) ^ (n - Sᶜ.card) else 0) =
      if S ⊆ Kᶜ then (((-1 : ℤ) ^ S.card : ℤ) : ℂ) else 0 := fun S => by
    rw [card_compl, Fintype.card_fin, Nat.sub_sub_self (card_le_univ S |>.trans_eq
      (Fintype.card_fin n))]
    simp only [subset_compl_comm (s := K), Int.cast_pow, Int.cast_neg, Int.cast_one]
  simp_rw [h]
  rw [← Finset.sum_filter, filter_subset_univ, ← Int.cast_sum, sum_powerset_neg_one_pow_card]
  simp only [compl_eq_empty_iff]
  split_ifs <;> simp

theorem sum_neg_one_pow_tensorMat_sum {d : ℕ} (Y : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ∑ S : Finset (Fin n), (-1 : ℂ) ^ (n - S.card) • tensorMat (fun _ : Fin n => ∑ i ∈ S, Y i) =
      ∑ σ : Perm (Fin n), tensorMat (fun k => Y (σ k)) := by
  ext f g
  let F : (Fin n → Fin n) → ℂ := fun h => ∏ k, Y (h k) (f k) (g k)
  have key : ∀ S : Finset (Fin n), ∏ k, ∑ i ∈ S, Y i (f k) (g k) =
      ∑ h : Fin n → Fin n, if univ.image h ⊆ S then F h else 0 := fun S => by
    rw [prod_univ_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext h
    simp [Fintype.mem_piFinset, image_subset_iff]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorMat]
  simp_rw [key, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have hcoef : ∀ h : Fin n → Fin n, (∑ S : Finset (Fin n),
      if univ.image h ⊆ S then (-1 : ℂ) ^ (n - S.card) * F h else 0) =
      if univ.image h = univ then F h else 0 := fun h => by
    have := sum_neg_one_pow_superset (univ.image h)
    simp_rw [← ite_zero_mul]
    rw [← sum_mul, this, ite_zero_mul, one_mul]
  simp_rw [hcoef]
  rw [← sum_filter]
  symm
  refine sum_nbij (fun σ : Perm (Fin n) => (⇑σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    simp [image_univ_equiv]
  · intro σ _ τ _ h
    exact DFunLike.coe_injective h
  · intro h hh
    have hs : Function.Surjective h := by
      intro j
      have : j ∈ univ.image h := by
        rw [(mem_filter.1 hh).2]
        exact mem_univ j
      simpa using this
    exact ⟨Equiv.ofBijective h ⟨Finite.injective_iff_surjective.2 hs, hs⟩, by simp, rfl⟩
  · intro σ _
    rfl

theorem tensorMat_comp_perm {d : ℕ} (Y : Fin n → Matrix (Fin d) (Fin d) ℂ) (σ : Perm (Fin n)) :
    tensorMat (fun k => Y (σ k)) = permTensorMat σ⁻¹ * tensorMat Y * permTensorMat σ := by
  ext f g
  rw [mul_permTensorMat_apply, permTensorMat_mul_apply]
  simp only [tensorMat, Function.comp_apply]
  rw [← Equiv.prod_comp σ⁻¹ (fun k => Y (σ k) (f k) (g k))]
  simp

theorem sum_single_mul_youngIdempotent_mul_single_inv (p : Nat.Partition n) :
    ∑ σ : Perm (Fin n), single σ (1 : ℂ) * youngIdempotent p * single σ⁻¹ 1 =
      ((n.factorial : ℂ) / spechtChar p 1) • centralIdempotent p := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hf := spechtChar_one_ne_zero' p
  simp_rw [youngIdempotent, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  rw [centralIdempotent_eq_sum_conj, smul_smul]
  congr 1
  field_simp

theorem normImmanant_transpose (p : Nat.Partition n) (A : Matrix (Fin n) (Fin n) ℂ) :
    normImmanant p Aᵀ = normImmanant p A := by
  simp only [normImmanant, transpose_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  rw [Equiv.inv_apply, spechtChar_inv, ← Equiv.prod_comp σ⁻¹ (fun i => A (σ i) i)]
  simp

theorem spechtChar_one_mul_normImmanant_eq_sum_subset {d : ℕ} (p : Nat.Partition n)
    (V : Matrix (Fin d) (Fin n) ℂ) :
    spechtChar p 1 * normImmanant p (Vᴴ * V) =
      ∑ T : Finset (Fin n), (-1 : ℂ) ^ (n - T.card) *
        Matrix.trace (tensorAction (d := d) (youngIdempotent p) *
          tensorMat (fun _ : Fin n => colGramSum V T)) := by
  set Y : Fin n → Matrix (Fin d) (Fin d) ℂ :=
    fun i => Matrix.vecMulVec (fun a => V a i) (fun a => star (V a i))
  set E := tensorAction (d := d) (youngIdempotent p) with hE
  have hsum : ∑ T : Finset (Fin n), (-1 : ℂ) ^ (n - T.card) *
      Matrix.trace (E * tensorMat (fun _ : Fin n => colGramSum V T)) =
      Matrix.trace (E * ∑ σ : Perm (Fin n), tensorMat (fun k => Y (σ k))) := by
    rw [← sum_neg_one_pow_tensorMat_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rfl
  have hconj : ∀ σ : Perm (Fin n), Matrix.trace (E * tensorMat (fun k => Y (σ k))) =
      Matrix.trace (tensorAction (single σ (1 : ℂ) * youngIdempotent p * single σ⁻¹ 1) *
        tensorMat Y) := fun σ => by
    rw [tensorMat_comp_perm, map_mul, map_mul, tensorAction_single, tensorAction_single,
      one_smul, one_smul, ← hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hsum, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [hconj]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← map_sum,
    sum_single_mul_youngIdempotent_mul_single_inv, map_smul, Matrix.smul_mul, Matrix.trace_smul,
    ← centralProj]
  have hA : ∀ i j, (Vᴴ * V)ᵀ i j = ∑ r : Fin d, V r i * star (V r j) := fun i j => by
    rw [transpose_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [conjTranspose_apply, mul_comm]
  have htr := trace_centralProj_mul_rankOneTensor p (fun i r => V r i) hA
  rw [normImmanant_transpose] at htr
  have hYeq : tensorMat Y = tensorMat
      (fun i => (fun r s => V r i * star (V s i) : Matrix (Fin d) (Fin d) ℂ)) := rfl
  rw [hYeq, htr, smul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hf := spechtChar_one_ne_zero' p
  field_simp

/-! ### Cauchy–Binet and the disjoint minor sum -/

/-- Cauchy–Binet formula for `A * B` with `A : r × m` and `B : m × r`. -/
theorem det_mul_eq_sum_det_submatrix {R : Type*} [CommRing R] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) R) (B : Matrix (Fin m) (Fin r) R) :
    (A * B).det = ∑ S : {s : Finset (Fin m) // s.card = r},
      (A.submatrix id (fun k => S.val.orderEmbOfFin S.property k)).det *
        (B.submatrix (fun k => S.val.orderEmbOfFin S.property k) id).det := by
  have step1 : (A * B).det =
      ∑ h : Fin r → Fin m, (∏ c, B (h c) c) * (A.submatrix id h).det := by
    simp only [det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
      Fintype.piFinset_univ, submatrix_apply, id]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have step2 : ∀ S : {s : Finset (Fin m) // s.card = r},
      (A.submatrix id (fun k => S.val.orderEmbOfFin S.property k)).det *
        (B.submatrix (fun k => S.val.orderEmbOfFin S.property k) id).det =
      ∑ τ : Perm (Fin r), (∏ c, B (S.val.orderEmbOfFin S.property (τ c)) c) *
        (A.submatrix id (fun c => S.val.orderEmbOfFin S.property (τ c))).det := by
    intro S
    rw [det_apply' (B.submatrix _ id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have : A.submatrix id (fun c => S.val.orderEmbOfFin S.property (τ c)) =
        (A.submatrix id (fun k => S.val.orderEmbOfFin S.property k)).submatrix id τ := rfl
    rw [this, det_permute']
    simp only [submatrix_apply, id]
    ring
  rw [step1, Fintype.sum_congr _ _ step2, ← Fintype.sum_prod_type']
  symm
  apply Finset.sum_of_injOn (fun p => fun c => p.1.val.orderEmbOfFin p.1.property (p.2 c))
  · rintro ⟨S, τ⟩ - ⟨S', τ'⟩ - h
    have key : ∀ (S : {s : Finset (Fin m) // s.card = r}) (τ : Perm (Fin r)),
        Set.range (fun c => S.val.orderEmbOfFin S.property (τ c)) = S.val := by
      intro S τ
      rw [show (fun c => S.val.orderEmbOfFin S.property (τ c)) = (S.val.orderEmbOfFin S.property) ∘
          τ from rfl,
        τ.surjective.range_comp, range_orderEmbOfFin]
    have hS : S = S' := by
      have := congrArg (fun f : Fin r → Fin m => Set.range f) h
      simp only [key] at this
      exact Subtype.ext (Finset.coe_injective this)
    subst hS
    have hτ : τ = τ' := by
      ext c
      exact congrArg Fin.val ((S.val.orderEmbOfFin S.property).injective (congrFun h c))
    rw [hτ]
  · intro _ _
    simp
  · intro h _ hh
    by_cases hinj : Function.Injective h
    · exfalso
      have hS : (univ.image h).card = r := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      let g : Fin r → Fin r := fun c =>
        ((univ.image h).orderIsoOfFin hS).symm ⟨h c, mem_image_of_mem h (mem_univ c)⟩
      have hg : Function.Injective g := by
        intro a b hab
        exact hinj (congrArg Subtype.val (((univ.image h).orderIsoOfFin hS).symm.injective hab))
      apply hh
      refine ⟨(⟨univ.image h, hS⟩, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)),
        by simp, ?_⟩
      funext c
      simp [g, ← coe_orderIsoOfFin_apply]
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, h i = h j ∧ i ≠ j := by
        simp only [Function.Injective] at hinj
        push Not at hinj
        exact hinj
      rw [det_zero_of_column_eq hne (fun k => by simp [hij]), mul_zero]
  · intro _ _
    rfl

/-- Cauchy–Binet for `A Aᴴ`. -/
theorem det_mul_conjTranspose_eq_sum {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    (A * Aᴴ).det = ∑ S : {s : Finset (Fin m) // s.card = r},
      ((‖(A.submatrix id (fun k => S.val.orderEmbOfFin S.property k)).det‖ ^ 2 : ℝ) : ℂ) := by
  rw [det_mul_eq_sum_det_submatrix]
  refine Fintype.sum_congr _ _ fun S => ?_
  rw [← conjTranspose_submatrix, det_conjTranspose]
  exact_mod_cast Complex.mul_conj' _

/-- A leading principal-type minor of `colGramSum W T` as a sum over `T`-supported column sets. -/
theorem det_submatrix_colGramSum_eq_sum {d r : ℕ} (W : Matrix (Fin d) (Fin n) ℂ)
    (f : Fin r → Fin d) (T : Finset (Fin n)) :
    ((colGramSum W T).submatrix f f).det =
      ∑ S : {s : Finset (Fin n) // s.card = r},
        if S.val ⊆ T then ((‖(W.submatrix f (fun k => S.val.orderEmbOfFin S.property k)).det‖ ^ 2 :
            ℝ) : ℂ)
        else 0 := by
  let A : Matrix (Fin r) (Fin n) ℂ := Matrix.of fun a i => if i ∈ T then W (f a) i else 0
  have hA : (colGramSum W T).submatrix f f = A * Aᴴ := by
    ext a b
    simp [colGramSum, A, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply,
      ite_mul, Finset.sum_ite_mem]
  rw [hA, det_mul_conjTranspose_eq_sum]
  refine Fintype.sum_congr _ _ fun S => ?_
  split_ifs with hST
  · congr 4
    ext a k
    simp [A, hST (orderEmbOfFin_mem _ _ _)]
  · obtain ⟨i, hiS, hiT⟩ := not_subset.mp hST
    obtain ⟨k, hk⟩ : i ∈ Set.range (S.val.orderEmbOfFin S.property) := by simpa using hiS
    rw [det_eq_zero_of_column_eq_zero k (fun a => by simp [A, hk, hiT])]
    simp

theorem sum_neg_one_pow_flagMinorProd_colGramSum (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (W : Matrix (Fin d) (Fin n) ℂ) :
    ∑ T : Finset (Fin n), (-1 : ℂ) ^ (n - T.card) * flagMinorProd p d hcol (colGramSum W T) =
      (disjointMinorSum p d hcol W : ℂ) := by
  simp only [flagMinorProd, det_submatrix_colGramSum_eq_sum, Fintype.prod_sum,
    Fintype.prod_ite_zero, Finset.mul_sum]
  rw [Finset.sum_comm, disjointMinorSum, Complex.ofReal_sum]
  refine Fintype.sum_congr _ _ fun S => ?_
  have hsub : ∀ T : Finset (Fin n), (∀ j, (S j).val ⊆ T) ↔
      (univ.biUnion fun j => (S j).val) ⊆ T := by
    intro T
    simp
  simp only [hsub, mul_ite, mul_zero, ← ite_zero_mul]
  rw [← Finset.sum_mul, sum_neg_one_pow_superset]
  split_ifs <;> push_cast <;> ring

/-! ### The highest-weight vector -/

/-- The highest-weight filling: position `i` gets the row of its cell. -/
@[expose] noncomputable def hwFill (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) : Fin n → Fin d :=
  tabFill (tabCell p) (ssytBounded.highestWeight hcol)

/-- The highest-weight vector: the column of the Young idempotent at `hwFill`. -/
@[expose] noncomputable def hwVec (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) : (Fin n → Fin d) → ℂ :=
  fun f => tensorAction (d := d) (youngIdempotent p) f (hwFill p d hcol)

/-- The normalizing constant of the highest-weight quadratic form. -/
@[expose] noncomputable def hwConst (p : Nat.Partition n) : ℂ :=
  star (spechtChar p 1 / (n.factorial : ℂ) * (#(YoungTab.rowStab (tabCell p)) : ℂ)) *
    (spechtChar p 1 / (n.factorial : ℂ) * (#(YoungTab.rowStab (tabCell p)) : ℂ)) *
      (#(YoungTab.colStab (tabCell p)) : ℂ)

theorem hwFill_val (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (i : Fin n) :
    (hwFill p d hcol i : ℕ) = YoungTab.rowOf (tabCell p) i := by
  rw [hwFill, tabFill_val]
  simp only [ssytBounded.highestWeight, SemistandardYoungTableau.highestWeight_apply,
    mem_of_cell, ite_true]

theorem hwConst_ne_zero (p : Nat.Partition n) : hwConst p ≠ 0 := by
  have hz : spechtChar p 1 / (n.factorial : ℂ) * (#(YoungTab.rowStab (tabCell p)) : ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (spechtChar_one_ne_zero' p)
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
      (Nat.cast_ne_zero.2 (card_ne_zero_of_mem (YoungTab.one_mem_rowStab _)))
  exact mul_ne_zero (mul_ne_zero (star_ne_zero.2 hz) hz)
    (Nat.cast_ne_zero.2 (card_ne_zero_of_mem (YoungTab.one_mem_colStab _)))

theorem rowOf_tabCell_symm (p : Nat.Partition n) (x : (YoungDiagram.ofPartition p).cells) :
    YoungTab.rowOf (tabCell p) ((tabCell p).symm x) = x.val.1 := by
  simp [YoungTab.rowOf]

theorem colOf_tabCell_symm (p : Nat.Partition n) (x : (YoungDiagram.ofPartition p).cells) :
    YoungTab.colOf (tabCell p) ((tabCell p).symm x) = x.val.2 := by
  simp [YoungTab.colOf]

/-- The positions in column `j` of `tabCell p`, numbered by their rows. -/
noncomputable def colCellEquiv (p : Nat.Partition n) (j : ℕ) :
    Fin ((YoungDiagram.ofPartition p).colLen j) ≃
      {a : Fin n // YoungTab.colOf (tabCell p) a = j} where
  toFun i := ⟨(tabCell p).symm ⟨(i.val, j), (YoungDiagram.mem_cells _).2
    (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)⟩, colOf_tabCell_symm p _⟩
  invFun a := ⟨YoungTab.rowOf (tabCell p) a.val, by
    have h := mem_of_cell (tabCell p) a.val
    rw [a.property] at h
    exact YoungDiagram.mem_iff_lt_colLen.1 h⟩
  left_inv i := Fin.ext (rowOf_tabCell_symm p _)
  right_inv a := Subtype.ext (YoungTab.eq_of_rowOf_colOf (tabCell p) (rowOf_tabCell_symm p _)
    ((colOf_tabCell_symm p _).trans a.property.symm))

theorem image_colOf_tabCell (p : Nat.Partition n) :
    univ.image (YoungTab.colOf (tabCell p)) = range ((YoungDiagram.ofPartition p).rowLen 0) := by
  ext j
  simp only [mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact colOf_tabCell_lt_rowLen p a
  · intro hj
    exact ⟨(tabCell p).symm ⟨(0, j), (YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_rowLen.2 hj)⟩, colOf_tabCell_symm p _⟩

theorem sum_colStab_sign_mul_prod_eq_flagMinorProd (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (B : Matrix (Fin d) (Fin d) ℂ) :
    ∑ σ ∈ YoungTab.colStab (tabCell p), ((Perm.sign σ : ℤ) : ℂ) *
      ∏ k, B (hwFill p d hcol k) (hwFill p d hcol (σ k)) = flagMinorProd p d hcol B := by
  set f0 := hwFill p d hcol
  set c := YoungTab.colOf (tabCell p)
  let M : Matrix (Fin n) (Fin n) ℂ := fun a b => if c a = c b then B (f0 a) (f0 b) else 0
  have h1 : ∑ σ ∈ YoungTab.colStab (tabCell p), ((Perm.sign σ : ℤ) : ℂ) *
      ∏ k, B (f0 k) (f0 (σ k)) = M.det := by
    rw [← det_transpose, det_apply, YoungTab.colStab, sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine prod_congr rfl fun k _ => ?_
      change _ = if c k = c (σ k) then _ else _
      rw [ite_eq_left (h k).symm]
    · obtain ⟨k, hk⟩ := not_forall.1 h
      rw [prod_eq_zero (mem_univ k), smul_zero]
      change (if c k = c (σ k) then _ else _) = _
      rw [ite_eq_right (Ne.symm hk)]
  have hM : M.BlockTriangular c := fun a b h => ite_eq_right h.ne'
  rw [h1, hM.det, image_colOf_tabCell, prod_range, flagMinorProd]
  refine prod_congr rfl fun j _ => ?_
  rw [← det_submatrix_equiv_self (colCellEquiv p j)]
  congr 1
  ext i k
  change (if c _ = c _ then _ else _) = _
  rw [ite_eq_left (((colCellEquiv p j) i).property.trans ((colCellEquiv p j) k).property.symm),
      submatrix_apply]
  congr 1 <;> exact Fin.ext ((hwFill_val p d hcol _).trans (rowOf_tabCell_symm p _))

theorem hwFill_apply_of_mem_rowStab (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) {r : Perm (Fin n)}
    (hr : r ∈ YoungTab.rowStab (tabCell p)) (i : Fin n) :
    hwFill p d hcol (r i) = hwFill p d hcol i :=
  Fin.ext (by rw [hwFill_val, hwFill_val, (YoungTab.mem_rowStab _).1 hr i])

theorem hwVec_apply (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (f : Fin n → Fin d) :
    hwVec p d hcol f =
      spechtChar p 1 / (n.factorial : ℂ) * (#(YoungTab.rowStab (tabCell p)) : ℂ) *
        ∑ q ∈ YoungTab.colStab (tabCell p),
          if f = hwFill p d hcol ∘ q then ((Perm.sign q : ℤ) : ℂ) else 0 := by
  rw [hwVec, youngIdempotent, map_smul, Matrix.smul_apply, smul_eq_mul, youngSymmetrizer_eq_ysym,
    tensorAction_ysym_apply, mul_assoc]
  congr 1
  have hiff : ∀ q : Perm (Fin n), ∀ r ∈ YoungTab.rowStab (tabCell p),
      (hwFill p d hcol = f ∘ ⇑(q * r) ↔ f = hwFill p d hcol ∘ ⇑q⁻¹) := by
    intro q r hr
    constructor
    · intro h
      funext i
      rw [Function.comp_apply, ← hwFill_apply_of_mem_rowStab p d hcol
        (YoungTab.inv_mem_rowStab _ hr), h]
      simp
    · rintro rfl
      funext i
      simp [hwFill_apply_of_mem_rowStab p d hcol hr]
  have hinner : ∀ q ∈ YoungTab.colStab (tabCell p),
      ∑ r ∈ YoungTab.rowStab (tabCell p),
        (if hwFill p d hcol = f ∘ ⇑(q * r) then ((Perm.sign q : ℤ) : ℂ) else 0) =
      (#(YoungTab.rowStab (tabCell p)) : ℂ) *
        if f = hwFill p d hcol ∘ ⇑q⁻¹ then ((Perm.sign q : ℤ) : ℂ) else 0 := by
    intro q _
    rw [sum_congr rfl fun r hr => if_congr (hiff q r hr) rfl rfl, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hinner, ← mul_sum]
  congr 1
  refine sum_nbij' (·⁻¹) (·⁻¹) (fun q hq => YoungTab.inv_mem_colStab _ hq)
    (fun q hq => YoungTab.inv_mem_colStab _ hq) (fun q _ => inv_inv q) (fun q _ => inv_inv q)
    fun q _ => ?_
  rw [Perm.sign_inv]

theorem sum_mul_eq_sum_colStab {d : ℕ} (p : Nat.Partition n) (f0 : Fin n → Fin d)
    (a : Perm (Fin n) → ℂ) (X : (Fin n → Fin d) → ℂ) :
    ∑ f, (∑ q ∈ YoungTab.colStab (tabCell p), if f = f0 ∘ q then a q else 0) * X f =
      ∑ q ∈ YoungTab.colStab (tabCell p), a q * X (f0 ∘ q) := by
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => by rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]

theorem sum_colStab_sign_mul_sign_mul_prod (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (B : Matrix (Fin d) (Fin d) ℂ)
    {q : Perm (Fin n)} (hq : q ∈ YoungTab.colStab (tabCell p)) :
    ∑ q' ∈ YoungTab.colStab (tabCell p), ((Perm.sign q : ℤ) : ℂ) * ((Perm.sign q' : ℤ) : ℂ) *
        ∏ k, B (hwFill p d hcol (q k)) (hwFill p d hcol (q' k)) =
      ∑ σ ∈ YoungTab.colStab (tabCell p), ((Perm.sign σ : ℤ) : ℂ) *
        ∏ k, B (hwFill p d hcol k) (hwFill p d hcol (σ k)) := by
  refine sum_nbij' (· * q⁻¹) (· * q)
    (fun q' hq' => YoungTab.mul_mem_colStab _ hq' (YoungTab.inv_mem_colStab _ hq))
    (fun σ hσ => YoungTab.mul_mem_colStab _ hσ hq) (fun q' _ => inv_mul_cancel_right q' q)
    (fun σ _ => mul_inv_cancel_right σ q) fun q' _ => ?_
  have hprod := Equiv.prod_comp q
    (fun k => B (hwFill p d hcol k) (hwFill p d hcol ((q' * q⁻¹) k)))
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hprod
  rw [hprod]
  congr 1
  rw [Perm.sign_mul, Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_comm]

theorem star_hwVec_dotProduct_tensorMat_mulVec (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (B : Matrix (Fin d) (Fin d) ℂ) :
    star (hwVec p d hcol) ⬝ᵥ (tensorMat (fun _ : Fin n => B) *ᵥ hwVec p d hcol) =
      hwConst p * flagMinorProd p d hcol B := by
  set z := spechtChar p 1 / (n.factorial : ℂ) * (#(YoungTab.rowStab (tabCell p)) : ℂ) with hz
  have hv : ∀ f, hwVec p d hcol f = ∑ q ∈ YoungTab.colStab (tabCell p),
      if f = hwFill p d hcol ∘ q then z * ((Perm.sign q : ℤ) : ℂ) else 0 := fun f => by
    rw [hwVec_apply, ← hz, mul_sum]
    simp_rw [mul_ite, mul_zero]
  have hsv : ∀ f, star (hwVec p d hcol) f = ∑ q ∈ YoungTab.colStab (tabCell p),
      if f = hwFill p d hcol ∘ q then star z * ((Perm.sign q : ℤ) : ℂ) else 0 := fun f => by
    rw [Pi.star_apply, hv, star_sum]
    simp_rw [apply_ite star, star_zero, star_mul', star_intCast]
  simp only [dotProduct, mulVec]
  simp_rw [hsv]
  rw [sum_mul_eq_sum_colStab]
  have hT : ∀ x, ∑ g, tensorMat (fun _ : Fin n => B) x g * hwVec p d hcol g =
      ∑ q ∈ YoungTab.colStab (tabCell p), z * ((Perm.sign q : ℤ) : ℂ) *
        tensorMat (fun _ : Fin n => B) x (hwFill p d hcol ∘ q) := fun x => by
    simp_rw [mul_comm (tensorMat (fun _ : Fin n => B) x _), hv]
    exact sum_mul_eq_sum_colStab p _ _ _
  simp_rw [hT]
  have hq : ∀ q ∈ YoungTab.colStab (tabCell p), star z * ((Perm.sign q : ℤ) : ℂ) *
      ∑ q' ∈ YoungTab.colStab (tabCell p), z * ((Perm.sign q' : ℤ) : ℂ) *
        tensorMat (fun _ : Fin n => B) (hwFill p d hcol ∘ q) (hwFill p d hcol ∘ q') =
      star z * z * flagMinorProd p d hcol B := by
    intro q hq
    rw [← sum_colStab_sign_mul_prod_eq_flagMinorProd,
      ← sum_colStab_sign_mul_sign_mul_prod p d hcol B hq, mul_sum, mul_sum]
    refine sum_congr rfl fun q' _ => ?_
    simp only [tensorMat, Function.comp_apply]
    ring
  rw [sum_congr rfl hq, sum_const, nsmul_eq_mul, hwConst, ← hz]
  ring

theorem hwVec_ne_zero (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) : hwVec p d hcol ≠ 0 := by
  intro h
  have h0 := congrFun h (hwFill p d hcol)
  rw [hwVec, youngIdempotent, map_smul, Matrix.smul_apply, smul_eq_mul, youngSymmetrizer_eq_ysym,
    Pi.zero_apply] at h0
  exact mul_ne_zero (div_ne_zero (spechtChar_one_ne_zero' p)
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
    (tensorAction_ysym_tabFill_self_ne_zero (tabCell p) _) h0

theorem ssytBounded.sum_label_eq {μ : YoungDiagram} {d : ℕ} (T : ssytBounded μ d) :
    ∑ c, (T.label c : ℕ) = ∑ v, T.labelCount v * v := by
  rw [← sum_fiberwise' univ T.label (fun v : Fin d => (v : ℕ))]
  exact sum_congr rfl fun v _ => by rw [sum_const, smul_eq_mul]; rfl

/-- The highest-weight tableau is the only bounded tableau of its weight. -/
theorem ssytBounded.eq_highestWeight_of_labelCount_eq {μ : YoungDiagram} {d : ℕ}
    (hd : μ.colLen 0 ≤ d) {T : ssytBounded μ d}
    (h : T.labelCount = (ssytBounded.highestWeight hd).labelCount) :
    T = ssytBounded.highestWeight hd := by
  have hhw : ∀ c : μ.cells, ((ssytBounded.highestWeight hd).label c : ℕ) = c.val.1 := fun c => by
    simp [ssytBounded.label, ssytBounded.highestWeight,
      SemistandardYoungTableau.highestWeight_apply, (μ.mem_cells _).1 c.property]
  have hle : ∀ c ∈ (univ : Finset μ.cells),
      ((ssytBounded.highestWeight hd).label c : ℕ) ≤ (T.label c : ℕ) := fun c _ => by
    rw [hhw]
    exact ssyt_row_le_entry T.val ((μ.mem_cells _).1 c.property)
  have hsum : ∑ c, ((ssytBounded.highestWeight hd).label c : ℕ) = ∑ c, (T.label c : ℕ) := by
    rw [ssytBounded.sum_label_eq, ssytBounded.sum_label_eq, h]
  refine ssytBounded.label_injective (funext fun c => Fin.ext ?_)
  exact ((sum_eq_sum_iff_of_le hle).1 hsum c (mem_univ c)).symm

theorem fillContent_hwFill (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) :
    fillContent (hwFill p d hcol) = (ssytBounded.highestWeight hcol).labelCount :=
  tabFill_fillContent _ _

theorem rank_youngWeightMat_hwFill (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) :
    (youngWeightMat (d := d) p (fillContent (hwFill p d hcol))).rank = 1 := by
  rw [rank_youngWeightMat_eq d p (fillContent_mem_fillWeights _), card_eq_one]
  refine ⟨ssytBounded.highestWeight hcol, ?_⟩
  ext T
  simp only [mem_filter, mem_univ, true_and, mem_singleton, fillContent_hwFill]
  exact ⟨ssytBounded.eq_highestWeight_of_labelCount_eq hcol, fun h => h ▸ rfl⟩

theorem youngWeightMat_mulVec_single_hwFill (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) :
    youngWeightMat (d := d) p (fillContent (hwFill p d hcol)) *ᵥ Pi.single (hwFill p d hcol) 1 =
      hwVec p d hcol := by
  rw [youngWeightMat, ← mulVec_mulVec, weightProj, diagonal_mulVec_single, ite_eq_left rfl, mul_one,
    mulVec_single_one]
  rfl

theorem exists_youngWeightMat_mulVec_eq_smul_hwVec (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (x : (Fin n → Fin d) → ℂ) :
    ∃ c : ℂ, youngWeightMat (d := d) p (fillContent (hwFill p d hcol)) *ᵥ x =
      c • hwVec p d hcol := by
  set A := youngWeightMat (d := d) p (fillContent (hwFill p d hcol))
  have hmem : hwVec p d hcol ∈ LinearMap.range A.mulVecLin :=
    ⟨Pi.single (hwFill p d hcol) 1, youngWeightMat_mulVec_single_hwFill p d hcol⟩
  have hrank : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 1 := by
    rw [Matrix.finrank_range_mulVecLin]
    exact rank_youngWeightMat_hwFill p d hcol
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨hwVec p d hcol, hmem⟩ :
    LinearMap.range A.mulVecLin) (fun h => hwVec_ne_zero p d hcol
      (congrArg Subtype.val h))).1 hrank ⟨A *ᵥ x, x, rfl⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-! ### Haar averages of rank-one tensors -/

section Haar

variable {d : ℕ}

theorem tensorMat_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    tensorMat (fun _ : Fin n => Aᴴ) = (tensorMat (fun _ : Fin n => A))ᴴ := by
  ext f g
  simp [tensorMat, conjTranspose_apply, star_prod]

theorem continuous_tensorMat_mulVec_apply (v : (Fin n → Fin d) → ℂ) (f : Fin n → Fin d) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v) f := by
  simp only [Matrix.mulVec, dotProduct, tensorMat]
  refine continuous_finsetSum _ fun g _ => ?_
  refine Continuous.mul ?_ continuous_const
  exact continuous_finsetProd _ fun i _ =>
    (continuous_subtypeVal.matrix_elem (f i) (g i))

theorem integrable_of_continuous_unitary {φ : Matrix.unitaryGroup (Fin d) ℂ → ℂ}
    (hφ : Continuous φ) : Integrable φ (unitaryHaar d) :=
  hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)


/-- The vector `U^{⊗ n} v`. -/
@[expose] def tensorOrbit (v : (Fin n → Fin d) → ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (Fin n → Fin d) → ℂ :=
  tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v

/-- The Haar average `∫ (U^{⊗ n} v) (U^{⊗ n} v)^* dU`. -/
@[expose] noncomputable def haarGram (v : (Fin n → Fin d) → ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun f g => ∫ U, tensorOrbit v U f * star (tensorOrbit v U g) ∂unitaryHaar d

theorem continuous_tensorOrbit_apply (v : (Fin n → Fin d) → ℂ) (f : Fin n → Fin d) :
    Continuous fun U => tensorOrbit v U f :=
  continuous_tensorMat_mulVec_apply v f

theorem integrable_tensorOrbit_mul (v : (Fin n → Fin d) → ℂ) (f g : Fin n → Fin d) :
    Integrable (fun U => tensorOrbit v U f * star (tensorOrbit v U g)) (unitaryHaar d) :=
  integrable_of_continuous_unitary
    ((continuous_tensorOrbit_apply v f).mul (continuous_tensorOrbit_apply v g).star)

theorem integral_star_dotProduct_mulVec (v : (Fin n → Fin d) → ℂ)
    (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ∫ U, star (tensorOrbit v U) ⬝ᵥ (Y *ᵥ tensorOrbit v U) ∂unitaryHaar d =
      Matrix.trace (Y * haarGram v) := by
  have h : ∀ U, star (tensorOrbit v U) ⬝ᵥ (Y *ᵥ tensorOrbit v U) =
      ∑ f, ∑ g, Y f g * (tensorOrbit v U g * star (tensorOrbit v U f)) := by
    intro U
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  simp_rw [h]
  refine (integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ =>
    (integrable_tensorOrbit_mul v g f).const_mul (Y f g)).trans ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine (integral_finsetSum _ fun g _ =>
    (integrable_tensorOrbit_mul v g f).const_mul (Y f g)).trans ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_const_mul]
  rfl


theorem tensorOrbit_mul (v : (Fin n → Fin d) → ℂ) (V U : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorOrbit v (V * U) =
      tensorMat (fun _ : Fin n => (V : Matrix (Fin d) (Fin d) ℂ)) *ᵥ tensorOrbit v U := by
  rw [tensorOrbit, tensorOrbit, mulVec_mulVec, tensorMat_mul]
  rfl

/-- Linear functionals of the Haar average are averages of products of linear functionals. -/
theorem sum_sum_mul_haarGram_mul_star (v : (Fin n → Fin d) → ℂ) (a b : (Fin n → Fin d) → ℂ) :
    ∑ h, ∑ h', a h * haarGram v h h' * star (b h') =
      ∫ U, (a ⬝ᵥ tensorOrbit v U) * star (b ⬝ᵥ tensorOrbit v U) ∂unitaryHaar d := by
  have hpt : ∀ U, (a ⬝ᵥ tensorOrbit v U) * star (b ⬝ᵥ tensorOrbit v U) =
      ∑ h, ∑ h', a h * star (b h') * (tensorOrbit v U h * star (tensorOrbit v U h')) := by
    intro U
    simp only [dotProduct, star_sum, star_mul', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
    ring
  simp_rw [hpt]
  refine Eq.symm ((integral_finsetSum _ fun h _ => integrable_finsetSum _ fun h' _ =>
    (integrable_tensorOrbit_mul v h h').const_mul (a h * star (b h'))).trans ?_)
  refine Finset.sum_congr rfl fun h _ => ?_
  refine (integral_finsetSum _ fun h' _ =>
    (integrable_tensorOrbit_mul v h h').const_mul (a h * star (b h'))).trans ?_
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [integral_const_mul]
  simp only [haarGram, Matrix.of_apply]
  ring

/-- Left invariance of Haar measure: `V^{⊗ n} T (V^{⊗ n})^* = T`. -/
theorem tensorMat_mul_haarGram_mul_conjTranspose (v : (Fin n → Fin d) → ℂ)
    (V : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorMat (fun _ : Fin n => (V : Matrix (Fin d) (Fin d) ℂ)) * haarGram v *
        (tensorMat (fun _ : Fin n => (V : Matrix (Fin d) (Fin d) ℂ)))ᴴ = haarGram v := by
  set X := tensorMat (fun _ : Fin n => (V : Matrix (Fin d) (Fin d) ℂ))
  ext f g
  have h1 : (X * haarGram v * Xᴴ) f g = ∑ h, ∑ h', X f h * haarGram v h h' * star (X g h') := by
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1, sum_sum_mul_haarGram_mul_star]
  have h2 : ∀ U, (X f ⬝ᵥ tensorOrbit v U) * star (X g ⬝ᵥ tensorOrbit v U) =
      tensorOrbit v (V * U) f * star (tensorOrbit v (V * U) g) := by
    intro U
    rw [tensorOrbit_mul]
    rfl
  simp_rw [h2]
  exact integral_mul_left_eq_self (fun U => tensorOrbit v U f * star (tensorOrbit v U g)) V

theorem tensorMat_mul_haarGram_comm (v : (Fin n → Fin d) → ℂ)
    (V : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorMat (fun _ : Fin n => (V : Matrix (Fin d) (Fin d) ℂ)) * haarGram v =
      haarGram v * tensorMat (fun _ : Fin n => (V : Matrix (Fin d) (Fin d) ℂ)) := by
  set X := tensorMat (fun _ : Fin n => (V : Matrix (Fin d) (Fin d) ℂ))
  have hX : Xᴴ * X = 1 := by
    rw [← tensorMat_conjTranspose, tensorMat_mul, ← tensorMat_one]
    congr 1
    funext _
    exact Matrix.UnitaryGroup.star_mul_self V
  conv_rhs => rw [← tensorMat_mul_haarGram_mul_conjTranspose v V]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hX, Matrix.mul_one]

/-- If every `U^{⊗ n} v` is fixed by `E`, then `E T = T`. -/
theorem mul_haarGram_of_mulVec (v : (Fin n → Fin d) → ℂ)
    (E : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hE : ∀ U, E *ᵥ tensorOrbit v U = tensorOrbit v U) : E * haarGram v = haarGram v := by
  ext f g
  have h1 : (E * haarGram v) f g =
      ∑ h, ∑ h', E f h * haarGram v h h' *
        star ((Pi.single g (1 : ℂ) : (Fin n → Fin d) → ℂ) h') := by
    simp only [Matrix.mul_apply, Pi.single_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp
  rw [h1, sum_sum_mul_haarGram_mul_star]
  simp only [single_dotProduct, one_mul]
  have h2 : ∀ U, E f ⬝ᵥ tensorOrbit v U = tensorOrbit v U f := fun U => by
    conv_rhs => rw [← hE U]
    rfl
  simp_rw [h2]
  rfl

end Haar

/-! ### Schur's lemma for the highest-weight Haar average -/

section Assembly

variable {d : ℕ}

theorem sum_sum_ite_eq_left {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ι → ℂ) (f : ι) :
    ∑ a, ∑ b, (if a = f then F a b else 0) = ∑ b, F f b := by
  rw [Finset.sum_eq_single f (fun a _ ha => by simp [ha]) (by simp)]
  simp

theorem sum_sum_ite_eq_right {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ι → ℂ) (g : ι) :
    ∑ a, ∑ b, (if b = g then F a b else 0) = ∑ a, F a g :=
  Finset.sum_congr rfl fun a _ => by simp

/-- A matrix commuting with every `U^{⊗ n}` commutes with every `M^{⊗ n}`. -/
theorem tensorMat_mul_comm_of_unitary (T : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ)) * T =
        T * tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ)))
    (M : Matrix (Fin d) (Fin d) ℂ) :
    tensorMat (fun _ : Fin n => M) * T = T * tensorMat (fun _ : Fin n => M) := by
  ext f g
  set C : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    fun a b => (if a = f then T b g else 0) - (if b = g then T f a else 0)
  have hC : ∀ N : Matrix (Fin d) (Fin d) ℂ, ∑ a, ∑ b, C a b * tensorMat (fun _ : Fin n => N) a b =
      (tensorMat (fun _ : Fin n => N) * T) f g - (T * tensorMat (fun _ : Fin n => N)) f g := by
    intro N
    simp only [C, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Matrix.mul_apply]
    congr 1
    · exact (sum_sum_ite_eq_left (fun a b => T b g * tensorMat (fun _ : Fin n => N) a b) f).trans
        (Finset.sum_congr rfl fun b _ => mul_comm _ _)
    · exact sum_sum_ite_eq_right (fun a b => T f a * tensorMat (fun _ : Fin n => N) a b) g
  have h := tensorPoly_eq_zero_of_unitary C (fun U hU => by
    rw [hC]
    exact sub_eq_zero.2 (congrFun (congrFun (hT ⟨U, hU⟩) f) g)) M
  rw [hC] at h
  exact sub_eq_zero.1 h

/-- A matrix commuting with every `M^{⊗ n}` commutes with the weight projections. -/
theorem mul_weightProj_comm_of_tensorMat (T : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hT : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      tensorMat (fun _ : Fin n => M) * T = T * tensorMat (fun _ : Fin n => M))
    (w : Fin d → ℕ) : T * weightProj w = weightProj w * T := by
  have hzero : ∀ f g : Fin n → Fin d, fillContent f ≠ fillContent g → T f g = 0 := by
    intro f g hfg
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hfg
    set β : Fin d → ℂ := Function.update (fun _ => 1) j 2
    have hβ : ∀ h : Fin n → Fin d, ∏ i, β (h i) = (2 : ℂ) ^ fillContent h j := by
      intro h
      rw [prod_eq_prod_pow_fillContent, Finset.prod_eq_single j]
      · simp [β]
      · intro k _ hk
        simp [β, Function.update_of_ne hk]
      · simp
    have h := congrFun (congrFun (hT (diagonal β)) f) g
    rw [tensorMat_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, hβ, hβ] at h
    have h2 : (2 : ℂ) ^ fillContent f j ≠ 2 ^ fillContent g j := by
      intro h2
      apply hj
      have h3 : ((2 ^ fillContent f j : ℕ) : ℂ) = ((2 ^ fillContent g j : ℕ) : ℂ) := by
        push_cast
        exact h2
      exact Nat.pow_right_injective le_rfl (Nat.cast_injective h3)
    have h4 : T f g * (2 ^ fillContent f j - 2 ^ fillContent g j) = 0 := by
      rw [mul_sub, mul_comm (T f g), h]
      ring
    exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h2)
  ext f g
  simp only [weightProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hfg : fillContent f = fillContent g
  · rw [hfg]
    ring
  · rw [hzero f g hfg]
    ring

/-- `T(p_p) T(a_p) = |R_p| T(p_p)` for the row symmetrizer `a_p`. -/
theorem tensorAction_youngIdempotent_mul_rowSym (p : Nat.Partition n) :
    tensorAction (d := d) (youngIdempotent p) * tensorAction (YoungTab.rowSym (tabCell p)) =
      (#(YoungTab.rowStab (tabCell p)) : ℂ) • tensorAction (d := d) (youngIdempotent p) := by
  rw [← map_mul, ← map_smul]
  congr 1
  have h : YoungTab.ysym (tabCell p) * YoungTab.rowSym (tabCell p) =
      (#(YoungTab.rowStab (tabCell p)) : ℂ) • YoungTab.ysym (tabCell p) := by
    rw [YoungTab.rowSym, Finset.mul_sum,
      Finset.sum_congr rfl fun r hr => YoungTab.ysym_mul_single (tabCell p) hr,
      Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [youngIdempotent, smul_mul_assoc, youngSymmetrizer_eq_ysym, h, smul_comm]

/-- Polarization at the highest-weight filling: if `∑_h φ h (M^{⊗ n})_{h, f₀} = 0` for every `M`,
then `∑_{σ ∈ R_p} φ (g ∘ σ) = 0` for every `g`. -/
theorem sum_rowStab_comp_eq_zero (p : Nat.Partition n)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (φ : (Fin n → Fin d) → ℂ)
    (hφ : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      ∑ h, φ h * tensorMat (fun _ : Fin n => M) h (hwFill p d hcol) = 0)
    (g : Fin n → Fin d) : ∑ σ ∈ YoungTab.rowStab (tabCell p), φ (g ∘ σ) = 0 := by
  set f0 := hwFill p d hcol
  set Y : Fin n → Matrix (Fin d) (Fin d) ℂ := fun i => Matrix.single (g i) (f0 i) 1
  have hmem : ∀ σ : Perm (Fin n), σ ∈ YoungTab.rowStab (tabCell p) ↔ ∀ k, f0 (σ k) = f0 k := by
    intro σ
    rw [YoungTab.mem_rowStab]
    refine forall_congr' fun k => ?_
    rw [Fin.ext_iff, hwFill_val, hwFill_val]
  have hσ : ∀ σ : Perm (Fin n), ∑ h, φ h * tensorMat (fun k => Y (σ k)) h f0 =
      if σ ∈ YoungTab.rowStab (tabCell p) then φ (g ∘ σ) else 0 := by
    intro σ
    have hprod : ∀ h, tensorMat (fun k => Y (σ k)) h f0 =
        if h = g ∘ σ ∧ σ ∈ YoungTab.rowStab (tabCell p) then 1 else 0 := by
      intro h
      simp only [tensorMat, Y, Matrix.single_apply]
      rw [Finset.prod_boole]
      have hiff : (∀ k ∈ (Finset.univ : Finset (Fin n)), g (σ k) = h k ∧ f0 (σ k) = f0 k) ↔
          (h = g ∘ σ ∧ σ ∈ YoungTab.rowStab (tabCell p)) := by
        rw [hmem, funext_iff]
        simp only [Finset.mem_univ, true_imp_iff, ← forall_and, Function.comp_apply]
        exact forall_congr' fun k => by rw [eq_comm (a := g (σ k))]
      by_cases hc : h = g ∘ σ ∧ σ ∈ YoungTab.rowStab (tabCell p)
      · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h' => hc (hiff.1 h')), ite_eq_right hc]
    simp_rw [hprod, mul_ite, mul_one, mul_zero]
    split_ifs with hs
    · simp [hs]
    · simp [hs]
  have hIE := congrArg (fun Z : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ => ∑ h, φ h * Z h f0)
    (sum_neg_one_pow_tensorMat_sum Y)
  have hL : ∑ h, φ h * (∑ S : Finset (Fin n),
      (-1 : ℂ) ^ (n - S.card) • tensorMat (fun _ : Fin n => ∑ i ∈ S, Y i)) h f0 = 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun S _ => ?_
    simp_rw [mul_left_comm (φ _)]
    rw [← Finset.mul_sum, hφ, mul_zero]
  have hR : ∑ h, φ h * (∑ σ : Perm (Fin n), tensorMat (fun k => Y (σ k))) h f0 =
      ∑ σ ∈ YoungTab.rowStab (tabCell p), φ (g ∘ σ) := by
    calc _ = ∑ σ : Perm (Fin n), ∑ h, φ h * tensorMat (fun k => Y (σ k)) h f0 := by
          simp only [Matrix.sum_apply, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ σ : Perm (Fin n), if σ ∈ YoungTab.rowStab (tabCell p) then φ (g ∘ σ) else 0 :=
          Finset.sum_congr rfl fun σ _ => hσ σ
      _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [← hR, ← hIE]
  exact hL

/-- If `∑_h N f h (M^{⊗ n}) h f₀ = 0` for every `f` and `M`, then `N` kills the row
symmetrizer. -/
theorem mul_tensorAction_rowSym_eq_zero (p : Nat.Partition n)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d)
    (N : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hN : ∀ f (M : Matrix (Fin d) (Fin d) ℂ),
      ∑ h, N f h * tensorMat (fun _ : Fin n => M) h (hwFill p d hcol) = 0) :
    N * tensorAction (YoungTab.rowSym (tabCell p)) = 0 := by
  ext f g
  rw [Matrix.zero_apply, YoungTab.rowSym, map_sum, Matrix.mul_sum, Matrix.sum_apply]
  simp only [tensorAction_single, one_smul, mul_permTensorMat_apply]
  rw [← sum_rowStab_comp_eq_zero p hcol (N f) (hN f) g]
  exact Finset.sum_nbij' (· ⁻¹) (· ⁻¹) (fun σ hσ => YoungTab.inv_mem_rowStab _ hσ)
    (fun σ hσ => YoungTab.inv_mem_rowStab _ hσ) (fun σ _ => inv_inv σ) (fun σ _ => inv_inv σ)
    fun σ _ => rfl

/-- **Schur's lemma** for the Haar average `T` of the highest-weight vector: `E T = T` and
`T E = μ E`, where `E = T(p_p)` is the Young idempotent on tensor space. -/
theorem haarGram_hwVec_spec (p : Nat.Partition n)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) :
    tensorAction (d := d) (youngIdempotent p) * haarGram (hwVec p d hcol) =
        haarGram (hwVec p d hcol) ∧
      ∃ μ : ℂ, haarGram (hwVec p d hcol) * tensorAction (d := d) (youngIdempotent p) =
        μ • tensorAction (d := d) (youngIdempotent p) := by
  set E := tensorAction (d := d) (youngIdempotent p) with hEdef
  set v0 := hwVec p d hcol with hv0def
  set f0 := hwFill p d hcol with hf0def
  set T := haarGram v0 with hTdef
  set e : (Fin n → Fin d) → ℂ := Pi.single f0 1 with hedef
  have hEE : E * E = E := by rw [hEdef, ← map_mul, youngIdempotent_mul_self]
  have hcolumn : ∀ (A : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (f : Fin n → Fin d),
      (A *ᵥ e) f = A f f0 := by
    intro A f
    simp [hedef, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hv0 : v0 = E *ᵥ e := by
    funext f
    rw [hcolumn]
    rfl
  have hEX : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      E * tensorMat (fun _ : Fin n => M) = tensorMat (fun _ : Fin n => M) * E :=
    fun M => tensorAction_mul_tensorMat _ M
  have horb : ∀ U, E *ᵥ tensorOrbit v0 U = tensorOrbit v0 U := by
    intro U
    simp only [tensorOrbit, hv0, mulVec_mulVec]
    rw [← Matrix.mul_assoc, hEX, Matrix.mul_assoc, hEE]
  have hET : E * T = T := mul_haarGram_of_mulVec v0 E horb
  have hcommU := tensorMat_mul_haarGram_comm v0
  have hcomm := tensorMat_mul_comm_of_unitary T hcommU
  have hPi := mul_weightProj_comm_of_tensorMat T hcomm (fillContent f0)
  have hPiv : weightProj (fillContent f0) *ᵥ v0 = v0 := by
    rw [hv0def, ← youngWeightMat_mulVec_single_hwFill p d hcol, youngWeightMat, mulVec_mulVec,
      ← Matrix.mul_assoc, ← tensorAction_mul_weightProj_comm, Matrix.mul_assoc,
      weightProj_mul_self]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, T *ᵥ v0 = μ • v0 := by
    obtain ⟨c, hc⟩ := exists_youngWeightMat_mulVec_eq_smul_hwVec p d hcol (T *ᵥ v0)
    refine ⟨c, ?_⟩
    calc T *ᵥ v0 = (E * T * weightProj (fillContent f0)) *ᵥ v0 := by
          rw [← mulVec_mulVec, hPiv, hET]
      _ = (E * weightProj (fillContent f0) * T) *ᵥ v0 := by
          rw [Matrix.mul_assoc, hPi, ← Matrix.mul_assoc]
      _ = youngWeightMat (d := d) p (fillContent (hwFill p d hcol)) *ᵥ (T *ᵥ v0) := by
          rw [youngWeightMat, mulVec_mulVec]
      _ = c • v0 := hc
  refine ⟨hET, μ, ?_⟩
  set R := T - μ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) with hRdef
  have hRv : R *ᵥ v0 = 0 := by
    rw [hRdef, sub_mulVec, hμ, smul_mulVec, one_mulVec, sub_self]
  have hRcomm : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      R * tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ)) =
        tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ)) * R := by
    intro U
    rw [hRdef, sub_mul, mul_sub, hcommU U, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  have hN : ∀ f (M : Matrix (Fin d) (Fin d) ℂ),
      ∑ h, (R * E) f h * tensorMat (fun _ : Fin n => M) h f0 = 0 := by
    intro f M
    have hC : ∀ N : Matrix (Fin d) (Fin d) ℂ,
        ∑ a, ∑ b, Matrix.of (fun a b => if b = f0 then (R * E) f a else 0) a b *
          tensorMat (fun _ : Fin n => N) a b =
        ∑ h, (R * E) f h * tensorMat (fun _ : Fin n => N) h f0 := by
      intro N
      simp only [Matrix.of_apply, ite_mul, zero_mul]
      exact sum_sum_ite_eq_right (fun a b => (R * E) f a * tensorMat (fun _ : Fin n => N) a b) f0
    rw [← hC]
    refine tensorPoly_eq_zero_of_unitary _ (fun U hU => ?_) M
    rw [hC]
    set X := tensorMat (fun _ : Fin n => U)
    have h1 : ∑ h, (R * E) f h * X h f0 = ((R * E * X) *ᵥ e) f := by
      rw [hcolumn, Matrix.mul_apply]
    have h2 : (R * E * X) *ᵥ e = 0 := by
      have hX := hRcomm ⟨U, hU⟩
      have hEX' := hEX U
      simp only at hX
      rw [Matrix.mul_assoc, hEX', ← mulVec_mulVec, ← mulVec_mulVec, ← hv0, mulVec_mulVec, hX,
        ← mulVec_mulVec, hRv, mulVec_zero]
    rw [h1, h2, Pi.zero_apply]
  have hNA := mul_tensorAction_rowSym_eq_zero p hcol (R * E) hN
  rw [Matrix.mul_assoc, tensorAction_youngIdempotent_mul_rowSym, Matrix.mul_smul] at hNA
  have hcard : (#(YoungTab.rowStab (tabCell p)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (YoungTab.one_mem_rowStab _))
  have hRE : R * E = 0 := (smul_eq_zero.1 hNA).resolve_left hcard
  rw [hRdef, sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hRE
  exact hRE

theorem flagMinorProd_one (p : Nat.Partition n)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) : flagMinorProd p d hcol 1 = 1 := by
  unfold flagMinorProd
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Matrix.submatrix_one _ (Fin.castLE_injective _), Matrix.det_one]

/-- **Unitary flag integral, general form**: for every `M`,
`s_p(1^d) ∫ ∏_j det((U^* M U)_{[λ'_j]}) dU = Tr(p_p M^{⊗ n})`. -/
theorem schurPoly_one_mul_integral_flagMinorProd (p : Nat.Partition n)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) :
    ((schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) *
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          flagMinorProd p d hcol
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * M * (U : Matrix (Fin d) (Fin d) ℂ))
          ∂(unitaryHaar d) =
      Matrix.trace
        (tensorAction (d := d) (youngIdempotent p) * tensorMat (fun _ : Fin n => M)) := by
  obtain ⟨hET, μ, hTE⟩ := haarGram_hwVec_spec p hcol
  set E := tensorAction (d := d) (youngIdempotent p)
  set v0 := hwVec p d hcol
  set T := haarGram v0
  have htr : ∀ Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ, E * Y = Y * E →
      Matrix.trace (T * Y) = μ * Matrix.trace (E * Y) := by
    intro Y hY
    calc Matrix.trace (T * Y) = Matrix.trace (E * T * Y) := by rw [hET]
      _ = Matrix.trace (T * Y * E) := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace (T * E * Y) := by rw [Matrix.mul_assoc, ← hY, ← Matrix.mul_assoc]
      _ = μ * Matrix.trace (E * Y) := by rw [hTE, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hint : ∀ N : Matrix (Fin d) (Fin d) ℂ,
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          flagMinorProd p d hcol
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * N * (U : Matrix (Fin d) (Fin d) ℂ))
          ∂(unitaryHaar d) =
        (hwConst p)⁻¹ * Matrix.trace (tensorMat (fun _ : Fin n => N) * T) := by
    intro N
    have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        flagMinorProd p d hcol
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * N * (U : Matrix (Fin d) (Fin d) ℂ)) =
          (hwConst p)⁻¹ *
            (star (tensorOrbit v0 U) ⬝ᵥ (tensorMat (fun _ : Fin n => N) *ᵥ tensorOrbit v0 U)) := by
      intro U
      rw [eq_inv_mul_iff_mul_eq₀ (hwConst_ne_zero p), ← star_hwVec_dotProduct_tensorMat_mulVec,
        ← tensorMat_mul (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * N), ← tensorMat_mul,
        tensorMat_conjTranspose, tensorOrbit, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        mulVec_mulVec, Matrix.mul_assoc]
    simp_rw [hpt]
    rw [integral_const_mul, integral_star_dotProduct_mulVec]
  have hE1 : E * 1 = 1 * E := by rw [Matrix.mul_one, Matrix.one_mul]
  have hone := hint 1
  simp only [Matrix.mul_one, Matrix.UnitaryGroup.star_mul_self, ← Matrix.star_eq_conjTranspose,
    flagMinorProd_one, integral_const] at hone
  rw [tensorMat_one, Matrix.one_mul, ← Matrix.mul_one T, htr 1 hE1, Matrix.mul_one,
    trace_tensorAction_youngIdempotent] at hone
  rw [hint M, Matrix.trace_mul_comm, htr _ (tensorAction_mul_tensorMat _ M)]
  simp only [probReal_univ, one_smul] at hone
  calc _ = ((schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) *
        ((hwConst p)⁻¹ * μ) * Matrix.trace (E * tensorMat (fun _ : Fin n => M)) := by ring
    _ = _ := by
      rw [show ((schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) *
          ((hwConst p)⁻¹ * μ) = 1 by linear_combination -hone, one_mul]

end Assembly


/-! ### The main theorems -/

section Main

open scoped ComplexOrder

theorem continuous_flagMinorProd (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) : Continuous (flagMinorProd p d hcol) := by
  unfold flagMinorProd
  exact continuous_finsetProd _ fun j _ => (continuous_id.matrix_submatrix _ _).matrix_det

theorem integrable_flagMinorProd_conj (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      flagMinorProd p d hcol
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * M * (U : Matrix (Fin d) (Fin d) ℂ)))
      (unitaryHaar d) :=
  integrable_of_continuous_unitary ((continuous_flagMinorProd p d hcol).comp
    ((continuous_subtypeVal.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_subtypeVal))

/-- Conjugating a partial Gram sum conjugates its vectors. -/
theorem conjTranspose_mul_colGramSum_mul {d : ℕ} (V : Matrix (Fin d) (Fin n) ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (T : Finset (Fin n)) :
    Uᴴ * colGramSum V T * U = colGramSum (Uᴴ * V) T := by
  simp only [colGramSum, Finset.mul_sum, Finset.sum_mul, mul_vecMulVec, vecMulVec_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : Uᴴ *ᵥ (fun a => V a i) = fun a => (Uᴴ * V) a i := by
    funext a
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hy : (fun a => star (V a i)) ᵥ* U = star (Uᴴ *ᵥ fun a => V a i) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
    rfl
  rw [hy, hx]
  rfl

/-- **Unitary flag integral**: for a Hermitian `M` with eigenvalues `α`,
`s_p(α) = s_p(1^d) ∫_{U(d)} ∏_j det((U^* M U)_{[λ'_j]}) dU`. -/
theorem schurPoly_eq_unitaryHaar_flagMinorProd (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : M.IsHermitian) :
    ((schurPoly (YoungDiagram.ofPartition p) hM.eigenvalues : ℝ) : ℂ) =
      ((schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) *
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          flagMinorProd p d hcol
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * M * (U : Matrix (Fin d) (Fin d) ℂ))
          ∂(unitaryHaar d) := by
  rw [schurPoly_one_mul_integral_flagMinorProd p hcol M,
    trace_youngIdempotent_mul_tensorMat_eq_schurPoly hM]

/-- **Flag integral for the normalized immanant**: for the Gram matrix `A = V^* V`,
`(f^p I_p(A)).re = s_p(1^d) ∫_{U(d)} ∑_{(S_j) covering} ∏_j |det (U^* V)_{[λ'_j], S_j}|² dU`. -/
theorem flag_integral_normImmanant (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (V : Matrix (Fin d) (Fin n) ℂ) :
    (spechtChar p 1 * normImmanant p (Vᴴ * V)).re =
      schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin d => (1 : ℝ)) *
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          disjointMinorSum p d hcol ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * V)
          ∂(unitaryHaar d) := by
  set s1 := schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin d => (1 : ℝ))
  have h1 : ∀ T : Finset (Fin n), Matrix.trace (tensorAction (d := d) (youngIdempotent p) *
      tensorMat (fun _ : Fin n => colGramSum V T)) =
        (s1 : ℂ) * ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          flagMinorProd p d hcol (colGramSum ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * V) T)
          ∂(unitaryHaar d) := by
    intro T
    rw [← schurPoly_one_mul_integral_flagMinorProd p hcol]
    simp_rw [conjTranspose_mul_colGramSum_mul]
    rfl
  have hint : ∀ T : Finset (Fin n), Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (-1 : ℂ) ^ (n - T.card) *
        flagMinorProd p d hcol (colGramSum ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * V) T))
      (unitaryHaar d) := by
    intro T
    refine ((integrable_flagMinorProd_conj p d hcol (colGramSum V T)).const_mul
      ((-1 : ℂ) ^ (n - T.card))).congr ?_
    exact Filter.Eventually.of_forall fun U => by
      simp only [conjTranspose_mul_colGramSum_mul]
  rw [spechtChar_one_mul_normImmanant_eq_sum_subset (d := d) p V]
  simp_rw [h1]
  have h2 : ∑ T : Finset (Fin n), (-1 : ℂ) ^ (n - T.card) * ((s1 : ℂ) *
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        flagMinorProd p d hcol (colGramSum ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * V) T)
        ∂(unitaryHaar d)) =
      ((s1 * ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        disjointMinorSum p d hcol ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * V) ∂(unitaryHaar d) : ℝ) :
          ℂ) := by
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    simp_rw [← sum_neg_one_pow_flagMinorProd_colGramSum]
    rw [integral_finsetSum _ fun T _ => hint T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [integral_const_mul]
    ring
  rw [h2, Complex.ofReal_re]

/-- The flag integral for `V V^*`, whose nonzero eigenvalues are those of the Gram matrix
`V^* V`: `s_p(α(V V^*)) = s_p(1^d) ∫_{U(d)} Re ∏_j det((U^* V V^* U)_{[λ'_j]}) dU`. -/
theorem schurPoly_mul_conjTranspose_eq_integral (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (V : Matrix (Fin d) (Fin n) ℂ) :
    schurPoly (YoungDiagram.ofPartition p)
        (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian.eigenvalues =
      schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin d => (1 : ℝ)) *
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          (flagMinorProd p d hcol
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (V * Vᴴ) * (U : Matrix (Fin d) (Fin d) ℂ))).re
          ∂(unitaryHaar d) := by
  have h := congrArg Complex.re (schurPoly_eq_unitaryHaar_flagMinorProd p d hcol (V * Vᴴ)
    (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  rw [h]
  congr 1
  exact (integral_re (integrable_flagMinorProd_conj p d hcol (V * Vᴴ))).symm

end Main

end Lieb
