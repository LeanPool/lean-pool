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

public import LeanPool.SumOfSquares.Toolkit.Inequalities.Determinant.Grade

/-!
# The inequalities of Hadamard, Fischer, and Koteljanskii

For a matrix `A = (X (i, j))` of indeterminates, with rows indexed by `ι` and columns by `κ`, let
`G = A Aᵀ` be its Gram matrix (`SoS.Gram.mat`) and `D_S = det G_{S,S}` its principal minors
(`SoS.Gram.det`), for `S ⊆ ι`.

* **Koteljanskii's inequality** (`SoS.Derives.koteljanskii`):
  `D_S D_T ≥ D_{S ∪ T} D_{S ∩ T}`, from no hypotheses, in degree `2 (|S| + |T|)` and size
  `2 (|S| + |T|)! N^{|S| + |T|}`, `N = |κ|`. For disjoint `S`, `T` it is **Fischer's inequality**
  `D_S D_T ≥ D_{S ∪ T}`.
* **Hadamard's inequality** (`SoS.Derives.hadamard`): `∏ᵢ G_{ii} ≥ det G`, from no hypotheses, in
  degree `2 |ι|` and size `(|ι|! + 1) N^{|ι|}`. For a square matrix, `det G = det(A)²`, so it is
  `det(A)² ≤ ∏ᵢ ‖aᵢ‖²`.
* **The Gram determinant is nonnegative** (`SoS.Derives.gram_det_nonneg`): `det G ≥ 0`, from no
  hypotheses, in degree `2 |ι|` and size `|ι|! N^{|ι|}`, since `det G = ∑_I det(A_{·,I})²`
  (Cauchy–Binet). For two rows it is the Cauchy–Schwarz inequality.

**Proof.** With `α`, `β` the blades of the rows in `S` and in `T`, listed as the common rows `U`
followed by the others (`SoS.Clifford.blade`), `‖α β‖² = D_S D_T` (the blade norm identity and
Cauchy–Binet), the components of `α β` of grade above `d = |S △ T|` vanish, and the component of
grade `d` has squared norm `D_{S ∩ T} D_{S ∪ T}` (`SoS.Clifford.sum_sq_mul_blade_append`). So
`D_S D_T - D_{S ∪ T} D_{S ∩ T} = ∑_{|L| < d} (α β)_L²`, a sum of squares in degree
`2 (|S| + |T|)`. Hadamard's inequality follows by induction on the rows: with `S' = S ∪ {a}`,
`∏_{i ∈ S'} G_{ii} - D_{S'} = G_{aa} (∏_{i ∈ S} G_{ii} - D_S) + (D_{{a}} D_S - D_{S'})`, the second
term being Fischer's inequality.

## References

* [J. Hadamard, *Résolution d'une question relative aux déterminants*][Had93]
* [E. Fischer, *Über den Hadamardschen Determinantensatz*][Fis08]
* [D. M. Koteljanskii_breve, *The theory of nonnegative and oscillating matrices*][Kot63]
* [R. A. Horn and C. R. Johnson, *Matrix analysis*, 2nd edition][HJ13]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

open scoped Nat

namespace Gram

variable (ι : Type*) {ι' : Type*} (κ : Type*) [Fintype κ]

/-- The **Gram matrix** `G = A Aᵀ`, `G_{ii'} = ∑ⱼ A_{ij} A_{i'j}`, of the matrix `A = (X (i, j))`
of indeterminates. -/
noncomputable def mat : Matrix ι ι (MvPolynomial (ι × κ) ℝ) :=
  Matrix.of fun i i' ↦ ∑ j, X (i, j) * X (i', j)

/-- The principal minor `D_S = det G_{S,S}` of the Gram matrix. -/
noncomputable def det [DecidableEq ι'] (S : Finset ι') : MvPolynomial (ι' × κ) ℝ :=
  ((mat ι' κ).submatrix ((↑) : S → ι') ((↑) : S → ι')).det

end Gram

namespace Gram

variable {ι κ : Type*} [Fintype κ]

/-! ### Degree and size -/

private theorem totalDegree_mat_le (i i' : ι) : (mat ι κ i i').totalDegree ≤ 2 := by
  rw [mat, Matrix.of_apply]
  exact totalDegree_finsetSum_le fun j _ ↦
    totalDegree_mul_le_of_le (totalDegree_X _).le (totalDegree_X _).le

private theorem coeffNorm1_mat_le (i i' : ι) : coeffNorm1 (mat ι κ i i') ≤ Fintype.card κ := by
  rw [mat, Matrix.of_apply]
  exact (coeffNorm1_sum_le_card_mul univ _ fun j _ ↦
    ((coeffNorm1_X_mul _ _).trans (coeffNorm1_X _)).le).trans_eq (by rw [card_univ, mul_one])

private theorem totalDegree_det_le [DecidableEq ι] (S : Finset ι) :
    (det κ S).totalDegree ≤ 2 * #S := by
  have := totalDegree_det_le_of_le ((mat ι κ).submatrix ((↑) : S → ι) (↑))
    fun i j ↦ totalDegree_mat_le (κ := κ) (i : ι) j
  rwa [Fintype.card_coe, mul_comm] at this

private theorem coeffNorm1_det_le [DecidableEq ι] (S : Finset ι) :
    coeffNorm1 (det κ S) ≤ (#S)! * (Fintype.card κ : ℝ) ^ #S := by
  have := coeffNorm1_det_le_of_le ((mat ι κ).submatrix ((↑) : S → ι) (↑))
    fun i j ↦ coeffNorm1_mat_le (κ := κ) (i : ι) j
  rwa [Fintype.card_coe] at this

/-- `a! N^a b! N^b ≤ (a + b)! N^{a + b}`. -/
private theorem factorial_mul_pow_le {N : ℝ} (hN : 0 ≤ N) (a b : ℕ) :
    (a ! * N ^ a) * (b ! * N ^ b) ≤ (a + b)! * N ^ (a + b) := by
  have h : ((a ! * b ! : ℕ) : ℝ) ≤ (a + b)! := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  push_cast at h
  calc (a ! * N ^ a) * (b ! * N ^ b) = (a ! * b ! : ℝ) * N ^ (a + b) := by ring
    _ ≤ _ := by gcongr

/-! ### Principal minors as Gram determinants -/

/-- The row `(X (i, j))ⱼ` of the matrix of indeterminates. -/
private noncomputable def row (i : ι) : κ → MvPolynomial (ι × κ) ℝ := fun j ↦ X (i, j)

/-- `f` lists the elements of `s`, each once. -/
private def Lists (s : Finset ι) {k : ℕ} (f : Fin k → ι) : Prop :=
  Function.Injective f ∧ ∀ i, i ∈ s ↔ ∃ a, f a = i

private theorem lists_equivFin (s : Finset ι) : Lists s fun a ↦ (s.equivFin.symm a : ι) :=
  ⟨Subtype.val_injective.comp s.equivFin.symm.injective, fun i ↦
    ⟨fun hi ↦ ⟨s.equivFin ⟨i, hi⟩, by simp⟩, fun ⟨a, ha⟩ ↦ ha ▸ (s.equivFin.symm a).property⟩⟩

private theorem Lists.append {s t x : Finset ι} {m n : ℕ} {f : Fin m → ι} {g : Fin n → ι}
    (hf : Lists s f) (hg : Lists t g) (hst : Disjoint s t) (hx : ∀ i, i ∈ x ↔ i ∈ s ∨ i ∈ t) :
    Lists x (Fin.append f g) := by
  refine ⟨Fin.append_injective_iff.2 ⟨hf.1, hg.1, fun a b h ↦ disjoint_left.1 hst
    ((hf.2 _).2 ⟨a, rfl⟩) ((hg.2 _).2 ⟨b, h.symm⟩)⟩, fun i ↦ ?_⟩
  rw [hx, hf.2, hg.2]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨Fin.castAdd n a, by simp⟩
    · exact ⟨Fin.natAdd m b, by simp⟩
  · rintro ⟨a, rfl⟩
    induction a using Fin.addCases with
    | left a => exact Or.inl ⟨a, by simp⟩
    | right b => exact Or.inr ⟨b, by simp⟩

private theorem comp_append {α β : Type*} {m n : ℕ} (h : α → β) (f : Fin m → α)
    (g : Fin n → α) : h ∘ Fin.append f g = Fin.append (h ∘ f) (h ∘ g) := by
  funext a
  induction a using Fin.addCases <;> simp

/-- The principal minor on the rows listed by `f` is their Gram determinant. -/
private theorem det_eq_gramDet [DecidableEq ι] {S : Finset ι} {k : ℕ} {f : Fin k → ι}
    (hf : Lists S f) : det κ S = Clifford.gramDet (row ∘ f) := by
  let e : Fin k ≃ S := Equiv.ofBijective (fun a ↦ ⟨f a, (hf.2 _).2 ⟨a, rfl⟩⟩)
    ⟨fun a b h ↦ hf.1 (congrArg Subtype.val h), fun i ↦
      let ⟨a, ha⟩ := (hf.2 i).1 i.property; ⟨a, Subtype.ext ha⟩⟩
  rw [det, ← Matrix.det_submatrix_equiv_self e]
  rfl

private theorem det_empty [DecidableEq ι] : det κ (∅ : Finset ι) = 1 :=
  Matrix.det_isEmpty

private theorem det_singleton [DecidableEq ι] (i : ι) : det κ {i} = mat ι κ i i :=
  Matrix.det_unique _

private theorem det_univ [Fintype ι] [DecidableEq ι] : det κ (univ : Finset ι) = (mat ι κ).det :=
  Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv mem_univ) _

/-! ### The certificates -/

open Clifford in
/-- With `α = U ∧ P` and `β = U ∧ Q`:
`D(U, P) D(U, Q) - D(U, P, Q) D(U) = ∑_{|L| < p + q} (α β)_L²`. -/
private theorem gramDet_sub {R : Type*} [CommRing R] [LinearOrder κ] {r p q : ℕ}
    (U : Fin r → κ → R) (P : Fin p → κ → R) (Q : Fin q → κ → R) :
    gramDet (Fin.append U P) * gramDet (Fin.append U Q) -
        gramDet (Fin.append U (Fin.append P Q)) * gramDet U =
      ∑ L with L.card < p + q, mul (blade (Fin.append U P)) (blade (Fin.append U Q)) L ^ 2 := by
  rw [sub_eq_iff_eq_add, mul_comm (gramDet (Fin.append U (Fin.append P Q))),
    ← normSq_blade (Fin.append U Q), ← normSq_mul_blade, normSq,
    ← sum_filter_add_sum_filter_not univ fun L ↦ L.card < p + q, ← sum_sq_mul_blade_append]
  congr 1
  refine (sum_subset (fun L hL ↦ ?_) fun L hL hL' ↦ ?_).symm
  · simp only [mem_filter, mem_univ, true_and] at hL ⊢
    omega
  · simp only [mem_filter, mem_univ, true_and] at hL hL'
    rw [mul_blade_append_eq_zero _ _ _ (by omega), sq, zero_mul]

/-- `D_S D_T - D_{S ∪ T} D_{S ∩ T}` is a sum of squares. -/
private theorem isSumSq_det_mul_det_sub [DecidableEq ι] (S T : Finset ι) :
    IsSumSq (det κ S * det κ T - det κ (S ∪ T) * det κ (S ∩ T)) := by
  let : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  have hu := lists_equivFin (S ∩ T)
  have hp := lists_equivFin (S \ T)
  have hq := lists_equivFin (T \ S)
  have hS := hu.append hp (x := S) (disjoint_left.2 fun i hi hi' ↦ by simp_all) fun i ↦ by
    simp only [mem_inter, mem_sdiff]; tauto
  have hT := hu.append hq (x := T) (disjoint_left.2 fun i hi hi' ↦ by simp_all) fun i ↦ by
    simp only [mem_inter, mem_sdiff]; tauto
  have hpq := hp.append hq (x := S \ T ∪ T \ S) (disjoint_left.2 fun i hi hi' ↦ by simp_all)
    fun i ↦ mem_union
  have hST := hu.append hpq (x := S ∪ T) (disjoint_left.2 fun i hi hi' ↦ by simp_all)
    fun i ↦ by simp only [mem_inter, mem_sdiff, mem_union]; tauto
  rw [det_eq_gramDet hS, det_eq_gramDet hT, det_eq_gramDet hST, det_eq_gramDet hu]
  simp only [comp_append]
  rw [gramDet_sub]
  exact IsSumSq.sum_sq _ _

/-- `D_S` is a sum of squares: the squared maximal minors of the rows in `S` (Cauchy–Binet). -/
private theorem isSumSq_det [DecidableEq ι] (S : Finset ι) : IsSumSq (det κ S) := by
  let : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  rw [det_eq_gramDet (lists_equivFin S), ← Clifford.normSq_blade, Clifford.normSq]
  exact IsSumSq.sum_sq _ _

/-- `∏_{i ∈ S} G_{ii} - D_S` is a sum of squares. -/
private theorem isSumSq_prod_sub_det [DecidableEq ι] (S : Finset ι) :
    IsSumSq (∏ i ∈ S, mat ι κ i i - det κ S) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty, det_empty, sub_self]; exact IsSumSq.zero
  | insert a S ha ih =>
    have h := isSumSq_det_mul_det_sub (κ := κ) {a} S
    rw [← insert_eq, singleton_inter_of_notMem ha, det_empty, mul_one, det_singleton] at h
    have hG : IsSumSq (mat ι κ a a) := by
      rw [mat, Matrix.of_apply]
      exact IsSumSq.sum_mul_self _ _
    rw [prod_insert ha]
    convert (hG.mul ih).add h using 1
    ring

end Gram

namespace Derives

variable {ι κ : Type*} [Fintype κ]

/-- **Koteljanskii's inequality** for Gram matrices: `D_S D_T ≥ D_{S ∪ T} D_{S ∩ T}` for the
principal minors `D_S = det G_{S,S}` of the Gram matrix `G = A Aᵀ` of a matrix `A` of
indeterminates, from no hypotheses, in degree `2 (|S| + |T|)` and size
`2 (|S| + |T|)! N^{|S| + |T|}`, `N = |κ|`. For disjoint `S` and `T` it is Fischer's
inequality.

Extends Koteljanskii's inequality for positive definite matrices [HJ13, Theorem 7.8.9] and, for
disjoint `S` and `T`, Fischer's inequality [Fis08, Satz III] (neither an SoS proof): an explicit sum
of squares in the matrix entries. Koteljanskii [Kot63] proves it for matrices with nonnegative
entries and minors, with ordered index blocks. -/
theorem koteljanskii [DecidableEq ι] (S T : Finset ι) :
    Derives (∅ : System (ι × κ)) (2 * (S.card + T.card)) 0
      (2 * ((S.card + T.card)! : ℝ) * (Fintype.card κ : ℝ) ^ (S.card + T.card))
      (Gram.det κ S * Gram.det κ T - Gram.det κ (S ∪ T) * Gram.det κ (S ∩ T)) := by
  have hc := card_union_add_card_inter S T
  refine Derives.of_isSumSq _ (Gram.isSumSq_det_mul_det_sub S T) ?_ ?_
  · refine (totalDegree_sub_le_of_le
      (totalDegree_mul_le_of_le (Gram.totalDegree_det_le S) (Gram.totalDegree_det_le T))
      (totalDegree_mul_le_of_le (Gram.totalDegree_det_le _) (Gram.totalDegree_det_le _))).trans
      (max_le (by omega) (by omega))
  · have h₁ := Gram.factorial_mul_pow_le (Nat.cast_nonneg (Fintype.card κ)) #S #T
    have h₂ := Gram.factorial_mul_pow_le (Nat.cast_nonneg (Fintype.card κ)) #(S ∪ T) #(S ∩ T)
    rw [hc] at h₂
    refine (coeffNorm1_sub_le_of_le
      (coeffNorm1_mul_le_of_le (Gram.coeffNorm1_det_le S) (Gram.coeffNorm1_det_le T))
      (coeffNorm1_mul_le_of_le (Gram.coeffNorm1_det_le _) (Gram.coeffNorm1_det_le _))).trans ?_
    linarith

/-- **The Gram determinant is nonnegative**: `det G ≥ 0` for the Gram matrix `G = A Aᵀ` of a
matrix `A` of indeterminates, from no hypotheses, in degree `2 |ι|` and size `|ι|! N^{|ι|}`,
`N = |κ|`: `det G = ∑_I det(A_{·,I})²` (Cauchy–Binet). For two rows it is the Cauchy–Schwarz
inequality.

Known; for `det G ≥ 0`, `det G` is a sum of squares of minors by the classical Cauchy–Binet
formula, as in [Had93, §2]. -/
theorem gram_det_nonneg [Fintype ι] [DecidableEq ι] :
    Derives (∅ : System (ι × κ)) (2 * Fintype.card ι) 0
      (((Fintype.card ι)! : ℝ) * (Fintype.card κ : ℝ) ^ Fintype.card ι) (Gram.mat ι κ).det := by
  have h := Gram.isSumSq_det (κ := κ) (univ : Finset ι)
  rw [Gram.det_univ] at h
  refine Derives.of_isSumSq _ h ?_
    (coeffNorm1_det_le_of_le _ fun i j ↦ Gram.coeffNorm1_mat_le i j)
  have := totalDegree_det_le_of_le (Gram.mat ι κ) fun i j ↦ Gram.totalDegree_mat_le i j
  omega

/-- **Hadamard's inequality** for Gram matrices: `∏ᵢ G_{ii} ≥ det G` for the Gram matrix
`G = A Aᵀ` of a matrix `A` of indeterminates, from no hypotheses, in degree `2 |ι|` and size
`(|ι|! + 1) N^{|ι|}`, `N = |κ|`.

Extends the real case of [Had93, §4] (not an SoS proof): an explicit sum of squares in the
entries. -/
theorem hadamard [Fintype ι] [DecidableEq ι] :
    Derives (∅ : System (ι × κ)) (2 * Fintype.card ι) 0
      ((((Fintype.card ι)! : ℝ) + 1) * (Fintype.card κ : ℝ) ^ Fintype.card ι)
      (∏ i, Gram.mat ι κ i i - (Gram.mat ι κ).det) := by
  have h := Gram.isSumSq_prod_sub_det (κ := κ) (univ : Finset ι)
  rw [Gram.det_univ] at h
  refine Derives.of_isSumSq _ h ?_ ?_
  · refine (totalDegree_sub_le_of_le
      (totalDegree_prod_le_of_le univ fun i _ ↦ Gram.totalDegree_mat_le i i)
      (totalDegree_det_le_of_le _ fun i j ↦ Gram.totalDegree_mat_le i j)).trans ?_
    rw [card_univ]
    exact max_le (by omega) (by omega)
  · have hp : coeffNorm1 (∏ i, Gram.mat ι κ i i) ≤ (Fintype.card κ : ℝ) ^ Fintype.card ι :=
      ((coeffNorm1_prod_le _ _).trans (prod_le_prod₀ (fun i _ ↦ coeffNorm1_nonneg _)
        fun i _ ↦ Gram.coeffNorm1_mat_le i i)).trans_eq (by rw [prod_const, card_univ])
    refine (coeffNorm1_sub_le_of_le hp
      (coeffNorm1_det_le_of_le _ fun i j ↦ Gram.coeffNorm1_mat_le i j)).trans_eq ?_
    ring

end Derives

end SoS
