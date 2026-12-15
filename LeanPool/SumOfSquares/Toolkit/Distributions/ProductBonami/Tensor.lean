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

public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Basic
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Size
public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentComparison

/-!
# Tensorization of the product Bonami bound

If every coordinate has a one-coordinate certificate, that is,
`∏_j (a_j² + c b_j²) - M_i[∏_j (a_j + z b_j)²]` is a sum of squares in the indeterminates
`a, b` (`SoS.ProductBonami.oneExpect`), then the independent coordinates satisfy the product
Bonami bound with constant `c` (`SoS.ProductBonami.bonamiBound_of_isSumSq`).

**Proof**, by induction on a set `D` of coordinates containing the variables of all `F_j`.
Adding `e`, `F_j = A_j + x_e B_j` with the multilinear `B_j = ∂_e F_j` and `A_j = F_j - x_e B_j`
not involving `x_e` (`MvPolynomial.exists_eq_add_X_mul`). By independence,
`E[∏_j F_j²] = E[M_e(A, B)]`. The certificate, of degree `2s`, is
`∑_k q_k(a, b)²` with `deg q_k ≤ s`, and `q_k(A, B)` has degree at most `s` in each variable, so
`E[q_k(A, B)²]` is a sum of squares (`SoS.isSumSq_indepExpect_sq`). Hence
`E[∏_j F_j²] ≤ E[∏_j (A_j² + c B_j²)] = ∑_J c^{|J|} E[∏_{j ∉ J} A_j² ∏_{j ∈ J} B_j²]`, and the
induction hypothesis bounds it by `∏_j (W_c(A_j) + c W_c(B_j)) = ∏_j W_c(F_j)`
(`SoS.weightedSqNorm_add_X_mul`).
-/

@[expose] public section

namespace SoS

namespace ProductBonami

open MvPolynomial Finset

variable {ι σ : Type*}

/-! ### Independence -/

/-- **Independence** for one coordinate: `E[∏_j (A_j + x_e B_j)²] = E[M_e(A, B)]` for `A_j`, `B_j`
not involving `x_e`. -/
private theorem indepExpect_prod_add_X_mul_sq [Fintype ι] {s : ℕ} {m : ι → ℕ → ℝ} {e : ι}
    (h0 : m e 0 = 1) {A B : Fin s → MvPolynomial ι (MvPolynomial σ ℝ)}
    (hA : ∀ j, ∀ β ∈ (A j).support, β e = 0) (hB : ∀ j, ∀ β ∈ (B j).support, β e = 0) :
    indepExpect m (∏ j, (A j + X e * B j) ^ 2) = indepExpect m (oneExpect (m e) A B) := by
  have hv : ∀ U, degreeOf e (mixProd A B U) = 0 := fun U ↦ Nat.le_zero.1 <|
    (degreeOf_prod_le _ _ _).trans_eq <| sum_eq_zero fun j _ ↦ by
      split_ifs
      · exact degreeOf_eq_zero_iff.2 (hB j)
      · exact degreeOf_eq_zero_iff.2 (hA j)
  have hW : ∀ I J, ∀ β ∈ (mixProd A B I * mixProd A B J).support, β e = 0 := fun I J β hβ ↦
    Nat.le_zero.1 ((le_degreeOf_of_mem_support e hβ).trans
      ((degreeOf_mul_le _ _ _).trans_eq (by rw [hv, hv])))
  rw [prod_add_mul_sq, oneExpect, indepExpect_sum, indepExpect_sum]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [indepExpect_sum, indepExpect_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [indepExpect_smul, indepExpect_smul, indepExpect_X_pow_mul h0 (hW _ _), smul_smul]

/-! ### The one-coordinate certificate at `a = A`, `b = B` -/

/-- The one-coordinate certificate has degree at most `2s`. -/
private theorem totalDegree_local_le {s : ℕ} (μ : ℕ → ℝ) (c : ℝ) :
    (∏ j : Fin s, ((X (Sum.inl j) : MvPolynomial (Fin s ⊕ Fin s) ℝ) ^ 2 +
      c • X (Sum.inr j) ^ 2) -
        oneExpect μ (fun j ↦ X (Sum.inl j)) fun j ↦ X (Sum.inr j)).totalDegree ≤ 2 * s := by
  have hv : ∀ U : Finset (Fin s), (mixProd (fun j ↦ (X (Sum.inl j) :
      MvPolynomial (Fin s ⊕ Fin s) ℝ)) (fun j ↦ X (Sum.inr j)) U).totalDegree ≤ s := fun U ↦
    (totalDegree_prod_le_of_le univ (d := 1) fun j _ ↦ by
      split_ifs <;> exact (totalDegree_X _).le).trans_eq (by simp)
  refine (totalDegree_sub_le_of_le (m := 2 * s) ?_ ?_).trans_eq (max_self _)
  · refine (totalDegree_prod_le_of_le univ (d := 2) fun j _ ↦ ?_).trans_eq (by simp [mul_comm])
    exact (totalDegree_add_le_of_le (totalDegree_X_pow _ 2).le
      ((totalDegree_smul_le _ _).trans (totalDegree_X_pow _ 2).le)).trans_eq (max_self 2)
  · exact totalDegree_finsetSum_le fun I _ ↦ totalDegree_finsetSum_le fun S _ ↦
      (totalDegree_smul_le _ _).trans ((totalDegree_mul_le_of_le (hv I) (hv _)).trans_eq
        (two_mul s).symm)

/-! ### Tensorization -/

/-- The product Bonami bound for the multilinear `F_j` whose variables lie in `D`. -/
private def BonamiOn [Fintype ι] (σ : Type*) (m : ι → ℕ → ℝ) (s : ℕ) (c : ℝ)
    (D : Finset ι) : Prop :=
  ∀ F : Fin s → MvPolynomial ι (MvPolynomial σ ℝ), (∀ j, ∀ β ∈ (F j).support, ∀ i, β i ≤ 1) →
    (∀ j, ∀ β ∈ (F j).support, ∀ i ∉ D, β i = 0) →
    IsSumSq (∏ j, weightedSqNorm c (F j) - indepExpect m (∏ j, F j ^ 2))

/-- No variables: `∏_j W_c(F_j) = E[∏_j F_j²]` for constants `F_j`. -/
private theorem bonamiOn_empty [Fintype ι] {m : ι → ℕ → ℝ} {s : ℕ} (c : ℝ)
    (h0 : ∀ i, m i 0 = 1) : BonamiOn σ m s c ∅ := by
  intro F _ hD
  have hz : ∀ j, ∀ β ∈ (F j).support, β = 0 := fun j β hβ ↦
    Finsupp.ext fun i ↦ hD j β hβ i (notMem_empty i)
  have hF : ∀ j, F j = C ((F j).coeff 0) := fun j ↦ by
    classical
    refine MvPolynomial.ext _ _ fun β ↦ ?_
    rw [coeff_C]
    split_ifs with h
    · rw [h]
    · exact notMem_support_iff.1 fun hβ ↦ h (hz j β hβ).symm
  have hW : ∀ j, weightedSqNorm c (F j) = (F j).coeff 0 ^ 2 := fun j ↦ by
    rw [weightedSqNorm_eq_of_support_subset c fun β hβ ↦ mem_singleton.2 (hz j β hβ),
      sum_singleton, map_zero, pow_zero, C_1, one_mul]
  have hP : ∏ j, F j ^ 2 = C (∏ j, (F j).coeff 0 ^ 2) := by
    rw [map_prod]
    exact prod_congr rfl fun j _ ↦ by rw [map_pow, ← hF j]
  rw [prod_congr rfl fun j _ ↦ hW j, hP, indepExpect_eq_momentExpect, momentExpect_C]
  simp [h0]

/-- `E[∑_k q_k(A, B)²]` is a sum of squares for `q_k` of degree at most `s`, at multilinear
`A`, `B`. -/
private theorem isSumSq_indepExpect_list_sum [Fintype ι] {m : ι → ℕ → ℝ} {s : ℕ} {τ : Type*}
    (hpos : ∀ i, IsPosMoment (m i) s) {ψ : τ → MvPolynomial ι (MvPolynomial σ ℝ)}
    (hψ : ∀ k i, degreeOf i (ψ k) ≤ 1) {L : List (MvPolynomial τ ℝ)}
    (hL : ∀ q ∈ L, q.totalDegree ≤ s) :
    IsSumSq (indepExpect m ((L.map fun q ↦ aeval ψ q * aeval ψ q).sum)) := by
  induction L with
  | nil => simp [indepExpect]
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, indepExpect_eq_momentExpect, momentExpect_add,
      ← indepExpect_eq_momentExpect, ← indepExpect_eq_momentExpect, ← sq]
    refine (isSumSq_indepExpect_sq hpos fun β hβ i ↦ ?_).add
      (ih fun p hp ↦ hL p (List.mem_cons_of_mem _ hp))
    exact (le_degreeOf_of_mem_support i hβ).trans
      ((degreeOf_aeval_le (hψ · i) q).trans (hL q List.mem_cons_self))

/-- The one-coordinate certificate at `a = A`, `b = B`:
`M_e(A, B) = ∏_j (A_j² + c B_j²) - ∑_k q_k(A, B)²` with `deg q_k ≤ s`. -/
private theorem exists_oneExpect_eq {m : ι → ℕ → ℝ} {s : ℕ} {c : ℝ} {e : ι}
    (hloc : IsSumSq (∏ j : Fin s, ((X (Sum.inl j) : MvPolynomial (Fin s ⊕ Fin s) ℝ) ^ 2 +
      c • X (Sum.inr j) ^ 2) - oneExpect (m e) (fun j ↦ X (Sum.inl j)) fun j ↦ X (Sum.inr j)))
    (A B : Fin s → MvPolynomial ι (MvPolynomial σ ℝ)) :
    ∃ L : List (MvPolynomial (Fin s ⊕ Fin s) ℝ), (∀ q ∈ L, q.totalDegree ≤ s) ∧
      oneExpect (m e) A B = ∏ j, (A j ^ 2 + c • B j ^ 2) -
        (L.map fun q ↦ aeval (Sum.elim A B) q * aeval (Sum.elim A B) q).sum := by
  obtain ⟨L, hL, hLd⟩ :=
    IsSumSq.exists_list_of_totalDegree_le hloc (totalDegree_local_le (m e) c)
  refine ⟨L, fun q hq ↦ by have := hLd q hq; omega, ?_⟩
  have h := congrArg (aeval (Sum.elim A B)) hL
  simp only [map_sub, map_prod, map_add, map_pow, map_smul, aeval_X, Sum.elim_inl, Sum.elim_inr,
    map_oneExpect, map_list_sum, List.map_map, Function.comp_def, map_mul] at h
  rw [← h]
  ring

/-- **The induction step**: adding a coordinate `e` to `D`. -/
private theorem bonamiOn_insert [Fintype ι] [DecidableEq ι] {m : ι → ℕ → ℝ} {s : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h0 : ∀ i, m i 0 = 1) (hpos : ∀ i, IsPosMoment (m i) s)
    (hloc : ∀ i, IsSumSq (∏ j : Fin s, ((X (Sum.inl j) : MvPolynomial (Fin s ⊕ Fin s) ℝ) ^ 2 +
      c • X (Sum.inr j) ^ 2) - oneExpect (m i) (fun j ↦ X (Sum.inl j)) fun j ↦ X (Sum.inr j)))
    {e : ι} {D : Finset ι} (ih : BonamiOn σ m s c D) : BonamiOn σ m s c (insert e D) := by
  classical
  intro F hF hD
  choose A B hAB hA hB using fun j ↦ exists_eq_add_X_mul (p := F j) (e := e) fun β hβ ↦ hF j β hβ e
  have hAm : ∀ j, ∀ β ∈ (A j).support, ∀ i, β i ≤ 1 := fun j β hβ ↦ hF j β (hA j β hβ).2
  have hBm : ∀ j, ∀ β ∈ (B j).support, ∀ i, β i ≤ 1 := fun j β hβ i ↦ by
    have := hF j _ (hB j β hβ).2 i
    rw [Finsupp.add_apply] at this
    omega
  have hAD : ∀ j, ∀ β ∈ (A j).support, ∀ i ∉ D, β i = 0 := fun j β hβ i hi ↦ by
    by_cases hie : i = e
    · exact hie ▸ (hA j β hβ).1
    · exact hD j β (hA j β hβ).2 i (by simp [hie, hi])
  have hBD : ∀ j, ∀ β ∈ (B j).support, ∀ i ∉ D, β i = 0 := fun j β hβ i hi ↦ by
    by_cases hie : i = e
    · exact hie ▸ (hB j β hβ).1
    · have := hD j _ (hB j β hβ).2 i (by simp [hie, hi])
      rw [Finsupp.add_apply] at this
      omega
  set G : Finset (Fin s) → Fin s → MvPolynomial ι (MvPolynomial σ ℝ) :=
    fun J j ↦ if j ∈ J then B j else A j
  have hG : ∀ J, IsSumSq (∏ j, weightedSqNorm c (G J j) - indepExpect m (∏ j, G J j ^ 2)) :=
    fun J ↦ ih (G J) (fun j ↦ by simp only [G]; split_ifs; exacts [hBm j, hAm j])
      fun j ↦ by simp only [G]; split_ifs; exacts [hBD j, hAD j]
  have hW : ∏ j, weightedSqNorm c (F j) = ∑ J, c ^ #J • ∏ j, weightedSqNorm c (G J j) := by
    rw [prod_congr rfl fun j _ ↦ by
      rw [hAB j, weightedSqNorm_add_X_mul c (fun β hβ ↦ (hA j β hβ).1)],
      Fintype.prod_add_smul]
    simp only [G, apply_ite]
  have hP : ∏ j, (A j ^ 2 + c • B j ^ 2) = ∑ J, c ^ #J • ∏ j, G J j ^ 2 := by
    rw [Fintype.prod_add_smul]
    simp only [G, ite_pow]
  obtain ⟨L, hLd, hL⟩ := exists_oneExpect_eq (σ := σ) (hloc e) A B
  have hE : indepExpect m (∏ j, F j ^ 2) = ∑ J, c ^ #J • indepExpect m (∏ j, G J j ^ 2) -
      indepExpect m ((L.map fun q ↦ aeval (Sum.elim A B) q * aeval (Sum.elim A B) q).sum) := by
    rw [prod_congr rfl fun j _ ↦ by rw [hAB j], indepExpect_prod_add_X_mul_sq (h0 e)
      (fun j β hβ ↦ (hA j β hβ).1) fun j β hβ ↦ (hB j β hβ).1, hL, indepExpect_sub, hP,
      indepExpect_sum]
    simp only [indepExpect_smul]
  have hsq := isSumSq_indepExpect_list_sum hpos (ψ := Sum.elim A B) (fun k i ↦ by
    rcases k with j | j
    · exact degreeOf_le_iff.2 (hAm j · · i)
    · exact degreeOf_le_iff.2 (hBm j · · i)) hLd
  rw [hW, hE, sub_sub_eq_add_sub, add_sub_right_comm, ← sum_sub_distrib]
  simp only [← smul_sub]
  exact (IsSumSq.sum fun J _ ↦ (Real.isSquare_iff.2 (pow_nonneg hc _)).isSumSq.smul
    (hG J)).add hsq

/-- **Tensorization**: one-coordinate certificates for every coordinate give the product Bonami
bound. -/
theorem bonamiBound_of_isSumSq [Fintype ι] {m : ι → ℕ → ℝ} {s : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ i, m i 0 = 1) (hpos : ∀ i, IsPosMoment (m i) s)
    (hloc : ∀ i, IsSumSq (∏ j : Fin s, ((X (Sum.inl j) : MvPolynomial (Fin s ⊕ Fin s) ℝ) ^ 2 +
      c • X (Sum.inr j) ^ 2) - oneExpect (m i) (fun j ↦ X (Sum.inl j)) fun j ↦ X (Sum.inr j))) :
    BonamiBound σ m s c := by
  classical
  have key : ∀ D : Finset ι, BonamiOn σ m s c D := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact bonamiOn_empty c h0
    | insert e D _ ih => exact bonamiOn_insert hc h0 hpos hloc ih
  exact fun F hF ↦ key univ F hF fun _ _ _ i hi ↦ absurd (mem_univ i) hi

end ProductBonami

end SoS
