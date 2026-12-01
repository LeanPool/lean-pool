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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Influence

/-!
# Restrictions of a truth table

For the truth table `f(x) = X x` of a function on the hypercube `ι → Bool`, a set `K` of live
coordinates, and a point `z` fixing the others, the restriction is `y ↦ f(merge K y z)`, where
`merge K y z` agrees with `y` on `K` and with `z` outside `K` (`SoS.Cube.merge`). Substituting
`X y ↦ X (merge K y z)` is a linear substitution of degree `1` and `‖·‖₁ = 1`, which maps the
system `{f(x)² = 1}` into itself (`SoS.Cube.map_merge_cubeSystem_subset`).

* `SoS.Cube.chi_merge`: `χ_S(merge K y z) = χ_{S ∩ K}(y) χ_{S \ K}(z)`.
* `SoS.Cube.rcoeff K P T z = ∑_{S ∩ K = T, P S} f̂(S) χ_{S \ K}(z)`: the Fourier coefficient at `T`
  of the restriction, keeping only the sets `S` with `P S`. With `P = ⊤` it is the substituted
  Fourier coefficient (`SoS.Cube.aeval_merge_coeff`); it vanishes unless `T ⊆ K`
  (`SoS.Cube.rcoeff_of_not_subset`).
* **Orthogonality over the fixed coordinates** (`SoS.Cube.sum_rcoeff_mul_rcoeff`):
  `∑_z rcoeff K P T z · rcoeff K Q T z = 2^n ∑_{S ∩ K = T, P S, Q S} f̂(S)²`.
* **Parseval for a restriction** (`SoS.DerivesEq.sum_rcoeff_sq_sub_one`): the equalities
  `f(x)² = 1` give `∑_T rcoeff K ⊤ T z² = 1`.
* `SoS.Cube.bcoeff K d i U`: for `i ∈ K`, the Fourier coefficients of the low part
  `z ↦ rcoeff K (|·| ≤ d) {i} z` as a function of `z`, at the sets `U` of size at most `d - 1`
  (`SoS.Cube.sum_chi_bcoeff`, `SoS.Cube.sum_bcoeff_sq`).
-/

@[expose] public section

namespace SoS

namespace Cube

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The point that agrees with `y` on `K` and with `z` outside `K`. -/
def merge (K : Finset ι) (y z : ι → Bool) : ι → Bool := fun i ↦ if i ∈ K then y i else z i

omit [Fintype ι] in
/-- `χ_S(merge K y z) = χ_{S ∩ K}(y) χ_{S \ K}(z)`. -/
theorem chi_merge (K S : Finset ι) (y z : ι → Bool) :
    chi S (merge K y z) = chi (S ∩ K) y * chi (S \ K) z := by
  simp only [chi, merge, apply_ite sgn]
  rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff]

/-- The Fourier coefficient at `T` of the restriction `y ↦ f(merge K y z)`, keeping only the sets
`S` with `P S`: `∑_{S ∩ K = T, P S} f̂(S) χ_{S \ K}(z)`, a linear polynomial. -/
noncomputable def rcoeff (K : Finset ι) (P : Finset ι → Prop) [DecidablePred P] (T : Finset ι)
    (z : ι → Bool) : MvPolynomial (ι → Bool) ℝ :=
  ∑ S with S ∩ K = T ∧ P S, C (chi (S \ K) z) * coeff S

theorem totalDegree_rcoeff_le (K : Finset ι) (P : Finset ι → Prop) [DecidablePred P]
    (T : Finset ι) (z : ι → Bool) : (rcoeff K P T z).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun S _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_coeff_le S)

theorem coeffNorm1_rcoeff_le (K : Finset ι) (P : Finset ι → Prop) [DecidablePred P]
    (T : Finset ι) (z : ι → Bool) : coeffNorm1 (rcoeff K P T z) ≤ 2 ^ Fintype.card ι := by
  refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ ?_).trans ?_
  · rw [coeffNorm1_C_mul, abs_chi, one_mul]
    exact coeffNorm1_coeff_le S
  · have : ((univ : Finset (Finset ι)).filter (fun S ↦ S ∩ K = T ∧ P S)).card ≤
        2 ^ Fintype.card ι :=
      (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_finset])
    rw [mul_one]
    exact_mod_cast this

/-- **Restricting the truth table**: the substitution `f(y) ↦ f(merge K y z)` maps `f̂(T)` to
`rcoeff K ⊤ T z`. -/
theorem aeval_merge_coeff (K T : Finset ι) (z : ι → Bool) :
    aeval (fun y ↦ (X (merge K y z) : MvPolynomial (ι → Bool) ℝ)) (coeff T) =
      rcoeff K (fun _ ↦ True) T z := by
  conv_lhs => rw [coeff]
  simp only [map_mul, map_sum, aeval_C, aeval_X, algebraMap_eq]
  simp_rw [X_eq_sum_coeff, chi_merge, mul_sum]
  rw [sum_comm, rcoeff, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  have h : ∑ y : ι → Bool, C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
      (C (chi T y) * (coeff S * C (chi (S ∩ K) y * chi (S \ K) z))) =
      C ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ y : ι → Bool, chi T y * chi (S ∩ K) y) *
        (C (chi (S \ K) z) * coeff S) := by
    rw [C_mul, map_sum, mul_sum, sum_mul]
    exact sum_congr rfl fun y _ ↦ by simp only [C_mul]; ring
  simp only [h, sum_chi_mul_chi, and_true]
  by_cases hS : S ∩ K = T
  · rw [ite_eq_left hS.symm, ite_eq_left hS, inv_mul_cancel₀ (by positivity), C_1, one_mul]
  · rw [ite_eq_right (Ne.symm hS), ite_eq_right hS, mul_zero, C_0, zero_mul]

theorem rcoeff_of_not_subset {K T : Finset ι} (h : ¬ T ⊆ K) (P : Finset ι → Prop)
    [DecidablePred P] (z : ι → Bool) : rcoeff K P T z = 0 :=
  sum_eq_zero fun S hS ↦ absurd (by rw [← (mem_filter.1 hS).2.1]; exact inter_subset_right) h

/-- Splitting the sets `S` according to `P`. -/
theorem rcoeff_true_eq_add (K : Finset ι) (P : Finset ι → Prop) [DecidablePred P] (T : Finset ι)
    (z : ι → Bool) :
    rcoeff K (fun _ ↦ True) T z = rcoeff K P T z + rcoeff K (fun S ↦ ¬ P S) T z := by
  simp only [rcoeff, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h1 : S ∩ K = T <;> by_cases h2 : P S <;> simp [h1, h2]

/-- Orthogonality over the fixed coordinates, for real coefficients `a`: two families of sets
with the same trace `T` on `K` are orthogonal unless they share a set. -/
private theorem sum_mul_sum_chi_sdiff (K T : Finset ι) (A B : Finset (Finset ι))
    (hA : ∀ S ∈ A, S ∩ K = T) (hB : ∀ S ∈ B, S ∩ K = T) (a : Finset ι → ℝ) :
    ∑ z : ι → Bool, (∑ S ∈ A, chi (S \ K) z * a S) * (∑ S ∈ B, chi (S \ K) z * a S) =
      2 ^ Fintype.card ι * ∑ S ∈ A ∩ B, a S ^ 2 := by
  calc ∑ z : ι → Bool, (∑ S ∈ A, chi (S \ K) z * a S) * (∑ S ∈ B, chi (S \ K) z * a S)
      = ∑ S ∈ A, ∑ S' ∈ B, a S * a S' * ∑ z : ι → Bool, chi (S \ K) z * chi (S' \ K) z := by
        simp_rw [sum_mul_sum, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun S' _ ↦ sum_congr rfl fun z _ ↦ by ring
    _ = ∑ S ∈ A, ∑ S' ∈ B, if S = S' then 2 ^ Fintype.card ι * a S ^ 2 else 0 := by
        refine sum_congr rfl fun S hS ↦ sum_congr rfl fun S' hS' ↦ ?_
        rw [sum_chi_mul_chi]
        by_cases h : S = S'
        · subst h
          rw [ite_eq_left rfl, ite_eq_left rfl]
          ring
        · have h' : S \ K ≠ S' \ K := fun h' ↦ h (by
            rw [← sdiff_union_inter S K, ← sdiff_union_inter S' K, h', hA S hS, hB S' hS'])
          rw [ite_eq_right h', ite_eq_right h, mul_zero]
    _ = ∑ S ∈ A, if S ∈ B then 2 ^ Fintype.card ι * a S ^ 2 else 0 :=
        sum_congr rfl fun S _ ↦ sum_ite_eq _ _ _
    _ = 2 ^ Fintype.card ι * ∑ S ∈ A ∩ B, a S ^ 2 := by
        rw [← sum_filter, filter_mem_eq_inter, mul_sum]

/-- **Orthogonality over the fixed coordinates**:
`∑_z rcoeff K P T z · rcoeff K Q T z = 2^n ∑_{S ∩ K = T, P S, Q S} f̂(S)²`. -/
theorem sum_rcoeff_mul_rcoeff (K : Finset ι) (P Q : Finset ι → Prop) [DecidablePred P]
    [DecidablePred Q] (T : Finset ι) :
    ∑ z : ι → Bool, rcoeff K P T z * rcoeff K Q T z =
      C (2 ^ Fintype.card ι) * ∑ S with S ∩ K = T ∧ P S ∧ Q S, coeff S ^ 2 := by
  apply MvPolynomial.funext
  intro g
  simp only [rcoeff, map_sum, map_mul, map_pow, eval_C, eval_coeff]
  have hAB : ((univ : Finset (Finset ι)).filter fun S ↦ S ∩ K = T ∧ P S) ∩
      (univ.filter fun S ↦ S ∩ K = T ∧ Q S) = univ.filter fun S ↦ S ∩ K = T ∧ P S ∧ Q S := by
    ext S
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    tauto
  rw [sum_mul_sum_chi_sdiff K T _ _ (fun S hS ↦ (mem_filter.1 hS).2.1)
    (fun S hS ↦ (mem_filter.1 hS).2.1), hAB]

omit [Fintype ι] in
/-- The substituted system `{f(merge K y z)² = 1}` is part of `{f(x)² = 1}`. -/
theorem map_merge_cubeSystem_subset (K : Finset ι) (z : ι → Bool) :
    (cubeSystem (ι → Bool)).map
      (fun y ↦ (X (merge K y z) : MvPolynomial (ι → Bool) ℝ)) ⊆ cubeSystem (ι → Bool) := by
  refine ⟨by simp [cubeSystem], ?_⟩
  rintro f ⟨g, ⟨x, rfl⟩, rfl⟩
  exact ⟨merge K x z, by simp⟩

/-- The Fourier coefficient at `U` of `z ↦ rcoeff K (|·| ≤ d) {i} z`, for `i ∈ K`:
`f̂(U ∪ {i})` when `i ∉ U`, `U` is disjoint from `K`, and `|U| + 1 ≤ d`, and `0` otherwise. -/
noncomputable def bcoeff (K : Finset ι) (d : ℕ) (i : ι) (U : Finset ι) :
    MvPolynomial (ι → Bool) ℝ :=
  if i ∉ U ∧ Disjoint U K ∧ U.card + 1 ≤ d then coeff (insert i U) else 0

theorem totalDegree_bcoeff_le (K : Finset ι) (d : ℕ) (i : ι) (U : Finset ι) :
    (bcoeff K d i U).totalDegree ≤ 1 := by
  unfold bcoeff
  split_ifs
  · exact totalDegree_coeff_le _
  · simp

theorem coeffNorm1_bcoeff_le (K : Finset ι) (d : ℕ) (i : ι) (U : Finset ι) :
    coeffNorm1 (bcoeff K d i U) ≤ 1 := by
  unfold bcoeff
  split_ifs
  · exact coeffNorm1_coeff_le _
  · simp

/-- Reindexing a sum over the `bcoeff`s, `i ∈ K`: the sets `U` with `bcoeff K d i U ≠ 0` are the
`S \ K = S.erase i` for the sets `S` with `S ∩ K = {i}` and `|S| ≤ d`. -/
private theorem sum_bcoeff_eq {M : Type*} [AddCommMonoid M] {K : Finset ι} {d : ℕ} {i : ι}
    (hi : i ∈ K) (G : Finset ι → MvPolynomial (ι → Bool) ℝ → M) (hG : ∀ U, G U 0 = 0) :
    ∑ U with U.card ≤ d - 1, G U (bcoeff K d i U) =
      ∑ S with S ∩ K = {i} ∧ S.card ≤ d, G (S \ K) (coeff S) := by
  have h1 : ∀ U, G U (bcoeff K d i U) =
      if i ∉ U ∧ Disjoint U K ∧ U.card + 1 ≤ d then G U (coeff (insert i U)) else 0 := by
    intro U
    unfold bcoeff
    split_ifs
    · rfl
    · exact hG U
  simp_rw [h1]
  rw [← sum_filter, filter_filter]
  refine sum_nbij' (insert i) (fun S ↦ S.erase i) (fun U hU ↦ ?_) (fun S hS ↦ ?_)
    (fun U hU ↦ ?_) (fun S hS ↦ ?_) (fun U hU ↦ ?_)
  · obtain ⟨-, hiU, hUK, hd⟩ := (mem_filter.1 hU).2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [insert_inter_of_mem hi, disjoint_iff_inter_eq_empty.1 hUK, insert_empty]
    · rw [card_insert_of_notMem hiU]
      exact hd
  · obtain ⟨hSK, hd⟩ := (mem_filter.1 hS).2
    have hiS : i ∈ S := mem_of_mem_inter_left (s₂ := K) (by rw [hSK]; exact mem_singleton_self i)
    have hc := card_erase_add_one hiS
    refine mem_filter.2 ⟨mem_univ _, by omega, notMem_erase i S, ?_, by omega⟩
    refine disjoint_left.2 fun j hj hjK ↦ ?_
    have hj' : j ∈ S ∩ K := mem_inter.2 ⟨mem_of_mem_erase hj, hjK⟩
    rw [hSK, mem_singleton] at hj'
    exact ne_of_mem_erase hj hj'
  · exact erase_insert (mem_filter.1 hU).2.2.1
  · obtain ⟨hSK, -⟩ := (mem_filter.1 hS).2
    exact insert_erase (mem_of_mem_inter_left (s₂ := K) (by rw [hSK]; exact mem_singleton_self i))
  · obtain ⟨-, -, hUK, -⟩ := (mem_filter.1 hU).2
    rw [insert_sdiff_of_mem _ hi, sdiff_eq_self_of_disjoint hUK]

/-- The low part of the restricted coefficient at `{i}`, `i ∈ K`, in the Fourier basis of the
fixed coordinates: a function of degree at most `d - 1` of `z`. -/
theorem sum_chi_bcoeff {K : Finset ι} {d : ℕ} {i : ι} (hi : i ∈ K) (z : ι → Bool) :
    ∑ U with U.card ≤ d - 1, C (chi U z) * bcoeff K d i U =
      rcoeff K (fun S ↦ S.card ≤ d) {i} z :=
  sum_bcoeff_eq hi (fun U p ↦ C (chi U z) * p) fun _ ↦ mul_zero _

theorem sum_bcoeff_sq {K : Finset ι} {d : ℕ} {i : ι} (hi : i ∈ K) :
    ∑ U with U.card ≤ d - 1, bcoeff K d i U ^ 2 =
      ∑ S with S ∩ K = {i} ∧ S.card ≤ d, coeff S ^ 2 :=
  sum_bcoeff_eq hi (fun _ p ↦ p ^ 2) fun _ ↦ zero_pow two_ne_zero

end Cube

namespace DerivesEq

open MvPolynomial Finset

/-- **Parseval for a restriction**: the equalities `f(x)² = 1` give
`∑_T rcoeff K ⊤ T z² = 1`, in degree `2` and size `2`. -/
theorem sum_rcoeff_sq_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (z : ι → Bool) :
    DerivesEq (cubeSystem (ι → Bool)) 2 2
      (∑ T, Cube.rcoeff K (fun _ ↦ True) T z ^ 2 - 1) := by
  have hN : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have h := (DerivesEq.sum univ fun y (_ : y ∈ univ) ↦
    DerivesEq.of_mem (X_sq_sub_one_mem_cubeSystem (Cube.merge K y z))
      (Cube.totalDegree_X_sq_sub_one_le (Cube.merge K y z))).C_mul (2 ^ Fintype.card ι : ℝ)⁻¹
  have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = 2 ^ Fintype.card ι := by simp
  refine (h.mono_size ?_).congr ?_
  · rw [abs_of_pos (inv_pos.2 hN)]
    refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ 2 fun y _ ↦
      Cube.coeffNorm1_X_sq_sub_one_le _) (inv_nonneg.2 hN.le)).trans_eq ?_
    rw [nsmul_eq_mul, hcard]
    field_simp
  · have hpars := congrArg (aeval fun y ↦ (X (Cube.merge K y z) : MvPolynomial (ι → Bool) ℝ))
      (Cube.sum_coeff_sq (ι := ι))
    simp only [map_sum, map_pow, Cube.aeval_merge_coeff, map_mul, aeval_C, algebraMap_eq,
      aeval_X] at hpars
    have hone : C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ _y : ι → Bool,
        (1 : MvPolynomial (ι → Bool) ℝ) = 1 := by
      rw [sum_const, nsmul_eq_mul, mul_one, ← map_natCast C, ← C_mul, hcard,
        inv_mul_cancel₀ hN.ne', C_1]
    rw [sum_sub_distrib, mul_sub, ← hpars, hone]

end DerivesEq

end SoS
