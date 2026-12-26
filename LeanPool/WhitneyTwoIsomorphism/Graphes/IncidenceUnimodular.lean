/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.Incidence
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Total unimodularity of signed incidence matrices

The sufficient column condition is preserved by injective row restriction.
The determinant proof is by induction on the size of a square minor. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {m n m' n' : Type*}

/-- Entries are zero or signed units, with at most one entry of each
    nonzero sign in every column. -/
def HasSignedUnitColumns (A : Matrix m n ℤ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) ∧
  (∀ j i k, A i j = 1 → A k j = 1 → i = k) ∧
  (∀ j i k, A i j = -1 → A k j = -1 → i = k)

/-- Restricting rows injectively preserves the column condition;
    columns may be selected arbitrarily. -/
theorem HasSignedUnitColumns.submatrix {A : Matrix m n ℤ}
    (h : HasSignedUnitColumns A) (f : m' → m) (g : n' → n)
    (hf : Function.Injective f) : HasSignedUnitColumns (A.submatrix f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact h.1 (f i) (g j)
  · intro j i k hi hk
    exact hf (h.2.1 (g j) (f i) (f k) hi hk)
  · intro j i k hi hk
    exact hf (h.2.2 (g j) (f i) (f k) hi hk)

/-- A column with nonzero sum has exactly one nonzero entry. -/
theorem HasSignedUnitColumns.exists_single_of_sum_ne_zero [Fintype m]
    {A : Matrix m n ℤ} (h : HasSignedUnitColumns A) (j : n)
    (hs : (∑ i : m, A i j) ≠ 0) :
    ∃ p : m, A p j ≠ 0 ∧ ∀ q : m, q ≠ p → A q j = 0 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : m, A p j ≠ 0 := by
    by_contra hn
    apply hs
    apply Finset.sum_eq_zero
    intro i _
    by_contra hi
    exact hn ⟨i, hi⟩
  refine ⟨p, hp, ?_⟩
  intro q hqp
  by_contra hq
  have hpv := h.1 p j
  have hqv := h.1 q j
  have hne : A p j ≠ A q j := by
    intro he
    rcases hpv with h0 | h1 | hm
    · exact hp h0
    · exact hqp (h.2.1 j q p (by omega) h1)
    · exact hqp (h.2.2 j q p (by omega) hm)
  have hsum : A p j + A q j = 0 := by omega
  have hother (i : m) (hip : i ≠ p) (hiq : i ≠ q) : A i j = 0 := by
    rcases h.1 i j with hi | hi | hi
    · exact hi
    · by_cases hp1 : A p j = 1
      · exact (hip (h.2.1 j i p hi hp1)).elim
      · exact (hiq (h.2.1 j i q hi (by omega))).elim
    · by_cases hpm : A p j = -1
      · exact (hip (h.2.2 j i p hi hpm)).elim
      · exact (hiq (h.2.2 j i q hi (by omega))).elim
  apply hs
  calc
    (∑ i : m, A i j) = ∑ i : m,
        ((if i = p then A p j else 0) + (if i = q then A q j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hip : i = p
      · subst i
        simp [Ne.symm hqp]
      · by_cases hiq : i = q
        · subst i
          simp [hqp]
        · simp [hip, hiq, hother i hip hiq]
    _ = A p j + A q j := by simp [Finset.sum_add_distrib]
    _ = 0 := hsum

/-- The determinant of a square matrix with signed unit columns is a sign. -/
theorem det_mem_sign_range_of_signedUnitColumns (k : ℕ) :
    ∀ A : Matrix (Fin k) (Fin k) ℤ, HasSignedUnitColumns A →
      A.det ∈ Set.range SignType.cast := by
  induction k with
  | zero =>
    intro A _
    exact ⟨1, by rw [SignType.coe_one, Matrix.det_fin_zero]⟩
  | succ k ih =>
    intro A h
    by_cases hz : ∀ j : Fin (k + 1), (∑ i, A i j) = 0
    · have hne : (fun _ : Fin (k + 1) => (1 : ℤ)) ≠ 0 := by
        intro he
        have he' := congrFun he (0 : Fin (k + 1))
        norm_num at he'
      have hker : Matrix.vecMul (fun _ : Fin (k + 1) => (1 : ℤ)) A = 0 := by
        funext j
        simpa [Matrix.vecMul, dotProduct] using hz j
      have hd : A.det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨_, hne, hker⟩
      exact ⟨0, by rw [SignType.coe_zero, hd]⟩
    · obtain ⟨j, hj⟩ := not_forall.mp hz
      obtain ⟨p, _, hp⟩ := h.exists_single_of_sum_ne_zero j hj
      rw [Matrix.det_succ_column A j, Fintype.sum_eq_single p]
      · change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
        refine mul_mem (mul_mem ?_ ?_) ?_
        · apply pow_mem
          exact ⟨-1, by simp⟩
        · rcases h.1 p j with h0 | h1 | hm
          · exact ⟨0, by simp [h0]⟩
          · exact ⟨1, by simp [h1]⟩
          · exact ⟨-1, by simp [hm]⟩
        · exact ih _ (h.submatrix p.succAbove j.succAbove Fin.succAbove_right_injective)
      · intro i hi
        rw [hp i hi, mul_zero, zero_mul]

/-- The signed unit column condition implies Mathlib total unimodularity. -/
theorem HasSignedUnitColumns.isTotallyUnimodular {A : Matrix m n ℤ}
    (h : HasSignedUnitColumns A) : A.IsTotallyUnimodular := by
  intro k f g hf _
  exact det_mem_sign_range_of_signedUnitColumns k _ (h.submatrix f g hf)

/-- The signed incidence matrix has signed unit columns, including loops
    (zero columns) and parallel edges (separate columns). -/
theorem Network.incidence_hasSignedUnitColumns {V E : Type*} (G : Network V E) :
    HasSignedUnitColumns (G.incidence ℤ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro v e
    by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
      norm_num [Network.incidence, ht, hh]
  · intro e i k hi hk
    have ht (v : V) (hv : G.incidence ℤ v e = 1) : G.tail e = v := by
      by_contra hn
      by_cases hh : G.head e = v <;> norm_num [Network.incidence, hn, hh] at hv
    exact (ht i hi).symm.trans (ht k hk)
  · intro e i k hi hk
    have hh (v : V) (hv : G.incidence ℤ v e = -1) : G.head e = v := by
      by_contra hn
      by_cases ht : G.tail e = v <;> norm_num [Network.incidence, ht, hn] at hv
    exact (hh i hi).symm.trans (hh k hk)

/-- Incidence matrices of edge-indexed networks are totally unimodular.
    No finiteness assumption on the whole network is needed. -/
theorem Network.incidence_isTotallyUnimodular {V E : Type*} (G : Network V E) :
    (G.incidence ℤ).IsTotallyUnimodular :=
  G.incidence_hasSignedUnitColumns.isTotallyUnimodular

end Theorie.Reseaux
