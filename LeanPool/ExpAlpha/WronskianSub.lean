/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.WronskianPoint
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.TotallySplit

/-!
# Paper, Lemma 3.4, stated with the subspace of combinations vanishing to order T.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- A subspace `W` of `K^d` of dimension `e` is spanned by `e` columns of an invertible matrix. -/
theorem exists_matrix_of_subspace {d : ℕ} (W : Submodule K (Fin d → K)) :
    ∃ (G : Matrix (Fin d) (Fin d) K) (S : Finset (Fin d)), G.det ≠ 0 ∧
      S.card = finrank K W ∧ ∀ j ∈ S, (fun α => G α j) ∈ W := by
  classical
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let bW := Module.finBasis K W
  let bW' := Module.finBasis K W'
  let b0 : Module.Basis (Fin (finrank K W) ⊕ Fin (finrank K W')) K (Fin d → K) :=
    (bW.prod bW').map (Submodule.prodEquivOfIsCompl W W' hW')
  have hcard : Fintype.card (Fin (finrank K W) ⊕ Fin (finrank K W')) = d := by
    have h := Module.finrank_eq_card_basis b0
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  let σ := Fintype.equivFinOfCardEq hcard
  let b := b0.reindex σ
  refine ⟨Matrix.of fun α j => b j α,
    Finset.univ.image (fun i : Fin (finrank K W) => σ (Sum.inl i)), ?_, ?_, ?_⟩
  · have h1 : (Matrix.of fun α j => b j α) = (Pi.basisFun K (Fin d)).toMatrix b := by
      apply Matrix.ext
      intro α j
      simp [Module.Basis.toMatrix_apply]
    rw [h1]
    exact Matrix.det_ne_zero_of_left_inverse
      (Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun K (Fin d)))
  · rw [Finset.card_image_of_injective _ (fun i j h => Sum.inl_injective (σ.injective h)),
      Finset.card_univ, Fintype.card_fin]
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    have h2 : b (σ (Sum.inl i)) = (bW i : Fin d → K) := by
      simp [b, b0]
    have h3 : (fun α => (Matrix.of fun α j => b j α) α (σ (Sum.inl i))) = b (σ (Sum.inl i)) := rfl
    rw [h3, h2]
    exact (bW i).2

/-- combinations `lam` with `∑ lam_α φ_α` vanishing to order `T` at `x0` -/
def vanishSub {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X]) (x0 : K) (T : ℕ) :
    Submodule K (Fin d → K) where
  carrier := {lam | ∀ m < T, ∑ α, lam α * (Q ω P m α).eval x0 = 0}
  add_mem' := by
    intro a b ha hb m hm
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha m hm, hb m hm, add_zero]
  zero_mem' := by
    intro m _
    simp
  smul_mem' := by
    intro c a ha m hm
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ha m hm, mul_zero]

omit [CharZero K] in
theorem mem_vanishSub {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X]) (x0 : K) (T : ℕ)
    (lam : Fin d → K) :
    lam ∈ vanishSub ω P x0 T ↔ ∀ m < T, ∑ α, lam α * (Q ω P m α).eval x0 = 0 := Iff.rfl

/-- **Lemma 3.4**, subspace form.  Let `e` be the dimension of the space of combinations vanishing
to order `T` at `0`.  Then `e (T - (d-1)) ≤ d H`, and at any `x0 ≠ 0` no nonzero combination
vanishes to order `d H - e (T - (d-1)) + d`. -/
theorem wronskian_lemma_sub {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X]) (H : ℕ)
    (hdeg : ∀ α, (P α).natDegree ≤ H)
    (hind : ∀ κ : Fin d → K, (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω α = ω β) →
      ∑ α, C (κ α) * P α = 0 → κ = 0) (T : ℕ) :
    finrank K (vanishSub ω P 0 T) * (T - (d - 1)) ≤ d * H ∧
    ∀ x0 : K, x0 ≠ 0 →
      vanishSub ω P x0 (d * H - finrank K (vanishSub ω P 0 T) * (T - (d - 1)) +
        (d - 1) + 1) = ⊥ := by
  classical
  obtain ⟨G, S, hG, hcard, hmem⟩ := exists_matrix_of_subspace (vanishSub ω P 0 T)
  have h := wronskian_lemma ω P H hdeg hind G hG S T (fun j hj m hm => hmem j hj m hm)
  rw [hcard] at h
  refine ⟨h.1, ?_⟩
  intro x0 hx0
  rw [Submodule.eq_bot_iff]
  intro lam hlam
  exact h.2 x0 hx0 lam (fun m hm => hlam m (by omega))

end ExpAlpha
