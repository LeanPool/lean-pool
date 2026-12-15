/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.DiscreteSeries.RestrictionLemma
public import LeanPool.GeneralizedRiemannHypothesis.New.Trace.GoodIdempotent

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: The chosen parameters satisfy the steepness hypothesis of the Laplace-method lemma. -/

@[expose] public section

namespace GRH

local grind_pattern Data.w_add_gap_le => D.w a τ, D.w b τ

private lemma Data.bound_grid_lowestKType {P} (D : Data P) {z : Bool}
    {τ : NumberField.InfinitePlace D.E} (ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat))
    (p : ∀ x, D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.rowParameter τ (ν x) + z.toNat)
    (y : D.GridIndex z 0 0) :
    let L := 2 * D.rowParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N := D.r + z.toNat
    |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) := by
  -- `L` counts the entries below entry `ν y` minus those above, with the opposite count for the
  -- entries of the opposite sign. Induction on `N` computes it: a far entry lies below every near
  -- one, as `D.w 0 τ` is large against the gap, and far signs alternate.
  intro L N
  let count (a i : ℕ) : ℤ :=
    (if D.rowParameter τ i < D.rowParameter τ a then 1
      else if D.rowParameter τ a < D.rowParameter τ i then -1 else 0) *
    (if (i + 1 - D.k) % 2 = (a + 1 - D.k) % 2 then 1 else -1)
  have h_sq_le : D.h ^ 2 ≤ D.w 0 τ := D.nat_le_of_hasLogBound
  have h_count (M a : ℕ) : |∑ i ∈ Finset.range M, count a i| ≤ M ∧ (a + 1 < D.k →
      ∑ i ∈ Finset.range M, count a i + M = ↑(M + M ⊓ D.k - 1 - 2 * a - (M - D.k) % 2)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      grind (splits := 20) [rowParameter]
  -- `entrySign 0 0 i` depends only on the parity of `i`
  have h_sign (i i' : ℕ) : entrySign 0 0 i = entrySign 0 0 i' ↔ i % 2 = i' % 2 := by
    have h_ne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [entrySign_eq, entrySign_eq]
    grind
  have h_L : L = ∑ i ∈ Finset.range N, count (ν y) i := by
    simp only [L, two_mul_lowestKType (hasGap_gridParam ..), twoRho, Finset.card_filter,
      reindex_equiv ν.symm, p, ν.apply_symm_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp only [ne_eq, h_sign]
    rw [← Fin.sum_univ_eq_sum_range, sub_sub_eq_add_sub, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by grind
  rw [h_L]
  exact h_count N (ν y)

/-- For either grid z, one ordering e of the indices gives the signs and parameter of the node
(0, 0), offset 0, the shape `IsSteep` with bound w₀(τ) = `Data.w` 0 τ at every
infinite place τ. -/
lemma Data.exists_isSteep {P} (D : Data P) z : ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃
  _, ∀ τ, IsSteep (D.gridParam z 0 0 0 τ) (D.w 0 τ) e := by
  let ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat) := D.gridNumber z
  let e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0 :=
    finSumFinEquiv.trans ((finCongr (by grind [n])).trans ν.symm)
  have he_inl (x : D.InitIndex 0) : (ν (e (.inl x)) : ℕ) = x := by simp [e]
  have he_inr (i : Fin (2 * D.ϱ + 2 + z.toNat)) :
      (ν (e (.inr i)) : ℕ) = D.n 0 - 1 + i := by simp [e]
  refine ⟨e, fun τ ↦ ?_⟩
  have p x : D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧ D.gridParam z 0 0 0 τ x =
    2 * D.rowParameter τ (ν x) + z.toNat := by cases z <;> aesop
  have : D.w D.h τ ≤ 2 * D.w 0 τ := by grind [(D.nat_le_of_hasLogBound : D.h ^ 2 ≤ D.w 0 τ)]
  have g := D.bound_grid_lowestKType ν p
  refine ⟨fun x ↦ ?_, fun i ↦ ?_, fun x ↦ ?_, fun i i' hi ↦ ?_, fun i ↦ ?_⟩
  · grind [entrySign_eq]
  · rw [neg_one_pow_eq_ite]
    grind [entrySign_eq]
  · grind [rowParameter, Bool]
  · grind [rowParameter, Bool]
  · have lower : -(3 * D.w 0 τ : ℤ) ≤ (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ∧
        (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ≤ -(D.w 0 τ : ℤ) := by
      grind [rowParameter, Bool]
    rw [Set.mem_Icc, neg_mul]
    exact_mod_cast lower

end GRH
