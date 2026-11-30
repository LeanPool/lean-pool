/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.GeneralisedIndex
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.FittingDuality
public import LeanPool.GeneralizedRiemannHypothesis.Lib.CM.LocalHeight.IsogenyIntegrality

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Fitting ideal bounded by a length over a DVR, through a matrix algebra quotient. -/

@[expose] public section

namespace GRH

open IsDiscreteValuationRing Matrix Module Submodule Fintype Ideal LinearMap

/-- Let ψ: A → M_d(O) be onto, N ⊆ A^ι an A-submodule, p ≠ 0, b < v(p). If the w in ((O/p)^d)^ι
killed by N through ψ lie in a submodule of length ≤ b, some square matrix B with rows in N
has v(det ψ(B)) ≤ b. -/
lemma exists_rows_addVal_det_le {O ι A d : Type} [CommRing O] [DVR O] [Fintype ι] [Ring A]
  [Algebra O A] [Fintype d] (ψ : A →ₐ[O] Matrix d d O) (hψ : (⇑ψ).Surjective)
  (N : Submodule A _) {p} (hp : p ≠ 0) {b} (hb : b < addVal O p) {Z : Submodule O (ι → d →
  QuotSpan p)} (hZ : length O Z ≤ b) (h : ∀ w, (∀ t ∈ N, ∑ j, ψ (t j) • w j = 0) → w ∈ Z) : ∃ B :
  Matrix .., (∀ i, B i ∈ N) ∧ addVal O ((comp ..) (B.map ψ)).det ≤ b := by
  -- Let σ(t) ∈ O^(ι × d) be the sum of the rows of the d × (ι × d) matrix ψ(t). As ψ is onto, σ(N)
  -- is the span of all rows of the ψ(t), t ∈ N. Apply duality to the lattice
  -- L = p·O^(ι × d) + σ(N): there are a matrix M with rows in L and an S with annihilator L and
  -- v(det M) ≤ length S. This S embeds in Z, so v(det M) ≤ b. Modulo p the rows of M, in groups of
  -- d, are the rows of some ψ(B), and b < v(p), so det ψ(B) has the valuation of det M.
  obtain ⟨E, hE : ∀ X : Matrix d d O, ψ (E X) = X⟩ := hψ.hasRightInverse
  let σ : (ι → A) →ₗ[O] (ι × d → O) :=
    .pi fun x : ι × d ↦ ∑ c : d, entryLinearMap O O c x.2 ∘ₗ ψ.toLinearMap ∘ₗ proj x.1
  have σ_apply (s : ι → A) (j : ι) (l : d) : σ s (j, l) = ∑ c : d, ψ (s j) c l := by simp [σ]
  let L : Submodule O (ι × d → O) := range (p • .id) ⊔ (N.restrictScalars O).map σ
  -- The rows of M lie in L, and L is the annihilator of S in O^(ι × d).
  obtain ⟨M, S, M_mem, mem_L, det_le⟩ :=
    exists_matrix_addVal_det_le_length L hp fun v ↦ mem_sup_left ⟨v, rfl⟩
  have S_le : S ≤ Z.map (LinearEquiv.curry O (QuotSpan p) ι d).symm.toLinearMap := by
    refine fun w hw ↦ ⟨fun j l ↦ w (j, l), h _ fun s hs ↦ funext fun i ↦ ?_, rfl⟩
    -- Row i of ψ(s) is σ(e • s), with e a preimage of the matrix unit at (i, i).
    let e : A := E (.single i i 1)
    have h_orth : ∑ x : ι × d, σ (e • s) x • w x = 0 :=
      (mem_L _).1 (mem_sup_right (mem_map_of_mem (N.smul_mem e hs))) w hw
    have σ_row (j : ι) (l : d) : σ (e • s) (j, l) = ψ (s j) i l := by
      simp only [σ_apply, Pi.smul_apply, smul_eq_mul, map_mul, e, hE]
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    simpa [σ_row, sum_prod_type] using h_orth
  have det_M : addVal O M.det ≤ b := by grw [det_le, length_le_of_le_map _ Z S_le, hZ]
  have M_row (k : ι) (c : d) : ∃ u : ι × d → O, ∃ s ∈ N, p • u + σ s = M (k, c) := by
    simpa [L, mem_sup] using M_mem (k, c)
  choose u t t_mem M_eq using M_row
  -- The matrix with ones in row c puts σ(t k c) into row c, so row (k, c) of ψ(B) is σ(t k c).
  let B : Matrix ι ι A := of fun k : ι ↦ ∑ c : d, E (updateRow 0 c 1) • t k c
  refine ⟨B, fun k ↦ N.sum_mem fun c _ ↦ N.smul_mem _ (t_mem k c), ?_⟩
  set ψB : Matrix (ι × d) (ι × d) O := comp ι ι d d O (B.map ψ)
  have B_apply (k j : ι) (c l : d) : ψB (k, c) (j, l) = σ (t k c) (j, l) := by
    simp only [ψB, B, σ_apply, comp_apply, Matrix.map_apply, of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hE, Matrix.sum_apply]
    rw [Finset.sum_eq_single c]
    · simp [Matrix.mul_apply, updateRow_apply]
    · intro i _ hic
      simp [Matrix.mul_apply, updateRow_apply, hic.symm]
    · simp
  have congr_p : p ∣ ψB.det - M.det := by
    rw [← Quotient.eq_zero_iff_dvd, map_sub, sub_eq_zero, RingHom.map_det, RingHom.map_det]
    congr 1
    ext ⟨k, c⟩ ⟨j, l⟩
    simp [B_apply, ← M_eq]
  have h_lt : addVal O M.det < addVal O (ψB.det - M.det) :=
    det_M.trans_lt (hb.trans_le (addVal_le_iff_dvd.2 congr_p))
  rwa [AddValuation.map_eq_of_lt_sub _ h_lt]

end GRH
