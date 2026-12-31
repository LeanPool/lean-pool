/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.ClassReps
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.BoxPartition

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
theorems (known result; see Lib.Adelic.Reduction.Defs).

This file: Crude explicit bound for the class number of the standard unimodular hermitian genus. -/

@[expose] public section

namespace GRH

open NumberField Matrix Fintype DoubleCoset Units

/-- If N is a nonzero natural number in the different of E and f is the number of infinite
places, then the standard definite hermitian space of rank n has at most (1 + 2(6N(fn)²)³)^{4fn²}
classes Γ\G_f/K, K = `Kf` the stabiliser of the standard lattice. -/
lemma Space.card_classes_le {E} [Field E] [CMType E] {N}
    [NeZero N] (h : ↑N ∈ differentIdeal ℤ (𝓞 E)) {n} [Fintype n] : .card (StdClasses
    (Kf E n)) ≤ (1 + 2 * shortBasisConst E n N ^ 3) ^ (4 * numInfPlaces E * card n ^ 2) := by
  choose Y l hY using fun g : StdClasses (Kf E n) ↦ exists_short_basis_stdSpace h g.out
  let A g := g.out⁻¹.val * (Y g).map (algebraMap ..); let G g := star (Y g) * 1 * Y g
  choose r o hr using exists_rat_near_of_mem_differentIdeal NeZero.out h 0
  let X g := (A g).inv.map r
  replace o g g' := mul_sub (A _).val _ ((X g).map (↑)) ▸ (l g').mul (by tauto)
  refine Set.ncard_univ _ ▸ .trans_eq (ENat.toNat_le_of_le_natCast
    (mod_cast Filling.encard_integral_le (fun g (k, i, j) ↦
    (G g * cond k (X g) 1) i j) (shortBasisConst E n N ^ 3).cast_nonneg (fun g _ (k, i, j)
    ↦ ⟨?_, fun _ ↦ ?_⟩) fun g' _ g _ e ↦ Quotient.out_equiv_out.1 (rel_iff.2 ?_))) (by simp; ring)
  · simp [G, mul_assoc]
    have b {B} := (U.gram_invariant g.out⁻¹ _ B ▸ ((l _).isInt_conjTranspose.mul .one).mul · i j)
    have basic := b (l g)
    have near := b (by simpa [A, mul_assoc, ↓val_inv] using (IsIntMatrix.one.sub (o g g)))
    cases k
    · simpa [← algebraMap_mem_Ô, ← Matrix.map_mul, ← Filling.finAdeleMat_conjTranspose,
        Matrix.star_eq_conjTranspose, Filling.finAdeleMat] using basic
    · simpa [← algebraMap_mem_Ô, ← Matrix.map_mul, ← Filling.finAdeleMat_conjTranspose,
        Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Filling.finAdeleMat] using near
  · rename_i w
    have : Nonempty n := ⟨i⟩
    have nearNorm (x : 𝔸f E) :
        ‖Φ w (r x)‖ ≤ (2 * (numInfPlaces E : ℝ)) ^ 2 * (N : ℝ) := by
      simpa using hr x w
    cases k
    · suffices ‖∑ t, star (Φ w ((Y g).val t i)) * Φ w ((Y g).val t j)‖ ≤
          (shortBasisConst E n N : ℝ) ^ 3 by
        simpa [G, Matrix.mul_apply] using this
      grw [norm_sum_le]
      simp only [norm_mul, norm_star]
      grw [hY, hY]
      simp
      ring_nf
      gcongr <;> norm_num [NeZero.one_le]
    · suffices ‖∑ t, (∑ s, star (Φ w ((Y g).val s i)) * Φ w ((Y g).val s t)) *
          Φ w (r ((A g).inv t j))‖ ≤ (shortBasisConst E n N : ℝ) ^ 3 by
        simpa [X, G, Matrix.mul_apply] using this
      grw [norm_sum_le]
      simp only [norm_mul]
      grw [norm_sum_le]
      simp only [norm_mul, norm_star]
      grw [hY, hY, nearNorm]
      simp
      ring_nf
      gcongr
      norm_num [NeZero.one_le]
  · simp only [funext_iff, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true,
      mul_one, Matrix.ext_iff] at e
    exact ⟨_, ⟨⟨_, gram_mul_of_gram_eq rfl (gram_inv_of_gram_eq e.1)⟩, rfl⟩, _, by
      simpa [mem_Kf, A, ↓val_inv, mul_assoc, (G _).mul_right_inj.1 (e.1 ▸ e.2)]
        using! IsIntMatrix.one.add ((o g g').sub (o g' g')), eq_mul_of_inv_mul_eq rfl⟩

end GRH
