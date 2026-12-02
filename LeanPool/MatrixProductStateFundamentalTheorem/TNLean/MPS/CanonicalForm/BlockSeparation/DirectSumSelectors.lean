/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.DirectSumUniqueness
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.Selectors
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical

/-!
# Direct-sum selectors for bases of normal tensors

This file connects BNT block separation to the generic pair-separation,
selector, and simultaneous word-span conclusions used by downstream MPS
arguments. Both the direct injectivity and finite-Condition-C1 chains are kept
at the BNT layer.

It also contains the following results.

* `MPSTensor.three_mul_pred_mul_pow_four_add_one_le_three_mul_pow_five` and
  `IsLeftCanonicalBNTPresentation.exists_basis_wordTupleSpanTop_le_three_totalDim_pow_five`
  (in `MPSTensor`): BNT input for the equal-size direct-sum branch.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

section DirectSumSelectors

variable {d L : ℕ}

/-- Same-dimension BNT-separated blocks give the equal-size direct-sum
directness conclusion once the direct-sum injectivity hypotheses are supplied.

This is the BNT-facing form of the equal-size branch of the direct-sum proof in
arXiv:quant-ph/0608197, lines 1346--1408. The theorem does
not infer injectivity or transport non-equivalence through blocking; those
inputs remain explicit. It is exported for the pair-trace theorem below and for
downstream direct-sum comparisons that need the image-space directness statement
before applying trace separation. -/
theorem groundSpace_inf_eq_bot_of_blocksNotGaugePhaseEquiv_same_dim_of_dim_ge
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPSTensor d (dim k))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : Fin d, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv (α := Fin d) A)
    {j k : Fin r} (hjk : j ≠ k) (hdim : dim j = dim k)
    (hAj_blk : Kraus.IsNBlkInjective (cast (congr_arg (MPSTensor d) hdim) (A j)) L)
    (hAk_blk : Kraus.IsNBlkInjective (A k) L)
    (hAj_inj : Kraus.IsInjective (cast (congr_arg (MPSTensor d) hdim) (A j)))
    (hAk_inj : Kraus.IsInjective (A k))
    (hL : 1 < L) :
    groundSpace (cast (congr_arg (MPSTensor d) hdim) (A j)) (L + (L + L)) ⊓
        groundSpace (A k) (L + (L + L)) = ⊥ := by
  obtain ⟨N, hNmin, hSep⟩ :=
    exists_ge_not_forall_mpv_eq_mul_of_blocksNotGaugePhaseEquiv_of_irreducible_TP
      A hIrr hLeft hOverlap hBlocks hjk hdim (max 2 L)
  have hN : 2 ≤ N := le_trans (Nat.le_max_left 2 L) hNmin
  have hLN : L ≤ N := le_trans (Nat.le_max_right 2 L) hNmin
  exact groundSpace_inf_eq_bot_of_exists_not_forall_mpv_eq_mul_of_dim_ge
    hAj_blk hAk_blk hAj_inj hAk_inj le_rfl hL ⟨N, hN, hLN, hSep⟩

/-- Same-dimension BNT-separated blocks give the PGVWC directness conclusion from
Condition C1 at a finite length \(L_0\).

The proof in arXiv:quant-ph/0608197, lines 1346--1408, first uses Condition
C1 in each block at length \(L_0\), then compares the spaces
\(\mathcal G_{L_0+1}^{A^j}\). This version follows that length convention and
does not assume one-site injectivity. -/
theorem groundSpace_inf_eq_bot_of_blocksNotGaugePhaseEquiv_same_dim_of_dim_ge_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPSTensor d (dim k))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : Fin d, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv (α := Fin d) A)
    {j k : Fin r} (hjk : j ≠ k) (hdim : dim j = dim k)
    {L₀ : ℕ}
    (hAj_c1 : Kraus.IsNBlkInjective (cast (congr_arg (MPSTensor d) hdim) (A j)) L₀)
    (hAk_c1 : Kraus.IsNBlkInjective (A k) L₀)
    (hAj_blk : Kraus.IsNBlkInjective
      (cast (congr_arg (MPSTensor d) hdim) (A j)) (L₀ + 1))
    (hAk_blk : Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hL₀ : 0 < L₀) :
    groundSpace (cast (congr_arg (MPSTensor d) hdim) (A j))
        ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ⊓
      groundSpace (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) = ⊥ := by
  obtain ⟨N, hNmin, hSep⟩ :=
    exists_ge_not_forall_mpv_eq_mul_of_blocksNotGaugePhaseEquiv_of_irreducible_TP
      A hIrr hLeft hOverlap hBlocks hjk hdim (max 2 (L₀ + 2))
  have hN : 2 ≤ N := le_trans (Nat.le_max_left 2 (L₀ + 2)) hNmin
  have hNlarge : L₀ + 1 < N := by
    have hge : L₀ + 2 ≤ N := le_trans (Nat.le_max_right 2 (L₀ + 2)) hNmin
    omega
  exact groundSpace_inf_eq_bot_of_exists_not_forall_mpv_eq_mul_of_dim_ge_succ
    hAj_c1 hAk_c1 hAj_blk hAk_blk le_rfl hL₀ ⟨N, hN, hNlarge, hSep⟩

/-- Same-dimension BNT-separated blocks give homogeneous pair trace separation
at the three-block length once the direct-sum injectivity hypotheses are
supplied.

This is the pair-trace form consumed by selector and word-span constructions.
The theorem still does not infer block injectivity at either length; those
remain explicit direct-sum inputs. -/
theorem pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_same_dim_of_dim_ge
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPSTensor d (dim k))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : Fin d, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv (α := Fin d) A)
    {j k : Fin r} (hjk : j ≠ k) (hdim : dim j = dim k)
    (hAj_blk : Kraus.IsNBlkInjective (cast (congr_arg (MPSTensor d) hdim) (A j)) L)
    (hAk_blk : Kraus.IsNBlkInjective (A k) L)
    (hAj_blk3 : Kraus.IsNBlkInjective
      (cast (congr_arg (MPSTensor d) hdim) (A j)) (L + (L + L)))
    (hAk_blk3 : Kraus.IsNBlkInjective (A k) (L + (L + L)))
    (hAj_inj : Kraus.IsInjective (cast (congr_arg (MPSTensor d) hdim) (A j)))
    (hAk_inj : Kraus.IsInjective (A k))
    (hL : 1 < L) :
    PairTraceSeparatingAt
    (cast (congr_arg (MPSTensor d) hdim) (A j)) (A k) (L + (L + L)) := by
  exact pairTraceSeparatingAt_of_groundSpace_inf_eq_bot_of_isNBlkInjective
    (groundSpace_inf_eq_bot_of_blocksNotGaugePhaseEquiv_same_dim_of_dim_ge
      A hIrr hLeft hOverlap hBlocks hjk hdim hAj_blk hAk_blk hAj_inj hAk_inj hL)
    hAj_blk3 hAk_blk3

/-- Same-dimension BNT-separated blocks give homogeneous pair trace separation
at the PGVWC length \(3(L_0+1)\), assuming Condition C1 at \(L_0\) and the
corresponding block injectivity at \(L_0+1\) and \(3(L_0+1)\). -/
theorem pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_same_dim_of_dim_ge_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPSTensor d (dim k))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : Fin d, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv (α := Fin d) A)
    {j k : Fin r} (hjk : j ≠ k) (hdim : dim j = dim k)
    {L₀ : ℕ}
    (hAj_c1 : Kraus.IsNBlkInjective (cast (congr_arg (MPSTensor d) hdim) (A j)) L₀)
    (hAk_c1 : Kraus.IsNBlkInjective (A k) L₀)
    (hAj_blk : Kraus.IsNBlkInjective
      (cast (congr_arg (MPSTensor d) hdim) (A j)) (L₀ + 1))
    (hAk_blk : Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hAj_blk3 : Kraus.IsNBlkInjective
      (cast (congr_arg (MPSTensor d) hdim) (A j))
      ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hAk_blk3 : Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hL₀ : 0 < L₀) :
    PairTraceSeparatingAt
      (cast (congr_arg (MPSTensor d) hdim) (A j)) (A k)
      ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) := by
  exact pairTraceSeparatingAt_of_groundSpace_inf_eq_bot_of_isNBlkInjective
    (groundSpace_inf_eq_bot_of_blocksNotGaugePhaseEquiv_same_dim_of_dim_ge_c1
      A hIrr hLeft hOverlap hBlocks hjk hdim hAj_c1 hAk_c1 hAj_blk hAk_blk hL₀)
    hAj_blk3 hAk_blk3

/-- Numbered-alphabet form, transported to any alphabet below. -/
private theorem forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_fin
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPSTensor d (dim k))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : Fin d, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv (α := Fin d) A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L)
    (hBlk3 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L + (L + L)))
    (hInj : ∀ k : Fin r, Kraus.IsInjective (A k))
    (hL : 1 < L) :
    ∀ k j : Fin r, j ≠ k → PairTraceSeparatingAt (A k) (A j) (L + (L + L)) := by
  intro k j hjk
  by_cases hdim : dim k = dim j
  · apply pairTraceSeparatingAt_uncast_left hdim
    exact pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_same_dim_of_dim_ge
      A hIrr hLeft hOverlap hBlocks hjk.symm hdim
      ((isNBlkInjective_cast_dim hdim (A k) L).2 (hBlk k))
      (hBlk j)
      ((isNBlkInjective_cast_dim hdim (A k) (L + (L + L))).2 (hBlk3 k))
      (hBlk3 j)
      ((isInjective_cast_dim hdim (A k)).2 (hInj k))
      (hInj j) hL
  · exact pairTraceSeparatingAt_threeBlock_of_isNBlkInjective_of_dim_ne
      (hBlk k) (hBlk j) (hBlk3 k) (hBlk3 j) hdim

/-- Numbered-alphabet form, transported to any alphabet below. -/
private theorem forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_c1_fin
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPSTensor d (dim k))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : Fin d, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv (α := Fin d) A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hBlk1 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hBlk3 : ∀ k : Fin r,
      Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hL₀ : 0 < L₀) :
    ∀ k j : Fin r, j ≠ k →
      PairTraceSeparatingAt (A k) (A j)
        ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) := by
  intro k j hjk
  by_cases hdim : dim k = dim j
  · apply pairTraceSeparatingAt_uncast_left hdim
    exact pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_same_dim_of_dim_ge_c1
      A hIrr hLeft hOverlap hBlocks hjk.symm hdim
      ((isNBlkInjective_cast_dim hdim (A k) L₀).2 (hBlk0 k))
      (hBlk0 j)
      ((isNBlkInjective_cast_dim hdim (A k) (L₀ + 1)).2 (hBlk1 k))
      (hBlk1 j)
      ((isNBlkInjective_cast_dim hdim (A k)
        ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1)))).2 (hBlk3 k))
      (hBlk3 j)
      hL₀
  · exact pairTraceSeparatingAt_threeBlock_of_isNBlkInjective_of_dim_ne
      (hBlk1 k) (hBlk1 j) (hBlk3 k) (hBlk3 j) hdim

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Physical relabelling along an equivalence preserves homogeneous pair trace
separation. -/
theorem pairTraceSeparatingAt_reindexPhysical_equiv {α₁ α₂ : Type*} {D₁ D₂ : ℕ}
    (e : α₁ ≃ α₂) (A : MPTensor α₂ (Fin D₁)) (B : MPTensor α₂ (Fin D₂)) (S : ℕ) :
    PairTraceSeparatingAt (Kraus.reindexPhysical e A) (Kraus.reindexPhysical e B) S ↔
      PairTraceSeparatingAt A B S := by
  simp only [PairTraceSeparatingAt, Kraus.evalWord_reindexPhysical, List.map_ofFn]
  refine ⟨fun h ΔA ΔB hw ↦ h ΔA ΔB fun w ↦ hw (e ∘ w), fun h ΔA ΔB hw ↦ h ΔA ΔB fun w ↦ ?_⟩
  simpa [Function.comp_def] using hw (e.symm ∘ w)

omit [DecidableEq α] in
/-- BNT-separated blocks give a common three-block homogeneous pair trace
separation length for every ordered pair, once the direct-sum injectivity
hypotheses are supplied.

The same-dimension branch uses the BNT non-gauge-equivalence witness.  The
unequal-dimension branch uses the strict-size part of the direct-sum argument.
No block injectivity is inferred here; the direct-sum hypotheses remain
explicit. -/
theorem forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L)
    (hBlk3 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L + (L + L)))
    (hInj : ∀ k : Fin r, Kraus.IsInjective (A k))
    (hL : 1 < L) :
    ∀ k j : Fin r, j ≠ k → PairTraceSeparatingAt (A k) (A j) (L + (L + L)) := by
  let e := (Fintype.equivFin α).symm
  intro k j hjk
  refine (pairTraceSeparatingAt_reindexPhysical_equiv e (A k) (A j) _).1 ?_
  exact forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_fin
      (fun k ↦ Kraus.reindexPhysical e (A k))
    (fun k ↦ (Kraus.isIrreducibleFamily_reindexPhysical_equiv e (A k)).2 (hIrr k))
    (fun k ↦ by rw [← hLeft k]; exact e.sum_comp fun i ↦ (A k i)ᴴ * A k i)
    (fun k ↦ by simpa only [mpvOverlap_reindexPhysical_equiv] using hOverlap k)
    (hBlocks.reindexPhysical e)
    (fun k ↦ (isNBlkInjective_reindexPhysical_equiv e (A k) L).2 (hBlk k))
    (fun k ↦ (isNBlkInjective_reindexPhysical_equiv e (A k) _).2 (hBlk3 k))
    (fun k ↦ (isInjective_reindexPhysical_equiv e (A k)).2 (hInj k))
    hL k j hjk

omit [DecidableEq α] in
/-- BNT-separated blocks give the PGVWC pair trace separation length from
Condition C1 at \(L_0\), without the one-site special case of Condition C1.

The length is \(3(L_0+1)\), written as
\((L_0+1)+((L_0+1)+(L_0+1))\) to match the formal concatenation of the three
blocks in arXiv:quant-ph/0608197, lines 1346--1408. -/
theorem forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hBlk1 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hBlk3 : ∀ k : Fin r,
      Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hL₀ : 0 < L₀) :
    ∀ k j : Fin r, j ≠ k →
      PairTraceSeparatingAt (A k) (A j)
        ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) := by
  let e := (Fintype.equivFin α).symm
  intro k j hjk
  refine (pairTraceSeparatingAt_reindexPhysical_equiv e (A k) (A j) _).1 ?_
  exact forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_c1_fin
      (fun k ↦ Kraus.reindexPhysical e (A k))
    (fun k ↦ (Kraus.isIrreducibleFamily_reindexPhysical_equiv e (A k)).2 (hIrr k))
    (fun k ↦ by rw [← hLeft k]; exact e.sum_comp fun i ↦ (A k i)ᴴ * A k i)
    (fun k ↦ by simpa only [mpvOverlap_reindexPhysical_equiv] using hOverlap k)
    (hBlocks.reindexPhysical e)
    (fun k ↦ (isNBlkInjective_reindexPhysical_equiv e (A k) L₀).2 (hBlk0 k))
    (fun k ↦ (isNBlkInjective_reindexPhysical_equiv e (A k) _).2 (hBlk1 k))
    (fun k ↦ (isNBlkInjective_reindexPhysical_equiv e (A k) _).2 (hBlk3 k))
    hL₀ k j hjk

omit [DecidableEq α] in
/-- For at least two BNT representatives, the direct-sum word tuples span the
full product algebra at the source length \(3(r-1)(L_0+1)\).

The pairwise three-block argument supplies an arbitrary value on one block and
zero on an anchor block. Identity--zero pair selectors remove the remaining
blocks without a separate injective prefix. This is the induction length in
arXiv:quant-ph/0608197, lines 1346--1408. -/
theorem wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hBlk1 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hBlk3 : ∀ k : Fin r,
      Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hL₀ : 0 < L₀) (hr : 2 ≤ r) :
    WordTupleSpanTop A
      ((r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1)))) :=
  wordTupleSpanTop_mul_pred_of_forall_pairTraceSeparatingAt A hr
    (forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_c1
      A hIrr hLeft hOverlap hBlocks hBlk0 hBlk1 hBlk3 hL₀)

omit [DecidableEq α] in
/-- Existential common-length form of
`forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv`.

Packages the universal pair-separation result into an existential: there is a
single finite length at which every ordered pair of distinct blocks is
trace-separated. -/
theorem exists_forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L)
    (hBlk3 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L + (L + L)))
    (hInj : ∀ k : Fin r, Kraus.IsInjective (A k))
    (hL : 1 < L) :
    ∃ S : ℕ, ∀ k j : Fin r, j ≠ k → PairTraceSeparatingAt (A k) (A j) S :=
  ⟨L + (L + L),
    forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv
      A hIrr hLeft hOverlap hBlocks hBlk hBlk3 hInj hL⟩

omit [DecidableEq α] in
/-- BNT-separated blocks give common pairwise block-separating equations at the
three-block length, once the direct-sum injectivity hypotheses are supplied.

This is the selector-facing consequence of the direct-sum input in
arXiv:quant-ph/0608197, lines 1346--1408: homogeneous trace separation at
\(L+(L+L)\) is converted into equations selecting one block against another. -/
theorem hasPairBlockSeparatingWords_threeBlock_of_blocksNotGaugePhaseEquiv
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L)
    (hBlk3 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L + (L + L)))
    (hInj : ∀ k : Fin r, Kraus.IsInjective (A k))
    (hL : 1 < L) :
    HasPairBlockSeparatingWords A (L + (L + L)) :=
  hasPairBlockSeparatingWords_of_forall_pairTraceSeparatingAt A
    (forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv
      A hIrr hLeft hOverlap hBlocks hBlk hBlk3 hInj hL)

omit [DecidableEq α] in
/-- BNT-separated blocks give common pairwise block-separating equations at
length \(3(L_0+1)\) from Condition C1 at \(L_0\). -/
theorem hasPairBlockSeparatingWords_threeBlock_of_blocksNotGaugePhaseEquiv_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hBlk1 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hBlk3 : ∀ k : Fin r,
      Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hL₀ : 0 < L₀) :
    HasPairBlockSeparatingWords A ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) :=
  hasPairBlockSeparatingWords_of_forall_pairTraceSeparatingAt A
    (forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_c1
      A hIrr hLeft hOverlap hBlocks hBlk0 hBlk1 hBlk3 hL₀)

omit [DecidableEq α] in
/-- Finite-C1 version of the BNT direct-sum product span.

The simultaneous block-word tuples span the full product algebra at
\[
  (L_0+1)+(r-1)\,3(L_0+1).
\]
The proof follows PGVWC07 by using Condition C1 at \(L_0\), the source
comparison length \(L_0+1\), and the three-block separation length
\(3(L_0+1)\). -/
theorem wordTupleSpanTop_of_blocksNotGaugePhaseEquiv_directSum_selectors_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    {L₀ : ℕ}
    (hBlk0 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hBlk1 : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) (L₀ + 1))
    (hBlk3 : ∀ k : Fin r,
      Kraus.IsNBlkInjective (A k) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))))
    (hL₀ : 0 < L₀) :
    WordTupleSpanTop A
      ((L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1)))) := by
  classical
  exact wordTupleSpanTop_of_common_blockInjective_of_pairBlockSeparatingWords A hBlk1
      (hasPairBlockSeparatingWords_threeBlock_of_blocksNotGaugePhaseEquiv_c1
        A hIrr hLeft hOverlap hBlocks hBlk0 hBlk1 hBlk3 hL₀)

end DirectSumSelectors

section BNTDirectSum

/-!
## BNT input for the equal-size direct-sum branch

This file connects the same-dimension BNT separation hypothesis to the
parent-Hamiltonian uniqueness input in the direct-sum proof of
arXiv:quant-ph/0608197, lines 1346--1408.

The intermediate statements keep the direct-sum hypotheses explicit:
`BlocksNotGaugePhaseEquiv` gives the long-chain non-proportional MPV witness,
while injectivity and finite-length block injectivity are separate inputs to
the parent-Hamiltonian argument. The final theorem derives these inputs from a
BNT canonical form and proves the source bound \(3D^5\).
-/

variable {d L : ℕ}

/-- The elementary numerical estimate in the sharp BNT block-separation bound. -/
theorem three_mul_pred_mul_pow_four_add_one_le_three_mul_pow_five
    {D : ℕ} (hD : 0 < D) :
    3 * ((D - 1) * (D ^ 4 + 1)) ≤ 3 * D ^ 5 := by
  have hDleD4 : D ≤ D ^ 4 := by
    simpa using (pow_le_pow_right' (a := D) hD (by omega : 1 ≤ 4))
  have hDsubLeD4 : D - 1 ≤ D ^ 4 :=
    (Nat.sub_le D 1).trans hDleD4
  have hCore : (D - 1) * (D ^ 4 + 1) ≤ D ^ 5 := by
    calc
      (D - 1) * (D ^ 4 + 1) = (D - 1) * D ^ 4 + (D - 1) := by ring
      _ ≤ (D - 1) * D ^ 4 + D ^ 4 := Nat.add_le_add_left hDsubLeD4 _
      _ = (D - 1) * D ^ 4 + 1 * D ^ 4 := by rw [one_mul]
      _ = ((D - 1) + 1) * D ^ 4 := (Nat.add_mul (D - 1) 1 (D ^ 4)).symm
      _ = D * D ^ 4 := by rw [Nat.sub_add_cancel (by omega)]
      _ = D ^ 5 := by ring
  exact Nat.mul_le_mul_left 3 hCore

namespace IsLeftCanonicalBNTPresentation

variable {P : SectorDecomposition (Fin d)}

/-- A BNT canonical form has a simultaneous representative word span at some
positive length at most \(3D^5\), where \(D\) is the total bond dimension.

For two or more representatives, this is the source estimate
\(3(g-1)(D^4+1)\leq 3D^5\). For one representative, ordinary block
injectivity at \(D^4\) gives the conclusion. This is the sharp
block-injectivity proposition of arXiv:1606.00608, lines 340--345. -/
theorem exists_basis_wordTupleSpanTop_le_three_totalDim_pow_five
    (hCF : IsLeftCanonicalBNTPresentation P) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 3 * P.totalDim ^ 5 ∧ WordTupleSpanTop P.basis N := by
  classical
  let j₀ : Fin P.basisCount := ⟨0, hCF.basisCount_pos⟩
  have hDpos : 0 < P.totalDim :=
    lt_of_lt_of_le (hCF.basis_dim_pos j₀) (P.basisDim_le_totalDim j₀)
  have hD4pos : 0 < P.totalDim ^ 4 := Nat.pow_pos hDpos
  have hBlk0 : ∀ j : Fin P.basisCount,
      Kraus.IsNBlkInjective (P.basis j) (P.totalDim ^ 4) :=
    hCF.basis_isNBlkInjective_totalDim_pow_four
  by_cases hCountOne : P.basisCount = 1
  · refine ⟨P.totalDim ^ 4, hD4pos, ?_, ?_⟩
    · calc
        P.totalDim ^ 4 = P.totalDim ^ 4 * 1 := by simp
        _ ≤ P.totalDim ^ 4 * (3 * P.totalDim) := by
          exact Nat.mul_le_mul_left _ (by omega)
        _ = 3 * P.totalDim ^ 5 := by ring
    · exact wordTupleSpanTop_of_card_eq_one_of_isNBlkInjective
        P.basis hCountOne hBlk0
  · have hCountTwo : 2 ≤ P.basisCount := by
      have hCountPos : 0 < P.basisCount :=
        lt_of_le_of_lt (Nat.zero_le j₀) j₀.isLt
      omega
    let : ∀ j : Fin P.basisCount, NeZero (P.basisDim j) :=
      fun j ↦ ⟨(hCF.basis_dim_pos j).ne'⟩
    have hBlk1 : ∀ j : Fin P.basisCount,
        Kraus.IsNBlkInjective (P.basis j) (P.totalDim ^ 4 + 1) := by
      intro j
      exact Kraus.isNBlkInjective_of_le hD4pos (hBlk0 j) (by omega)
    have hBlk3 : ∀ j : Fin P.basisCount,
        Kraus.IsNBlkInjective (P.basis j)
          ((P.totalDim ^ 4 + 1) +
            ((P.totalDim ^ 4 + 1) + (P.totalDim ^ 4 + 1))) := by
      intro j
      exact Kraus.isNBlkInjective_of_le hD4pos (hBlk0 j) (by omega)
    have hIrr : ∀ k, Kraus.IsIrreducibleFamily (P.basis k) :=
      hCF.basis_irreducible
    have hLeft : ∀ k, ∑ i : Fin d, (P.basis k i)ᴴ * (P.basis k i) = 1 :=
      hCF.basis_left_canonical
    have hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (P.basis k) (P.basis k) N)
        Filter.atTop (nhds (1 : ℂ)) :=
      hCF.basis_normalized_self_overlap
    have hSpan : WordTupleSpanTop P.basis
        ((P.basisCount - 1) *
          ((P.totalDim ^ 4 + 1) +
            ((P.totalDim ^ 4 + 1) + (P.totalDim ^ 4 + 1)))) :=
      wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1
        P.basis hIrr hLeft hOverlap hCF.basis_distinct
        hBlk0 hBlk1 hBlk3 hD4pos hCountTwo
    refine ⟨(P.basisCount - 1) *
      ((P.totalDim ^ 4 + 1) +
        ((P.totalDim ^ 4 + 1) + (P.totalDim ^ 4 + 1))), ?_, ?_, hSpan⟩
    · exact Nat.mul_pos (by omega) (by omega)
    · have hCountLe : P.basisCount ≤ P.totalDim :=
        P.basisCount_le_totalDim hCF.basis_dim_pos
      have hPredLe : P.basisCount - 1 ≤ P.totalDim - 1 :=
        Nat.sub_le_sub_right hCountLe 1
      have hFirst :
          (P.basisCount - 1) *
              ((P.totalDim ^ 4 + 1) +
                ((P.totalDim ^ 4 + 1) + (P.totalDim ^ 4 + 1))) ≤
            (P.totalDim - 1) *
              ((P.totalDim ^ 4 + 1) +
                ((P.totalDim ^ 4 + 1) + (P.totalDim ^ 4 + 1))) :=
        Nat.mul_le_mul_right _ hPredLe
      refine hFirst.trans ?_
      calc
        (P.totalDim - 1) *
            ((P.totalDim ^ 4 + 1) +
              ((P.totalDim ^ 4 + 1) + (P.totalDim ^ 4 + 1))) =
            3 * ((P.totalDim - 1) * (P.totalDim ^ 4 + 1)) := by ring
        _ ≤ 3 * P.totalDim ^ 5 :=
          three_mul_pred_mul_pow_four_add_one_le_three_mul_pow_five hDpos

end IsLeftCanonicalBNTPresentation

end BNTDirectSum

end MPSTensor
