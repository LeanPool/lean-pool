/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BNTPresentation.SectorBlocking
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.DirectSumSelectors
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.TraceSeparation
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.VerticalForm.FirstSiteBlocking
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.RepresentativeGroupedLemmaL

/-!
# Representative separation after injective blocking

For a BNT canonical-form sector decomposition whose representative tensors are
already injective, the representative word tuples span the full product matrix
algebra at every sufficiently large length.  Pairwise separation gives a fixed
selector suffix, while one-site injectivity gives a full matrix-algebra prefix
at every positive remaining length.

The file also derives the corresponding statement from an unblocked BNT
canonical form and a positive blocking length at which every representative
becomes injective.  Pair separation is proved before blocking at a divisible
word length and transported exactly to the blocked representatives; no
preservation theorem for the full canonical-form structure is assumed.

This is the post-blocking form of the block-injectivity input in
arXiv:1606.00608, lines 318--345.  In particular, line 332 supplies the
injectivity hypothesis after blocking.  No right-unital normalization or
period-window hypothesis is used.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {g : ℕ} {dim : Fin g → ℕ}

/-- Fixed block selectors and block injectivity at one positive length give simultaneous
word-tuple span at every sufficiently large length. -/
theorem eventually_wordTupleSpanTop_of_blockSelectorWords_of_isNBlkInjective
    {α : Type*} [Fintype α] (A : (k : Fin g) → MPTensor α (Fin (dim k)))
    {s p : ℕ} (hSel : HasBlockSelectorWords A s) (hp : 0 < p)
    (hAtP : ∀ k, Kraus.IsNBlkInjective (A k) p) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, WordTupleSpanTop A L := by
  refine ⟨s + p, ?_⟩
  intro L hL
  have hs_le : s ≤ L := by omega
  have hp_le : p ≤ L - s := by omega
  have hSpan := wordTupleSpanTop_of_common_blockInjective_of_blockSelectorWords A
    (fun k => Kraus.isNBlkInjective_of_le hp (hAtP k) hp_le) hSel
  simpa [Nat.sub_add_cancel hs_le] using hSpan

end MPSTensor

namespace MPSTensor.IsLeftCanonicalBNTPresentation

variable {α : Type*} [Fintype α] {P : SectorDecomposition α}

/-- The minimal BNT representatives have full simultaneous word-tuple span at
every sufficiently large length once they have already been made injective by
blocking.

The fixed selector suffix is obtained from the direct-sum separation argument
at the lengths (1), (2), and (6).  For a total length beyond the selector
suffix, injectivity supplies the remaining positive-length prefix.

**Scope restriction (already injectively blocked representatives):** the
hypothesis `∀ j, Kraus.IsInjective (P.basis j)` is the conclusion of the blocking
step in arXiv:1606.00608, line 332.  This theorem does not transport an
unblocked first-site action through that blocking.  See
`docs/paper-gaps/cpgsv17_bicf_block_separation.tex`. -/
theorem eventuallyRepresentativeWordTupleSpan_of_basis_injective
    (hCF : IsLeftCanonicalBNTPresentation P)
    (hInj : ∀ j, Kraus.IsInjective (P.basis j)) :
    P.EventuallyRepresentativeWordTupleSpan := by
  classical
  let : ∀ j : Fin P.basisCount, NeZero (P.basisDim j) :=
    fun j ↦ ⟨(hCF.basis_dim_pos j).ne'⟩
  have hBlkPos : ∀ (j : Fin P.basisCount) (n : ℕ), 0 < n →
      Kraus.IsNBlkInjective (P.basis j) n := by
    intro j n hn
    exact wordSpan_eq_top_of_isInjective (hInj j) hn
  have hIrr : ∀ k, Kraus.IsIrreducibleFamily (P.basis k) :=
    hCF.basis_irreducible
  have hLeft : ∀ k, ∑ i : α, (P.basis k i)ᴴ * (P.basis k i) = 1 :=
    hCF.basis_left_canonical
  have hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (P.basis k) (P.basis k) N)
      Filter.atTop (nhds (1 : ℂ)) :=
    hCF.basis_normalized_self_overlap
  have hBlocks : BlocksNotGaugePhaseEquiv P.basis :=
    hCF.basis_distinct
  have hPair : HasPairBlockSeparatingWords P.basis 6 := by
    simpa using
      (hasPairBlockSeparatingWords_threeBlock_of_blocksNotGaugePhaseEquiv_c1
        P.basis hIrr hLeft hOverlap hBlocks
        (fun j ↦ hBlkPos j 1 (by omega))
        (fun j ↦ hBlkPos j 2 (by omega))
        (fun j ↦ hBlkPos j 6 (by omega))
        (by omega : 0 < 1))
  let selectorLength := (P.basisCount - 1) * 6
  have hSelectors : HasBlockSelectorWords P.basis selectorLength := by
    simpa [selectorLength] using
      hasBlockSelectorWords_of_pairBlockSeparatingWords P.basis hPair
  change ∃ L₀ : ℕ, ∀ L ≥ L₀, WordTupleSpanTop P.basis L
  exact eventually_wordTupleSpanTop_of_blockSelectorWords_of_isNBlkInjective
    P.basis (p := 1) hSelectors (by omega) (fun j => hBlkPos j 1 (by omega))

/-- Common block injectivity of the representatives at a positive length `p` gives pairwise
trace separation of distinct representatives at length `6 * p`, by the three-block
separation argument with Condition C1 at length `2 * p - 1`. -/
private theorem pairTraceSeparatingAt_six_mul_of_common_isNBlkInjective
    (hCF : IsLeftCanonicalBNTPresentation P) {p : ℕ} (hp : 0 < p)
    (hAtP : ∀ j : Fin P.basisCount, Kraus.IsNBlkInjective (P.basis j) p) :
    ∀ k j : Fin P.basisCount, j ≠ k →
      PairTraceSeparatingAt (P.basis k) (P.basis j) (6 * p) := by
  classical
  let : ∀ j : Fin P.basisCount, NeZero (P.basisDim j) :=
    fun j ↦ ⟨(hCF.basis_dim_pos j).ne'⟩
  have hAtLeastP : ∀ (j : Fin P.basisCount) (n : ℕ), p ≤ n →
      Kraus.IsNBlkInjective (P.basis j) n := by
    intro j n hpn
    exact Kraus.isNBlkInjective_of_le hp (hAtP j) hpn
  let L₀ := 2 * p - 1
  have hBlk0 : ∀ j : Fin P.basisCount, Kraus.IsNBlkInjective (P.basis j) L₀ := by
    intro j
    apply hAtLeastP j
    dsimp [L₀]
    omega
  have hBlk1 : ∀ j : Fin P.basisCount, Kraus.IsNBlkInjective (P.basis j) (L₀ + 1) := by
    intro j
    apply hAtLeastP j
    dsimp [L₀]
    omega
  have hBlk3 : ∀ j : Fin P.basisCount,
      Kraus.IsNBlkInjective (P.basis j) ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) := by
    intro j
    apply hAtLeastP j
    dsimp [L₀]
    omega
  have hIrr : ∀ k, Kraus.IsIrreducibleFamily (P.basis k) :=
    hCF.basis_irreducible
  have hLeft : ∀ k, ∑ i : α, (P.basis k i)ᴴ * (P.basis k i) = 1 :=
    hCF.basis_left_canonical
  have hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (P.basis k) (P.basis k) N)
      Filter.atTop (nhds (1 : ℂ)) :=
    hCF.basis_normalized_self_overlap
  have hBlocks : BlocksNotGaugePhaseEquiv P.basis :=
    hCF.basis_distinct
  have hL₀ : 0 < L₀ := by
    dsimp [L₀]
    omega
  have hSepOriginalRaw :=
    forall_pairTraceSeparatingAt_threeBlock_of_blocksNotGaugePhaseEquiv_c1
      P.basis hIrr hLeft hOverlap hBlocks hBlk0 hBlk1 hBlk3 hL₀
  have hLength : (L₀ + 1) + ((L₀ + 1) + (L₀ + 1)) = 6 * p := by
    dsimp [L₀]
    omega
  have hSepOriginal : ∀ k j : Fin P.basisCount, j ≠ k →
      PairTraceSeparatingAt (P.basis k) (P.basis j) (6 * p) := by
    intro k j hjk
    rw [← hLength]
    exact hSepOriginalRaw k j hjk
  exact hSepOriginal

/-- Physical blocking transports the BNT hypotheses needed for simultaneous
representative separation, without asserting preservation of the entire
canonical-form structure.

Suppose `p > 0` and every `p`-blocked representative is injective.  Pair
separation is first obtained for the original representatives at length
`6 * p`, using Condition C1 at length `2 * p - 1`, and is then transported to
length `6` for the blocked representatives.  The resulting selector suffix,
together with injectivity of the blocked representatives, gives simultaneous
word-tuple span at every sufficiently large blocked length.

This is the representative-level form of the blocking and block-injectivity
argument in arXiv:1606.00608, lines 318--344, used in Appendix C.3, Lemma L,
lines 1835--1858. -/
theorem eventuallyRepresentativeWordTupleSpan_block
    (hCF : IsLeftCanonicalBNTPresentation P) (p : ℕ) (hp : 0 < p)
    (hInj : ∀ j, Kraus.IsInjective (Kraus.block (P.basis j) p)) :
    (P.block p).EventuallyRepresentativeWordTupleSpan := by
  classical
  let : ∀ j : Fin P.basisCount, NeZero (P.basisDim j) :=
    fun j ↦ ⟨(hCF.basis_dim_pos j).ne'⟩
  have hAtP : ∀ j : Fin P.basisCount, Kraus.IsNBlkInjective (P.basis j) p := by
    intro j
    exact (Kraus.isNBlkInjective_iff_isInjective_block (P.basis j) p).2 (hInj j)
  have hSepOriginal :=
    pairTraceSeparatingAt_six_mul_of_common_isNBlkInjective hCF hp hAtP
  have hSepBlocked : ∀ k j : Fin P.basisCount, j ≠ k →
      PairTraceSeparatingAt
        (Kraus.block (P.basis k) p)
        (Kraus.block (P.basis j) p) 6 := by
    intro k j hjk
    exact pairTraceSeparatingAt_block
      (P.basis k) (P.basis j) p 6 (hSepOriginal k j hjk)
  have hPair : HasPairBlockSeparatingWords (P.block p).basis 6 := by
    change HasPairBlockSeparatingWords
      (fun j ↦ Kraus.block (P.basis j) p) 6
    exact hasPairBlockSeparatingWords_of_forall_pairTraceSeparatingAt
      (fun j ↦ Kraus.block (P.basis j) p) hSepBlocked
  let selectorLength := (P.basisCount - 1) * 6
  have hSelectors : HasBlockSelectorWords (P.block p).basis selectorLength := by
    change HasBlockSelectorWords (P.block p).basis ((P.basisCount - 1) * 6)
    exact hasBlockSelectorWords_of_pairBlockSeparatingWords (P.block p).basis hPair
  have hBlkPos : ∀ (j : Fin P.basisCount) (n : ℕ), 0 < n →
      Kraus.IsNBlkInjective ((P.block p).basis j) n := by
    intro j n hn
    change Kraus.IsNBlkInjective (Kraus.block (P.basis j) p) n
    exact wordSpan_eq_top_of_isInjective (hInj j) hn
  change ∃ L₁ : ℕ, ∀ L ≥ L₁, WordTupleSpanTop (P.block p).basis L
  exact eventually_wordTupleSpanTop_of_blockSelectorWords_of_isNBlkInjective
    (P.block p).basis (p := 1) hSelectors (by omega)
      (fun j => hBlkPos j 1 (by omega))

/-- The representatives of a BNT canonical form have eventual simultaneous word-tuple span.

Choose a common positive block-injectivity length `p`.  Block injectivity propagates to every
length at least `p`.  The three-block separation argument then gives pairwise separating words
of length `6 * p`; multiplying them gives one selector for each representative.  Appending a
long enough block-injective prefix spans the full product of representative matrix algebras.

Source: arXiv:1606.00608, lines 318--344 and Appendix C.3, lines 1848--1858. -/
theorem eventuallyRepresentativeWordTupleSpan
    (hCF : IsLeftCanonicalBNTPresentation P) :
    P.EventuallyRepresentativeWordTupleSpan := by
  classical
  let : ∀ j : Fin P.basisCount, NeZero (P.basisDim j) :=
    fun j ↦ ⟨(hCF.basis_dim_pos j).ne'⟩
  obtain ⟨p, hp, hAtP⟩ := hCF.exists_common_basis_isNBlkInjective
  have hSep :=
    pairTraceSeparatingAt_six_mul_of_common_isNBlkInjective hCF hp hAtP
  have hPair : HasPairBlockSeparatingWords P.basis (6 * p) :=
    hasPairBlockSeparatingWords_of_forall_pairTraceSeparatingAt P.basis hSep
  let selectorLength := (P.basisCount - 1) * (6 * p)
  have hSelectors : HasBlockSelectorWords P.basis selectorLength := by
    simpa [selectorLength] using
      hasBlockSelectorWords_of_pairBlockSeparatingWords P.basis hPair
  change ∃ L₁ : ℕ, ∀ L ≥ L₁, WordTupleSpanTop P.basis L
  exact eventually_wordTupleSpanTop_of_blockSelectorWords_of_isNBlkInjective
    P.basis hSelectors hp hAtP

/-- Representative-grouped Lemma L for an already injectively blocked BNT
canonical form.

This removes the explicit word-tuple-span hypothesis from the grouped theorem,
but retains the post-blocking injectivity conclusion of arXiv:1606.00608,
line 332.  The grouping and power-sum argument is Appendix C.3, lines
1835--1858. -/
theorem insertedTensor_basis_eq_of_firstSiteActionAgree_of_basis_injective
    (hCF : IsLeftCanonicalBNTPresentation P)
    (hInj : ∀ j, Kraus.IsInjective (P.basis j))
    {Y Z : Matrix α α ℂ}
    (hAct : FirstSiteActionAgree P.toTensor Y Z) :
    ∀ j, insertedTensor Y (P.basis j) = insertedTensor Z (P.basis j) := by
  exact P.insertedTensor_basis_eq_of_firstSiteActionAgree
    (hCF.eventuallyRepresentativeWordTupleSpan_of_basis_injective hInj) hAct

/-- Representative-grouped Lemma L before physical blocking.

Suppose that every representative has full word span at one common positive
length `L`.  Blocking `L + 1` sites makes every representative injective,
while leaving a length-`L` tail after the first-site insertion.  Representative
separation on the blocked tensors gives equality of the induced insertions;
the length-`L` word span then recovers equality of the original insertions.

This is the blocking step of arXiv:1606.00608, lines 318--344, composed with
Appendix C.3, Lemma L, lines 1835--1858.

The common positive length is explicit in this auxiliary theorem.  It is
derived from the BNT canonical-form hypotheses by
`IsLeftCanonicalBNTPresentation.exists_common_basis_isNBlkInjective` and eliminated in
`insertedTensor_basis_eq_of_firstSiteActionAgree` below. -/
theorem insertedTensor_basis_eq_of_firstSiteActionAgree_of_common_blockInjective
    (hCF : IsLeftCanonicalBNTPresentation P) (L : ℕ) (hL : 0 < L)
    (hInj : ∀ j, Kraus.IsNBlkInjective (P.basis j) L)
    {Y Z : Matrix α α ℂ}
    (hAct : FirstSiteActionAgree P.toTensor Y Z) :
    ∀ j, insertedTensor Y (P.basis j) = insertedTensor Z (P.basis j) := by
  classical
  have hInjSucc : ∀ j, Kraus.IsInjective (Kraus.block (P.basis j) (L + 1)) := by
    intro j
    exact (Kraus.isNBlkInjective_iff_isInjective_block (P.basis j) (L + 1)).1
      (Kraus.isNBlkInjective_succ_of_isNBlkInjective (P.basis j) hL (hInj j))
  have hSpan := hCF.eventuallyRepresentativeWordTupleSpan_block
    (L + 1) (by omega) hInjSucc
  have hActBlocked : FirstSiteActionAgree (P.block (L + 1)).toTensor
      (firstSiteActionOnBlock L Y) (firstSiteActionOnBlock L Z) :=
    (hAct.block L).of_sameMPV (P.sameMPV₂_block_toTensor (L + 1))
  have hEq := (P.block (L + 1)).insertedTensor_basis_eq_of_firstSiteActionAgree
    hSpan hActBlocked
  intro j
  exact insertedTensor_eq_of_firstSiteActionOnBlock_block_eq (P.basis j) L (hInj j) (hEq j)

/-- Representative-grouped Lemma L for an unblocked BNT canonical form.

Irreducibility, left-canonicality, and normalized self-overlap force each basis
representative to have period one and hence to be normal.  A common positive
block-injectivity length for the finite representative family then supplies
the blocking hypothesis of the preceding theorem.

Source: arXiv:1606.00608, lines 318--344 and Appendix C.3, Lemma L,
lines 1835--1858; the period-one characterization is the non-periodic
canonical-form condition of arXiv:2011.12127, lines 1815--1837. -/
theorem insertedTensor_basis_eq_of_firstSiteActionAgree
    (hCF : IsLeftCanonicalBNTPresentation P)
    {Y Z : Matrix α α ℂ}
    (hAct : FirstSiteActionAgree P.toTensor Y Z) :
    ∀ j, insertedTensor Y (P.basis j) = insertedTensor Z (P.basis j) := by
  obtain ⟨L, hL, hInj⟩ := hCF.exists_common_basis_isNBlkInjective
  exact hCF.insertedTensor_basis_eq_of_firstSiteActionAgree_of_common_blockInjective
    L hL hInj hAct

/-- Same-MPV transport of representative-grouped Lemma L for an unblocked BNT
canonical form.

Source: arXiv:1606.00608, lines 318--344 and Appendix C.3, Lemma L,
lines 1835--1858. -/
theorem insertedTensor_basis_eq_of_sameMPV₂Pos_firstSiteActionAgree
    {D : ℕ} (A : MPTensor α (Fin D)) (hCF : IsLeftCanonicalBNTPresentation P)
    (hAP : SameMPV₂Pos A P.toTensor)
    {Y Z : Matrix α α ℂ}
    (hAct : FirstSiteActionAgree A Y Z) :
    ∀ j, insertedTensor Y (P.basis j) = insertedTensor Z (P.basis j) := by
  exact hCF.insertedTensor_basis_eq_of_firstSiteActionAgree (hAct.of_sameMPVPos hAP)

end MPSTensor.IsLeftCanonicalBNTPresentation
