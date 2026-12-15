/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.TraceSeparation
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.PerCopyHorizontalCF

/-!
# Selector constructors for MPDO biCF

This module builds block-selector word families from pairwise separation and
collects the resulting finite-length witnesses into horizontal canonical-form
data. It also proves the direct-sum interpolation step: a common full pair span
at length $S$ gives a full simultaneous span at length $(r-1)S$, without
adding a positive-length padding or an injective prefix.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {r : ℕ} {dim : Fin r → ℕ}

/-- Full pair product-span realizes an arbitrary matrix on the first block and
zero on the second, without prescribing the values on the remaining blocks. -/
theorem exists_mem_span_wordTuple_eq_and_eq_zero_of_pairWordTupleSpanTop [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    {k j : Fin r} (hSpan : PairWordTupleSpanTop (A k) (A j) S)
    (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) :
    ∃ M : (l : Fin r) → Matrix (Fin (dim l)) (Fin (dim l)) ℂ,
      M ∈ Submodule.span ℂ (Set.range (wordTuple A S)) ∧ M k = X ∧ M j = 0 := by
  have : Fintype α := Fintype.ofFinite α
  classical
  have htarget : (X, (0 : Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) ∈
      Submodule.span ℂ (Set.range (pairWordTuple (A k) (A j) S)) := by
    rw [hSpan]
    exact Submodule.mem_top
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp htarget with ⟨c, hc⟩
  let M : (l : Fin r) → Matrix (Fin (dim l)) (Fin (dim l)) ℂ :=
    fun l => ∑ w : Fin S → α, c w • Kraus.evalWord (A l) (List.ofFn w)
  refine ⟨M, ?_, ?_, ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, ?_⟩
    ext l
    simp [M, wordTuple]
  · have hk := congrArg
      (LinearMap.fst ℂ (Matrix (Fin (dim k)) (Fin (dim k)) ℂ)
        (Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) hc
    simpa [M, pairWordTuple, Fintype.linearCombination_apply] using hk
  · have hj := congrArg
      (LinearMap.snd ℂ (Matrix (Fin (dim k)) (Fin (dim k)) ℂ)
        (Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) hc
    simpa [M, pairWordTuple, Fintype.linearCombination_apply] using hj

/-- Pair product-span at length $S$ gives a length-$S$ selector for the first
block of the pair. -/
theorem hasBlockSelectorOn_of_pairWordTupleSpanTop [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    {k j : Fin r} (hSpan : PairWordTupleSpanTop (A k) (A j) S) :
    HasBlockSelectorOn A k S {j} := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨M, hM, hMk, hMj⟩ :=
    exists_mem_span_wordTuple_eq_and_eq_zero_of_pairWordTupleSpanTop
      A hSpan (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)
  refine ⟨M, hM, hMk, ?_⟩
  intro l hl
  have hlj : l = j := by simpa using hl
  subst l
  exact hMj

/-- Pair trace-separation at length `S` gives a length-`S` selector for the
first block of the pair. -/
theorem hasBlockSelectorOn_of_pairTraceSeparatingAt [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    {k j : Fin r} (hSep : PairTraceSeparatingAt (A k) (A j) S) :
    HasBlockSelectorOn A k S {j} := by
  have : Fintype α := Fintype.ofFinite α
  exact hasBlockSelectorOn_of_pairWordTupleSpanTop A
      (pairWordTupleSpanTop_of_pairTraceSeparatingAt (A k) (A j) hSep)

/-- A common pair product-span length for all ordered distinct pairs gives
pairwise block separators. -/
theorem hasPairBlockSeparatingWords_of_forall_pairWordTupleSpanTop [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (hSpan : ∀ k j : Fin r, j ≠ k → PairWordTupleSpanTop (A k) (A j) S) :
    HasPairBlockSeparatingWords A S := by
  have : Fintype α := Fintype.ofFinite α
  intro k j hjk
  exact hasBlockSelectorOn_of_pairWordTupleSpanTop A (hSpan k j hjk)

/-- A common pair trace-separation length for all ordered distinct pairs gives
pairwise block separators. -/
theorem hasPairBlockSeparatingWords_of_forall_pairTraceSeparatingAt [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (hSep : ∀ k j : Fin r, j ≠ k → PairTraceSeparatingAt (A k) (A j) S) :
    HasPairBlockSeparatingWords A S := by
  have : Fintype α := Fintype.ofFinite α
  intro k j hjk
  exact hasBlockSelectorOn_of_pairTraceSeparatingAt A (hSep k j hjk)

/-- Existential form of the pair trace-separation criterion for pairwise block
separators. -/
theorem exists_hasPairBlockSeparatingWords_of_exists_forall_pairTraceSeparatingAt [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hSep : ∃ S : ℕ,
      ∀ k j : Fin r, j ≠ k → PairTraceSeparatingAt (A k) (A j) S) :
    ∃ S : ℕ, HasPairBlockSeparatingWords A S := by
  have : Fintype α := Fintype.ofFinite α
  rcases hSep with ⟨S, hS⟩
  exact ⟨S, hasPairBlockSeparatingWords_of_forall_pairTraceSeparatingAt A hS⟩

/-- Right-canonical normalization propagates a full simultaneous word-tuple
span by one site.

If the length-$L$ word tuples span the full product matrix algebra, represent
the tuple $j\mapsto (A^j_a)^\dagger M_j$ at that length, prepend $A^j_a$, and
sum over $a$. The normalization
$$
  \sum_a A^j_a(A^j_a)^\dagger=I
$$
then recovers the arbitrary target tuple $M$ at length $L+1$.

This is the simultaneous-tuple form of the unital propagation in
arXiv:quant-ph/0608197, lines 893--898. -/
theorem wordTupleSpanTop_succ_of_unital [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L : ℕ} (hSpan : WordTupleSpanTop A L)
    (hUnital : ∀ k : Fin r, ∑ a : α, A k a * (A k a)ᴴ = 1) :
    WordTupleSpanTop A (L + 1) := by
  classical
  unfold WordTupleSpanTop at hSpan ⊢
  apply top_unique
  intro M _
  have hN : ∀ a : α,
      (fun k : Fin r ↦ (A k a)ᴴ * M k) ∈
        Submodule.span ℂ (Set.range (wordTuple A L)) := by
    simp [hSpan]
  have hLetter : ∀ a : α,
      wordTuple A 1 (fun _ ↦ a) ∈
        Submodule.span ℂ (Set.range (wordTuple A 1)) :=
    fun a ↦ Submodule.subset_span ⟨fun _ ↦ a, rfl⟩
  have hProduct : ∀ a : α,
      (fun k : Fin r ↦
        wordTuple A 1 (fun _ ↦ a) k * ((A k a)ᴴ * M k)) ∈
          Submodule.span ℂ (Set.range (wordTuple A (1 + L))) :=
    fun a ↦ pointwise_mul_mem_span_wordTuple_add A (hLetter a) (hN a)
  have hSum : (∑ a : α, fun k : Fin r ↦
      wordTuple A 1 (fun _ ↦ a) k * ((A k a)ᴴ * M k)) ∈
        Submodule.span ℂ (Set.range (wordTuple A (1 + L))) :=
    Submodule.sum_mem _ fun a _ ↦ hProduct a
  have hSumEq : (∑ a : α, fun k : Fin r ↦
      wordTuple A 1 (fun _ ↦ a) k * ((A k a)ᴴ * M k)) = M := by
    funext k
    rw [Finset.sum_apply]
    simp only [wordTuple, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
      Kraus.evalWord_nil, mul_one]
    simp_rw [← Matrix.mul_assoc]
    rw [← Finset.sum_mul, hUnital k, one_mul]
  rw [hSumEq] at hSum
  rw [Nat.add_comm 1 L] at hSum
  exact hSum

/-- Right-canonical normalization propagates a full simultaneous word-tuple
span to every larger length. This is the induction-based extension of the one-step
propagation in arXiv:quant-ph/0608197, lines 893--898. -/
theorem wordTupleSpanTop_of_ge_of_unital [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L n : ℕ} (hSpan : WordTupleSpanTop A L)
    (hUnital : ∀ k : Fin r, ∑ a : α, A k a * (A k a)ᴴ = 1)
    (hLn : L ≤ n) :
    WordTupleSpanTop A n := by
  exact Nat.le_induction hSpan
    (fun m _ h ↦ wordTupleSpanTop_succ_of_unital A h hUnital) n hLn

/-- Multiplying two partial selectors for the same block produces a selector
that vanishes on the union of their target sets. -/
theorem HasBlockSelectorOn.mul
    {A : (k : Fin r) → MPTensor α (Fin (dim k))} {k : Fin r}
    {L S : ℕ} {targets₁ targets₂ : Finset (Fin r)}
    (h₁ : HasBlockSelectorOn A k L targets₁)
    (h₂ : HasBlockSelectorOn A k S targets₂) :
    HasBlockSelectorOn A k (L + S) (targets₁ ∪ targets₂) := by
  classical
  rcases h₁ with ⟨M, hM, hMk, hMzero⟩
  rcases h₂ with ⟨N, hN, hNk, hNzero⟩
  refine ⟨fun j => M j * N j, ?_, ?_, ?_⟩
  · exact pointwise_mul_mem_span_wordTuple_add A hM hN
  · simp [hMk, hNk]
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · simp [hMzero j hj]
    · simp [hNzero j hj]

/-- Pairwise block-separating word polynomials multiply to a selector on any
finite target set. -/
theorem hasBlockSelectorOn_finset_of_pairBlockSeparatingWords [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (hPair : HasPairBlockSeparatingWords A S)
    (k : Fin r) (targets : Finset (Fin r))
    (htargets : ∀ j : Fin r, j ∈ targets → j ≠ k) :
    HasBlockSelectorOn A k (targets.card * S) targets := by
  have : Fintype α := Fintype.ofFinite α
  classical
  revert htargets
  refine Finset.induction_on targets ?base ?step
  · intro _
    -- This is the base of induction over the target blocks, not a physical
    -- chain of length zero.
    have hEmptyTargets : HasBlockSelectorOn A k 0 ∅ := by
      refine ⟨wordTuple A 0 (fun i ↦ Fin.elim0 i), ?_, ?_, ?_⟩
      · exact Submodule.subset_span ⟨fun i ↦ Fin.elim0 i, rfl⟩
      · simp [wordTuple]
      · simp
    simpa using hEmptyTargets
  · intro j targets hj_not_mem ih htargets_insert
    have htargets_tail : ∀ l : Fin r, l ∈ targets → l ≠ k := by
      intro l hl
      exact htargets_insert l (Finset.mem_insert_of_mem hl)
    have htail := ih htargets_tail
    have hjk : j ≠ k := htargets_insert j (Finset.mem_insert_self j targets)
    have hsingle : HasBlockSelectorOn A k S {j} := hPair k j hjk
    have hmul : HasBlockSelectorOn A k (targets.card * S + S) (targets ∪ {j}) :=
      htail.mul hsingle
    have hsets : targets ∪ {j} = insert j targets := by
      ext l
      simp
    have hlen : (insert j targets).card * S = targets.card * S + S := by
      rw [Finset.card_insert_of_notMem hj_not_mem]
      exact Nat.succ_mul targets.card S
    simpa [hsets, hlen] using hmul

/-- If a finite block family has exactly one block, block injectivity of that
block gives the simultaneous word-tuple spanning property. -/
theorem wordTupleSpanTop_of_card_eq_one_of_isNBlkInjective [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {L : ℕ}
    (hr : r = 1) (hInj : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L) :
    WordTupleSpanTop A L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let k₀ : Fin r := ⟨0, by omega⟩
  unfold WordTupleSpanTop
  apply top_unique
  intro X _
  have hX : X k₀ ∈ Submodule.span ℂ
      (Set.range fun w : Fin L → α ↦ Kraus.evalWord (A k₀) (List.ofFn w)) := by
    rw [show Submodule.span ℂ
      (Set.range fun w : Fin L → α ↦ Kraus.evalWord (A k₀) (List.ofFn w)) = ⊤ by
        exact (hInj k₀).span_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, ?_⟩
  funext k
  have hk : k = k₀ := by
    apply Fin.ext
    omega
  subst k
  simpa [wordTuple] using hc

/-- If every distinct pair has full product span at length $S$, then for at
least two blocks the simultaneous tuples have full span at length
$(r-1)S$.

For a chosen block, one pair interpolant gives the prescribed matrix on that
block and zero on an anchor block. Multiplying by identity--zero pair
selectors for the remaining $r-2$ blocks kills every other component without
adding a separate injective prefix. This is the finite-dimensional direct-sum
step in arXiv:quant-ph/0608197, lines 1346--1408. -/
theorem wordTupleSpanTop_mul_pred_of_forall_pairWordTupleSpanTop [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (hr : 2 ≤ r)
    (hPair : ∀ k j : Fin r, j ≠ k → PairWordTupleSpanTop (A k) (A j) S) :
    WordTupleSpanTop A ((r - 1) * S) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  unfold WordTupleSpanTop
  apply top_unique
  intro X _
  have hContribution : ∀ k : Fin r,
      ∃ M : (l : Fin r) → Matrix (Fin (dim l)) (Fin (dim l)) ℂ,
        M ∈ Submodule.span ℂ (Set.range (wordTuple A ((r - 1) * S))) ∧
          M k = X k ∧ ∀ l : Fin r, l ≠ k → M l = 0 := by
    intro k
    obtain ⟨j, hjk⟩ := exists_ne k
    obtain ⟨M, hM, hMk, hMj⟩ :=
      exists_mem_span_wordTuple_eq_and_eq_zero_of_pairWordTupleSpanTop
        A (hPair k j hjk) (X k)
    let targets : Finset (Fin r) := (Finset.univ.erase k).erase j
    have htargets : ∀ l : Fin r, l ∈ targets → l ≠ k := by
      intro l hl
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have hSelectors : HasPairBlockSeparatingWords A S :=
      hasPairBlockSeparatingWords_of_forall_pairWordTupleSpanTop A hPair
    obtain ⟨N, hN, hNk, hNzero⟩ :=
      hasBlockSelectorOn_finset_of_pairBlockSeparatingWords
        A hSelectors k targets htargets
    have hcard : targets.card = r - 2 := by
      simp [targets, hjk, Fintype.card_fin]
      omega
    have hlen : S + targets.card * S = (r - 1) * S := by
      calc
        S + targets.card * S = 1 * S + (r - 2) * S := by rw [hcard, one_mul]
        _ = (1 + (r - 2)) * S := (Nat.add_mul 1 (r - 2) S).symm
        _ = (r - 1) * S := by
          congr 1
          omega
    let C : (l : Fin r) → Matrix (Fin (dim l)) (Fin (dim l)) ℂ :=
      fun l ↦ M l * N l
    refine ⟨C, ?_, ?_, ?_⟩
    · have hC := pointwise_mul_mem_span_wordTuple_add A hM hN
      rw [hlen] at hC
      exact hC
    · simp [C, hMk, hNk]
    · intro l hlk
      by_cases hlj : l = j
      · subst l
        simp [C, hMj]
      · have hltarget : l ∈ targets := by
          simp [targets, hlk, hlj]
        simp [C, hNzero l hltarget]
  choose M hM hMdiag hMoff using hContribution
  have hsum : (∑ k : Fin r, M k) ∈
      Submodule.span ℂ (Set.range (wordTuple A ((r - 1) * S))) :=
    Submodule.sum_mem _ fun k _ ↦ hM k
  have hsum_eq : (∑ k : Fin r, M k) = X := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · exact hMdiag l
    · intro k _ hkl
      exact hMoff k l hkl.symm
    · intro hl
      exact False.elim (hl (Finset.mem_univ l))
  rw [hsum_eq] at hsum
  exact hsum

/-- Pair trace separation at a common length gives the same sharp
simultaneous word-tuple span for a family of at least two blocks. -/
theorem wordTupleSpanTop_mul_pred_of_forall_pairTraceSeparatingAt [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (hr : 2 ≤ r)
    (hPair : ∀ k j : Fin r, j ≠ k → PairTraceSeparatingAt (A k) (A j) S) :
    WordTupleSpanTop A ((r - 1) * S) := by
  have : Fintype α := Fintype.ofFinite α
  exact wordTupleSpanTop_mul_pred_of_forall_pairWordTupleSpanTop A hr fun k j hjk ↦
      pairWordTupleSpanTop_of_pairTraceSeparatingAt (A k) (A j) (hPair k j hjk)

/-- Tuple-span selectors on `Finset.univ.erase k` recover coefficient-based
block-selector words. -/
theorem hasBlockSelectorWords_of_forall_hasBlockSelectorOn_univ_erase [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (h : ∀ k : Fin r, HasBlockSelectorOn A k S (Finset.univ.erase k)) :
    HasBlockSelectorWords A S := by
  classical
  intro k
  rcases h k with ⟨M, hM, hMk, hMzero⟩
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp hM with ⟨c, hc⟩
  refine ⟨c, ?_, ?_⟩
  · have hk := congrArg (fun N => N k) hc
    simpa [wordTuple, hMk] using hk
  · intro j hjk
    have hjmem : j ∈ Finset.univ.erase k := by
      simp [hjk]
    have hj := congrArg (fun N => N j) hc
    simpa [wordTuple, hMzero j hjmem] using hj

/-- Pairwise block-separating word polynomials assemble into full block-selector
words by multiplying the pairwise selectors for the chosen block against all
other blocks. -/
theorem hasBlockSelectorWords_of_pairBlockSeparatingWords [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (hPair : HasPairBlockSeparatingWords A S) :
    HasBlockSelectorWords A ((r - 1) * S) := by
  classical
  refine hasBlockSelectorWords_of_forall_hasBlockSelectorOn_univ_erase A ?_
  intro k
  have htargets : ∀ j : Fin r, j ∈ Finset.univ.erase k → j ≠ k := by
    intro j hj
    exact (Finset.mem_erase.mp hj).1
  have hsel := hasBlockSelectorOn_finset_of_pairBlockSeparatingWords A hPair k
    (Finset.univ.erase k) htargets
  have hcard : (Finset.univ.erase k).card = r - 1 := by
    simp [Fintype.card_fin]
  simpa [hcard] using hsel

/-- Any finite-length product-algebra spanning witness already contains block
selectors as a special case. -/
theorem hasBlockSelectorWords_of_wordTupleSpanTop {α : Type*} [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {S : ℕ} (hSpan : WordTupleSpanTop A S) :
    HasBlockSelectorWords A S := by
  classical
  intro k
  let target : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ :=
    fun j => if j = k then 1 else 0
  have htarget : target ∈ Submodule.span ℂ (Set.range (wordTuple A S)) := by
    rw [hSpan]
    exact Submodule.mem_top
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp htarget with ⟨c, hc⟩
  refine ⟨c, ?_, ?_⟩
  · simpa [target, wordTuple, Fintype.linearCombination_apply] using
      congrArg (fun M => M k) hc
  · intro j hj
    simpa [target, hj, wordTuple, Fintype.linearCombination_apply] using
      congrArg (fun M => M j) hc

private theorem exists_dualCoeffs_of_wordEntryFamily_linearIndependent [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L : ℕ} (hLI : LinearIndependent ℂ (wordEntryFamily A L)) :
    ∃ coeff : BlockEntryIndex dim → (Fin L → α) → ℂ,
      ∀ x y : BlockEntryIndex dim,
        ∑ w : Fin L → α, coeff x w * wordEntryFamily A L y w =
          if x = y then 1 else 0 := by
  classical
  let lc := Fintype.linearCombination ℂ (wordEntryFamily A L)
  have hlcKer : lc.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact funext (Fintype.linearIndependent_iff.mp hLI c
      (by simpa [lc, Fintype.linearCombination_apply] using hc))
  obtain ⟨Ψ, hΨ⟩ := lc.exists_leftInverse_of_injective hlcKer
  let coeff : BlockEntryIndex dim → (Fin L → α) → ℂ :=
    fun x w => Ψ ((Pi.single w (1 : ℂ) : (Fin L → α) → ℂ)) x
  have hΨ_apply :
      ∀ (f : (Fin L → α) → ℂ) (x : BlockEntryIndex dim),
        Ψ f x = ∑ w : Fin L → α, f w * coeff x w := by
    intro f x
    calc
      Ψ f x = Ψ (∑ w : Fin L → α, (Pi.single w (f w) : (Fin L → α) → ℂ)) x := by
        simpa using
          congrArg (fun g : ((Fin L → α) → ℂ) => Ψ g x) (Finset.univ_sum_single f).symm
      _ = ∑ w : Fin L → α, Ψ ((Pi.single w (f w) : (Fin L → α) → ℂ)) x := by
        rw [map_sum]
        simp
      _ = ∑ w : Fin L → α, f w * coeff x w := by
        refine Finset.sum_congr rfl ?_
        intro w _
        have hsingle_smul :
            ((Pi.single w (f w) : (Fin L → α) → ℂ)) =
              f w • ((Pi.single w (1 : ℂ) : (Fin L → α) → ℂ)) := by
          ext z
          by_cases hzw : z = w
          · subst hzw
            simp
          · simp [Pi.single_eq_of_ne hzw]
        rw [hsingle_smul]
        simp [coeff]
  refine ⟨coeff, ?_⟩
  intro x y
  have hsingle :
      lc ((Pi.single y (1 : ℂ) : BlockEntryIndex dim → ℂ)) = wordEntryFamily A L y := by
    ext w
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single y]
    · simp
    · intro z _ hzy
      simp [Pi.single_eq_of_ne hzy]
    · intro hy
      exact False.elim (hy (Finset.mem_univ y))
  have hy : Ψ (wordEntryFamily A L y) x = if x = y then 1 else 0 := by
    have hleft :
        Ψ (lc ((Pi.single y (1 : ℂ) : BlockEntryIndex dim → ℂ))) =
          ((Pi.single y (1 : ℂ) : BlockEntryIndex dim → ℂ)) := by
      simpa using congrArg (fun f => f ((Pi.single y (1 : ℂ) : BlockEntryIndex dim → ℂ))) hΨ
    simpa [hsingle, Pi.single_apply] using congrFun hleft x
  simpa [hΨ_apply (wordEntryFamily A L y) x, mul_comm] using hy

/-- Linear independence of the scalar word-entry family forces the tuple-valued
length-`L` word evaluations to span the full product algebra. -/
theorem wordTupleSpanTop_of_wordEntryFamily_linearIndependent [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L : ℕ} (hLI : LinearIndependent ℂ (wordEntryFamily A L)) :
    WordTupleSpanTop A L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  rcases exists_dualCoeffs_of_wordEntryFamily_linearIndependent A hLI with
    ⟨coeff, hcoeff⟩
  rw [WordTupleSpanTop, span_range_eq_top_iff_surjective_fintypeLinearCombination]
  intro M
  let c : (Fin L → α) → ℂ :=
    fun w => ∑ x : BlockEntryIndex dim, blockEntryValue M x * coeff x w
  refine ⟨c, ?_⟩
  ext j a b
  calc
    (Fintype.linearCombination ℂ (wordTuple A L) c) j a b
        = (∑ w : Fin L → α, c w • Kraus.evalWord (A j) (List.ofFn w)) a b := by
            simp [Fintype.linearCombination_apply, wordTuple, Pi.smul_apply]
    _ = ∑ w : Fin L → α, c w * wordEntryFamily A L ⟨j, (a, b)⟩ w := by
          simp_rw [Matrix.sum_apply, Matrix.smul_apply]
          simp [wordEntryFamily, blockEntryValue, wordTuple]
    _ = ∑ w : Fin L → α,
          ∑ x : BlockEntryIndex dim,
            blockEntryValue M x * (coeff x w * wordEntryFamily A L ⟨j, (a, b)⟩ w) := by
          unfold c
          refine Finset.sum_congr rfl ?_
          intro w _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro x _
          ring
    _ = ∑ x : BlockEntryIndex dim,
          blockEntryValue M x *
            (∑ w : Fin L → α, coeff x w * wordEntryFamily A L ⟨j, (a, b)⟩ w) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [← Finset.mul_sum]
    _ = ∑ x : BlockEntryIndex dim,
          blockEntryValue M x * (if x = ⟨j, (a, b)⟩ then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [hcoeff x ⟨j, (a, b)⟩]
    _ = blockEntryValue M ⟨j, (a, b)⟩ := by
          rw [Finset.sum_eq_single ⟨j, (a, b)⟩]
          · simp
          · intro x _ hx
            simp [hx]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
    _ = M j a b := rfl

/-- The linear-independence criterion above gives the abstract selector data
modeled on arXiv:1606.00608, lines 340--345. -/
theorem hasBlockSelectorWords_of_wordEntryFamily_linearIndependent [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L : ℕ} (hLI : LinearIndependent ℂ (wordEntryFamily A L)) :
    HasBlockSelectorWords A L :=
  hasBlockSelectorWords_of_wordTupleSpanTop A
    (wordTupleSpanTop_of_wordEntryFamily_linearIndependent A hLI)

/-- The linear-independence criterion above also yields the `HasFiniteWordTraceSeparation` witness
used by `HorizontalCFData`. -/
theorem hasFiniteWordTraceSeparation_of_wordEntryFamily_linearIndependent [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L : ℕ} (hLI : LinearIndependent ℂ (wordEntryFamily A L)) :
    HasFiniteWordTraceSeparation A := by
  have : Fintype α := Fintype.ofFinite α
  exact hasFiniteWordTraceSeparation_of_wordTupleSpanTop A
      (wordTupleSpanTop_of_wordEntryFamily_linearIndependent A hLI)

/-- Abstract finite-length data isolating the content of the block-injectivity
proposition from arXiv:1606.00608, lines 340--345.

A family is `PropBlockInjective` if there is a common blocking length making
all blocks injective, together with a second finite family of words selecting
individual blocks. Concatenating an injective prefix with a selector suffix then
spans the full product algebra. -/
def PropBlockInjective [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) : Prop :=
  ∃ L S : ℕ, (∀ k, Kraus.IsNBlkInjective (A k) L) ∧ HasBlockSelectorWords A S

/-- Common block injectivity plus pairwise block-separating word polynomials
produce the abstract block-injectivity selector data. -/
theorem propBlockInjective_of_common_blockInjective_of_pairBlockSeparatingWords [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L S : ℕ}
    (hInj : ∀ k, Kraus.IsNBlkInjective (A k) L)
    (hPair : HasPairBlockSeparatingWords A S) :
    PropBlockInjective A :=
  ⟨L, (r - 1) * S, hInj, hasBlockSelectorWords_of_pairBlockSeparatingWords A hPair⟩

/-- Common block injectivity plus finite-length block selectors yield the full
word-tuple span condition. -/
theorem wordTupleSpanTop_of_common_blockInjective_of_blockSelectorWords [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L S : ℕ}
    (hInj : ∀ k, Kraus.IsNBlkInjective (A k) L)
    (hSel : HasBlockSelectorWords A S) :
    WordTupleSpanTop A (L + S) := by
  classical
  unfold WordTupleSpanTop
  apply top_unique
  intro M _
  have hMk_mem :
      ∀ k : Fin r,
        M k ∈ Submodule.span ℂ
          (Set.range fun u : Fin L → α => Kraus.evalWord (A k) (List.ofFn u)) := by
    intro k
    rw [show Submodule.span ℂ
      (Set.range fun u : Fin L → α => Kraus.evalWord (A k) (List.ofFn u)) = ⊤ by
        exact (hInj k).span_eq_top]
    exact Submodule.mem_top
  choose prefixCoeffs hprefix using
    fun k =>
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hMk_mem k)
  choose selectorCoeffs hselector_self hselector_off using hSel
  let assembled : (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ :=
    ∑ k : Fin r, ∑ u : Fin L → α, ∑ v : Fin S → α,
      (prefixCoeffs k u * selectorCoeffs k v) •
        wordTuple A (L + S) (Fin.append u v)
  have hassembled_mem :
      assembled ∈ Submodule.span ℂ (Set.range (wordTuple A (L + S))) := by
    unfold assembled
    refine Submodule.sum_mem _ ?_
    intro k _
    refine Submodule.sum_mem _ ?_
    intro u _
    refine Submodule.sum_mem _ ?_
    intro v _
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨Fin.append u v, rfl⟩
  have hassembled : assembled = M := by
    funext j
    unfold assembled
    calc
      (∑ k : Fin r, ∑ u : Fin L → α, ∑ v : Fin S → α,
            (prefixCoeffs k u * selectorCoeffs k v) •
              wordTuple A (L + S) (Fin.append u v)) j
          = ∑ k : Fin r, ∑ u : Fin L → α, ∑ v : Fin S → α,
              (prefixCoeffs k u * selectorCoeffs k v) •
                (Kraus.evalWord (A j) (List.ofFn u) *
                  Kraus.evalWord (A j) (List.ofFn v)) := by
              simp [wordTuple, List.ofFn_fin_append, Kraus.evalWord_append]
      _ = ∑ k : Fin r, ∑ u : Fin L → α,
            prefixCoeffs k u •
              (Kraus.evalWord (A j) (List.ofFn u) *
                ∑ v : Fin S → α,
                  selectorCoeffs k v • Kraus.evalWord (A j) (List.ofFn v)) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            refine Finset.sum_congr rfl ?_
            intro u _
            calc
              ∑ v : Fin S → α,
                  (prefixCoeffs k u * selectorCoeffs k v) •
                    (Kraus.evalWord (A j) (List.ofFn u) *
                      Kraus.evalWord (A j) (List.ofFn v))
                = ∑ v : Fin S → α,
                    prefixCoeffs k u •
                      (Kraus.evalWord (A j) (List.ofFn u) *
                        (selectorCoeffs k v • Kraus.evalWord (A j) (List.ofFn v))) := by
                    refine Finset.sum_congr rfl ?_
                    intro v _
                    rw [Matrix.mul_smul]
                    simp [smul_smul]
              _ = prefixCoeffs k u •
                    (Kraus.evalWord (A j) (List.ofFn u) *
                      ∑ v : Fin S → α,
                        selectorCoeffs k v • Kraus.evalWord (A j) (List.ofFn v)) := by
                    rw [Matrix.mul_sum, Finset.smul_sum]
      _ = ∑ k : Fin r, ∑ u : Fin L → α,
            if h : k = j then
              prefixCoeffs k u • Kraus.evalWord (A j) (List.ofFn u)
            else 0 := by
            refine Finset.sum_congr rfl ?_
            intro k _
            refine Finset.sum_congr rfl ?_
            intro u _
            by_cases hkj : k = j
            · subst hkj
              simp [hselector_self]
            · have hjk : j ≠ k := by
                intro hjk
                exact hkj hjk.symm
              have hzero :
                  ∑ v : Fin S → α,
                    selectorCoeffs k v • Kraus.evalWord (A j) (List.ofFn v) = 0 :=
                hselector_off k j hjk
              simp [hkj, hzero]
      _ = ∑ u : Fin L → α,
            prefixCoeffs j u • Kraus.evalWord (A j) (List.ofFn u) := by
            simp
      _ = M j := hprefix j
  rw [← hassembled]
  exact hassembled_mem

/-- Common block injectivity plus pairwise block-separating word polynomials
yield the full word-tuple span condition. -/
theorem wordTupleSpanTop_of_common_blockInjective_of_pairBlockSeparatingWords [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L S : ℕ}
    (hInj : ∀ k, Kraus.IsNBlkInjective (A k) L)
    (hPair : HasPairBlockSeparatingWords A S) :
    WordTupleSpanTop A (L + (r - 1) * S) := by
  have : Fintype α := Fintype.ofFinite α
  exact wordTupleSpanTop_of_common_blockInjective_of_blockSelectorWords A hInj
      (hasBlockSelectorWords_of_pairBlockSeparatingWords A hPair)

/-- Common block injectivity plus pairwise block-separating word polynomials
imply `HasFiniteWordTraceSeparation`. -/
theorem hasFiniteWordTraceSeparation_of_common_blockInjective_of_pairBlockSeparatingWords [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {L S : ℕ}
    (hInj : ∀ k, Kraus.IsNBlkInjective (A k) L)
    (hPair : HasPairBlockSeparatingWords A S) :
    HasFiniteWordTraceSeparation A := by
  have : Fintype α := Fintype.ofFinite α
  exact hasFiniteWordTraceSeparation_of_wordTupleSpanTop A
      (wordTupleSpanTop_of_common_blockInjective_of_pairBlockSeparatingWords A hInj hPair)

/-- The abstract block-injectivity selector data imply the finite-length word-tuple
span condition. -/
theorem wordTupleSpanTop_of_propBlockInjective [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hProp : PropBlockInjective A) :
    ∃ N : ℕ, WordTupleSpanTop A N := by
  rcases hProp with ⟨L, S, hInj, hSel⟩
  exact ⟨L + S,
    wordTupleSpanTop_of_common_blockInjective_of_blockSelectorWords A hInj hSel⟩

/-- The abstract block-injectivity selector data imply `HasFiniteWordTraceSeparation`. -/
theorem hasFiniteWordTraceSeparation_of_propBlockInjective [Fintype α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hProp : PropBlockInjective A) :
    HasFiniteWordTraceSeparation A := by
  rcases wordTupleSpanTop_of_propBlockInjective A hProp with ⟨N, hN⟩
  exact hasFiniteWordTraceSeparation_of_wordTupleSpanTop A hN

end MPSTensor

namespace MPOTensor

variable {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ} {μ : Fin r → ℂ}

/-- A finite-length block-separation hypothesis yields `HorizontalCFData`. -/
theorem horizontalCFData_of_wordTupleSpanTop
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hInj : ∀ k, Kraus.IsInjective (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * A k i = 1)
    (hμne : ∀ k, μ k ≠ 0)
    (hSpan : ∃ L : ℕ, MPSTensor.WordTupleSpanTop A L) :
    HorizontalCFData μ A := by
  rcases hSpan with ⟨L, hL⟩
  refine {
    block_injective := hInj
    left_canonical := hLeft
    weightNeZero := hμne
    finiteWordTraceSeparation := ?_
  }
  exact MPSTensor.hasFiniteWordTraceSeparation_of_wordTupleSpanTop A hL

/-- Linear independence of the scalar word-entry family is another concrete
route into `HorizontalCFData`: it already implies the finite-length product
algebra span condition. -/
theorem horizontalCFData_of_wordEntryFamily_linearIndependent
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hInj : ∀ k, Kraus.IsInjective (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * A k i = 1)
    (hμne : ∀ k, μ k ≠ 0)
    {L : ℕ}
    (hLI : LinearIndependent ℂ (MPSTensor.wordEntryFamily A L)) :
    HorizontalCFData μ A :=
  horizontalCFData_of_wordTupleSpanTop A hInj hLeft hμne
    ⟨L, MPSTensor.wordTupleSpanTop_of_wordEntryFamily_linearIndependent A hLI⟩

/-- The abstract block-injectivity selector data yield `HorizontalCFData` through
the finite-length span criterion. -/
theorem horizontalCFData_of_propBlockInjective
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hInj : ∀ k, Kraus.IsInjective (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * A k i = 1)
    (hμne : ∀ k, μ k ≠ 0)
    (hProp : MPSTensor.PropBlockInjective A) :
    HorizontalCFData μ A := by
  refine {
    block_injective := hInj
    left_canonical := hLeft
    weightNeZero := hμne
    finiteWordTraceSeparation :=
      MPSTensor.hasFiniteWordTraceSeparation_of_propBlockInjective A hProp
  }


/-!
## Why the remaining `HorizontalCFData` fields are still insufficient

The strengthened hypotheses used above are strictly extra data. A simple
obstruction shows that one cannot derive finite-word trace separation from blockwise
injectivity, left-canonicality, and nonzero (even pairwise distinct) weights alone.

Take `r = 2`, `d = 1`, `dim k = 1`, and let both blocks be the same scalar tensor
`A_k(0) = 1`, while the weights are `μ 0 = 1` and `μ 1 = 2`. Then each block is
injective and left-canonical, and the weights are distinct and nonzero. However for
any blocking length `L` there is only one word `w : Fin L → Fin 1`, and
`evalWord (A k) (List.ofFn w) = 1` for both blocks. Choosing `Δ 0 = 1` and
`Δ 1 = -1` makes

`∑ k, Matrix.trace (Δ k * evalWord (A k) (List.ofFn w)) = 0`

for that unique word, while `Δ ≠ 0`. Therefore `HasFiniteWordTraceSeparation A` fails.

The predicate `PropBlockInjective` expresses one abstract finite-length route,
while `wordEntryFamily` gives a second, equivalent linear-algebra criterion.
For a basis of normal tensors, the additional separation hypotheses provide
such a finite-length witness; they do not follow from the three fields in the
counterexample alone.
-/

end MPOTensor
