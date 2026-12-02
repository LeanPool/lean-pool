/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.PostBlockedRepresentativeSpan

/-!
# Simultaneous blocking of a basis of normal tensors

A basis of normal tensors admits one positive physical blocking for which the
blocked representatives span their full product matrix algebra in one letter.
This is the simultaneous block-injectivity statement of arXiv:1606.00608,
lines 317--345, applied to the basis of normal tensors defined at lines
271--274.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {d D : ℕ}

/-- Positive physical blocking preserves a basis of normal tensors.

If \((A_j)_{j=1}^g\) is a basis of normal tensors for \(A\) and \(p>0\),
then \((A_j^{[p]})_{j=1}^g\) is a basis of normal tensors for \(A^{[p]}\).
The closed-chain coefficients at blocked length \(N\) are the original
coefficients at length \(Np\), and the same configuration equivalence carries
eventual linear independence to the blocked alphabet.

This is a derived transport lemma. Its source context is the blocking
construction at arXiv:1606.00608, lines 227--231, and the basis-of-normal-
tensors definition at lines 271--274. -/
theorem IsBasisOfNormalTensors.block {α : Type*} [Fintype α]
    {g : ℕ} {dim : Fin g → ℕ}
    {A : MPTensor α (Fin D)} {B : (j : Fin g) → MPTensor α (Fin (dim j))}
    (hBNT : IsBasisOfNormalTensors A (fun j ↦ ⟨dim j, B j⟩))
    {p : ℕ} (hp : 0 < p) :
    IsBasisOfNormalTensors (Kraus.block A p)
      (fun j ↦ ⟨dim j, Kraus.block (B j) p⟩) := by
  classical
  refine
    { blocks_normal := fun j ↦ (hBNT.blocks_normal j).block p hp
      spans_mpv := ?_
      eventually_li := ?_ }
  · intro N hN
    obtain ⟨c, hc⟩ := hBNT.spans_mpv (N * p) (Nat.mul_pos hN hp)
    refine ⟨c, fun σ ↦ ?_⟩
    simp only [mpv_block_eq_mpv_blockConfig]
    exact hc _
  · obtain ⟨N₀, hLI⟩ := hBNT.eventually_li
    refine ⟨N₀, fun N hN ↦ ?_⟩
    let e := Kraus.blockConfigEquiv α N p
    apply linearIndependent_mpvState_of_configEquiv e
      (fun j ↦ Kraus.block (B j) p) B
    · intro j σ
      simpa [e] using mpv_block_eq_mpv_blockConfig (B j) p (e.symm σ)
    · exact hLI (N * p) (lt_of_lt_of_le hN (Nat.le_mul_of_pos_right N hp))

/-- A simultaneous length-`L` word span becomes a simultaneous one-letter
span after blocking `L` physical sites. -/
theorem wordTupleSpanTop_block_one {α : Type*}
    {g : ℕ} {dim : Fin g → ℕ}
    (B : (j : Fin g) → MPTensor α (Fin (dim j))) {L : ℕ}
    (hSpan : WordTupleSpanTop B L) :
    WordTupleSpanTop (fun j => Kraus.block (B j) L) 1 := by
  unfold WordTupleSpanTop at hSpan ⊢
  have hEq : wordTuple (fun j => Kraus.block (B j) L) 1 =
      wordTuple B L ∘ Equiv.funUnique (Fin 1) (Fin L → α) := by
    funext σ j
    simp [wordTuple, Kraus.evalWord, Equiv.funUnique]
  rw [hEq, Set.range_comp, (Equiv.funUnique (Fin 1) (Fin L → α)).surjective.range_eq,
    Set.image_univ, hSpan]

private theorem hasBlockSelectorWords_of_family_gaugeEquiv
    {α : Type*} [Fintype α] {g : ℕ} {dim : Fin g → ℕ}
    {A B : (j : Fin g) → MPTensor α (Fin (dim j))} {S : ℕ}
    (hSel : HasBlockSelectorWords A S)
    (hGauge : ∀ j, GaugeEquiv (A j) (B j)) :
    HasBlockSelectorWords B S := by
  intro k
  obtain ⟨c, hself, hoff⟩ := hSel k
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨X, hX⟩ := hGauge k
    calc
      (∑ w, c w • Kraus.evalWord (B k) (List.ofFn w)) =
          ∑ w, c w • ((X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) *
            Kraus.evalWord (A k) (List.ofFn w) *
            ((X⁻¹ : GL (Fin (dim k)) ℂ) : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [evalWord_gauge X hX]
      _ = (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) *
          (∑ w, c w • Kraus.evalWord (A k) (List.ofFn w)) *
          ((X⁻¹ : GL (Fin (dim k)) ℂ) : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) := by
        rw [Matrix.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro w _
        simp
      _ = 1 := by
        rw [hself]
        simp
  · intro j hjk
    obtain ⟨X, hX⟩ := hGauge j
    calc
      (∑ w, c w • Kraus.evalWord (B j) (List.ofFn w)) =
          ∑ w, c w • ((X : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) *
            Kraus.evalWord (A j) (List.ofFn w) *
            ((X⁻¹ : GL (Fin (dim j)) ℂ) : Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [evalWord_gauge X hX]
      _ = (X : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) *
          (∑ w, c w • Kraus.evalWord (A j) (List.ofFn w)) *
          ((X⁻¹ : GL (Fin (dim j)) ℂ) : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) := by
        rw [Matrix.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro w _
        simp
      _ = 0 := by
        rw [hoff j hjk]
        simp

/-- Pairwise non-equivalent normal tensors have one common positive word length at
which their labelled word evaluations span the full direct sum of matrix algebras.

Let \(B_1,\ldots,B_g\) be normal tensors of positive bond dimension, in the spectral sense
of arXiv:1606.00608, lines 233--235, no two of which
are gauge equivalent up to a nonzero scalar.  Then there is \(L>0\) such that the
tuples \((B_1^w,\ldots,B_g^w)\), for the words \(w\) of length \(L\), span
\(\bigoplus_j M_{D_j}\).  Perron gauges put all tensors in left-canonical form,
after which the block-injectivity argument gives simultaneous selectors.  The gauges
are then removed and the resulting injectivity and selectors give the simultaneous
span.

The scalar in the non-equivalence hypothesis cannot be dropped: the tensors \(A\)
and \(-A\) are not gauge equivalent in general, yet their words of each length are
equal or opposite, so the tuples never span the direct sum.

Source: arXiv:1606.00608, block injectivity of a basis of normal tensors at lines
317--345; the argument uses only normality and pairwise non-equivalence up to a
scalar of the tensors. -/
theorem exists_positive_wordTupleSpanTop_of_isNormal
    {α : Type*} [Fintype α] {g : ℕ} {dim : Fin g → ℕ} {B : (j : Fin g) → MPTensor α (Fin (dim j))}
    (hNormal : ∀ j, IsNormalTensor (B j)) (hdimPos : ∀ j, 0 < dim j)
    (hDistinct : BlocksNotGaugePhaseEquiv B) :
    ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop B L := by
  classical
  let : ∀ j : Fin g, NeZero (dim j) := fun j => ⟨(hdimPos j).ne'⟩
  choose σ _hσ _hσfix hTP hGauge hPrim hIrr using
    fun j => (hNormal j).exists_tpGauge
  let prepared : (j : Fin g) → MPTensor α (Fin (dim j)) :=
    fun j => Kraus.tpGauge (B j) (σ j)
  have hPreparedDistinct : BlocksNotGaugePhaseEquiv prepared := by
    intro j k hjk hdim hGPE
    apply hDistinct j k hjk hdim
    exact gaugePhaseEquiv_of_gaugeEquiv_left_right_cast hdim
      (hGauge j) (by simpa [prepared] using hGPE) (hGauge k)
  have hPreparedNormal : ∀ j, Kraus.IsNormal (prepared j) := by
    intro j
    exact isNormal_of_tp_primitive_irreducible
      (prepared j) (hTP j) (hPrim j) (hIrr j)
  obtain ⟨p, hp, hAtP⟩ :=
    exists_common_isNBlkInjective_of_isNormal_leftCanonical
      prepared hTP (fun j => (hdimPos j).ne') hPreparedNormal
  have hAtLeastP : ∀ j n, p ≤ n → Kraus.IsNBlkInjective (prepared j) n := by
    intro j n hpn
    exact Kraus.isNBlkInjective_of_le hp (hAtP j) hpn
  have hPreparedOverlap : ∀ k,
      Filter.Tendsto (fun N => mpvOverlap (prepared k) (prepared k) N)
        Filter.atTop (nhds (1 : ℂ)) :=
    fun j =>
      overlap_tendsto_one_of_peripheralPrimitive_of_irreducible
        (prepared j) (hIrr j) (hTP j) (hPrim j)
  have hPair : HasPairBlockSeparatingWords prepared
      ((p + 1) + ((p + 1) + (p + 1))) :=
    hasPairBlockSeparatingWords_threeBlock_of_blocksNotGaugePhaseEquiv_c1
      prepared hIrr hTP hPreparedOverlap hPreparedDistinct
      hAtP
      (fun j => hAtLeastP j (p + 1) (by omega))
      (fun j => hAtLeastP j ((p + 1) + ((p + 1) + (p + 1))) (by omega))
      hp
  let selectorLength :=
    (g - 1) * ((p + 1) + ((p + 1) + (p + 1)))
  have hPreparedSelectors : HasBlockSelectorWords prepared selectorLength := by
    simpa [selectorLength] using
      hasBlockSelectorWords_of_pairBlockSeparatingWords prepared hPair
  have hSelectors : HasBlockSelectorWords B selectorLength :=
    hasBlockSelectorWords_of_family_gaugeEquiv hPreparedSelectors
      (fun j => (hGauge j).symm)
  have hOriginalAtP : ∀ j, Kraus.IsNBlkInjective (B j) p := by
    intro j
    exact isNBlkInjective_of_gaugeEquiv (hAtP j) (hGauge j).symm
  have hSpan : WordTupleSpanTop B (p + selectorLength) :=
    wordTupleSpanTop_of_common_blockInjective_of_blockSelectorWords
      B hOriginalAtP hSelectors
  exact ⟨p + selectorLength, Nat.add_pos_left hp selectorLength, hSpan⟩

/-- A basis of normal tensors has one common positive word length at which the
labelled word evaluations span the full product matrix algebra.

The BNT hypothesis supplies positive bond dimensions and excludes
gauge-phase-equivalent duplicate representatives, the hypotheses of
`exists_positive_wordTupleSpanTop_of_isNormal`.

Source: arXiv:1606.00608, BNT definition at lines 271--274 and block
injectivity at lines 317--345. -/
theorem IsBasisOfNormalTensors.exists_positive_wordTupleSpanTop
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {g : ℕ} {dim : Fin g → ℕ}
    {A : MPTensor α β} {B : (j : Fin g) → MPTensor α (Fin (dim j))}
    (hBNT : IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩)) :
    ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop B L :=
  exists_positive_wordTupleSpanTop_of_isNormal hBNT.blocks_normal hBNT.blocks_dim_pos
    hBNT.blocks_not_gaugePhaseEquiv

/-- A simultaneous product-algebra word span makes each component block injective
at the same length. -/
theorem isNBlkInjective_of_wordTupleSpanTop
    {α : Type*} [Finite α] {g : ℕ} {dim : Fin g → ℕ}
    (B : (j : Fin g) → MPTensor α (Fin (dim j))) {L : ℕ}
    (hSpan : WordTupleSpanTop B L) (j : Fin g) :
    Kraus.IsNBlkInjective (B j) L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  unfold Kraus.IsNBlkInjective
  apply top_unique
  intro M _
  let target : (k : Fin g) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ :=
    fun k => if h : k = j then cast (congrArg (fun n => Matrix (Fin n) (Fin n) ℂ)
      (congrArg dim h.symm)) M else 0
  have htarget : target ∈ Submodule.span ℂ (Set.range (wordTuple B L)) := by
    rw [hSpan]
    exact Submodule.mem_top
  rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp htarget with ⟨c, hc⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).2
  refine ⟨c, ?_⟩
  have hj := congrArg (fun X => X j) hc
  simpa [target, wordTuple, Fintype.linearCombination_apply] using hj

/-- Representative word tuples of a CPSV basis of normal tensors span their product
matrix algebra at every sufficiently large length.

Starting from one positive simultaneous span, its component words remain injective at
all larger lengths.  The original span also supplies fixed block selectors; concatenating
an injective prefix with those selectors gives the simultaneous span at each large length.

Source: arXiv:1606.00608, lines 317--345, used in Appendix C.3, Lemma L,
lines 1835--1858. -/
theorem IsBasisOfNormalTensors.eventually_wordTupleSpanTop
    {g : ℕ} {dim : Fin g → ℕ}
    {A : MPSTensor d D} {B : (j : Fin g) → MPSTensor d (dim j)}
    (hBNT : IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, WordTupleSpanTop B L := by
  obtain ⟨p, hp, hSpan⟩ := hBNT.exists_positive_wordTupleSpanTop
  have hSelectors : HasBlockSelectorWords B p :=
    hasBlockSelectorWords_of_wordTupleSpanTop B hSpan
  have hAtP : ∀ j, Kraus.IsNBlkInjective (B j) p :=
    fun j => isNBlkInjective_of_wordTupleSpanTop B hSpan j
  exact eventually_wordTupleSpanTop_of_blockSelectorWords_of_isNBlkInjective
    B hSelectors hp hAtP

/-- A basis of normal tensors becomes simultaneously injective after one
common positive blocking.

The common positive word span is absorbed into one physical letter by
blocking the same number of sites.

Source: arXiv:1606.00608, BNT definition at lines 271--274 and block
injectivity at lines 317--345. -/
theorem IsBasisOfNormalTensors.exists_blocked_wordTupleSpanTop_one
    {α : Type*} [Fintype α] {g : ℕ} {dim : Fin g → ℕ}
    {A : MPTensor α (Fin D)} {B : (j : Fin g) → MPTensor α (Fin (dim j))}
    (hBNT : IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩)) :
    ∃ L : ℕ, 0 < L ∧
      WordTupleSpanTop (fun j => Kraus.block (B j) L) 1 := by
  obtain ⟨L, hL, hSpan⟩ := hBNT.exists_positive_wordTupleSpanTop
  exact ⟨L, hL, wordTupleSpanTop_block_one B hSpan⟩

end MPSTensor
