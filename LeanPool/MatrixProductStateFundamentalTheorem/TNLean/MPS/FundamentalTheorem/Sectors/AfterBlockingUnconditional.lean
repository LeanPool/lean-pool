/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BNTPresentation.PreparedBlocks
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.FundamentalTheorem.Sectors.FundamentalCoord

/-!
# Unconditional after-blocking Fundamental Theorem without periodic FT

This module proves the non-periodic after-blocking Fundamental Theorem of matrix product vectors
for arbitrary input tensors `A` and `B`, with no pre-supplied canonical forms, no auxiliary
comparison hypotheses, and no dependence on the periodic Fundamental Theorem.

The proof separates the source stages (`arXiv:1606.00608`, lines 214--361 and 1135--1199;
`arXiv:2011.12127`, Section IV, Theorem IV.4 and Corollary IV.5, lines 1793--1906 and
2114--2124):

1. Period-removal blocking and zero-tail removal (`SameMPV₂Pos` at one common `p₀ > 0`).
2. Representative-level BNT selection (`collapsedBntSectorDecomp` on each side).
3. Simultaneous block-injectivity blocking at one common `q > 0` and nested-to-flat transport
   via `nestedBlockEquiv`, yielding `WordTupleSpanTop · 1`, one-site injectivity, and
   `PairTraceSeparatingAt · · 1`.
4. Unconditional proportional and equal BNT comparison transported from `Fin m` to
   `Fin (p₀ * q) → α`, with the identically-zero positive-length MPV case handled uniformly via
   the empty sector decomposition.

## Main results

* `MPSTensor.wordTupleSpanTop_mul_of_wordTupleSpanTop`
* `MPSTensor.pairTraceSeparatingAt_of_wordTupleSpanTop`
* `MPSTensor.exists_positive_wordTupleSpanTop_and_pairTraceSeparatingAt_of_isNormal`
* `MPSTensor.frequently_mpv_ne_zero_of_exists_pos_mpv_ne_zero`
* `MPSTensor.exists_common_blockInjective_bnt_presentations_pair`
* `MPSTensor.fundamentalTheorem_proportional_afterBlocking_unconditional`
* `MPSTensor.fundamentalTheorem_proportional_afterBlocking_isLeftCanonicalBNTPresentation`
* `MPSTensor.fundamentalTheorem_equal_afterBlocking_unconditional`
* `MPSTensor.fundamentalTheorem_equal_afterBlocking_isLeftCanonicalBNTPresentation`
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators
open Filter

namespace MPSTensor

section TransportAndTraceSeparation

variable {α : Type*}

/-- A full simultaneous fixed-length word-tuple span persists at every positive multiple of that
length by concatenating words of the base length.

Source: `arXiv:1606.00608`, lines 317--345; `arXiv:2011.12127`, lines 2114--2124. -/
theorem wordTupleSpanTop_mul_of_wordTupleSpanTop
    {r : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPTensor α (Fin (dim k))) {L m : ℕ} (hm : 0 < m)
    (hSpan : WordTupleSpanTop B L) :
    WordTupleSpanTop B (m * L) := by
  have hEq : L + (m - 1) * L = m * L := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.succ_mul, Nat.add_comm]
  rw [← hEq]
  exact wordTupleSpanTop_add_mul_of_wordTupleSpanTop B hSpan hSpan (m - 1)

/-- Full simultaneous fixed-length direct-sum word span implies homogeneous trace separation for
every distinct ordered pair of blocks at that same length.

Source: `arXiv:1606.00608`, Definition `defnbi` and Proposition `propblockinj`, lines 317--345;
`quant-ph/0608197`, lines 1321--1408. -/
theorem pairTraceSeparatingAt_of_wordTupleSpanTop
    {r : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPTensor α (Fin (dim k))) {L : ℕ}
    (hSpan : WordTupleSpanTop B L) {j k : Fin r} (hjk : j ≠ k) :
    PairTraceSeparatingAt (B j) (B k) L := by
  classical
  intro Δj Δk hΔ
  let Δ : (m : Fin r) → Matrix (Fin (dim m)) (Fin (dim m)) ℂ := fun m =>
    if hmj : m = j then
      cast (congr_arg (fun n => Matrix (Fin n) (Fin n) ℂ) (congr_arg dim hmj.symm)) Δj
    else if hmk : m = k then
      cast (congr_arg (fun n => Matrix (Fin n) (Fin n) ℂ) (congr_arg dim hmk.symm)) Δk
    else 0
  have hZero : ∀ w : Fin L → α,
      (∑ m : Fin r, Matrix.trace (Δ m * Kraus.evalWord (B m) (List.ofFn w))) = 0 := by
    intro w
    have hSupport :
        (∑ m : Fin r, Matrix.trace (Δ m * Kraus.evalWord (B m) (List.ofFn w))) =
          Matrix.trace (Δ j * Kraus.evalWord (B j) (List.ofFn w)) +
            Matrix.trace (Δ k * Kraus.evalWord (B k) (List.ofFn w)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j, k} : Finset (Fin r)))]
      · exact Finset.sum_pair hjk
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [Δ, hm.1, hm.2]
    rw [hSupport, show Δ j = Δj by simp [Δ], show Δ k = Δk by simp [Δ, hjk.symm]]
    exact hΔ w
  have hAll := block_matrices_eq_zero_of_wordTupleSpanTop_trace B hSpan Δ hZero
  exact ⟨by simpa [Δ] using hAll j, by simpa [Δ, hjk.symm] using hAll k⟩

/-- Any finite family of pairwise gauge-phase inequivalent normal tensors admits one common
positive word length with full product-algebra span, finite-word trace separation, and
homogeneous trace separation for every distinct ordered pair.

Source: `arXiv:1606.00608`, lines 317--345; `arXiv:2011.12127`, lines 2114--2124;
`quant-ph/0608197`, lines 1321--1408. -/
theorem exists_positive_wordTupleSpanTop_and_pairTraceSeparatingAt_of_isNormal
    [Fintype α] {g : ℕ} {dim : Fin g → ℕ}
    {B : (j : Fin g) → MPTensor α (Fin (dim j))}
    (hNormal : ∀ j, IsNormalTensor (B j))
    (hDimPos : ∀ j, 0 < dim j)
    (hDistinct : BlocksNotGaugePhaseEquiv B) :
    ∃ L : ℕ, 0 < L ∧
      WordTupleSpanTop B L ∧
      HasFiniteWordTraceSeparation B ∧
      ∀ j k : Fin g, j ≠ k → PairTraceSeparatingAt (B j) (B k) L := by
  obtain ⟨L, hL, hSpan⟩ := exists_positive_wordTupleSpanTop_of_isNormal hNormal hDimPos hDistinct
  exact ⟨L, hL, hSpan, hasFiniteWordTraceSeparation_of_wordTupleSpanTop B hSpan,
    fun _ _ hjk => pairTraceSeparatingAt_of_wordTupleSpanTop B hSpan hjk⟩

/-- Reindexing both tensors along a physical map preserves positive-length MPV equality. -/
private lemma sameMPV₂Pos_reindexPhysical {α' : Type*} {D₁ D₂ : ℕ}
    (f : α' → α) {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} (h : SameMPV₂Pos A B) :
    SameMPV₂Pos (Kraus.reindexPhysical f A) (Kraus.reindexPhysical f B) := fun N hN σ => by
  rw [mpv_reindexPhysical, mpv_reindexPhysical]; exact h N hN (fun n => f (σ n))

/-- Reindexing both tensors along a physical map preserves eventual nonzero proportionality. -/
private lemma eventuallyNonzeroProportionalMPV₂_reindexPhysical {α' : Type*} {D₁ D₂ : ℕ}
    (f : α' → α) {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (h : EventuallyNonzeroProportionalMPV₂ A B) :
    EventuallyNonzeroProportionalMPV₂ (Kraus.reindexPhysical f A) (Kraus.reindexPhysical f B) :=
  h.mono fun _ ⟨c, hc, hEq⟩ => ⟨c, hc, fun σ => by
    rw [mpv_reindexPhysical, mpv_reindexPhysical]; exact hEq (fun n => f (σ n))⟩

/-- Eventual nonzero MPV proportionality transports across positive-length MPV equality. -/
private lemma eventuallyNonzeroProportionalMPV₂_of_sameMPV₂Pos {D₁ D₁' D₂ D₂' : ℕ}
    {A : MPTensor α (Fin D₁)} {A' : MPTensor α (Fin D₁')}
    {B : MPTensor α (Fin D₂)} {B' : MPTensor α (Fin D₂')}
    (hAA' : SameMPV₂Pos A A') (hBB' : SameMPV₂Pos B B')
    (hProp : EventuallyNonzeroProportionalMPV₂ A B) :
    EventuallyNonzeroProportionalMPV₂ A' B' := by
  filter_upwards [hProp, eventually_gt_atTop 0] with N ⟨c, hc, hEq⟩ hNpos
  exact ⟨c, hc, fun σ => by rw [← hAA' N hNpos σ, ← hBB' N hNpos σ]; exact hEq σ⟩

/-- From eventual nonzero proportionality of two sector decompositions and a unitary phase
matching of their BNT bases, derive eventual proportionality of matched sector power sums.

Source: `arXiv:1606.00608`, lines 283--301 and Appendix MPV proof, lines 1182--1188. -/
private lemma coeff_proportional_of_matched_unitary [Finite α]
    {P Q : SectorDecomposition α} (hLI : HasBNTSectorData P)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor)
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
    (ζ : Fin Q.basisCount → ℂ)
    (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ)
    (hConj : ∀ (k : Fin Q.basisCount) (i : α),
      Q.basis k i =
        ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
          (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
          (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) :
    ∀ᶠ N in atTop, ∃ c : ℂ, c ≠ 0 ∧
      ∀ k : Fin Q.basisCount, P.coeff N (β k) = c * (ζ k) ^ N * Q.coeff N k := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨N₀, hN₀⟩ := hLI
  have hMpv : ∀ (k : Fin Q.basisCount) (N : ℕ) (σ : Fin N → α),
      mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ := fun k N σ => by
    rw [mpv_eq_pow_mul_of_gaugePhase
      (A := cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k)))
      (B := Q.basis k) (unitaryGL (U k)) (ζ k) (hConj k) N σ,
      mpv_cast_dim (hDim k) (P.basis (β k)) N σ]
  filter_upwards [hProp, eventually_gt_atTop N₀] with N ⟨c, hc, hEq⟩ hgt
  refine ⟨c, hc, fun k => ?_⟩
  have hSumZero :
      (∑ j : Fin P.basisCount,
        (P.coeff N j - c * (ζ (β.symm j)) ^ N * Q.coeff N (β.symm j)) •
          mpvState (P.basis j) N) = 0 := by
    apply PiLp.ext
    intro σ
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mpvState_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hQreidx :
        c * mpv Q.toTensor σ =
          ∑ j : Fin P.basisCount,
            (c * (ζ (β.symm j)) ^ N * Q.coeff N (β.symm j)) * mpv (P.basis j) σ := by
      rw [Q.mpv_toTensor_eq_sum_coeff σ, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun k' _ => ?_).trans (Equiv.sum_comp β
        (fun j : Fin P.basisCount =>
          (c * (ζ (β.symm j)) ^ N * Q.coeff N (β.symm j)) * mpv (P.basis j) σ))
      simp only [Equiv.symm_apply_apply, hMpv k' N σ]; ring
    have hDiff :
        (∑ j : Fin P.basisCount,
          (P.coeff N j - c * (ζ (β.symm j)) ^ N * Q.coeff N (β.symm j)) *
            mpv (P.basis j) σ) =
          mpv P.toTensor σ - c * mpv Q.toTensor σ := by
      rw [P.mpv_toTensor_eq_sum_coeff σ, hQreidx, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hDiff, hEq σ, sub_self]
  simpa only [Equiv.symm_apply_apply, sub_eq_zero] using
    (Fintype.linearIndependent_iff.mp (hN₀ N hgt)) _ hSumZero (β k)

/-- Unwind a reindexed phase-unitary conjugation identity across `e : Fin m ≃ α`. -/
private lemma unreindex_phase_conj {m D₁ D₂ : ℕ} (e : Fin m ≃ α) (hDim : D₁ = D₂)
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {ζ : ℂ}
    {U : Matrix.unitaryGroup (Fin D₂) ℂ}
    (hConj : ∀ i : Fin m, B (e i) =
      ζ • ((U : Matrix _ _ ℂ) * (cast (congr_arg (fun n => MPTensor (Fin m) (Fin n)) hDim)
        (Kraus.reindexPhysical e A)) i * (U : Matrix _ _ ℂ)ᴴ)) (w : α) :
    B w = ζ • ((U : Matrix _ _ ℂ) * (cast (congr_arg (fun n => MPTensor α (Fin n)) hDim) A) w *
      (U : Matrix _ _ ℂ)ᴴ) := by
  have hraw := hConj (e.symm w)
  rw [← reindexPhysical_cast_dim e hDim A] at hraw
  simpa only [Kraus.reindexPhysical, Equiv.apply_symm_apply] using hraw

/-- Transport the proportional unitary BNT sector matching from `Fin m` to an arbitrary finite
alphabet `α` along an abstract equivalence `e : Fin m ≃ α`. -/
private lemma proportional_unitary_match_via_equiv [Fintype α] {m : ℕ} (e : Fin m ≃ α)
    {P Q : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (ζ : Fin Q.basisCount → ℂ)
      (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α), Q.basis k i =
        ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
          (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
          (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) := by
  obtain ⟨β', hDim', ζ', U', hζ', hConj'⟩ :=
    ft_sector_bnt_proportional_unitary_sector_match_witnesses
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hP e)
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hQ e)
      (eventuallyNonzeroProportionalMPV₂_reindexPhysical e hProp)
  let β : Fin Q.basisCount ≃ Fin P.basisCount := β'
  let hDim : ∀ k, P.basisDim (β k) = Q.basisDim k := hDim'
  let U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ := U'
  exact ⟨β, hDim, ζ', U, hζ', fun k => unreindex_phase_conj e (hDim k) (hConj' k)⟩

/-- Transport the equal-case unitary BNT sector matching, copy weights, and global unitary gauge
from `Fin m` to an arbitrary finite alphabet `α` along an abstract equivalence `e : Fin m ≃ α`. -/
private lemma equal_unitary_global_gauge_via_equiv [Fintype α] {m : ℕ} (e : Fin m ≃ α)
    {P Q : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
      (ζ : Fin Q.basisCount → ℂ)
      (Ublock : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ)
      (hTotal : P.totalDim = Q.totalDim)
      (U : Matrix.unitaryGroup (Fin Q.totalDim) ℂ),
      (∀ k : Fin Q.basisCount, P.copies (β k) = Q.copies k) ∧
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α), Q.basis k i =
        ζ k • ((Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
          (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
          (Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
      (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
        Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
      (∀ i : α, Q.toTensor i =
        (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
          cast (by rw [hTotal] :
            Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
            Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) *
          (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ) := by
  have hP' := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hP e
  have hQ' := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hQ e
  have hEq' := sameMPV₂Pos_reindexPhysical e hEqual
  obtain ⟨β', hDim', hCopies', τ', ζ', Ublock', _, hζ', hConj', hWeight', _, _⟩ :=
    ft_sector_bnt_equal_unitary_global_gauge_witnesses hP' hQ' hEq'
  obtain ⟨hTotal', Y', hYunit', hGlobalGL⟩ :=
    fundamentalTheorem_equal_canonicalForm_unitary hP' hQ' hEq'
  let β : Fin Q.basisCount ≃ Fin P.basisCount := β'
  let hDim : ∀ k, P.basisDim (β k) = Q.basisDim k := hDim'
  let τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)) := τ'
  let Ublock : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ := Ublock'
  let hTotal : P.totalDim = Q.totalDim := hTotal'
  let Y : GL (Fin Q.totalDim) ℂ := Y'
  have hYunit : (Y : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin Q.totalDim) ℂ := hYunit'
  refine ⟨β, hDim, τ, ζ', Ublock, hTotal, ⟨(Y : Matrix _ _ ℂ), hYunit⟩, hCopies', hζ',
    fun k => unreindex_phase_conj e (hDim k) (hConj' k), hWeight', fun w => ?_⟩
  have hg : Q.toTensor (e (e.symm w)) =
      (Y : Matrix _ _ ℂ) * cast (by rw [hTotal] :
          Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
          Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor (e (e.symm w))) *
        ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix _ _ ℂ) := hGlobalGL (e.symm w)
  have hYinv :
      ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) =
        (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ := by
    rw [Matrix.coe_units_inv, ← Matrix.star_eq_conjTranspose]
    exact Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hYunit)
  rw [hYinv] at hg
  simpa only [Equiv.apply_symm_apply] using hg

end TransportAndTraceSeparation

section CommonBlockInjectiveBNT

variable {α : Type*}

/-- An empty sector decomposition has zero total bond dimension and vanishing MPVs at every
length. -/
private lemma empty_sectorDecomposition_mpv_zero {P : SectorDecomposition α}
    (hZero : P.basisCount = 0) :
    P.totalDim = 0 ∧ ∀ (N : ℕ) (σ : Fin N → α), mpv P.toTensor σ = 0 := by
  have hEmptyB : IsEmpty (Fin P.basisCount) := by rw [hZero]; infer_instance
  have hTotalCopies : P.totalCopies = 0 := Finset.sum_eq_zero fun j _ => (hEmptyB.false j).elim
  have hEmptyC : IsEmpty (Fin P.totalCopies) := by rw [hTotalCopies]; infer_instance
  refine ⟨Finset.sum_eq_zero fun s _ => (hEmptyC.false s).elim, fun N σ => ?_⟩
  rw [P.mpv_toTensor_eq_sum_coeff σ]
  exact Finset.sum_eq_zero fun j _ => (hEmptyB.false j).elim

/-- Blocking and physically reindexing a sector decomposition preserves `HasBNTSectorData`
without requiring `0 < basisCount`. -/
private lemma hasBNTSectorData_block_reindexPhysical [Finite α] {α' : Type*} [Finite α']
    {P : SectorDecomposition α} (hData : HasBNTSectorData P)
    {q : ℕ} (hq : 0 < q) (e : α' ≃ (Fin q → α)) :
    HasBNTSectorData ((P.block q).reindexPhysical e) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite α'
  obtain ⟨N₀, hLI⟩ := hData
  exact ⟨N₀, fun N hN =>
    linearIndependent_mpvState_reindexPhysical_equiv e (fun j => Kraus.block (P.basis j) q)
      (linearIndependent_mpvState_of_configEquiv (Kraus.blockConfigEquiv α N q)
        (fun j => Kraus.block (P.basis j) q) P.basis
        (fun j σ => by rw [mpv_block_eq_mpv_blockConfig, Equiv.apply_symm_apply])
        (hLI (N * q) (lt_of_lt_of_le hN (Nat.le_mul_of_pos_right N hq))))⟩

/-- If a tensor vanishes at every positive multiple of a positive blocking length `p`, then it
vanishes at every positive length. -/
private lemma forall_pos_mpv_eq_zero_of_block_pos_mpv_eq_zero [Finite α]
    {D : ℕ} (A : MPTensor α (Fin D)) {p : ℕ} (hp : 0 < p)
    (hZero : ∀ (N : ℕ), 0 < N → ∀ σ : Fin N → (Fin p → α), mpv (Kraus.block A p) σ = 0) :
    ∀ (M : ℕ), 0 < M → ∀ τ : Fin M → α, mpv A τ = 0 := by
  have : Fintype α := Fintype.ofFinite α
  classical
  obtain ⟨rA, dimA, μA, blocksA, _, _, _, _, _, _, _, _, hμA, _, _, _,
      hAPos, _, _, hCycA, _⟩ :=
    afterBlocking_perBlockCyclicData_of_sameMPV₂Pos A A (SameMPV₂Pos.refl A)
  by_cases hr : rA = 0
  · intro M hM τ
    rw [hAPos M hM τ, mpv_toTensorFromBlocks_eq_sum]
    have : IsEmpty (Fin rA) := by rw [hr]; infer_instance
    exact Finset.sum_eq_zero fun k _ => (IsEmpty.false k).elim
  · exfalso
    obtain ⟨F⟩ :=
      exists_commonBlockedCyclicSectorFamily_of_hasPrimitiveIrreducibleCyclicSectors blocksA hCycA
    let props := fun x => F.derived_properties (F.flatKey x).1 (F.flatKey x).2
    have hCountPos : 0 < ∑ k : Fin rA, F.period k :=
      lt_of_lt_of_le (F.period_pos ⟨0, Nat.pos_of_ne_zero hr⟩)
        (Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ _))
    let P₀ := collapsedBntSectorDecomp (α := Fin F.p → α)
      (F.commonFlatWeight μA) F.commonFlatBlocks (fun x => pow_ne_zero F.p (hμA (F.flatKey x).1))
    have hP₀ : IsLeftCanonicalBNTPresentation P₀ :=
      isLeftCanonicalBNTPresentation_collapsedBntSectorDecomp_of_tp_primitive_irr_blocks
        _ _ (fun x => (props x).2.2.2) (fun x => (props x).1) (fun x => (props x).2.1)
        (fun x => (props x).2.2.1) _ hCountPos
    have hAP₀ : SameMPV₂Pos (Kraus.block A F.p) P₀.toTensor :=
      (sameMPV₂Pos_block_toTensorFromBlocks A μA blocksA hAPos F.p F.p_pos).trans
        ((F.reindexed_nonzero_part μA).toSameMPV₂Pos.trans
          (collapsedBntSectorDecomp_sameMPV₂Pos _ _ _).symm)
    obtain ⟨N, hNpos, hStateNe⟩ :=
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.block hP₀ hp).toIsBNTSectorPresentation
        |>.exists_pos_mpvState_ne_zero
    have hExists : ∃ σ : Fin N → Fin p → Fin F.p → α, mpv (P₀.block p).toTensor σ ≠ 0 := by
      by_contra hAll; push Not at hAll
      exact hStateNe (PiLp.ext fun σ => show mpv (P₀.block p).toTensor σ = 0 from hAll σ)
    obtain ⟨σ, hσNe⟩ := hExists
    apply hσNe
    rw [show mpv (P₀.block p).toTensor σ = mpv (Kraus.block (Kraus.block A F.p) p) σ from by
      rw [← SectorDecomposition.block_toTensor]
      exact (sameMPV₂Pos_block _ _ hAP₀ p hp N hNpos σ).symm,
      mpv_block_eq_mpv_blockConfig, mpv_block_eq_mpv_blockConfig]
    let τ : Fin (N * p * F.p) → α :=
      Kraus.blockConfigEquiv α (N * p) F.p (Kraus.blockConfigEquiv (Fin F.p → α) N p σ)
    have hEqLen : N * p * F.p = (N * F.p) * p := by ring
    let τ' : Fin ((N * F.p) * p) → α := fun i => τ (Fin.cast hEqLen.symm i)
    have hmpvCast : mpv A τ = mpv A τ' := by
      simp only [mpv, coeff]; congr 2; exact List.ofFn_congr hEqLen τ
    rw [show mpv A (Kraus.blockConfigEquiv α (N * p) F.p
        (Kraus.blockConfigEquiv (Fin F.p → α) N p σ)) = mpv A τ from rfl, hmpvCast]
    have hBlkP := mpv_block_eq_mpv_blockConfig A p ((Kraus.blockConfigEquiv α (N * F.p) p).symm τ')
    rw [Equiv.apply_symm_apply] at hBlkP
    rw [← hBlkP]
    exact hZero (N * F.p) (Nat.mul_pos hNpos F.p_pos) _

/-- If an arbitrary tensor has a nonzero MPV at some positive length, then it has a nonzero MPV
at infinitely many lengths.

Source: `arXiv:1606.00608`, lines 214--302 and 1182--1188. -/
theorem frequently_mpv_ne_zero_of_exists_pos_mpv_ne_zero [Finite α]
    {D : ℕ} (A : MPTensor α (Fin D))
    (hNe : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) :
    ∃ᶠ N in atTop, ∃ σ : Fin N → α, mpv A σ ≠ 0 := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨M₀, hM₀⟩ := Filter.mem_atTop_sets.mp hU
  by_contra hNo; push Not at hNo
  let p : ℕ := max M₀ 1
  have hp : 0 < p := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M₀ 1)
  have hBlkZero : ∀ (N : ℕ), 0 < N → ∀ σ : Fin N → (Fin p → α), mpv (Kraus.block A p) σ = 0 := by
    intro N hN σ
    rw [mpv_block_eq_mpv_blockConfig]
    exact hNo (N * p) (hM₀ (N * p) (le_trans (le_max_left M₀ 1) (Nat.le_mul_of_pos_left p hN))) _
  obtain ⟨N, hNpos, σ, hσNe⟩ := hNe
  exact hσNe (forall_pos_mpv_eq_zero_of_block_pos_mpv_eq_zero A hp hBlkZero N hNpos σ)

/-- Collapse an extra-blocked primitive irreducible TP family along `nestedBlockEquiv` into a
left-canonical normal `SectorDecomposition` at flat length `p₀ = pA * m`. -/
private lemma collapsed_bnt_at_multiple [Fintype α] {D r p₀ pA m : ℕ}
    (hEq : p₀ = pA * m) (hm : 0 < m)
    {dim : Fin r → ℕ} {μ : Fin r → ℂ} {A : MPTensor α (Fin D)}
    {blocks : (k : Fin r) → MPTensor (Fin pA → α) (Fin (dim k))}
    (hAPos : SameMPV₂Pos (Kraus.block A pA) (toTensorFromBlocks (μ := μ) blocks))
    (hμ : ∀ k, μ k ≠ 0) (hTP : ∀ k, IsLeftCanonical (blocks k))
    (hPrim : ∀ k, _root_.IsPrimitive (Kraus.transferMap (blocks k)))
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (blocks k)) (hDim : ∀ k, 0 < dim k) :
    ∃ P₀ : SectorDecomposition (Fin p₀ → α),
      SameMPV₂Pos (Kraus.block A p₀) P₀.toTensor ∧
      (∀ j, IsNormalTensor (P₀.basis j)) ∧ (∀ j, IsLeftCanonical (P₀.basis j)) ∧
      (∀ j, 0 < P₀.basisDim j) ∧ HasBNTSectorData P₀ ∧ BlocksNotGaugePhaseEquiv P₀.basis := by
  classical
  let : ∀ k, NeZero (dim k) := fun k => ⟨(hDim k).ne'⟩
  let e : (Fin p₀ → α) ≃ (Fin m → Fin pA → α) := nestedBlockEquiv α hEq
  have hEx := fun k =>
    Kraus.tp_primitive_irreducible_extra_blocking (blocks k) (hTP k) (hPrim k) (hIrr k) hm
  let μ' : Fin r → ℂ := fun k => (μ k) ^ m
  let blocks' : (k : Fin r) → MPTensor (Fin p₀ → α) (Fin (dim k)) :=
    fun k => Kraus.reindexPhysical e (Kraus.block (blocks k) m)
  have hμ' : ∀ k, μ' k ≠ 0 := fun k => pow_ne_zero m (hμ k)
  have hTP' : ∀ k, IsLeftCanonical (blocks' k) := fun k =>
    (Kraus.isTP_reindexPhysical_iff e _).2 (hEx k).1
  have hPrim' : ∀ k, _root_.IsPrimitive (Kraus.transferMap (blocks' k)) := fun k =>
    (isPrimitive_transferMap_reindexPhysical_equiv e _).2 (hEx k).2.1
  have hIrr' : ∀ k, Kraus.IsIrreducibleFamily (blocks' k) := fun k =>
    (Kraus.isIrreducibleFamily_reindexPhysical_equiv e _).2 (hEx k).2.2
  have hPos' : SameMPV₂Pos (Kraus.block A p₀) (toTensorFromBlocks (μ := μ') blocks') := by
    have hRe := sameMPV₂Pos_reindexPhysical e
      (sameMPV₂Pos_block_toTensorFromBlocks _ μ blocks hAPos m hm)
    rwa [reindexPhysical_nestedBlockEquiv_block_block A hEq] at hRe
  let P₀ := collapsedBntSectorDecomp μ' blocks' hμ'
  refine ⟨P₀, hPos'.trans (collapsedBntSectorDecomp_sameMPV₂Pos μ' blocks' hμ').symm,
    fun j => by
      let : NeZero (P₀.basisDim j) := ⟨(hDim _).ne'⟩
      exact isNormalTensor_of_isIrreducibleFamily_leftCanonical _ (hIrr' _) (hPrim' _) (hTP' _),
    fun _ => hTP' _, fun _ => hDim _,
    collapsedBntSectorDecomp_hasBNT μ' blocks' hTP' hIrr' hPrim' hμ',
    (mpvPhaseClassData blocks').blocks_not_equiv⟩

/-- **Common block-injective BNT presentations for two arbitrary tensors.**

Given arbitrary tensors `A` and `B`, there exist a common positive blocking length `p` (via
period-removal blocking, simultaneous block-injectivity blocking, and nested-to-flat reindexing)
and collapsed representative-level sector decompositions `P` and `Q` on `Fin p → α` with
positive-length MPV agreement (`SameMPV₂Pos`), normality, left-canonicity, one-site injectivity,
`HasBNTSectorData`, simultaneous one-site direct-sum span (`WordTupleSpanTop · 1`), and one-site
homogeneous pairwise trace separation (`PairTraceSeparatingAt · · 1`), with `0 < basisCount`
precisely when the corresponding input tensor has a nonzero positive-length MPV.

Source: `arXiv:1606.00608`, lines 214--345 and 1135--1148; `arXiv:2011.12127`,
lines 1793--1885 and 2114--2124. -/
theorem exists_common_blockInjective_bnt_presentations_pair [Fintype α]
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧
      SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      (∀ j, IsNormalTensor (P.basis j) ∧ IsLeftCanonical (P.basis j) ∧
        Kraus.IsInjective (P.basis j)) ∧
      (∀ k, IsNormalTensor (Q.basis k) ∧ IsLeftCanonical (Q.basis k) ∧
        Kraus.IsInjective (Q.basis k)) ∧
      HasBNTSectorData P ∧ HasBNTSectorData Q ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → PairTraceSeparatingAt (P.basis j₁) (P.basis j₂) 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → PairTraceSeparatingAt (Q.basis k₁) (Q.basis k₂) 1) ∧
      (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
      (0 < Q.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0) := by
  classical
  -- Stage 1 & 2: common period-removal length `p₀ = pA * pB` and collapsed BNT decompositions.
  obtain ⟨pA, hpA, _, _, _, _, _, _, _, _, hAPosA, _, _, hμA₀, _, hTPA₀, _, hPrimA₀, _,
      hIrrA₀, _, hDimA, _⟩ :=
    unconditional_commonPrimitiveIrreducibleBlocks A A (SameMPV₂Pos.refl A)
  obtain ⟨pB, hpB, _, _, _, _, _, _, _, _, hBPosB, _, _, hμB₀, _, hTPB₀, _, hPrimB₀, _,
      hIrrB₀, _, hDimB, _⟩ :=
    unconditional_commonPrimitiveIrreducibleBlocks B B (SameMPV₂Pos.refl B)
  let p₀ : ℕ := pA * pB
  have hp₀ : 0 < p₀ := Nat.mul_pos hpA hpB
  obtain ⟨P₀, hAP₀, hNormalP₀, hLeftP₀, hDimP₀, hDataP₀, hDistP₀⟩ :=
    collapsed_bnt_at_multiple rfl hpB hAPosA hμA₀ hTPA₀ hPrimA₀ hIrrA₀ hDimA
  obtain ⟨Q₀, hBQ₀, hNormalQ₀, hLeftQ₀, hDimQ₀, hDataQ₀, hDistQ₀⟩ :=
    collapsed_bnt_at_multiple (Nat.mul_comm pA pB) hpA hBPosB hμB₀ hTPB₀ hPrimB₀ hIrrB₀ hDimB
  -- Stage 3: simultaneous block-injectivity blocking at one common refinement length `q`.
  obtain ⟨qP, hqP, hSpanP₀⟩ :=
    exists_positive_wordTupleSpanTop_of_isNormal hNormalP₀ hDimP₀ hDistP₀
  obtain ⟨qQ, hqQ, hSpanQ₀⟩ :=
    exists_positive_wordTupleSpanTop_of_isNormal hNormalQ₀ hDimQ₀ hDistQ₀
  let q : ℕ := qP * qQ
  have hq : 0 < q := Nat.mul_pos hqP hqQ
  have hSpanPq : WordTupleSpanTop P₀.basis q := by
    rw [show q = qQ * qP from Nat.mul_comm qP qQ]
    exact wordTupleSpanTop_mul_of_wordTupleSpanTop P₀.basis hqQ hSpanP₀
  have hSpanQq := wordTupleSpanTop_mul_of_wordTupleSpanTop Q₀.basis hqP hSpanQ₀
  -- Stage 4: nested-to-flat word reindexing to `Fin (p₀ * q) → α`.
  let p : ℕ := p₀ * q
  have hp : 0 < p := Nat.mul_pos hp₀ hq
  let e : (Fin p → α) ≃ (Fin q → Fin p₀ → α) := nestedBlockEquiv α rfl
  let P := (P₀.block q).reindexPhysical e
  let Q := (Q₀.block q).reindexPhysical e
  have hReidxMPV : ∀ {D' : ℕ} (T : MPTensor α (Fin D')) (R₀ : SectorDecomposition (Fin p₀ → α)),
      SameMPV₂Pos (Kraus.block T p₀) R₀.toTensor →
      SameMPV₂Pos (Kraus.block T p) ((R₀.block q).reindexPhysical e).toTensor := by
    intro D' T R₀ hTR₀
    have hBlk : SameMPV₂Pos (Kraus.block (Kraus.block T p₀) q) (R₀.block q).toTensor := by
      rw [← SectorDecomposition.block_toTensor]; exact sameMPV₂Pos_block _ _ hTR₀ q hq
    have hRe := sameMPV₂Pos_reindexPhysical e hBlk
    rwa [reindexPhysical_nestedBlockEquiv_block_block T rfl] at hRe
  have hAP := hReidxMPV A P₀ hAP₀
  have hBQ := hReidxMPV B Q₀ hBQ₀
  have hNormalP : ∀ j, IsNormalTensor (P.basis j) := fun j =>
    ((hNormalP₀ j).block q hq).reindexPhysical e
  have hNormalQ : ∀ k, IsNormalTensor (Q.basis k) := fun k =>
    ((hNormalQ₀ k).block q hq).reindexPhysical e
  have hDataP := hasBNTSectorData_block_reindexPhysical hDataP₀ hq e
  have hDataQ := hasBNTSectorData_block_reindexPhysical hDataQ₀ hq e
  have hSpanP : WordTupleSpanTop P.basis 1 :=
    (wordTupleSpanTop_reindexPhysical_equiv e (P₀.block q).basis 1).2
      (wordTupleSpanTop_block_one P₀.basis hSpanPq)
  have hSpanQ : WordTupleSpanTop Q.basis 1 :=
    (wordTupleSpanTop_reindexPhysical_equiv e (Q₀.block q).basis 1).2
      (wordTupleSpanTop_block_one Q₀.basis hSpanQq)
  have hNonzeroIff :
      ∀ {D' : ℕ} (T : MPTensor α (Fin D')) (R : SectorDecomposition (Fin p → α)),
        SameMPV₂Pos (Kraus.block T p) R.toTensor →
        (∀ j, IsNormalTensor (R.basis j)) → HasBNTSectorData R →
        (0 < R.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv T σ ≠ 0) := by
    intro D' T R hTR hNormR hDataR
    constructor
    · intro hPos
      obtain ⟨N, hNpos, hStateNe⟩ :=
        (⟨hPos, hTR, hNormR, hDataR⟩ : IsBNTSectorPresentation (Kraus.block T p) R)
          |>.exists_pos_mpvState_ne_zero
      have hExists : ∃ σ : Fin N → (Fin p → α), mpv (Kraus.block T p) σ ≠ 0 := by
        by_contra hZero; push Not at hZero
        exact hStateNe (PiLp.ext fun σ => show mpv (Kraus.block T p) σ = 0 from hZero σ)
      obtain ⟨σ, hσ⟩ := hExists
      refine ⟨N * p, Nat.mul_pos hNpos hp, Kraus.blockConfigEquiv α N p σ, ?_⟩
      rwa [← mpv_block_eq_mpv_blockConfig]
    · intro ⟨N, hNpos, σ, hσ⟩
      by_contra hZero
      refine hσ (forall_pos_mpv_eq_zero_of_block_pos_mpv_eq_zero T hp (fun M hM τ => ?_) N hNpos σ)
      rw [hTR M hM τ]
      exact (empty_sectorDecomposition_mpv_zero (Nat.eq_zero_of_not_pos hZero)).2 M τ
  refine ⟨p, hp, P, Q, hAP, hBQ,
    fun j => ⟨hNormalP j, (Kraus.isTP_reindexPhysical_iff e _).2 (Kraus.IsTP.block (hLeftP₀ j) q),
      hSpanP.isInjective_one j⟩,
    fun k => ⟨hNormalQ k, (Kraus.isTP_reindexPhysical_iff e _).2 (Kraus.IsTP.block (hLeftQ₀ k) q),
      hSpanQ.isInjective_one k⟩,
    hDataP, hDataQ, hSpanP, hSpanQ,
    fun _ _ hne => pairTraceSeparatingAt_of_wordTupleSpanTop P.basis hSpanP hne,
    fun _ _ hne => pairTraceSeparatingAt_of_wordTupleSpanTop Q.basis hSpanQ hne,
    hNonzeroIff A P hAP hNormalP hDataP, hNonzeroIff B Q hBQ hNormalQ hDataQ⟩

end CommonBlockInjectiveBNT

section UnconditionalAfterBlockingFT

variable {α : Type*} [Fintype α]

/-- **Unconditional after-blocking proportional Fundamental Theorem (arbitrary tensors).**

For arbitrary tensors `A` and `B` with eventually nonzero proportional MPVs (no canonical forms,
no nonzero-MPV hypothesis, no periodic FT), produces one common `p > 0` and block-injective
left-canonical BNT decompositions `P, Q` on `Fin p → α` with one-site direct-sum span, pairwise
trace separation, unitary sector matching, and eventual sector-coefficient proportionality.

Source: `arXiv:1606.00608`, Theorem `thm1` and Corollary `thm:Fundamental-CFII`,
lines 214--352 and 1135--1199; `arXiv:2011.12127`, Section IV, Theorem IV.4. -/
theorem fundamentalTheorem_proportional_afterBlocking_unconditional
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hProp : EventuallyNonzeroProportionalMPV₂ A B) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → PairTraceSeparatingAt (P.basis j₁) (P.basis j₂) 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → PairTraceSeparatingAt (Q.basis k₁) (Q.basis k₂) 1) ∧
      (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
      (0 < Q.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0) ∧
      (0 < P.basisCount → IsLeftCanonicalBNTPresentation P) ∧
      (0 < Q.basisCount → IsLeftCanonicalBNTPresentation Q) ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
        (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
        (ζ : Fin Q.basisCount → ℂ)
        (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
        (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
        (∀ (k : Fin Q.basisCount) (i : Fin p → α),
          Q.basis k i =
            ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
              (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                (P.basis (β k))) i *
              (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
        (∀ᶠ N in atTop, ∃ c : ℂ, c ≠ 0 ∧
          ∀ k : Fin Q.basisCount, P.coeff N (β k) = c * (ζ k) ^ N * Q.coeff N k) := by
  classical
  obtain ⟨p, hp, P, Q, hAP, hBQ, hPblk, hQblk, hDataP, hDataQ, hSpanP, hSpanQ,
      hSepP, hSepQ, hPosP, hPosQ⟩ := exists_common_blockInjective_bnt_presentations_pair A B
  have hLP : 0 < P.basisCount → IsLeftCanonicalBNTPresentation P := fun h =>
    ⟨⟨h, SameMPV₂Pos.refl _, fun j => (hPblk j).1, hDataP⟩, fun j => (hPblk j).2.1⟩
  have hLQ : 0 < Q.basisCount → IsLeftCanonicalBNTPresentation Q := fun h =>
    ⟨⟨h, SameMPV₂Pos.refl _, fun k => (hQblk k).1, hDataQ⟩, fun k => (hQblk k).2.1⟩
  have hNonzeroEquiv :
      (∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ↔
        (∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0) := by
    have hDir : ∀ {D₁' D₂' : ℕ} (X : MPTensor α (Fin D₁')) (Y : MPTensor α (Fin D₂')),
        EventuallyNonzeroProportionalMPV₂ X Y →
        (∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv X σ ≠ 0) →
        (∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv Y σ ≠ 0) := by
      intro _ _ X Y hXY hXne
      obtain ⟨N, ⟨σ, hXσ⟩, hNpos, c, _, hEq⟩ :=
        ((frequently_mpv_ne_zero_of_exists_pos_mpv_ne_zero X hXne).and_eventually
          ((eventually_gt_atTop 0).and hXY)).exists
      exact ⟨N, hNpos, σ, fun hY0 => hXσ (by rw [hEq σ, hY0, mul_zero])⟩
    exact ⟨hDir A B hProp, hDir B A hProp.symm⟩
  refine ⟨p, hp, P, Q, hAP, hBQ, hSpanP, hSpanQ, hSepP, hSepQ, hPosP, hPosQ, hLP, hLQ, ?_⟩
  by_cases hPpos : 0 < P.basisCount
  · have hQpos : 0 < Q.basisCount := hPosQ.mpr (hNonzeroEquiv.mp (hPosP.mp hPpos))
    have hPropPQ := eventuallyNonzeroProportionalMPV₂_of_sameMPV₂Pos hAP hBQ (hProp.block p hp)
    obtain ⟨β, hDim, ζ, U, hζ, hConj⟩ := proportional_unitary_match_via_equiv
      (Fintype.equivFin (Fin p → α)).symm (hLP hPpos) (hLQ hQpos) hPropPQ
    exact ⟨β, hDim, ζ, U, hζ, hConj,
      coeff_proportional_of_matched_unitary hDataP hPropPQ β hDim ζ U hConj⟩
  · have hP0 : P.basisCount = 0 := Nat.eq_zero_of_not_pos hPpos
    have hQ0 : Q.basisCount = 0 :=
      Nat.eq_zero_of_not_pos fun h => hPpos (hPosP.mpr (hNonzeroEquiv.mpr (hPosQ.mp h)))
    have : IsEmpty (Fin Q.basisCount) := by rw [hQ0]; infer_instance
    exact ⟨finCongr (hQ0.trans hP0.symm), fun k => (IsEmpty.false k).elim,
      fun k => (IsEmpty.false k).elim, fun k => (IsEmpty.false k).elim,
      fun k => (IsEmpty.false k).elim, fun k => (IsEmpty.false k).elim,
      Eventually.of_forall fun _ => ⟨1, one_ne_zero, fun k => (IsEmpty.false k).elim⟩⟩

/-- **Unconditional after-blocking proportional Fundamental Theorem (nonzero MPVs).**

Specialization returning literal `IsLeftCanonicalBNTPresentation` on both sides when `A` has a
nonzero positive-length MPV.

Source: `arXiv:1606.00608`, Theorem `thm1` and Corollary `thm:Fundamental-CFII`,
lines 214--352 and 1135--1199; `arXiv:2011.12127`, Section IV, Theorem IV.4. -/
theorem fundamentalTheorem_proportional_afterBlocking_isLeftCanonicalBNTPresentation
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hProp : EventuallyNonzeroProportionalMPV₂ A B)
    (hNonzero : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      IsLeftCanonicalBNTPresentation P ∧ IsLeftCanonicalBNTPresentation Q ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → PairTraceSeparatingAt (P.basis j₁) (P.basis j₂) 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → PairTraceSeparatingAt (Q.basis k₁) (Q.basis k₂) 1) ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
        (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
        (ζ : Fin Q.basisCount → ℂ)
        (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
        (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
        (∀ (k : Fin Q.basisCount) (i : Fin p → α),
          Q.basis k i =
            ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
              (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                (P.basis (β k))) i *
              (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
        (∀ᶠ N in atTop, ∃ c : ℂ, c ≠ 0 ∧
          ∀ k : Fin Q.basisCount, P.coeff N (β k) = c * (ζ k) ^ N * Q.coeff N k) := by
  obtain ⟨p, hp, P, Q, hAP, hBQ, hSpanP, hSpanQ, hSepP, hSepQ,
      hPosP, _, hLP, hLQ, β, hDim, ζ, U, hζ, hConj, hCoeff⟩ :=
    fundamentalTheorem_proportional_afterBlocking_unconditional A B hProp
  have hPpos : 0 < P.basisCount := hPosP.mpr hNonzero
  have hQpos : 0 < Q.basisCount := by
    rw [show Q.basisCount = P.basisCount from by simpa using Fintype.card_congr β]; exact hPpos
  exact ⟨p, hp, P, Q, hAP, hBQ, hLP hPpos, hLQ hQpos, hSpanP, hSpanQ, hSepP, hSepQ,
    β, hDim, ζ, U, hζ, hConj, hCoeff⟩

/-- **Unconditional after-blocking equal Fundamental Theorem (arbitrary tensors).**

For arbitrary tensors `A` and `B` with `SameMPV₂Pos A B` (no canonical forms, no nonzero-MPV
hypothesis, no periodic FT), produces one common `p > 0` and block-injective left-canonical BNT
decompositions `P, Q` on `Fin p → α` with one-site direct-sum span, pairwise trace separation,
unitary block matching, matched copy multiplicities and weights, equal total bond dimensions,
and a global unitary gauge `U ∈ U(Q.totalDim)` conjugating `P.toTensor` to `Q.toTensor`.

Source: `arXiv:1606.00608`, Corollary `II_cor2` and Corollary `thm:Fundamental-CFII`,
lines 214--361 and 1135--1199; `arXiv:2011.12127`, Section IV, Corollary IV.5. -/
theorem fundamentalTheorem_equal_afterBlocking_unconditional
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → PairTraceSeparatingAt (P.basis j₁) (P.basis j₂) 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → PairTraceSeparatingAt (Q.basis k₁) (Q.basis k₂) 1) ∧
      (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
      (0 < Q.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0) ∧
      (0 < P.basisCount → IsLeftCanonicalBNTPresentation P) ∧
      (0 < Q.basisCount → IsLeftCanonicalBNTPresentation Q) ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
        (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
        (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
        (ζ : Fin Q.basisCount → ℂ)
        (Ublock : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ)
        (hTotal : P.totalDim = Q.totalDim)
        (U : Matrix.unitaryGroup (Fin Q.totalDim) ℂ),
        (∀ k : Fin Q.basisCount, P.copies (β k) = Q.copies k) ∧
        (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
        (∀ (k : Fin Q.basisCount) (i : Fin p → α),
          Q.basis k i =
            ζ k • ((Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
              (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                (P.basis (β k))) i *
              (Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
        (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
          Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
        (∀ i : Fin p → α,
          Q.toTensor i =
            (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
              cast (by rw [hTotal] :
                Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) *
              (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ) := by
  classical
  obtain ⟨p, hp, P, Q, hAP, hBQ, hPblk, hQblk, hDataP, hDataQ, hSpanP, hSpanQ,
      hSepP, hSepQ, hPosP, hPosQ⟩ := exists_common_blockInjective_bnt_presentations_pair A B
  have hLP : 0 < P.basisCount → IsLeftCanonicalBNTPresentation P := fun h =>
    ⟨⟨h, SameMPV₂Pos.refl _, fun j => (hPblk j).1, hDataP⟩, fun j => (hPblk j).2.1⟩
  have hLQ : 0 < Q.basisCount → IsLeftCanonicalBNTPresentation Q := fun h =>
    ⟨⟨h, SameMPV₂Pos.refl _, fun k => (hQblk k).1, hDataQ⟩, fun k => (hQblk k).2.1⟩
  have hNonzeroEquiv :
      (∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ↔
        (∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv B σ ≠ 0) :=
    ⟨fun ⟨N, hN, σ, hσ⟩ => ⟨N, hN, σ, by rwa [← hSame N hN σ]⟩,
     fun ⟨N, hN, σ, hσ⟩ => ⟨N, hN, σ, by rwa [hSame N hN σ]⟩⟩
  refine ⟨p, hp, P, Q, hAP, hBQ, hSpanP, hSpanQ, hSepP, hSepQ, hPosP, hPosQ, hLP, hLQ, ?_⟩
  by_cases hPpos : 0 < P.basisCount
  · have hQpos : 0 < Q.basisCount := hPosQ.mpr (hNonzeroEquiv.mp (hPosP.mp hPpos))
    exact equal_unitary_global_gauge_via_equiv (Fintype.equivFin (Fin p → α)).symm
      (hLP hPpos) (hLQ hQpos) (hAP.symm.trans ((sameMPV₂Pos_block A B hSame p hp).trans hBQ))
  · have hP0 : P.basisCount = 0 := Nat.eq_zero_of_not_pos hPpos
    have hQ0 : Q.basisCount = 0 :=
      Nat.eq_zero_of_not_pos fun h => hPpos (hPosP.mpr (hNonzeroEquiv.mpr (hPosQ.mp h)))
    have hTotal : P.totalDim = Q.totalDim :=
      (empty_sectorDecomposition_mpv_zero hP0).1.trans
        (empty_sectorDecomposition_mpv_zero hQ0).1.symm
    have : IsEmpty (Fin Q.basisCount) := by rw [hQ0]; infer_instance
    have : IsEmpty (Fin Q.totalDim) := by
      rw [(empty_sectorDecomposition_mpv_zero hQ0).1]; infer_instance
    exact ⟨finCongr (hQ0.trans hP0.symm), fun k => (IsEmpty.false k).elim,
      fun k => (IsEmpty.false k).elim, fun k => (IsEmpty.false k).elim,
      fun k => (IsEmpty.false k).elim, hTotal, 1,
      fun k => (IsEmpty.false k).elim, fun k => (IsEmpty.false k).elim,
      fun k => (IsEmpty.false k).elim, fun k => (IsEmpty.false k).elim,
      fun _ => Matrix.ext fun r _ => (IsEmpty.false r).elim⟩

/-- **Unconditional after-blocking equal Fundamental Theorem (nonzero MPVs).**

Specialization returning literal `IsLeftCanonicalBNTPresentation` on both sides when `A` has a
nonzero positive-length MPV.

Source: `arXiv:1606.00608`, Corollary `II_cor2` and Corollary `thm:Fundamental-CFII`,
lines 214--361 and 1135--1199; `arXiv:2011.12127`, Section IV, Corollary IV.5. -/
theorem fundamentalTheorem_equal_afterBlocking_isLeftCanonicalBNTPresentation
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B)
    (hNonzero : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      IsLeftCanonicalBNTPresentation P ∧ IsLeftCanonicalBNTPresentation Q ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → PairTraceSeparatingAt (P.basis j₁) (P.basis j₂) 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → PairTraceSeparatingAt (Q.basis k₁) (Q.basis k₂) 1) ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
        (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
        (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
        (ζ : Fin Q.basisCount → ℂ)
        (Ublock : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ)
        (hTotal : P.totalDim = Q.totalDim)
        (U : Matrix.unitaryGroup (Fin Q.totalDim) ℂ),
        (∀ k : Fin Q.basisCount, P.copies (β k) = Q.copies k) ∧
        (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
        (∀ (k : Fin Q.basisCount) (i : Fin p → α),
          Q.basis k i =
            ζ k • ((Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
              (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                (P.basis (β k))) i *
              (Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
        (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
          Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
        (∀ i : Fin p → α,
          Q.toTensor i =
            (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
              cast (by rw [hTotal] :
                Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) *
              (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ) := by
  obtain ⟨p, hp, P, Q, hAP, hBQ, hSpanP, hSpanQ, hSepP, hSepQ,
      hPosP, _, hLP, hLQ, β, hDim, τ, ζ, Ublock, hTotal, U,
      hCopies, hζ, hConj, hWeight, hGlobal⟩ :=
    fundamentalTheorem_equal_afterBlocking_unconditional A B hSame
  have hPpos : 0 < P.basisCount := hPosP.mpr hNonzero
  have hQpos : 0 < Q.basisCount := by
    rw [show Q.basisCount = P.basisCount from by simpa using Fintype.card_congr β]; exact hPpos
  exact ⟨p, hp, P, Q, hAP, hBQ, hLP hPpos, hLQ hQpos, hSpanP, hSpanQ, hSepP, hSepQ,
    β, hDim, τ, ζ, Ublock, hTotal, U, hCopies, hζ, hConj, hWeight, hGlobal⟩

end UnconditionalAfterBlockingFT

end MPSTensor
