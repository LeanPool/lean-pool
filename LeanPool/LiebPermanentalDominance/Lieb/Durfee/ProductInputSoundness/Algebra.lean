/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.SharpWidthDrop
public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.HeightDropSeven
public import LeanPool.LiebPermanentalDominance.Lieb.Basic.ImmanantAPI
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.FlagIntegral
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.NaruseProof

/-! # Certificate algebra, hook weights, and symmetric line slices -/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7

namespace Lieb.Durfee

/-! ### Legal horizontal removals and certificate definitions -/

section CertDefs

/-- A legal horizontal removal `S` from `γ` is the skew strip `γ \ η` for a subdiagram `η ≤ γ`
with `γ / η` a horizontal strip (`IsHorizStripOver η γ`). -/
@[expose] def IsLegalRemoval (γ : YoungDiagram) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ η : YoungDiagram, IsHorizStripOver η γ ∧ S = γ.cells \ η.cells

/-- The bottom frontier (maximal horizontal removal) `Z(γ)` of `γ`: the bottom cell
`(γ.colLen j - 1, j)` of each nonempty column `j < γ.rowLen 0`. -/
@[expose] def fullStrip (γ : YoungDiagram) : Finset (ℕ × ℕ) :=
  (Finset.range (γ.rowLen 0)).image fun j => (γ.colLen j - 1, j)

/-- Removing the first row / bottom frontier from `γ` yields the diagram with `rowLen i = γ.rowLen (i + 1)`. -/
@[expose] def stripTail (γ : YoungDiagram) : YoungDiagram :=
  YoungAux.ofRowFun (fun i => γ.rowLen (i + 1))
    (fun _ _ h => γ.rowLen_anti _ _ (Nat.add_le_add_right h 1))
    (γ.colLen 0)
    ((YoungAux.rowLen_eq_zero_iff γ _).2 (Nat.le_succ _))

theorem stripTail_rowLen (γ : YoungDiagram) (i : ℕ) :
    (stripTail γ).rowLen i = γ.rowLen (i + 1) :=
  YoungAux.rowLen_ofRowFun _ _ _ _ i

theorem isHorizStripOver_stripTail (γ : YoungDiagram) : IsHorizStripOver (stripTail γ) γ := by
  rw [isHorizStripOver_iff_rowLen]
  exact ⟨fun i => by rw [stripTail_rowLen]; exact γ.rowLen_anti i (i + 1) (Nat.le_succ i),
    fun i => by rw [stripTail_rowLen]⟩

theorem fullStrip_eq_sdiff_stripTail (γ : YoungDiagram) :
    fullStrip γ = γ.cells \ (stripTail γ).cells := by
  ext ⟨r, c⟩
  simp only [fullStrip, Finset.mem_image, Finset.mem_range, Finset.mem_sdiff,
    YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, stripTail_rowLen, not_lt,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    have hmem0 : (0, j) ∈ γ := (YoungDiagram.mem_iff_lt_rowLen).2 hj
    have hcolpos : 0 < γ.colLen j := (YoungDiagram.mem_iff_lt_colLen).1 hmem0
    have hmem : (γ.colLen j - 1, j) ∈ γ := (YoungDiagram.mem_iff_lt_colLen).2 (by omega)
    have hnot : (γ.colLen j, j) ∉ γ := by
      rw [YoungDiagram.mem_iff_lt_colLen]; omega
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmem hnot
    exact ⟨hmem, by rw [Nat.sub_add_cancel hcolpos]; omega⟩
  · rintro ⟨h1, h2⟩
    have h0 : c < γ.rowLen 0 := lt_of_lt_of_le h1 (γ.rowLen_anti 0 r (Nat.zero_le _))
    have hmem : (r, c) ∈ γ := (YoungDiagram.mem_iff_lt_rowLen).2 h1
    have hnot : (r + 1, c) ∉ γ := by rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    rw [YoungDiagram.mem_iff_lt_colLen] at hmem hnot
    exact ⟨c, h0, by omega, rfl⟩

theorem isLegalRemoval_fullStrip (γ : YoungDiagram) : IsLegalRemoval γ (fullStrip γ) :=
  ⟨stripTail γ, isHorizStripOver_stripTail γ, fullStrip_eq_sdiff_stripTail γ⟩

theorem card_fullStrip (γ : YoungDiagram) : (fullStrip γ).card = γ.rowLen 0 := by
  unfold fullStrip
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).2), Finset.card_range]

theorem subset_fullStrip_of_isLegalRemoval {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : IsLegalRemoval γ S) : S ⊆ fullStrip γ := by
  obtain ⟨η, hη, rfl⟩ := hS
  rw [fullStrip_eq_sdiff_stripTail]
  obtain ⟨_, hhor⟩ := (isHorizStripOver_iff_rowLen η γ).1 hη
  rintro ⟨r, c⟩ hx
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, stripTail_rowLen]
  have hnot : ¬ c < η.rowLen r := by
    rw [← YoungDiagram.mem_iff_lt_rowLen]
    exact hx.2
  have := hhor r
  omega

theorem card_le_rowLen_of_isLegalRemoval {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : IsLegalRemoval γ S) : S.card ≤ γ.rowLen 0 := by
  calc S.card ≤ (fullStrip γ).card := Finset.card_le_card (subset_fullStrip_of_isLegalRemoval hS)
    _ = γ.rowLen 0 := card_fullStrip γ

theorem eq_fullStrip_of_card_eq {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : IsLegalRemoval γ S) (hcard : S.card = γ.rowLen 0) : S = fullStrip γ :=
  Finset.eq_of_subset_of_card_le (subset_fullStrip_of_isLegalRemoval hS)
    (by rw [card_fullStrip, hcard])

theorem boxContent_injOn_fullStrip (γ : YoungDiagram) :
    Set.InjOn boxContent (fullStrip γ : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, fullStrip, Finset.mem_image, Finset.mem_range] at hx hy
  obtain ⟨j₁, hj₁, rfl⟩ := hx
  obtain ⟨j₂, hj₂, rfl⟩ := hy
  simp only [boxContent] at hxy
  have h1 : 0 < γ.colLen j₁ :=
    (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj₁)
  have h2 : 0 < γ.colLen j₂ :=
    (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj₂)
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hanti := γ.colLen_anti j₁ j₂ hlt.le
    omega
  · rfl
  · have hanti := γ.colLen_anti j₂ j₁ hgt.le
    omega

theorem boxContent_injOn_of_isLegalRemoval {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : IsLegalRemoval γ S) : Set.InjOn boxContent (S : Set (ℕ × ℕ)) :=
  (boxContent_injOn_fullStrip γ).mono (Finset.coe_subset.2 (subset_fullStrip_of_isLegalRemoval hS))

/-- The unique diagram `η` obtained by removing a legal horizontal removal `S` from `γ`
(defaults to `γ` when `S` is not a legal horizontal removal). -/
@[expose] noncomputable def removeDiag (γ : YoungDiagram) (S : Finset (ℕ × ℕ)) : YoungDiagram :=
  by classical exact if h : IsLegalRemoval γ S then h.choose else γ

theorem isHorizStripOver_removeDiag {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : IsLegalRemoval γ S) : IsHorizStripOver (removeDiag γ S) γ := by
  classical
  simp only [removeDiag, dite_eq_left hS]
  exact hS.choose_spec.1

theorem sdiff_removeDiag_cells {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : IsLegalRemoval γ S) : γ.cells \ (removeDiag γ S).cells = S := by
  classical
  simp only [removeDiag, dite_eq_left hS]
  exact hS.choose_spec.2.symm

theorem removeDiag_cells {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : IsLegalRemoval γ S) : (removeDiag γ S).cells = γ.cells \ S := by
  have hsub : (removeDiag γ S).cells ⊆ γ.cells :=
    YoungDiagram.cells_subset_iff.2 (isHorizStripOver_removeDiag hS).1
  have hsd := sdiff_removeDiag_cells hS
  conv_rhs => rw [← hsd]
  exact (Finset.sdiff_sdiff_eq_self hsub).symm

theorem removeDiag_card {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : IsLegalRemoval γ S) : (removeDiag γ S).card + S.card = γ.card := by
  have hsub : (removeDiag γ S).cells ⊆ γ.cells :=
    YoungDiagram.cells_subset_iff.2 (isHorizStripOver_removeDiag hS).1
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [sdiff_removeDiag_cells hS, add_comm] at h
  exact h

theorem removeDiag_eq_of_sdiff {γ η : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hη : IsHorizStripOver η γ) (hS : S = γ.cells \ η.cells) :
    removeDiag γ S = η := by
  have hL : IsLegalRemoval γ S := ⟨η, hη, hS⟩
  apply YoungDiagram.ext
  rw [removeDiag_cells hL, hS, Finset.sdiff_sdiff_eq_self (YoungDiagram.cells_subset_iff.2 hη.1)]

theorem isLegalRemoval_sdiff_of_subset {γ : YoungDiagram} {J S : Finset (ℕ × ℕ)}
    (hJ : IsLegalRemoval γ J) (hS : IsLegalRemoval γ S) (hJS : J ⊆ S) :
    IsLegalRemoval (removeDiag γ J) (S \ J) := by
  refine ⟨removeDiag γ S, ?_, ?_⟩
  · have hsub : (removeDiag γ S).cells ⊆ (removeDiag γ J).cells := by
      rw [removeDiag_cells hS, removeDiag_cells hJ]
      exact Finset.sdiff_subset_sdiff (Subset.refl _) hJS
    refine ⟨YoungDiagram.cells_subset_iff.1 hsub, ?_⟩
    intro x hx y hy hcol
    have hsubJ : (removeDiag γ J).cells ⊆ γ.cells :=
      YoungDiagram.cells_subset_iff.2 (isHorizStripOver_removeDiag hJ).1
    have hx' : x ∈ γ.cells \ (removeDiag γ S).cells :=
      Finset.mem_sdiff.2 ⟨hsubJ (Finset.mem_sdiff.1 hx).1, (Finset.mem_sdiff.1 hx).2⟩
    have hy' : y ∈ γ.cells \ (removeDiag γ S).cells :=
      Finset.mem_sdiff.2 ⟨hsubJ (Finset.mem_sdiff.1 hy).1, (Finset.mem_sdiff.1 hy).2⟩
    exact (isHorizStripOver_removeDiag hS).2 x hx' y hy' hcol
  · rw [removeDiag_cells hJ, removeDiag_cells hS]
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hxS, hxJ⟩
      have hxγ : x ∈ γ.cells := by
        have hsd := sdiff_removeDiag_cells hS
        have hx' : x ∈ γ.cells \ (removeDiag γ S).cells := hsd.symm ▸ hxS
        exact (Finset.mem_sdiff.1 hx').1
      exact ⟨⟨hxγ, hxJ⟩, fun h => h.2 hxS⟩
    · rintro ⟨⟨hxγ, hxJ⟩, hnot⟩
      have hxS : x ∈ S := by
        by_contra hc
        exact hnot ⟨hxγ, hc⟩
      exact ⟨hxS, hxJ⟩

theorem isLegalRemoval_empty (γ : YoungDiagram) : IsLegalRemoval γ ∅ :=
  ⟨γ, ⟨le_rfl, fun _ hx => by simp at hx⟩, by simp⟩

/-- The raw mixed-sector gap `gap(q, r, S)`:
`∏_{x ∈ S} (r + 2q - 1 + c(x)) / r^{\overline{|S|}} - ∏_{x ∈ S} (q - 1 + c(x)) / (-q)^{\overline{|S|}}`. -/
@[expose] def mixedGap (q r : ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  (∏ x ∈ S, ((r : ℚ) + 2 * q - 1 + (boxContent x : ℚ))) /
      (∏ k ∈ range S.card, ((r : ℚ) + k)) -
    (∏ x ∈ S, ((q : ℚ) - 1 + (boxContent x : ℚ))) /
      (∏ k ∈ range S.card, (-(q : ℚ) + k))

theorem mixedGap_empty (q r : ℕ) : mixedGap q r ∅ = 0 := by
  simp [mixedGap]

/-- The exact Pieri slice weight `w(J, X) = ∏_{x ∈ J, y ∈ X \ J} (1 + 1 / (c(x) - c(y)))`. -/
@[expose] def sliceWeight (J X : Finset (ℕ × ℕ)) : ℚ :=
  ∏ x ∈ J, ∏ y ∈ X \ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ)))

/-- The Newton falling-factorial coefficient `newton(q, S)[k - 1]`:
for `i = |S|` and `k ≤ i`, this is the coefficient of `t^{\underline{i - k}}` in
`∏_{x ∈ S} (t + 2q - i + c(x))`, computed by forward differences at `0, 1, …, i - k`. -/
@[expose] def newtonCoeff (q k : ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  if k ≤ S.card then
    (1 / ((S.card - k).factorial : ℚ)) *
      ∑ t ∈ range (S.card - k + 1),
        (-1 : ℚ) ^ (S.card - k - t) * (((S.card - k).choose t : ℕ) : ℚ) *
          ∏ x ∈ S, (((2 * q : ℤ) - (S.card : ℤ) + (t : ℤ) + boxContent x : ℤ) : ℚ)
  else 0

theorem newtonCoeff_empty {q k : ℕ} (hk : 1 ≤ k) : newtonCoeff q k ∅ = 0 := by
  simp [newtonCoeff, show ¬ k ≤ 0 by omega]

/-- The exact shared Schmidt-rank hook gain `W_k(Z)` on the full strip `Z`:
`W_k(Z) = (V / C(q, k)) * (∑_{J ⊆ Z, |J| = k} w(J, Z) √(∏_{x ∈ J} (q - c(x))))²`,
where `V = ∏_{x ∈ Z} (q + c(x)) / (q - c(x))`. -/
@[expose] noncomputable def sharedSchmidtGain (q k : ℕ) (Z : Finset (ℕ × ℕ)) : ℝ :=
  ((∏ x ∈ Z, (((q : ℝ) + (boxContent x : ℝ)) / ((q : ℝ) - (boxContent x : ℝ)))) /
      ((q.choose k : ℕ) : ℝ)) *
    (∑ J ∈ Z.powersetCard k,
      (sliceWeight J Z : ℝ) * Real.sqrt (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ)))) ^ 2

/-- Rational dyadic-grid lower bound `slice_gains(Z, grid)[k - 1]` for `sharedSchmidtGain`
(`certificates/verifiers/product_input/d12_even/slices.py`), obtained by replacing each `√(q - c)` with `⌊grid √(q - c)⌋ / grid`. -/
@[expose] def sliceGainRat (q k : ℕ) (Z : Finset (ℕ × ℕ)) (grid : ℕ := 4096) : ℚ :=
  ((∏ x ∈ Z, (((q : ℚ) + (boxContent x : ℚ)) / ((q : ℚ) - (boxContent x : ℚ)))) /
      ((q.choose k : ℕ) : ℚ)) *
    (∑ J ∈ Z.powersetCard k,
      sliceWeight J Z *
        ∏ x ∈ J, ((Nat.sqrt (grid ^ 2 * ((q : ℤ) - boxContent x).toNat) : ℚ) / (grid : ℚ))) ^ 2

/-- The full-strip marked matching moment `v_k(S) = moments(q, q, S)[k]` (`certificates/verifiers/product_input/d10_marked/fast.py`, `certificates/verifiers/product_input/d12_even/prices.py`):
`(1 / C(q, k)²) ∑_{J ⊆ S, |J| = k} w(J, S) ∏_{x ∈ J} (2q - |S| + c(x)) / (q - c(x))`. -/
@[expose] def markedMoment (q k : ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  (1 / (((q.choose k : ℕ) : ℚ) * ((q.choose k : ℕ) : ℚ))) *
    ∑ J ∈ S.powersetCard k,
      sliceWeight J S *
        ∏ x ∈ J, ((((2 * q : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ) /
          ((q : ℚ) - (boxContent x : ℚ)))

theorem markedMoment_empty {q k : ℕ} (hk : 1 ≤ k) : markedMoment q k ∅ = 0 := by
  have hpc : (∅ : Finset (ℕ × ℕ)).powersetCard k = ∅ := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
      not_and]
    rintro rfl
    simp; omega
  simp [markedMoment, hpc]

/-- The suppressed marked contraction eigenvalue `g_J(S)`:
supported on `S ⊇ J`, equal to `w(J, S) ∏_{x ∈ J} (2q - |S| + c(x)) / (q + c(x))`. -/
@[expose] def markedContractionFactor (q : ℕ) (J S : Finset (ℕ × ℕ)) : ℚ :=
  if J ⊆ S then
    sliceWeight J S *
      ∏ x ∈ J, ((((2 * q : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ) /
        ((q : ℚ) + (boxContent x : ℚ)))
  else 0

/-- Rational hook-length Specht dimension `f^λ = |λ|! / ∏_{c ∈ λ} h_λ(c)` in `ℚ`. -/
@[expose] def hookDimQ (μ : YoungDiagram) : ℚ :=
  (μ.card.factorial : ℚ) / ∏ c ∈ μ.cells, (hookLength μ c : ℚ)

/-- The ordinary Pieri factor `f_ν(x)` for an old cell `x` and horizontal addition `ν / μ`: `0` if `ν \ μ` uses column `x.2`, and
`∏_{y ∈ ν \ μ} (1 + 1 / (c(y) - c(x)))` otherwise. -/
@[expose] def oldStripFactor (μ ν : YoungDiagram) (x : ℕ × ℕ) : ℚ :=
  if ∃ y ∈ ν.cells \ μ.cells, y.2 = x.2 then 0
  else ∏ y ∈ ν.cells \ μ.cells, (1 + 1 / ((boxContent y : ℚ) - (boxContent x : ℚ)))

/-- The exact transposed ordinary-projector eigenvalue `b_ν(T)` (`paper/paper.tex`, `certificates/verifiers/product_input/core_signed/replay.py`)
for a horizontal `p`-strip addition `ν` of `μ` and a legal removal `T` of `μ` (`|T| ≤ p`). -/
@[expose] def transposedProjEig (q p : ℕ) (μ ν : YoungDiagram) (T : Finset (ℕ × ℕ)) : ℚ :=
  (hookDimQ ν / ((((μ.card + p).choose p : ℕ) : ℚ) * hookDimQ μ)) *
    (1 / ((p.descFactorial T.card : ℕ) : ℚ)) *
    ∑ K ∈ T.powerset,
      (-1 : ℚ) ^ (T.card - K.card) * sliceWeight K T *
        (∏ x ∈ K, ((((q + p : ℤ) - (T.card : ℤ) + boxContent x : ℤ) : ℚ) *
          oldStripFactor μ ν x)) *
        (∏ x ∈ T \ K, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))

/-- The finite set of all horizontal `p`-strip additions `ν` of `μ`. -/
@[expose] noncomputable def horizAdditions (μ : YoungDiagram) (p : ℕ) : Finset YoungDiagram :=
  by
    classical
    exact ((Finset.univ : Finset (Nat.Partition (μ.card + p))).image YoungDiagram.ofPartition).filter
      fun ν => IsHorizStripOver μ ν

theorem mem_horizAdditions {μ ν : YoungDiagram} {p : ℕ} :
    ν ∈ horizAdditions μ p ↔ IsHorizStripOver μ ν ∧ (ν.cells \ μ.cells).card = p := by
  classical
  simp only [horizAdditions, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨π, rfl⟩, hhor⟩
    refine ⟨hhor, ?_⟩
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor.1)]
    have hc := YoungDiagram.card_ofPartition π
    simp only [YoungDiagram.card] at hc ⊢
    omega
  · rintro ⟨hhor, hcard⟩
    have hsub : μ.cells ⊆ ν.cells := YoungDiagram.cells_subset_iff.2 hhor.1
    have hνcard : ν.card = μ.card + p := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [hcard] at h
      simp only [YoungDiagram.card] at h ⊢
      omega
    exact ⟨⟨ν.toPartition hνcard, YoungDiagram.ofPartition_toPartition hνcard⟩, hhor⟩

/-- The canonical set of negative ordinary outputs `minus_outputs(γ, J)` (`certificates/verifiers/product_input/d13_w18/verify_type.py`):
all horizontal `(q - |J|)`-strip additions `ν` of `γ \ J` whose transposed projector eigenvalue
on the full remaining strip `Z(γ) \ J` is strictly negative. -/
@[expose] noncomputable def canonicalNegOutputs (q : ℕ) (γ : YoungDiagram) (J : Finset (ℕ × ℕ)) :
    Finset YoungDiagram :=
  by
    classical
    exact (horizAdditions (removeDiag γ J) (q - J.card)).filter fun ν =>
      transposedProjEig q (q - J.card) (removeDiag γ J) ν (fullStrip γ \ J) < 0

/-- The signed residual column (`certificates/verifiers/product_input/core_signed/replay.py`, `certificates/verifiers/product_input/d12_even/recheck.py`, `certificates/verifiers/product_input/d13_w18/verify_type.py`)
for a marked removal `J` and an arbitrary subset `negOutputs` of horizontal `(q - |J|)`-strip
additions of `γ \ J`. -/
@[expose] noncomputable def signedResidualCol (q : ℕ) (γ : YoungDiagram) (J : Finset (ℕ × ℕ))
    (negOutputs : Finset YoungDiagram) (S : Finset (ℕ × ℕ)) : ℚ :=
  if J ⊆ S then
    markedContractionFactor q J S *
      (((q.choose J.card : ℕ) : ℚ) - 1 +
        2 * ∑ ν ∈ negOutputs, transposedProjEig q (q - J.card) (removeDiag γ J) ν (S \ J))
  else 0

/-- The three product-input certificate price term families. -/
inductive ProductPriceTerm (q : ℕ) where
  /-- Shared Schmidt-rank hook budget at degree `k` (`1 ≤ k < q`, `s` column). -/
  | sharedSchmidt (k : ℕ)
  /-- Pairwise marked rank comparison at degree `j` (`1 ≤ j < q`, `m` column). -/
  | markedRank (j : ℕ)
  /-- Signed residual comparison at marked removal `J` (`1 ≤ |J| < q`, `r` column). -/
  | signedResidual (J : Finset (ℕ × ℕ))

/-- Exact nonnegative rational price list for a restricted type (`certificates/verifiers/product_input/d13_w18/verify_type.py`). -/
abbrev ProductTypeCert (q : ℕ) := List (ProductPriceTerm q × ℚ)

/-- Legality of a `ProductPriceTerm q` for a restricted long type `γ`. -/
@[expose] def ProductPriceTerm.IsLegal (q : ℕ) (γ : YoungDiagram) : ProductPriceTerm q → Prop
  | .sharedSchmidt k => 1 ≤ k ∧ k < q ∧ γ.rowLen 0 = q
  | .markedRank j => 1 ≤ j ∧ j < q ∧ γ.rowLen 0 = q
  | .signedResidual J => IsLegalRemoval γ J ∧ 1 ≤ J.card ∧ J.card < q

/-- The nonnegative-expectation mixed-sector column `col(t, S)` of a certificate term `t`
(matching `certificates/verifiers/product_input/d12_even/prices.py` and `certificates/verifiers/product_input/d12_even/recheck.py`, where `∑_S y(S) col(t, S) ≥ 0` on product
inputs). -/
@[expose] noncomputable def productPriceCol (q : ℕ) (γ : YoungDiagram) :
    ProductPriceTerm q → Finset (ℕ × ℕ) → ℝ
  | .sharedSchmidt k, S =>
      (newtonCoeff q k S : ℝ) - if S = fullStrip γ then sharedSchmidtGain q k (fullStrip γ) else 0
  | .markedRank j, S =>
      ((((q.choose j : ℕ) : ℚ) * markedMoment q j S - markedMoment q q S : ℚ) : ℝ)
  | .signedResidual J, S =>
      (signedResidualCol q γ J (canonicalNegOutputs q γ J) S : ℝ)

/-- The additive mixed-sector certificate evaluation `eval(t, S) = -col(t, S)`: on product inputs
`∑_S y(S) eval(t, S) ≤ 0`, so `gap(q, r, S) + ∑ w_t eval(t, S) ≥ 0` (equivalently
`gap(q, r, S) - ∑ w_t col(t, S) ≥ 0` as in `certificates/verifiers/product_input/d12_even/recheck.py`) certifies `∑_S y(S) gap(S) ≥ 0`. -/
@[expose] noncomputable def productTermEval (q : ℕ) (γ : YoungDiagram)
    (t : ProductPriceTerm q) (S : Finset (ℕ × ℕ)) : ℝ :=
  -productPriceCol q γ t S

/-- Validity of a product-input restricted-type certificate `cert` for `(q, r, γ)`:
every weight is `≥ 0`, every term is legal for `(q, γ)`, and on every nonempty legal horizontal
removal `S` of `γ` with `S.card ≤ q`, the raw mixed gap plus the weighted sum of term evaluations
is `≥ 0`. When `cert = []`, this reduces literally to `0 ≤ mixedGap q r S`. -/
@[expose] def ProductTypeCertValid (q r : ℕ) (γ : YoungDiagram) (cert : ProductTypeCert q) : Prop :=
  (∀ p ∈ cert, 0 ≤ p.2 ∧ p.1.IsLegal q γ) ∧
    ∀ S : Finset (ℕ × ℕ), IsLegalRemoval γ S → S.Nonempty → S.card ≤ q →
      0 ≤ (mixedGap q r S : ℝ) +
        (cert.map fun p => (p.2 : ℝ) * productTermEval q γ p.1 S).sum

theorem productPriceCol_empty {q : ℕ} {γ : YoungDiagram} {t : ProductPriceTerm q}
    (ht : t.IsLegal q γ) : productPriceCol q γ t ∅ = 0 := by
  cases t with
  | sharedSchmidt k =>
    obtain ⟨hk1, hkq, hrow⟩ := ht
    have hne : (∅ : Finset (ℕ × ℕ)) ≠ fullStrip γ := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_empty, card_fullStrip, hrow] at hc
      omega
    simp [productPriceCol, newtonCoeff_empty hk1, hne]
  | markedRank j =>
    obtain ⟨hj1, hjq, _⟩ := ht
    simp [productPriceCol, markedMoment_empty hj1, markedMoment_empty (by omega : 1 ≤ q)]
  | signedResidual J =>
    obtain ⟨_, hJ1, _⟩ := ht
    have hnot : ¬ J ⊆ (∅ : Finset (ℕ × ℕ)) := by
      intro h
      have := Finset.card_le_card h
      rw [Finset.card_empty] at this
      omega
    simp [productPriceCol, signedResidualCol, hnot]

end CertDefs

/-! ### Section 2: Algebraic, Vandermonde, and hook-content identities -/

section AlgebraicIdentities

/-- `sytCount (ofPartition p) = finrank (spechtSpace p)` for every `p ⊢ n`. -/
theorem sytCount_eq_finrank {n : ℕ} (p : Nat.Partition n) :
    sytCount (YoungDiagram.ofPartition p) = Module.finrank ℂ (spechtSpace p) := by
  have hcard_pos : ∀ q : Nat.Partition n,
      0 < Fintype.card (ssytBounded (YoungDiagram.ofPartition q) n) := by
    intro q
    have hcol : (YoungDiagram.ofPartition q).colLen 0 ≤ n := by
      have h1 := colLen_zero_le_card (YoungDiagram.ofPartition q)
      rw [YoungDiagram.card_ofPartition] at h1
      exact h1
    have h := card_labelCount_one_eq_sytCount n (YoungDiagram.ofPartition q)
      (YoungDiagram.card_ofPartition q)
    have hpos : 0 < sytCount (YoungDiagram.ofPartition q) := sytCount_pos _
    rw [← h] at hpos
    exact lt_of_lt_of_le hpos (Finset.card_filter_le _ _)
  have hsum1 := pow_eq_sum_sytCount_mul_card n n
  have hsum2 := sum_finrank_mul_sum_rank (n := n) n
  have hr : ∀ q : Nat.Partition n,
      ∑ w ∈ fillWeights n n, (youngWeightMat (d := n) q w).rank =
        Fintype.card (ssytBounded (YoungDiagram.ofPartition q) n) := by
    intro q
    calc ∑ w ∈ fillWeights n n, (youngWeightMat (d := n) q w).rank
        = ∑ w ∈ fillWeights n n,
            #{T : ssytBounded (YoungDiagram.ofPartition q) n | T.labelCount = w} :=
          Finset.sum_congr rfl fun w hw => rank_youngWeightMat_eq n q hw
      _ = Fintype.card (ssytBounded (YoungDiagram.ofPartition q) n) := sum_card_labelCount q
  simp_rw [hr] at hsum2
  have hle : ∀ q ∈ (Finset.univ : Finset (Nat.Partition n)),
      sytCount (YoungDiagram.ofPartition q) *
          Fintype.card (ssytBounded (YoungDiagram.ofPartition q) n) ≤
        Module.finrank ℂ (spechtSpace q) *
          Fintype.card (ssytBounded (YoungDiagram.ofPartition q) n) :=
    fun q _ => Nat.mul_le_mul_right _ (sytCount_le_finrank q)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (hsum1.symm.trans hsum2.symm) p (Finset.mem_univ p)
  exact Nat.eq_of_mul_eq_mul_right (hcard_pos p) heq

theorem finrank_spechtSpace_mul_prod_hookLength {n : ℕ} (p : Nat.Partition n) :
    Module.finrank ℂ (spechtSpace p) *
        ∏ c ∈ (YoungDiagram.ofPartition p).cells, hookLength (YoungDiagram.ofPartition p) c =
      n.factorial := by
  rw [← sytCount_eq_finrank p]
  have h := sytCount_mul_prod_hookLength (YoungDiagram.ofPartition p)
  rwa [YoungDiagram.card_ofPartition] at h

theorem hookDimQ_eq_finrank {n : ℕ} (p : Nat.Partition n) :
    hookDimQ (YoungDiagram.ofPartition p) = (Module.finrank ℂ (spechtSpace p) : ℚ) := by
  unfold hookDimQ
  have hpos : (0 : ℚ) < ∏ c ∈ (YoungDiagram.ofPartition p).cells,
      (hookLength (YoungDiagram.ofPartition p) c : ℚ) :=
    Finset.prod_pos fun c hc => Nat.cast_pos.2 (hookLength_pos hc)
  rw [div_eq_iff hpos.ne', YoungDiagram.card_ofPartition]
  exact_mod_cast (finrank_spechtSpace_mul_prod_hookLength p).symm

/-- Product of `x_b - x_a` over `a < b` in `Fin p`. -/
@[expose] def vandProd {R : Type*} [CommRing R] {p : ℕ} (x : Fin p → R) : R :=
  ∏ a : Fin p, ∏ b ∈ Ioi a, (x b - x a)

theorem vandProd_comp_perm {R : Type*} [CommRing R] {p : ℕ} (x : Fin p → R) (π : Perm (Fin p)) :
    vandProd (x ∘ π) = (Perm.sign π : ℤ) * vandProd x := by
  have hdet := Matrix.det_vandermonde x
  have hdet' := Matrix.det_vandermonde (x ∘ π)
  have hsub : Matrix.vandermonde (x ∘ π) = (Matrix.vandermonde x).submatrix π id := by
    ext i j; simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute, hdet] at hdet'
  simpa [vandProd, Units.smul_def, zsmul_eq_mul] using hdet'.symm

theorem vandProd_eq_zero_of_eq {R : Type*} [CommRing R] {p : ℕ} {x : Fin p → R}
    {i j : Fin p} (hij : i ≠ j) (hxy : x i = x j) : vandProd x = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · unfold vandProd
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact Finset.prod_eq_zero (Finset.mem_Ioi.2 hlt) (by rw [hxy, sub_self])
  · unfold vandProd
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    exact Finset.prod_eq_zero (Finset.mem_Ioi.2 hgt) (by rw [hxy, sub_self])

theorem vandProd_ne_zero_of_inj {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} {x : Fin p → R}
    (hx : Function.Injective x) : vandProd x ≠ 0 := by
  unfold vandProd
  refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b hb => ?_
  exact sub_ne_zero.2 fun h => (Finset.mem_Ioi.1 hb).ne' (hx h)

/-- Helper: the permutation moving `k` to `Fin.last p` and mapping `k.succAbove i ↦ i.castSucc`. -/
private def slideToLast {p : ℕ} (k : Fin (p + 1)) : Perm (Fin (p + 1)) where
  toFun x :=
    if x = k then Fin.last p
    else if h : (x : ℕ) < (k : ℕ) then ⟨x.1, by omega⟩
    else ⟨x.1 - 1, by have := x.2; omega⟩
  invFun y :=
    if h : (y : ℕ) = p then k
    else k.succAbove ⟨y.1, by have := y.2; omega⟩
  left_inv x := by
    by_cases hx : x = k
    · subst hx; simp
    · simp only [hx, ↓reduceIte]
      by_cases hlt : (x : ℕ) < (k : ℕ)
      · have hne : (x : ℕ) ≠ p := by have := k.2; omega
        simp only [hlt, ↓reduceDIte, hne]
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa using hlt))]
        exact Fin.ext rfl
      · have hne : (x : ℕ) - 1 ≠ p := by have := x.2; omega
        simp only [hlt, ↓reduceDIte, hne]
        have hgt : (k : ℕ) < (x : ℕ) := by
          have : (x : ℕ) ≠ (k : ℕ) := fun h => hx (Fin.ext h)
          omega
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; omega))]
        exact Fin.ext (by simp; omega)
  right_inv y := by
    by_cases hy : (y : ℕ) = p
    · simp only [hy, ↓reduceDIte, ↓reduceIte]
      exact Fin.ext (by simp [hy])
    · simp only [hy, ↓reduceDIte]
      set i : Fin p := ⟨y.1, by have := y.2; omega⟩
      have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
      change (if k.succAbove i = k then Fin.last p
        else if h : (k.succAbove i : ℕ) < (k : ℕ) then ⟨(k.succAbove i : ℕ), by omega⟩
        else ⟨(k.succAbove i : ℕ) - 1, by have := (k.succAbove i).2; omega⟩) = y
      rw [ite_eq_right hne]
      by_cases hlt : (y : ℕ) < (k : ℕ)
      · have hval : (k.succAbove i : ℕ) = y.1 := by
          have h1 : k.succAbove i = i.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa [i] using hlt))
          rw [h1]; rfl
        have hlt' : (k.succAbove i : ℕ) < (k : ℕ) := by omega
        simp only [hlt', ↓reduceDIte]
        exact Fin.ext hval
      · have hval : (k.succAbove i : ℕ) = y.1 + 1 := by
          have h1 : k.succAbove i = i.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp [i]; omega))
          simp [h1, i]
        have hnot : ¬ ((k.succAbove i : ℕ) < (k : ℕ)) := by omega
        simp only [hnot, ↓reduceDIte]
        exact Fin.ext (by simp [hval])

private theorem slideToLast_self {p : ℕ} (k : Fin (p + 1)) :
    slideToLast k k = Fin.last p := by
  simp [slideToLast]

private theorem slideToLast_succAbove {p : ℕ} (k : Fin (p + 1)) (i : Fin p) :
    slideToLast k (k.succAbove i) = i.castSucc := by
  have h : (slideToLast k) ((slideToLast k).symm i.castSucc) = i.castSucc :=
    (slideToLast k).apply_symm_apply i.castSucc
  have hne : (i.castSucc : ℕ) ≠ p := by simp; omega
  have hinv : (slideToLast k).symm i.castSucc = k.succAbove i := by
    change (if h : (i.castSucc : ℕ) = p then k else k.succAbove ⟨i.castSucc.1, _⟩) = k.succAbove i
    rw [dite_eq_right hne]
    rfl
  rwa [hinv] at h

private theorem slideToLast_last (p : ℕ) : slideToLast (Fin.last p) = 1 := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [slideToLast_self]
  · have h := slideToLast_succAbove (Fin.last p) i
    rw [Fin.succAbove_last] at h
    exact congrArg Fin.val h

private theorem slideToLast_castSucc_eq {p : ℕ} (j : Fin p) :
    slideToLast j.castSucc = slideToLast j.succ * Equiv.swap j.castSucc j.succ := by
  ext x
  simp only [Perm.mul_apply]
  by_cases hx1 : x = j.castSucc
  · subst hx1; rw [Equiv.swap_apply_left, slideToLast_self, slideToLast_self]
  · by_cases hx2 : x = j.succ
    · subst hx2
      rw [Equiv.swap_apply_right]
      have hL := slideToLast_succAbove j.castSucc j
      have hR := slideToLast_succAbove j.succ j
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl] at hL
      rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at hR
      rw [hL, hR]
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx1
      rw [← hi, slideToLast_succAbove]
      have hij : i ≠ j := by
        rintro rfl
        rw [Fin.succAbove_of_le_castSucc _ _ le_rfl] at hi
        exact hx2 hi.symm
      have hEq : j.succ.succAbove i = j.castSucc.succAbove i := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; have := Fin.lt_def.1 hlt; omega)),
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; have := Fin.lt_def.1 hlt; omega))]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; have := Fin.lt_def.1 hgt; omega)),
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; have := Fin.lt_def.1 hgt; omega))]
      rw [← hEq, slideToLast_succAbove]

private theorem sign_slideToLast {p : ℕ} (k : Fin (p + 1)) :
    ((Perm.sign (slideToLast k) : ℤ) : ℚ) = (-1 : ℚ) ^ (p - (k : ℕ)) := by
  suffices h : ∀ m : ℕ, ∀ (k : Fin (p + 1)), p - (k : ℕ) = m →
      ((Perm.sign (slideToLast k) : ℤ) : ℚ) = (-1 : ℚ) ^ m from h _ k rfl
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk' : k = Fin.last p := Fin.ext (by simp [Fin.val_last]; have := k.2; omega)
    subst hk'
    rw [slideToLast_last]; simp
  | succ m ih =>
    intro k hk
    have hklt : (k : ℕ) < p := by omega
    set k0 : Fin p := ⟨k.1, hklt⟩
    have hk_eq : k = k0.castSucc := Fin.ext rfl
    rw [hk_eq, slideToLast_castSucc_eq k0]
    have hne : k0.castSucc ≠ k0.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Perm.sign_mul, Perm.sign_swap hne, Units.val_mul, Int.cast_mul,
      ih k0.succ (by simp [k0]; omega)]
    simp [pow_succ]

/-- Lift `σ : Perm (Fin p)` to `Perm (Fin (p + 1))` fixing `Fin.last p`. -/
private def liftPerm {p : ℕ} (σ : Perm (Fin p)) : Perm (Fin (p + 1)) where
  toFun := Fin.snoc (fun i => (σ i).castSucc) (Fin.last p)
  invFun := Fin.snoc (fun i => (σ⁻¹ i).castSucc) (Fin.last p)
  left_inv x := by
    refine Fin.lastCases ?_ (fun i => ?_) x <;> simp
  right_inv x := by
    refine Fin.lastCases ?_ (fun i => ?_) x <;> simp

private theorem liftPerm_castSucc {p : ℕ} (σ : Perm (Fin p)) (i : Fin p) :
    liftPerm σ i.castSucc = (σ i).castSucc := by
  simp [liftPerm]

private theorem liftPerm_last {p : ℕ} (σ : Perm (Fin p)) :
    liftPerm σ (Fin.last p) = Fin.last p := by
  simp [liftPerm]

private theorem liftPerm_one {p : ℕ} : liftPerm (1 : Perm (Fin p)) = 1 := by
  ext x; refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [liftPerm]

private theorem liftPerm_mul {p : ℕ} (σ τ : Perm (Fin p)) :
    liftPerm (σ * τ) = liftPerm σ * liftPerm τ := by
  ext x; refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [liftPerm]

private theorem liftPerm_swap {p : ℕ} (a b : Fin p) :
    liftPerm (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · rw [liftPerm_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
  · rw [liftPerm_castSucc]
    by_cases h1 : i = a
    · subst h1; simp
    · by_cases h2 : i = b
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Fin.castSucc_injective p h))
            (fun h => h2 (Fin.castSucc_injective p h))]

private theorem sign_liftPerm {p : ℕ} (σ : Perm (Fin p)) :
    Perm.sign (liftPerm σ) = Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [liftPerm_one, map_one, map_one]
  | swap_mul f a b hab ih =>
    have hab' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective p h)
    rw [liftPerm_mul, liftPerm_swap, Perm.sign_mul, Perm.sign_mul, Perm.sign_swap hab,
      Perm.sign_swap hab', ih]

/-- Bijection `Fin (p + 1) × Perm (Fin p) ≃ Perm (Fin (p + 1))` sending `(k, σ)` to
`liftPerm σ * slideToLast k` (which maps `k ↦ Fin.last p` and `k.succAbove i ↦ (σ i).castSucc`). -/
private noncomputable def permSplitEquiv (p : ℕ) : Fin (p + 1) × Perm (Fin p) ≃ Perm (Fin (p + 1)) :=
  Equiv.ofBijective (fun ks => liftPerm ks.2 * slideToLast ks.1) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · rintro ⟨k₁, σ₁⟩ ⟨k₂, σ₂⟩ h
      dsimp only at h
      have hk : k₁ = k₂ := by
        have h1 : (liftPerm σ₁ * slideToLast k₁) k₁ = Fin.last p := by
          simp [slideToLast_self, liftPerm_last]
        have h2 : (liftPerm σ₂ * slideToLast k₂) k₂ = Fin.last p := by
          simp [slideToLast_self, liftPerm_last]
        have h1' : (liftPerm σ₂ * slideToLast k₂) k₁ = Fin.last p := by rw [← h]; exact h1
        exact (liftPerm σ₂ * slideToLast k₂).injective (h1'.trans h2.symm)
      subst hk
      have hσ : σ₁ = σ₂ := by
        ext i
        have h1 := congrArg (fun π : Perm (Fin (p + 1)) => π (k₁.succAbove i)) h
        simp only [Perm.mul_apply, slideToLast_succAbove, liftPerm_castSucc] at h1
        exact congrArg Fin.val (Fin.castSucc_injective p h1)
      exact Prod.ext rfl hσ
    · simp [Fintype.card_perm, Nat.factorial_succ]

private theorem prod_linear_deg_and_coeff {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]
    {ι : Type*} (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).natDegree ≤ s.card ∧
    (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff s.card =
      ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
    set f : Polynomial R := Polynomial.C (a x) * Polynomial.X + Polynomial.C (b x)
    set g : Polynomial R := ∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))
    have hf_deg : f.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hfg_deg : (f * g).natDegree ≤ s.card + 1 := by
      calc (f * g).natDegree ≤ f.natDegree + g.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + s.card := Nat.add_le_add hf_deg ih.1
        _ = s.card + 1 := by omega
    refine ⟨hfg_deg, ?_⟩
    have hf_mul : f * g = Polynomial.C (a x) * (Polynomial.X * g) + Polynomial.C (b x) * g := by
      simp only [f]; ring
    rw [hf_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, ih.2,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1), mul_zero, add_zero]

/-- **Vandermonde permutation sum**:
`∑_{π ∈ S_p} sign(π) ∏_{a < b} (z_{π b} - z_{π a} + 1) = p! ∏_{a < b} (z_b - z_a)`. -/
theorem sum_perm_sign_prod_shift :
    ∀ (p : ℕ) (z : Fin p → ℚ),
      ∑ π : Perm (Fin p), ((Perm.sign π : ℤ) : ℚ) *
          ∏ a : Fin p, ∏ b ∈ Ioi a, (z (π b) - z (π a) + 1) =
        (p.factorial : ℚ) * vandProd z
  | 0, z => by simp [vandProd]
  | p + 1, z => by
    set z' : Fin p → ℚ := fun i => z i.castSucc with hz'
    let zp : Fin (p + 1) → Polynomial ℚ := Fin.snoc (fun i => Polynomial.C (z' i)) Polynomial.X
    let P : Polynomial ℚ :=
      ∑ π : Perm (Fin (p + 1)), Polynomial.C ((Perm.sign π : ℤ) : ℚ) *
        ∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (zp (π b) - zp (π a) + 1)
    let Q : Polynomial ℚ :=
      Polynomial.C (((p + 1).factorial : ℕ) : ℚ) *
        ∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (zp b - zp a)
    have hzp_eval : ∀ (t : ℚ) (i : Fin (p + 1)), (zp i).eval t = Fin.snoc (α := fun _ => ℚ) z' t i :=
      fun t i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [zp]
    have hP_eval : ∀ t : ℚ, P.eval t =
        ∑ π : Perm (Fin (p + 1)), ((Perm.sign π : ℤ) : ℚ) *
          ∏ a : Fin (p + 1), ∏ b ∈ Ioi a,
            (Fin.snoc (α := fun _ => ℚ) z' t (π b) - Fin.snoc (α := fun _ => ℚ) z' t (π a) + 1) := by
      intro t
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
        hzp_eval]
    have hQ_eval : ∀ t : ℚ, Q.eval t =
        ((p + 1).factorial : ℚ) * vandProd (Fin.snoc z' t) := by
      intro t
      simp only [Q, vandProd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, hzp_eval]
    by_cases hinj : Function.Injective z'
    · have hroot : ∀ j : Fin p, (P - Q).eval (z' j) = 0 := by
        intro j
        rw [Polynomial.eval_sub, hP_eval, hQ_eval]
        have hQ0 : vandProd (Fin.snoc z' (z' j)) = 0 :=
          vandProd_eq_zero_of_eq (Fin.castSucc_ne_last j) (by simp)
        have hP0 : ∑ π : Perm (Fin (p + 1)), ((Perm.sign π : ℤ) : ℚ) *
            ∏ a : Fin (p + 1), ∏ b ∈ Ioi a,
              (Fin.snoc (α := fun _ => ℚ) z' (z' j) (π b) -
                Fin.snoc (α := fun _ => ℚ) z' (z' j) (π a) + 1) = 0 := by
          set τ : Perm (Fin (p + 1)) := Equiv.swap j.castSucc (Fin.last p)
          have hτne : j.castSucc ≠ Fin.last p := Fin.castSucc_ne_last j
          have hτz : ∀ x, Fin.snoc (α := fun _ => ℚ) z' (z' j) (τ x) =
              Fin.snoc (α := fun _ => ℚ) z' (z' j) x := by
            intro x
            by_cases h1 : x = j.castSucc
            · subst h1; simp [τ]
            · by_cases h2 : x = Fin.last p
              · subst h2; simp [τ]
              · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
          set F : Perm (Fin (p + 1)) → ℚ := fun π => ((Perm.sign π : ℤ) : ℚ) *
            ∏ a : Fin (p + 1), ∏ b ∈ Ioi a,
              (Fin.snoc (α := fun _ => ℚ) z' (z' j) (π b) -
                Fin.snoc (α := fun _ => ℚ) z' (z' j) (π a) + 1)
          have hF : ∀ π, F (τ * π) = -F π := by
            intro π
            simp only [F, Perm.sign_mul, τ, Perm.sign_swap hτne, Perm.mul_apply, hτz]
            push_cast; ring
          have hsum := Fintype.sum_equiv (Equiv.mulLeft τ) (fun π => F (τ * π)) F (fun _ => rfl)
          simp_rw [hF, Finset.sum_neg_distrib] at hsum
          linarith
        rw [hP0, hQ0, mul_zero, sub_self]
      -- Compute degree ≤ p and coeff p for each term of `P` via `permSplitEquiv p`
      have hterm : ∀ (k : Fin (p + 1)) (σ : Perm (Fin p)),
          let π := permSplitEquiv p (k, σ)
          (∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (zp (π b) - zp (π a) + 1)).natDegree ≤ p ∧
          (∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (zp (π b) - zp (π a) + 1)).coeff p =
            (-1 : ℚ) ^ (p - (k : ℕ)) *
              ∏ i : Fin p, ∏ j ∈ Ioi i, (z' (σ j) - z' (σ i) + 1) := by
        intro k σ
        set π := permSplitEquiv p (k, σ)
        have hπk : π k = Fin.last p := by simp [π, permSplitEquiv, slideToLast_self, liftPerm_last]
        have hπs : ∀ i : Fin p, π (k.succAbove i) = (σ i).castSucc := fun i => by
          simp [π, permSplitEquiv, slideToLast_succAbove, liftPerm_castSucc]
        have hzpk : zp (π k) = Polynomial.X := by rw [hπk]; simp [zp]
        have hzps : ∀ i : Fin p, zp (π (k.succAbove i)) = Polynomial.C (z' (σ i)) := fun i => by
          rw [hπs i]; simp [zp]
        -- Factor the product over `a : Fin (p + 1)` into `a = k` and `a = k.succAbove i`
        have hprod_eq : ∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (zp (π b) - zp (π a) + 1) =
            Polynomial.C (∏ i : Fin p, ∏ j ∈ Ioi i, (z' (σ j) - z' (σ i) + 1)) *
            ∏ i : Fin p,
              (Polynomial.C (if k < k.succAbove i then (-1 : ℚ) else 1) * Polynomial.X +
               Polynomial.C (if k < k.succAbove i then z' (σ i) + 1 else 1 - z' (σ i))) := by
          rw [Fin.prod_univ_succAbove _ k]
          -- First factor: `a = k`, `b ∈ Ioi k`
          have hfirst : ∏ b ∈ Ioi k, (zp (π b) - zp (π k) + 1) =
              ∏ i ∈ univ.filter (fun i : Fin p => k < k.succAbove i),
                (Polynomial.C (-1 : ℚ) * Polynomial.X + Polynomial.C (z' (σ i) + 1)) := by
            refine (Finset.prod_bij (fun i _ => k.succAbove i) ?_ ?_ ?_ ?_).symm
            · intro i hi; exact Finset.mem_Ioi.2 (Finset.mem_filter.1 hi).2
            · intro i _ j _ h; exact Fin.succAbove_right_injective h
            · intro b hb
              have hbk : b ≠ k := (Finset.mem_Ioi.1 hb).ne'
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hbk
              exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.1 hb⟩, rfl⟩
            · intro i _
              rw [hzpk, hzps i, map_add, map_one, map_neg, map_one]
              ring
          -- Second factor: `a = k.succAbove i`, split `b ∈ Ioi a` into `b = k` (when `a < k`) and `b = k.succAbove j` (`j > i`)
          have hsecond : ∏ i : Fin p, ∏ b ∈ Ioi (k.succAbove i), (zp (π b) - zp (π (k.succAbove i)) + 1) =
              (∏ i ∈ univ.filter (fun i : Fin p => ¬ k < k.succAbove i),
                (Polynomial.C (1 : ℚ) * Polynomial.X + Polynomial.C (1 - z' (σ i)))) *
              Polynomial.C (∏ i : Fin p, ∏ j ∈ Ioi i, (z' (σ j) - z' (σ i) + 1)) := by
            have hinner : ∀ i : Fin p,
                ∏ b ∈ Ioi (k.succAbove i), (zp (π b) - zp (π (k.succAbove i)) + 1) =
                (if ¬ k < k.succAbove i then Polynomial.C (1 : ℚ) * Polynomial.X + Polynomial.C (1 - z' (σ i)) else 1) *
                Polynomial.C (∏ j ∈ Ioi i, (z' (σ j) - z' (σ i) + 1)) := by
              intro i
              have hlt_iff : k ∈ Ioi (k.succAbove i) ↔ ¬ k < k.succAbove i := by
                rw [Finset.mem_Ioi]
                have hne := Fin.succAbove_ne k i
                constructor <;> intro h
                · exact not_lt.2 h.le
                · exact lt_of_le_of_ne (not_lt.1 h) hne
              have herase : ∏ b ∈ (Ioi (k.succAbove i)).erase k, (zp (π b) - zp (π (k.succAbove i)) + 1) =
                  Polynomial.C (∏ j ∈ Ioi i, (z' (σ j) - z' (σ i) + 1)) := by
                rw [map_prod]
                refine (Finset.prod_bij (fun j _ => k.succAbove j) ?_ ?_ ?_ ?_).symm
                · intro j hj
                  refine Finset.mem_erase.2 ⟨Fin.succAbove_ne k j, Finset.mem_Ioi.2 ?_⟩
                  exact (Fin.strictMono_succAbove k) (Finset.mem_Ioi.1 hj)
                · intro j₁ _ j₂ _ h; exact Fin.succAbove_right_injective h
                · intro b hb
                  obtain ⟨hbk, hbi⟩ := Finset.mem_erase.1 hb
                  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hbk
                  refine ⟨j, Finset.mem_Ioi.2 ?_, rfl⟩
                  exact (Fin.strictMono_succAbove k).lt_iff_lt.1 (Finset.mem_Ioi.1 hbi)
                · intro j _
                  rw [hzps j, hzps i, map_add, map_sub, map_one]
              by_cases hmem : k ∈ Ioi (k.succAbove i)
              · rw [← Finset.mul_prod_erase _ _ hmem, herase, ite_eq_left (hlt_iff.1 hmem),
                  hzpk, hzps i, map_sub, map_one]
                ring
              · rw [Finset.erase_eq_of_notMem hmem] at herase
                rw [herase, ite_eq_right (fun h => hmem (hlt_iff.2 h)), one_mul]
            simp_rw [hinner, Finset.prod_mul_distrib, map_prod]
            congr 1
            rw [← Finset.prod_filter]
          rw [hfirst, hsecond]
          have hmerge : (∏ i ∈ univ.filter (fun i : Fin p => k < k.succAbove i),
                (Polynomial.C (-1 : ℚ) * Polynomial.X + Polynomial.C (z' (σ i) + 1))) *
              (∏ i ∈ univ.filter (fun i : Fin p => ¬ k < k.succAbove i),
                (Polynomial.C (1 : ℚ) * Polynomial.X + Polynomial.C (1 - z' (σ i)))) =
              ∏ i : Fin p,
                (Polynomial.C (if k < k.succAbove i then (-1 : ℚ) else 1) * Polynomial.X +
                 Polynomial.C (if k < k.succAbove i then z' (σ i) + 1 else 1 - z' (σ i))) := by
            rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin p => k < k.succAbove i)]
            congr 1
            · refine Finset.prod_congr rfl fun i hi => by
                have h := (Finset.mem_filter.1 hi).2; simp [h]
            · refine Finset.prod_congr rfl fun i hi => by
                have h := (Finset.mem_filter.1 hi).2; simp [h]
          rw [← mul_assoc, hmerge, mul_comm]
        dsimp only
        rw [hprod_eq]
        obtain ⟨hdeg, hcoeff⟩ := prod_linear_deg_and_coeff (univ : Finset (Fin p))
          (fun i => if k < k.succAbove i then (-1 : ℚ) else 1)
          (fun i => if k < k.succAbove i then z' (σ i) + 1 else 1 - z' (σ i))
        rw [Finset.card_univ, Fintype.card_fin] at hdeg hcoeff
        refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg, ?_⟩
        rw [Polynomial.coeff_C_mul, hcoeff]
        have hcard : (univ.filter fun i : Fin p => k < k.succAbove i).card = p - (k : ℕ) := by
          have hfilt : univ.filter (fun i : Fin p => k < k.succAbove i) =
              univ.filter (fun i : Fin p => (k : ℕ) ≤ (i : ℕ)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> intro h
            · by_contra hc
              have h1 : i.castSucc < k := by simp [Fin.lt_def]; omega
              rw [Fin.succAbove_of_castSucc_lt _ _ h1] at h
              exact not_lt.2 h1.le h
            · have h1 : k ≤ i.castSucc := by simp [Fin.le_def]; omega
              rw [Fin.succAbove_of_le_castSucc _ _ h1]
              simp [Fin.lt_def]; omega
          rw [hfilt]
          have hbij : (univ.filter fun i : Fin p => (k : ℕ) ≤ (i : ℕ)).card = (Ico (k : ℕ) p).card := by
            refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hi).2, i.2⟩
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro m hm
              obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
              exact ⟨⟨m, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
          rw [hbij, Nat.card_Ico]
        have hprod_sign : ∏ i : Fin p, (if k < k.succAbove i then (-1 : ℚ) else 1) =
            (-1 : ℚ) ^ (p - (k : ℕ)) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
        rw [hprod_sign, mul_comm]
      have hP_deg : P.natDegree ≤ p := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun π _ => ?_)
        obtain ⟨⟨k, σ⟩, rfl⟩ := (permSplitEquiv p).surjective π
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hterm k σ).1
      have hP_coeff : P.coeff p = ((p + 1).factorial : ℚ) * vandProd z' := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        rw [← Fintype.sum_equiv (permSplitEquiv p) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have hstep : ∀ (k : Fin (p + 1)) (σ : Perm (Fin p)),
            ((Perm.sign (permSplitEquiv p (k, σ)) : ℤ) : ℚ) *
              (∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (zp (permSplitEquiv p (k, σ) b) - zp (permSplitEquiv p (k, σ) a) + 1)).coeff p =
            ((Perm.sign σ : ℤ) : ℚ) * ∏ i : Fin p, ∏ j ∈ Ioi i, (z' (σ j) - z' (σ i) + 1) := by
          intro k σ
          rw [(hterm k σ).2]
          simp only [permSplitEquiv, Equiv.ofBijective_apply, Perm.sign_mul, sign_liftPerm,
            Units.val_mul, Int.cast_mul, sign_slideToLast]
          have hsq : (-1 : ℚ) ^ (p - (k : ℕ)) * (-1 : ℚ) ^ (p - (k : ℕ)) = 1 := by
            rw [← mul_pow]; norm_num
          linear_combination ((Perm.sign σ : ℤ) : ℚ) *
            (∏ i : Fin p, ∏ j ∈ Ioi i, (z' (σ j) - z' (σ i) + 1)) * hsq
        simp_rw [hstep]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          sum_perm_sign_prod_shift p z', Nat.factorial_succ, Nat.cast_mul, mul_assoc]
      have hQ_prod : ∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (zp b - zp a) =
          Polynomial.C (vandProd z') *
            ∏ i : Fin p, (Polynomial.C (1 : ℚ) * Polynomial.X + Polynomial.C (-z' i)) := by
        rw [Fin.prod_univ_castSucc]
        have hlast : ∏ b ∈ Ioi (Fin.last p), (zp b - zp (Fin.last p)) = 1 := by
          have : Ioi (Fin.last p) = ∅ := by
            ext b; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]; exact Fin.le_last b
          rw [this, Finset.prod_empty]
        rw [hlast, mul_one]
        have hinner : ∀ i : Fin p, ∏ b ∈ Ioi i.castSucc, (zp b - zp i.castSucc) =
            (Polynomial.C (1 : ℚ) * Polynomial.X + Polynomial.C (-z' i)) *
              Polynomial.C (∏ j ∈ Ioi i, (z' j - z' i)) := by
          intro i
          have hmem : Fin.last p ∈ Ioi i.castSucc := Finset.mem_Ioi.2 (Fin.castSucc_lt_last i)
          rw [← Finset.mul_prod_erase _ _ hmem]
          congr 1
          · simp [zp, sub_eq_add_neg]
          · rw [map_prod]
            refine (Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_).symm
            · intro j hj
              exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last j, Finset.mem_Ioi.2 (Fin.castSucc_lt_castSucc_iff.2 (Finset.mem_Ioi.1 hj))⟩
            · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective p h
            · intro b hb
              obtain ⟨hbl, hbi⟩ := Finset.mem_erase.1 hb
              obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hbl
              exact ⟨j, Finset.mem_Ioi.2 (Fin.castSucc_lt_castSucc_iff.1 (Finset.mem_Ioi.1 hbi)), rfl⟩
            · intro j _; simp [zp]
        simp_rw [hinner, Finset.prod_mul_distrib]
        rw [mul_comm, ← map_prod]
        rfl
      have hQ_deg_coeff : Q.natDegree ≤ p ∧ Q.coeff p = ((p + 1).factorial : ℚ) * vandProd z' := by
        obtain ⟨hd, hc⟩ := prod_linear_deg_and_coeff (univ : Finset (Fin p))
          (fun _ => (1 : ℚ)) (fun i => -z' i)
        rw [Finset.card_univ, Fintype.card_fin] at hd hc
        simp only [Q, hQ_prod, ← mul_assoc, ← map_mul]
        refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hd, ?_⟩
        rw [Polynomial.coeff_C_mul, hc, Finset.prod_const_one, mul_one]
      have hPQ_zero : P - Q = 0 := by
        by_contra hne
        have hlt : (P - Q).natDegree < p := by
          have hle : (P - Q).natDegree ≤ p := (Polynomial.natDegree_sub_le P Q).trans (max_le hP_deg hQ_deg_coeff.1)
          refine lt_of_le_of_ne hle fun heq => ?_
          have hlc : (P - Q).coeff p = 0 := by rw [Polynomial.coeff_sub, hP_coeff, hQ_deg_coeff.2, sub_self]
          have hne_lc : (P - Q).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hne
          rw [Polynomial.leadingCoeff, heq] at hne_lc
          exact hne_lc hlc
        have hsub : (univ.image z').val ⊆ (P - Q).roots := by
          intro r hr
          rw [Finset.mem_val, Finset.mem_image] at hr
          obtain ⟨j, -, rfl⟩ := hr
          exact (Polynomial.mem_roots hne).2 (hroot j)
        have hcard_le : (univ.image z').card ≤ (P - Q).roots.card := by
          have hnd : (univ.image z').val.Nodup := (univ.image z').nodup
          exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.2 hsub)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard_le
        have hdeg_ge := Polynomial.card_roots' (P - Q)
        omega
      have hPQ : P = Q := sub_eq_zero.1 hPQ_zero
      have heval := congrArg (fun f : Polynomial ℚ => f.eval (z (Fin.last p))) hPQ
      rw [hP_eval, hQ_eval] at heval
      have hsnoc : Fin.snoc z' (z (Fin.last p)) = z := by
        ext x
        refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [z']
      rwa [hsnoc] at heval
    · obtain ⟨j₁, j₂, hjeq, hjne⟩ := Function.not_injective_iff.1 hinj
      have hQ0 : vandProd z = 0 :=
        vandProd_eq_zero_of_eq (fun h => hjne (Fin.castSucc_injective p h)) hjeq
      have hP0 : ∑ π : Perm (Fin (p + 1)), ((Perm.sign π : ℤ) : ℚ) *
          ∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (z (π b) - z (π a) + 1) = 0 := by
        set τ : Perm (Fin (p + 1)) := Equiv.swap j₁.castSucc j₂.castSucc
        have hτne : j₁.castSucc ≠ j₂.castSucc := fun h => hjne (Fin.castSucc_injective p h)
        have hτz : ∀ x, z (τ x) = z x := by
          intro x
          by_cases h1 : x = j₁.castSucc
          · subst h1; simp [τ, z'] at hjeq ⊢; exact hjeq.symm
          · by_cases h2 : x = j₂.castSucc
            · subst h2; simp [τ, z'] at hjeq ⊢; exact hjeq
            · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
        set F : Perm (Fin (p + 1)) → ℚ := fun π => ((Perm.sign π : ℤ) : ℚ) *
          ∏ a : Fin (p + 1), ∏ b ∈ Ioi a, (z (π b) - z (π a) + 1)
        have hF : ∀ π, F (τ * π) = -F π := by
          intro π
          simp only [F, Perm.sign_mul, τ, Perm.sign_swap hτne, Perm.mul_apply, hτz]
          push_cast; ring
        have hsum := Fintype.sum_equiv (Equiv.mulLeft τ) (fun π => F (τ * π)) F (fun _ => rfl)
        simp_rw [hF, Finset.sum_neg_distrib] at hsum
        linarith
      rw [hP0, hQ0, mul_zero]

/-- **Permutation sum for `L(π)`**: for injective `z : Fin p → ℚ`,
`∑_{π ∈ S_p} ∏_{a < b} (1 + 1 / (z_{π b} - z_{π a})) = p!`. -/
theorem sum_perm_sliceProd {p : ℕ} {z : Fin p → ℚ} (hz : Function.Injective z) :
    ∑ π : Perm (Fin p),
        ∏ a : Fin p, ∏ b ∈ Ioi a, (1 + 1 / (z (π b) - z (π a))) =
      (p.factorial : ℚ) := by
  have hv : vandProd z ≠ 0 := vandProd_ne_zero_of_inj hz
  refine mul_right_cancel₀ hv ?_
  rw [Finset.sum_mul, ← sum_perm_sign_prod_shift p z]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hvp := vandProd_comp_perm z π
  have hsign_sq : ((Perm.sign π : ℤ) : ℚ) * ((Perm.sign π : ℤ) : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
  have hv_eq : vandProd z = ((Perm.sign π : ℤ) : ℚ) * vandProd (z ∘ π) := by
    rw [hvp, ← mul_assoc]
    have : ((Perm.sign π : ℤ) : ℚ) * ((Perm.sign π : ℤ) : ℚ) * vandProd z = vandProd z := by
      rw [hsign_sq, one_mul]
    simpa [Int.cast_mul] using this.symm
  rw [hv_eq, mul_left_comm]
  congr 1
  unfold vandProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hne : z (π b) - z (π a) ≠ 0 := sub_ne_zero.2 fun h =>
    (Finset.mem_Ioi.1 hb).ne' (π.injective (hz h))
  simp only [Function.comp_apply]
  field_simp

/-- Multiplicativity of `sliceWeight`: for `K ⊆ J ⊆ S`,
`w(K, J) * w(J, S) = w(K, S) * w(J \ K, S \ K)`. -/
theorem sliceWeight_mul_sliceWeight {K J S : Finset (ℕ × ℕ)} (hKJ : K ⊆ J) (hJS : J ⊆ S) :
    sliceWeight K J * sliceWeight J S = sliceWeight K S * sliceWeight (J \ K) (S \ K) := by
  unfold sliceWeight
  have hS_split : S \ K = (J \ K) ∪ (S \ J) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxS, hxK⟩
      by_cases hxJ : x ∈ J
      · exact Or.inl ⟨hxJ, hxK⟩
      · exact Or.inr ⟨hxS, hxJ⟩
    · rintro (⟨hxJ, hxK⟩ | ⟨hxS, hxJ⟩)
      · exact ⟨hJS hxJ, hxK⟩
      · exact ⟨hxS, fun hxK => hxJ (hKJ hxK)⟩
  have hS_disj : Disjoint (J \ K) (S \ J) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
  have hJ_split : J = K ∪ (J \ K) := (Finset.union_sdiff_of_subset hKJ).symm
  have hJ_disj : Disjoint K (J \ K) := Finset.disjoint_sdiff
  have hSK_sdiff : (S \ K) \ (J \ K) = S \ J := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxS, hxK⟩, hnot⟩
      exact ⟨hxS, fun hxJ => hnot ⟨hxJ, hxK⟩⟩
    · rintro ⟨hxS, hxJ⟩
      exact ⟨⟨hxS, fun hxK => hxJ (hKJ hxK)⟩, fun h => hxJ h.1⟩
  have h1 : ∏ x ∈ K, ∏ y ∈ S \ K, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ))) =
      (∏ x ∈ K, ∏ y ∈ J \ K, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ)))) *
      (∏ x ∈ K, ∏ y ∈ S \ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ)))) := by
    rw [hS_split, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => Finset.prod_union hS_disj
  have h2 : ∏ x ∈ J, ∏ y ∈ S \ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ))) =
      (∏ x ∈ K, ∏ y ∈ S \ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ)))) *
      (∏ x ∈ J \ K, ∏ y ∈ S \ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ)))) := by
    have h := Finset.prod_union (f := fun x => ∏ y ∈ S \ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ)))) hJ_disj
    rwa [← hJ_split] at h
  rw [h1, h2, hSK_sdiff]
  ring

/-- `sliceWeight K S` as a ratio of shifted Vandermonde products:
for an enumeration `f : Fin m ≃ S` with `c i = boxContent (f i)`,
`vandProd (fun i => c i + if f i ∈ K then 1 else 0) = sliceWeight K S * vandProd c`. -/
theorem vandProd_shift_eq_sliceWeight_mul {m : ℕ} {K S : Finset (ℕ × ℕ)} (hKS : K ⊆ S)
    (hInj : Set.InjOn boxContent (S : Set (ℕ × ℕ))) (f : Fin m ≃ S) :
    vandProd (fun i : Fin m => (boxContent (f i).1 : ℚ) + if (f i).1 ∈ K then 1 else 0) =
      sliceWeight K S * vandProd (fun i : Fin m => (boxContent (f i).1 : ℚ)) := by
  set c : Fin m → ℚ := fun i => (boxContent (f i).1 : ℚ)
  set sh : Fin m → ℚ := fun i => c i + if (f i).1 ∈ K then 1 else 0
  have hc_inj : Function.Injective c := fun i j h => by
    have h' : boxContent (f i).1 = boxContent (f j).1 := Int.cast_injective h
    exact f.injective (Subtype.ext (hInj (f i).2 (f j).2 h'))
  have hv_ne : vandProd c ≠ 0 := vandProd_ne_zero_of_inj hc_inj
  -- Ratio of each pair `(a, b)` with `a < b`:
  have hpair : ∀ (a b : Fin m), a < b →
      (sh b - sh a) / (c b - c a) =
        (if (f b).1 ∈ K ∧ (f a).1 ∉ K then 1 + 1 / (c b - c a) else 1) *
        (if (f a).1 ∈ K ∧ (f b).1 ∉ K then 1 + 1 / (c a - c b) else 1) := by
    intro a b hab
    have hne : c b - c a ≠ 0 := sub_ne_zero.2 fun h => hab.ne' (hc_inj h)
    have hne' : c a - c b ≠ 0 := sub_ne_zero.2 fun h => hab.ne (hc_inj h)
    by_cases ha : (f a).1 ∈ K <;> by_cases hb : (f b).1 ∈ K
    · simp only [sh, ha, hb, ↓reduceIte, not_true_eq_false, and_false, mul_one]
      have : (c b + 1) - (c a + 1) = c b - c a := by ring
      rw [this, div_self hne]
    · simp only [sh, ha, hb, ↓reduceIte, not_false_eq_true, and_true, false_and, one_mul]
      field_simp; ring
    · simp only [sh, ha, hb, ↓reduceIte, not_false_eq_true, and_true, false_and, mul_one]
      field_simp; ring
    · simp only [sh, ha, hb, ↓reduceIte, false_and, mul_one]
      have : (c b + 0) - (c a + 0) = c b - c a := by ring
      rw [this, div_self hne]
  have hdiv : vandProd sh / vandProd c =
      ∏ a : Fin m, ∏ b ∈ Ioi a,
        ((if (f b).1 ∈ K ∧ (f a).1 ∉ K then 1 + 1 / (c b - c a) else 1) *
         (if (f a).1 ∈ K ∧ (f b).1 ∉ K then 1 + 1 / (c a - c b) else 1)) := by
    unfold vandProd
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun b hb => hpair a b (Finset.mem_Ioi.1 hb)
  have hsw : sliceWeight K S =
      ∏ a : Fin m, ∏ b ∈ Ioi a,
        ((if (f b).1 ∈ K ∧ (f a).1 ∉ K then 1 + 1 / (c b - c a) else 1) *
         (if (f a).1 ∈ K ∧ (f b).1 ∉ K then 1 + 1 / (c a - c b) else 1)) := by
    have h1 : sliceWeight K S =
        ∏ i : Fin m, ∏ j : Fin m,
          if (f i).1 ∈ K ∧ (f j).1 ∉ K then 1 + 1 / (c i - c j) else 1 := by
      unfold sliceWeight
      have h2 : ∏ i : Fin m, ∏ j : Fin m,
            (if (f i).1 ∈ K ∧ (f j).1 ∉ K then 1 + 1 / (c i - c j) else 1) =
          ∏ i : Fin m, if (f i).1 ∈ K then
            ∏ j : Fin m, (if (f i).1 ∈ K ∧ (f j).1 ∉ K then 1 + 1 / (c i - c j) else 1) else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with hi
        · rfl
        · simp [hi]
      have hinner : ∀ i : Fin m,
          (if (f i).1 ∈ K then ∏ j : Fin m, (if (f i).1 ∈ K ∧ (f j).1 ∉ K then 1 + 1 / (c i - c j) else 1) else 1) =
          if (f i).1 ∈ K then ∏ y ∈ S \ K, (1 + 1 / ((boxContent (f i).1 : ℚ) - (boxContent y : ℚ))) else 1 := by
        intro i
        split_ifs with hi
        · simp only [hi, true_and]
          rw [← Finset.prod_filter]
          refine Finset.prod_bij (fun j _ => (f j).1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j hj; exact Finset.mem_sdiff.2 ⟨(f j).2, (Finset.mem_filter.1 hj).2⟩
          · intro j₁ _ j₂ _ h; exact f.injective (Subtype.ext h)
          · intro y hy
            obtain ⟨hyS, hyK⟩ := Finset.mem_sdiff.1 hy
            exact ⟨f.symm ⟨y, hyS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hyK⟩, by simp⟩
        · rfl
      rw [h2]
      simp_rw [hinner]
      rw [← Finset.prod_filter]
      refine (Finset.prod_bij (fun i _ => (f i).1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro i hi; exact (Finset.mem_filter.1 hi).2
      · intro i₁ _ i₂ _ h; exact f.injective (Subtype.ext h)
      · intro x hx
        exact ⟨f.symm ⟨x, hKS hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩
    rw [h1]
    have hsplit : ∀ (g : Fin m → Fin m → ℚ), (∀ i, g i i = 1) →
        ∏ i : Fin m, ∏ j : Fin m, g i j =
          ∏ a : Fin m, ∏ b ∈ Ioi a, (g b a * g a b) := by
      intro g hg
      have hdiag : ∀ i : Fin m, ∏ j : Fin m, g i j =
          (∏ j ∈ Iio i, g i j) * (∏ j ∈ Ioi i, g i j) := by
        intro i
        rw [← Finset.mul_prod_erase univ (g i) (Finset.mem_univ i), hg i, one_mul]
        have heq : univ.erase i = Iio i ∪ Ioi i := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
        have hdisj : Disjoint (Iio i) (Ioi i) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          exact not_lt.2 (Finset.mem_Iio.1 h1).le (Finset.mem_Ioi.1 h2)
        rw [heq, Finset.prod_union hdisj]
      simp_rw [hdiag, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_sigma (univ : Finset (Fin m)) (fun i => Iio i) (fun p => g p.1 p.2),
        ← Finset.prod_sigma (univ : Finset (Fin m)) (fun a => Ioi a) (fun p => g p.2 p.1)]
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨i, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
          Finset.mem_Ioi, true_and] at hp ⊢; exact hp
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · rintro ⟨a, b⟩ hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
        exact ⟨⟨b, a⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_Iio.2 hp⟩, rfl⟩
    exact hsplit (fun i j => if (f i).1 ∈ K ∧ (f j).1 ∉ K then 1 + 1 / (c i - c j) else 1)
      (fun i => by simp)
  rw [← hsw] at hdiv
  exact (div_eq_iff hv_ne).1 hdiv

/-- **Row-sum identity for the inverse branching matrix `B`**:
for `S` with injective `boxContent` and `S.card ≤ p`,
`∑_{K ⊆ S} (-1)^{|S| - |K|} w(K, S) ∏_{x ∈ K} (q + p - |S| + c(x)) ∏_{x ∈ S \ K} (q - 1 + c(x)) = p^{\underline{|S|}}`. -/
theorem sum_cohMatB_num_eq_descFactorial (q p : ℕ) {S : Finset (ℕ × ℕ)}
    (hInj : Set.InjOn boxContent (S : Set (ℕ × ℕ))) (hSp : S.card ≤ p) :
    ∑ K ∈ S.powerset,
        (-1 : ℚ) ^ (S.card - K.card) * sliceWeight K S *
          (∏ x ∈ K, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) *
          (∏ x ∈ S \ K, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) =
      (p.descFactorial S.card : ℚ) := by
  set m := S.card
  obtain ⟨f⟩ := Fintype.truncEquivFinOfCardEq (Fintype.card_coe S)
  set e : Fin m ≃ S := f.symm
  set c : Fin m → ℚ := fun i => (boxContent (e i).1 : ℚ)
  have hc_inj : Function.Injective c := fun i j h => by
    have h' : boxContent (e i).1 = boxContent (e j).1 := Int.cast_injective h
    exact e.injective (Subtype.ext (hInj (e i).2 (e j).2 h'))
  have hv_ne : vandProd c ≠ 0 := vandProd_ne_zero_of_inj hc_inj
  -- Consider the matrix `M i j = (q + p - m + c i) * (c i + 1)^j - (q - 1 + c i) * (c i)^j`
  let A : Matrix (Fin m) (Fin m) ℚ := fun i j =>
    (((q + p : ℤ) - (m : ℤ) + boxContent (e i).1 : ℤ) : ℚ) * (c i + 1) ^ (j : ℕ)
  let B : Matrix (Fin m) (Fin m) ℚ := fun i j =>
    -((((q : ℤ) - 1 + boxContent (e i).1 : ℤ) : ℚ) * (c i) ^ (j : ℕ))
  -- Step 1: Multilinear row expansion of `det (A + B)` gives `LHS * vandProd c`
  have hdet_row : (A + B).det =
      (∑ K ∈ S.powerset,
        (-1 : ℚ) ^ (m - K.card) * sliceWeight K S *
          (∏ x ∈ K, (((q + p : ℤ) - (m : ℤ) + boxContent x : ℤ) : ℚ)) *
          (∏ x ∈ S \ K, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))) * vandProd c := by
    have hdet_add : (A + B).det =
        ∑ I : Finset (Fin m),
          (Matrix.of fun i j => if i ∈ I then A i j else B i j).det := by
      simp only [Matrix.det_apply, Matrix.add_apply, Matrix.of_apply]
      have hprod : ∀ σ : Perm (Fin m),
          ∏ i : Fin m, (A (σ i) i + B (σ i) i) =
            ∑ I : Finset (Fin m), ∏ i : Fin m, if σ i ∈ I then A (σ i) i else B (σ i) i := by
        intro σ
        rw [Finset.prod_add, Finset.powerset_univ]
        refine Finset.sum_bij (fun T _ => T.image σ) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro T₁ _ T₂ _ h
          ext i
          have := congrArg (fun U => σ i ∈ U) h
          simpa [Finset.mem_image, σ.injective.eq_iff] using this
        · intro I _
          refine ⟨I.image σ.symm, Finset.mem_univ _, ?_⟩
          ext x; simp [Finset.mem_image]
        · intro T _
          rw [Finset.prod_ite]
          have hT : univ.filter (fun i => σ i ∈ T.image σ) = T := by
            ext i; simp [Finset.mem_image, σ.injective.eq_iff]
          have hTc : univ.filter (fun i => ¬ σ i ∈ T.image σ) = univ \ T := by
            ext i; simp [Finset.mem_image, σ.injective.eq_iff]
          rw [hT, hTc]
      simp_rw [hprod, smul_sum]
      rw [Finset.sum_comm]
    rw [hdet_add, Finset.sum_mul]
    -- Reindex `I : Finset (Fin m)` to `K ∈ S.powerset` via `I ↦ I.image (fun i => (e i).1)`
    refine Finset.sum_bij (fun I _ => I.image fun i => (e i).1) ?_ ?_ ?_ ?_
    · intro I _
      rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (e i).2
    · intro I₁ _ I₂ _ h
      ext i
      have := congrArg (fun K => (e i).1 ∈ K) h
      simpa [Finset.mem_image, (Subtype.val_injective.comp e.injective).eq_iff] using this
    · intro K hK
      have hKS : K ⊆ S := Finset.mem_powerset.1 hK
      refine ⟨univ.filter (fun i : Fin m => (e i).1 ∈ K), Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; exact ⟨e.symm ⟨x, hKS hx⟩, by simpa using hx, by simp⟩
    · intro I _
      set K := I.image fun i => (e i).1
      have hKS : K ⊆ S := by
        intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact (e i).2
      have hmemK : ∀ i : Fin m, (e i).1 ∈ K ↔ i ∈ I := fun i => by
        simp [K, Finset.mem_image]
      let α : Fin m → ℚ := fun i =>
        if i ∈ I then (((q + p : ℤ) - (m : ℤ) + boxContent (e i).1 : ℤ) : ℚ)
        else -(((q : ℤ) - 1 + boxContent (e i).1 : ℤ) : ℚ)
      let sh : Fin m → ℚ := fun i => c i + if (e i).1 ∈ K then 1 else 0
      have hmat : Matrix.of (fun i j => if i ∈ I then A i j else B i j) =
          Matrix.diagonal α * Matrix.vandermonde sh := by
        ext i j
        simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde, A, B, α, sh, hmemK]
        split_ifs
        · simp [c]
        · simp [c]; ring
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
      have hsh : (∏ i : Fin m, ∏ j ∈ Ioi i, (sh j - sh i)) = sliceWeight K S * vandProd c :=
        vandProd_shift_eq_sliceWeight_mul hKS hInj e
      rw [hsh]
      have hα : ∏ i : Fin m, α i =
          (-1 : ℚ) ^ (m - K.card) *
            (∏ x ∈ K, (((q + p : ℤ) - (m : ℤ) + boxContent x : ℤ) : ℚ)) *
            (∏ x ∈ S \ K, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) := by
        rw [Finset.prod_ite]
        have hI : univ.filter (fun i : Fin m => i ∈ I) = I := by ext i; simp
        have hIc : univ.filter (fun i : Fin m => i ∉ I) = Iᶜ := by ext i; simp
        rw [hI, hIc]
        have hP1 : ∏ i ∈ I, (((q + p : ℤ) - (m : ℤ) + boxContent (e i).1 : ℤ) : ℚ) =
            ∏ x ∈ K, (((q + p : ℤ) - (m : ℤ) + boxContent x : ℤ) : ℚ) :=
          (Finset.prod_image (f := fun x : ℕ × ℕ => (((q + p : ℤ) - (m : ℤ) + boxContent x : ℤ) : ℚ))
            (g := fun i : Fin m => (e i).1)
            (fun i₁ _ i₂ _ h => e.injective (Subtype.ext h))).symm
        have hP2 : ∏ i ∈ Iᶜ, -(((q : ℤ) - 1 + boxContent (e i).1 : ℤ) : ℚ) =
            (-1 : ℚ) ^ (m - K.card) *
              ∏ x ∈ S \ K, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) := by
          have hneg : ∏ i ∈ Iᶜ, -(((q : ℤ) - 1 + boxContent (e i).1 : ℤ) : ℚ) =
              (-1 : ℚ) ^ Iᶜ.card * ∏ i ∈ Iᶜ, (((q : ℤ) - 1 + boxContent (e i).1 : ℤ) : ℚ) := by
            rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun _ _ => by ring
          rw [hneg]
          have hcardK : K.card = I.card :=
            Finset.card_image_of_injective _ (Subtype.val_injective.comp e.injective)
          have hcardIc : Iᶜ.card = m - K.card := by
            rw [Finset.card_compl, Fintype.card_fin, hcardK]
          rw [hcardIc]
          congr 1
          refine Finset.prod_bij (fun i _ => (e i).1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi
            exact Finset.mem_sdiff.2 ⟨(e i).2, fun h => (Finset.mem_compl.1 hi) ((hmemK i).1 h)⟩
          · intro i₁ _ i₂ _ h; exact e.injective (Subtype.ext h)
          · intro x hx
            obtain ⟨hxS, hxK⟩ := Finset.mem_sdiff.1 hx
            refine ⟨e.symm ⟨x, hxS⟩, Finset.mem_compl.2 fun h => hxK ?_, by simp⟩
            have h1 := (hmemK (e.symm ⟨x, hxS⟩)).2 h
            simpa using h1
        rw [hP1, hP2]; ring
      rw [hα]; ring
  -- Step 2: Factor `A + B = Matrix.vandermonde c * U` with `U` upper triangular
  let U : Matrix (Fin m) (Fin m) ℚ := fun l j =>
    if (l : ℕ) < (j : ℕ) then
      (((q + p : ℤ) - (m : ℤ) : ℤ) : ℚ) * ((j : ℕ).choose (l : ℕ) : ℚ) +
        (if 1 ≤ (l : ℕ) then ((j : ℕ).choose ((l : ℕ) - 1) : ℚ) else 0)
    else if l = j then (((p : ℤ) + 1 - (m : ℤ) + (j : ℕ) : ℤ) : ℚ)
    else 0
  have hAB_eq : A + B = Matrix.vandermonde c * U := by
    ext i j
    change A i j + B i j = ∑ l : Fin m, c i ^ (l : ℕ) * U l j
    have hpow : (c i + 1) ^ (j : ℕ) = ∑ l ∈ range ((j : ℕ) + 1), c i ^ l * ((j : ℕ).choose l : ℚ) := by
      rw [add_pow]; refine Finset.sum_congr rfl fun l _ => by simp
    have hRHS : ∑ l : Fin m, c i ^ (l : ℕ) * U l j =
        ∑ l ∈ range ((j : ℕ) + 1),
          c i ^ l * (if l < (j : ℕ) then
            (((q + p : ℤ) - (m : ℤ) : ℤ) : ℚ) * ((j : ℕ).choose l : ℚ) +
              (if 1 ≤ l then ((j : ℕ).choose (l - 1) : ℚ) else 0)
          else (((p : ℤ) + 1 - (m : ℤ) + (j : ℕ) : ℤ) : ℚ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun l : Fin m => (l : ℕ) ≤ (j : ℕ))]
      have hzero : ∑ l ∈ univ.filter (fun l : Fin m => ¬ (l : ℕ) ≤ (j : ℕ)), c i ^ (l : ℕ) * U l j = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hgt : (j : ℕ) < (l : ℕ) := not_le.1 (Finset.mem_filter.1 hl).2
        have h1 : ¬ (l : ℕ) < (j : ℕ) := by omega
        have h2 : l ≠ j := fun h => by subst h; omega
        have hU0 : U l j = 0 := by simp only [U, h1, h2, ↓reduceIte]
        rw [hU0, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun l _ => (l : ℕ)) ?_ ?_ ?_ ?_
      · intro l hl; exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hl).2)
      · intro l₁ _ l₂ _ h; exact Fin.ext h
      · intro l hl
        have hlj : l ≤ (j : ℕ) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        exact ⟨⟨l, lt_of_le_of_lt hlj j.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlj⟩, rfl⟩
      · intro l hl
        have hlj : (l : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.1 hl).2
        simp only [U]
        by_cases hlt : (l : ℕ) < (j : ℕ)
        · rw [ite_eq_left hlt, ite_eq_left hlt]
        · have heq : l = j := Fin.ext (by omega)
          rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_left heq]
    rw [hRHS, Finset.sum_range_succ, ite_eq_right (lt_irrefl _)]
    have hlt_sum : ∑ l ∈ range (j : ℕ), c i ^ l *
        (if l < (j : ℕ) then
          (((q + p : ℤ) - (m : ℤ) : ℤ) : ℚ) * ((j : ℕ).choose l : ℚ) +
            (if 1 ≤ l then ((j : ℕ).choose (l - 1) : ℚ) else 0)
        else (((p : ℤ) + 1 - (m : ℤ) + (j : ℕ) : ℤ) : ℚ)) =
        (((q + p : ℤ) - (m : ℤ) : ℤ) : ℚ) * (∑ l ∈ range (j : ℕ), c i ^ l * ((j : ℕ).choose l : ℚ)) +
        c i * (∑ l ∈ range (j : ℕ), c i ^ l * ((j : ℕ).choose l : ℚ)) -
        c i ^ (j : ℕ) * ((j : ℕ) : ℚ) := by
      have h1 : ∀ l ∈ range (j : ℕ),
          c i ^ l * (if l < (j : ℕ) then
            (((q + p : ℤ) - (m : ℤ) : ℤ) : ℚ) * ((j : ℕ).choose l : ℚ) +
              (if 1 ≤ l then ((j : ℕ).choose (l - 1) : ℚ) else 0)
          else (((p : ℤ) + 1 - (m : ℤ) + (j : ℕ) : ℤ) : ℚ)) =
          (((q + p : ℤ) - (m : ℤ) : ℤ) : ℚ) * (c i ^ l * ((j : ℕ).choose l : ℚ)) +
            (if 1 ≤ l then c i ^ l * ((j : ℕ).choose (l - 1) : ℚ) else 0) := by
        intro l hl
        rw [ite_eq_left (Finset.mem_range.1 hl)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      cases hj : (j : ℕ) with
      | zero => simp
      | succ j' =>
        have hstep2 : ∑ l ∈ range (j' + 1), (if 1 ≤ l then c i ^ l * ((j' + 1).choose (l - 1) : ℚ) else 0) =
            c i * ∑ k ∈ range j', c i ^ k * ((j' + 1).choose k : ℚ) := by
          rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ite_eq_left (by omega), Nat.add_sub_cancel, pow_succ]; ring
        have hstep3 : ∑ l ∈ range (j' + 1), c i ^ l * ((j' + 1).choose l : ℚ) =
            (∑ k ∈ range j', c i ^ k * ((j' + 1).choose k : ℚ)) + c i ^ j' * ((j' + 1 : ℕ) : ℚ) := by
          rw [Finset.sum_range_succ, Nat.choose_succ_self_right]
        rw [hstep2, hstep3, mul_add, pow_succ]; ring
    rw [hlt_sum]
    have hsplit_pow : (c i + 1) ^ (j : ℕ) =
        (∑ l ∈ range (j : ℕ), c i ^ l * ((j : ℕ).choose l : ℚ)) + c i ^ (j : ℕ) := by
      rw [hpow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
    have hci : (boxContent (e i).1 : ℚ) = c i := rfl
    simp only [A, B]
    rw [hsplit_pow]
    push_cast
    rw [hci]
    ring
  have hU_tri : U.BlockTriangular id := by
    intro l j hlj
    simp only [id_eq] at hlj
    have h1 : ¬ (l : ℕ) < (j : ℕ) := by have := Fin.lt_def.1 hlj; omega
    have h2 : l ≠ j := hlj.ne'
    simp only [U, h1, h2, ↓reduceIte]
  have hdet_col : (A + B).det = (p.descFactorial m : ℚ) * vandProd c := by
    rw [hAB_eq, Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_of_isUpperTriangular hU_tri]
    have hdiag : ∏ j : Fin m, U j j = (p.descFactorial m : ℚ) := by
      have h1 : ∏ j : Fin m, U j j = ∏ j ∈ range m, ((p + 1 - m + j : ℕ) : ℚ) := by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [U, lt_irrefl, ↓reduceIte]
        have hle : m ≤ p + 1 := by omega
        have : ((p + 1 - m + (j : ℕ) : ℕ) : ℤ) = (p : ℤ) + 1 - (m : ℤ) + (j : ℕ) := by omega
        exact_mod_cast this.symm
      rw [h1, ← Finset.prod_range_reflect (fun j => ((p + 1 - m + j : ℕ) : ℚ)) m]
      have h2 : ∏ j ∈ range m, ((p + 1 - m + (m - 1 - j) : ℕ) : ℚ) =
          ∏ j ∈ range m, ((p - j : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        congr 1; omega
      rw [h2]
      -- `p.descFactorial m = ∏ j < m, (p - j)`
      have hdesc : ∀ k ≤ p, (p.descFactorial k : ℚ) = ∏ j ∈ range k, ((p - j : ℕ) : ℚ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih (by omega), mul_comm]
      exact (hdesc m hSp).symm
    rw [hdiag, mul_comm]; rfl
  exact mul_right_cancel₀ hv_ne (hdet_row.symm.trans hdet_col)

/-- **Sum of slice weights over `k`-subsets**:
for `X` with injective `boxContent` and `k ≤ X.card`, `∑_{|J|=k} w(J, X) = C(|X|, k)`. -/
theorem sum_sliceWeight_powersetCard {X : Finset (ℕ × ℕ)}
    (hInj : Set.InjOn boxContent (X : Set (ℕ × ℕ))) {k : ℕ} (hk : k ≤ X.card) :
    ∑ J ∈ X.powersetCard k, sliceWeight J X = (X.card.choose k : ℚ) := by
  set m := X.card
  set l := m - k
  have hlk : l + k = m := Nat.sub_add_cancel hk
  obtain ⟨f⟩ := Fintype.truncEquivFinOfCardEq (Fintype.card_coe X)
  set e : Fin m ≃ X := f.symm
  set c : Fin m → ℚ := fun i => (boxContent (e i).1 : ℚ)
  have hc_inj : Function.Injective c := fun i j h => by
    have h' : boxContent (e i).1 = boxContent (e j).1 := Int.cast_injective h
    exact e.injective (Subtype.ext (hInj (e i).2 (e j).2 h'))
  -- Sum `L(π)` over `π : Perm (Fin m)` grouped by the image `J` of the last `k` indices
  let lastSet (π : Perm (Fin m)) : Finset (ℕ × ℕ) :=
    (univ.filter fun a : Fin m => l ≤ (a : ℕ)).image fun a => (e (π a)).1
  have hlast_mem : ∀ π : Perm (Fin m), lastSet π ∈ X.powersetCard k := by
    intro π
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact (e (π a)).2, ?_⟩
    rw [Finset.card_image_of_injective _ (fun a b h => π.injective (e.injective (Subtype.ext h)))]
    have hcard : (univ.filter fun a : Fin m => l ≤ (a : ℕ)).card = (Ico l m).card := by
      refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 ha).2, a.2⟩
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
        exact ⟨⟨n, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hcard, Nat.card_Ico]; omega
  -- For each `J ∈ X.powersetCard k`, fiber sum of `L(π)` equals `sliceWeight J X * l! * k!`
  have hfiber : ∀ J ∈ X.powersetCard k,
      ∑ π ∈ univ.filter (fun π : Perm (Fin m) => lastSet π = J),
        ∏ a : Fin m, ∏ b ∈ Ioi a, (1 + 1 / (c (π b) - c (π a))) =
      sliceWeight J X * (l.factorial : ℚ) * (k.factorial : ℚ) := by
    intro J hJ
    obtain ⟨hJX, hJk⟩ := Finset.mem_powersetCard.1 hJ
    have hcompl_card : (X \ J).card = l := by
      rw [Finset.card_sdiff_of_subset hJX]; omega
    let eL' : Fin l ≃ (X \ J : Finset (ℕ × ℕ)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
    let eR' : Fin k ≃ (J : Finset (ℕ × ℕ)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJk])).symm
    -- Build bijection `(πL, πR) : Perm (Fin l) × Perm (Fin k) ≃ {π | lastSet π = J}`
    let mkPerm (p : Perm (Fin l) × Perm (Fin k)) : Perm (Fin m) :=
      Equiv.ofBijective (fun a : Fin m =>
        if h : (a : ℕ) < l then e.symm ⟨(eL' (p.1 ⟨a.1, h⟩)).1, (Finset.mem_sdiff.1 (eL' (p.1 ⟨a.1, h⟩)).2).1⟩
        else e.symm ⟨(eR' (p.2 ⟨a.1 - l, by omega⟩)).1, hJX (eR' (p.2 ⟨a.1 - l, by omega⟩)).2⟩) <| by
        refine (Finite.injective_iff_bijective).1 fun a b hab => ?_
        by_cases ha : (a : ℕ) < l <;> by_cases hb : (b : ℕ) < l
        · simp only [ha, hb, ↓reduceDIte] at hab
          have h1 := congrArg Subtype.val (e.symm.injective hab)
          have h2 := p.1.injective (eL'.injective (Subtype.ext h1))
          exact Fin.ext (by simpa using congrArg Fin.val h2)
        · simp only [ha, hb, ↓reduceDIte] at hab
          have h1 := congrArg Subtype.val (e.symm.injective hab)
          have hmemJ : (eL' (p.1 ⟨a.1, ha⟩)).1 ∈ J := h1 ▸ (eR' (p.2 ⟨b.1 - l, by omega⟩)).2
          exact absurd hmemJ (Finset.mem_sdiff.1 (eL' (p.1 ⟨a.1, ha⟩)).2).2
        · simp only [ha, hb, ↓reduceDIte] at hab
          have h1 := congrArg Subtype.val (e.symm.injective hab)
          have hmemJ : (eL' (p.1 ⟨b.1, hb⟩)).1 ∈ J := h1.symm ▸ (eR' (p.2 ⟨a.1 - l, by omega⟩)).2
          exact absurd hmemJ (Finset.mem_sdiff.1 (eL' (p.1 ⟨b.1, hb⟩)).2).2
        · simp only [ha, hb, ↓reduceDIte] at hab
          have h1 := congrArg Subtype.val (e.symm.injective hab)
          have h2 := p.2.injective (eR'.injective (Subtype.ext h1))
          have h3 := congrArg Fin.val h2
          simp only at h3
          exact Fin.ext (by omega)
    have hmk_last : ∀ p, lastSet (mkPerm p) = J := by
      intro p
      ext x
      simp only [lastSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hnot : ¬ (a : ℕ) < l := by omega
        simp only [mkPerm, Equiv.ofBijective_apply, hnot, ↓reduceDIte, Equiv.apply_symm_apply]
        exact (eR' (p.2 ⟨a.1 - l, by omega⟩)).2
      · intro hxJ
        set idx : Fin k := p.2.symm (eR'.symm ⟨x, hxJ⟩)
        refine ⟨⟨l + idx.1, by omega⟩, by simp, ?_⟩
        have hnot : ¬ (l + idx.1 < l) := by omega
        simp only [mkPerm, Equiv.ofBijective_apply, hnot, ↓reduceDIte, Equiv.apply_symm_apply]
        have hsub : (⟨l + idx.1 - l, by omega⟩ : Fin k) = idx := Fin.ext (by simp)
        rw [hsub]; simp [idx]
    -- Factor `∏ a < b` for `mkPerm (πL, πR)` into left-left, right-right, and left-right (= `sliceWeight J X`)
    have hmk_prod : ∀ p : Perm (Fin l) × Perm (Fin k),
        ∏ a : Fin m, ∏ b ∈ Ioi a, (1 + 1 / (c (mkPerm p b) - c (mkPerm p a))) =
          sliceWeight J X *
          (∏ a : Fin l, ∏ b ∈ Ioi a, (1 + 1 / ((boxContent (eL' (p.1 b)).1 : ℚ) - (boxContent (eL' (p.1 a)).1 : ℚ)))) *
          (∏ a : Fin k, ∏ b ∈ Ioi a, (1 + 1 / ((boxContent (eR' (p.2 b)).1 : ℚ) - (boxContent (eR' (p.2 a)).1 : ℚ)))) := by
      intro p
      -- Split `a : Fin m` into `(a : ℕ) < l` and `¬ (a : ℕ) < l`
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun a : Fin m => (a : ℕ) < l)]
      -- Second factor (`a ≥ l`): every `b > a` also has `b ≥ l`
      have hRR : ∏ a ∈ univ.filter (fun a : Fin m => ¬ (a : ℕ) < l),
          ∏ b ∈ Ioi a, (1 + 1 / (c (mkPerm p b) - c (mkPerm p a))) =
          ∏ a : Fin k, ∏ b ∈ Ioi a,
            (1 + 1 / ((boxContent (eR' (p.2 b)).1 : ℚ) - (boxContent (eR' (p.2 a)).1 : ℚ))) := by
        refine (Finset.prod_bij (fun (a : Fin k) _ => (⟨l + a.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_).symm
        · intro a _; simp
        · intro a₁ _ a₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        · intro a ha
          have hge : l ≤ (a : ℕ) := not_lt.1 (Finset.mem_filter.1 ha).2
          exact ⟨⟨a.1 - l, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
        · intro a _
          refine Finset.prod_bij (fun (b : Fin k) _ => (⟨l + b.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro b hb; exact Finset.mem_Ioi.2 (Fin.lt_def.2 (by simp; exact Fin.lt_def.1 (Finset.mem_Ioi.1 hb)))
          · intro b₁ _ b₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
          · intro b hb
            have hlt := Fin.lt_def.1 (Finset.mem_Ioi.1 hb)
            simp only at hlt
            exact ⟨⟨b.1 - l, by omega⟩, Finset.mem_Ioi.2 (Fin.lt_def.2 (by simp; omega)),
              Fin.ext (by simp; omega)⟩
          · intro b _
            have hna : ¬ l + a.1 < l := by omega
            have hnb : ¬ l + b.1 < l := by omega
            simp only [c, mkPerm, Equiv.ofBijective_apply, hna, hnb, ↓reduceDIte,
              Equiv.apply_symm_apply]
            have ha' : (⟨l + a.1 - l, by omega⟩ : Fin k) = a := Fin.ext (by simp)
            have hb' : (⟨l + b.1 - l, by omega⟩ : Fin k) = b := Fin.ext (by simp)
            rw [ha', hb']
      -- First factor (`a < l`): split `b > a` into `b < l` and `b ≥ l`
      have hLL_LR : ∏ a ∈ univ.filter (fun a : Fin m => (a : ℕ) < l),
          ∏ b ∈ Ioi a, (1 + 1 / (c (mkPerm p b) - c (mkPerm p a))) =
          sliceWeight J X *
          ∏ a : Fin l, ∏ b ∈ Ioi a,
            (1 + 1 / ((boxContent (eL' (p.1 b)).1 : ℚ) - (boxContent (eL' (p.1 a)).1 : ℚ))) := by
        have hsplit_a : ∀ a ∈ univ.filter (fun a : Fin m => (a : ℕ) < l),
            ∏ b ∈ Ioi a, (1 + 1 / (c (mkPerm p b) - c (mkPerm p a))) =
            (∏ b ∈ (Ioi a).filter (fun b : Fin m => ¬ (b : ℕ) < l),
              (1 + 1 / (c (mkPerm p b) - c (mkPerm p a)))) *
            (∏ b ∈ (Ioi a).filter (fun b : Fin m => (b : ℕ) < l),
              (1 + 1 / (c (mkPerm p b) - c (mkPerm p a)))) := fun a _ => by
          rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
        rw [Finset.prod_congr rfl hsplit_a, Finset.prod_mul_distrib]
        congr 1
        · -- Cross product `a < l, b ≥ l` equals `sliceWeight J X`
          have hcross : ∏ a ∈ univ.filter (fun a : Fin m => (a : ℕ) < l),
              ∏ b ∈ (Ioi a).filter (fun b : Fin m => ¬ (b : ℕ) < l),
                (1 + 1 / (c (mkPerm p b) - c (mkPerm p a))) =
              ∏ y ∈ X \ J, ∏ x ∈ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ))) := by
            calc ∏ a ∈ univ.filter (fun a : Fin m => (a : ℕ) < l),
                  ∏ b ∈ (Ioi a).filter (fun b : Fin m => ¬ (b : ℕ) < l),
                    (1 + 1 / (c (mkPerm p b) - c (mkPerm p a)))
                = ∏ a : Fin l, ∏ b : Fin k,
                    (1 + 1 / ((boxContent (eR' (p.2 b)).1 : ℚ) - (boxContent (eL' (p.1 a)).1 : ℚ))) := by
                  refine (Finset.prod_bij (fun (a : Fin l) _ => (⟨a.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_).symm
                  · intro a _; simp
                  · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro a ha
                    have hlt := (Finset.mem_filter.1 ha).2
                    exact ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
                  · intro a _
                    refine Finset.prod_bij (fun (b : Fin k) _ => (⟨l + b.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
                    · intro b _; exact Finset.mem_filter.2 ⟨Finset.mem_Ioi.2 (Fin.lt_def.2 (by simp; omega)), by simp⟩
                    · intro b₁ _ b₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
                    · intro b hb
                      have hge : l ≤ (b : ℕ) := not_lt.1 (Finset.mem_filter.1 hb).2
                      exact ⟨⟨b.1 - l, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
                    · intro b _
                      have ha' : (a : ℕ) < l := a.2
                      have hnb : ¬ l + b.1 < l := by omega
                      simp only [c, mkPerm, Equiv.ofBijective_apply, ha', hnb, ↓reduceDIte,
                        Equiv.apply_symm_apply]
                      have hb' : (⟨l + b.1 - l, by omega⟩ : Fin k) = b := Fin.ext (by simp)
                      rw [hb']
              _ = ∏ y ∈ X \ J, ∏ x ∈ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ))) := by
                  refine Finset.prod_bij (fun (a : Fin l) _ => (eL' (p.1 a)).1) ?_ ?_ ?_ ?_
                  · intro a _; exact (eL' (p.1 a)).2
                  · intro a₁ _ a₂ _ h; exact p.1.injective (eL'.injective (Subtype.ext h))
                  · intro y hy; exact ⟨p.1.symm (eL'.symm ⟨y, hy⟩), Finset.mem_univ _, by simp⟩
                  · intro a _
                    refine Finset.prod_bij (fun (b : Fin k) _ => (eR' (p.2 b)).1) ?_ ?_ ?_ (fun _ _ => rfl)
                    · intro b _; exact (eR' (p.2 b)).2
                    · intro b₁ _ b₂ _ h; exact p.2.injective (eR'.injective (Subtype.ext h))
                    · intro x hx; exact ⟨p.2.symm (eR'.symm ⟨x, hx⟩), Finset.mem_univ _, by simp⟩
          rw [hcross, Finset.prod_comm]; rfl
        · -- Left-left product
          refine (Finset.prod_bij (fun (a : Fin l) _ => (⟨a.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_).symm
          · intro a _; simp
          · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro a ha
            exact ⟨⟨a.1, (Finset.mem_filter.1 ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro a _
            refine Finset.prod_bij (fun (b : Fin l) _ => (⟨b.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
            · intro b hb
              have hlt : (a : ℕ) < (b : ℕ) := Fin.lt_def.1 (Finset.mem_Ioi.1 hb)
              exact Finset.mem_filter.2 ⟨Finset.mem_Ioi.2 (Fin.lt_def.2 hlt), b.2⟩
            · intro b₁ _ b₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro b hb
              obtain ⟨hba, hbl⟩ := Finset.mem_filter.1 hb
              have hlt : (a : ℕ) < (b : ℕ) := Fin.lt_def.1 (Finset.mem_Ioi.1 hba)
              exact ⟨⟨b.1, hbl⟩, Finset.mem_Ioi.2 (Fin.lt_def.2 hlt), Fin.ext rfl⟩
            · intro b _
              simp only [c, mkPerm, Equiv.ofBijective_apply, a.2, b.2, ↓reduceDIte, Equiv.apply_symm_apply]
      rw [hLL_LR, hRR]
    -- Reindex the fiber sum over `Perm (Fin l) × Perm (Fin k)` via `mkPerm`
    have hbij : ∑ π ∈ univ.filter (fun π : Perm (Fin m) => lastSet π = J),
          ∏ a : Fin m, ∏ b ∈ Ioi a, (1 + 1 / (c (π b) - c (π a))) =
        ∑ p : Perm (Fin l) × Perm (Fin k),
          ∏ a : Fin m, ∏ b ∈ Ioi a, (1 + 1 / (c (mkPerm p b) - c (mkPerm p a))) := by
      refine (Finset.sum_bij (fun p _ => mkPerm p) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro p _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmk_last p⟩
      · intro p₁ _ p₂ _ h
        ext a
        · have h1 := congrArg (fun π : Perm (Fin m) => π ⟨a.1, by omega⟩) h
          simp only [mkPerm, Equiv.ofBijective_apply, a.2, ↓reduceDIte] at h1
          have h2 : (eL' (p₁.1 a)).1 = (eL' (p₂.1 a)).1 := by
            have := congrArg Subtype.val (e.symm.injective h1)
            simpa using this
          exact congrArg Fin.val (eL'.injective (Subtype.ext h2))
        · have h1 := congrArg (fun π : Perm (Fin m) => π ⟨l + a.1, by omega⟩) h
          have hnot : ¬ l + a.1 < l := by omega
          simp only [mkPerm, Equiv.ofBijective_apply, hnot, ↓reduceDIte] at h1
          have ha' : (⟨l + a.1 - l, by omega⟩ : Fin k) = a := Fin.ext (by simp)
          rw [ha'] at h1
          have h2 : (eR' (p₁.2 a)).1 = (eR' (p₂.2 a)).1 := by
            have := congrArg Subtype.val (e.symm.injective h1)
            simpa using this
          exact congrArg Fin.val (eR'.injective (Subtype.ext h2))
      · intro π hπ
        have hlast := (Finset.mem_filter.1 hπ).2
        have hmemR : ∀ a : Fin k, (e (π ⟨l + a.1, by omega⟩)).1 ∈ J := fun a => by
          have hm : (e (π ⟨l + a.1, by omega⟩)).1 ∈ lastSet π :=
            Finset.mem_image.2 ⟨⟨l + a.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, rfl⟩
          rwa [hlast] at hm
        have hmemL : ∀ a : Fin l, (e (π ⟨a.1, by omega⟩)).1 ∈ X \ J := fun a => by
          refine Finset.mem_sdiff.2 ⟨(e (π ⟨a.1, by omega⟩)).2, fun hJ' => ?_⟩
          have hmem' : (e (π ⟨a.1, by omega⟩)).1 ∈ lastSet π := hlast.symm ▸ hJ'
          obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hmem'
          have hge : l ≤ (b : ℕ) := (Finset.mem_filter.1 hb).2
          have heq := π.injective (e.injective (Subtype.ext hbe))
          have := congrArg Fin.val heq
          simp at this; omega
        let pL : Perm (Fin l) := Equiv.ofBijective (fun a => eL'.symm ⟨(e (π ⟨a.1, by omega⟩)).1, hmemL a⟩) <|
          (Finite.injective_iff_bijective).1 fun a₁ a₂ h => by
            have h1 := congrArg Subtype.val (eL'.symm.injective h)
            have h2 := congrArg Fin.val (π.injective (e.injective (Subtype.ext h1)))
            exact Fin.ext (by simpa using h2)
        let pR : Perm (Fin k) := Equiv.ofBijective (fun a => eR'.symm ⟨(e (π ⟨l + a.1, by omega⟩)).1, hmemR a⟩) <|
          (Finite.injective_iff_bijective).1 fun a₁ a₂ h => by
            have h1 := congrArg Subtype.val (eR'.symm.injective h)
            have h2 := congrArg Fin.val (π.injective (e.injective (Subtype.ext h1)))
            simp at h2; exact Fin.ext (by omega)
        refine ⟨(pL, pR), Finset.mem_univ _, ?_⟩
        ext a
        by_cases ha : (a : ℕ) < l
        · simp only [mkPerm, Equiv.ofBijective_apply, ha, ↓reduceDIte, pL, Equiv.apply_symm_apply,
            Subtype.coe_eta]
          have ha' : (⟨a.1, by omega⟩ : Fin m) = a := Fin.ext rfl
          simp [ha']
        · simp only [mkPerm, Equiv.ofBijective_apply, ha, ↓reduceDIte, pR, Equiv.apply_symm_apply]
          have ha' : (⟨l + (a.1 - l), by omega⟩ : Fin m) = a := Fin.ext (by simp; omega)
          have hsub : (⟨(e (π ⟨l + (a.1 - l), by omega⟩)).1,
              hJX (hmemR ⟨a.1 - l, by omega⟩)⟩ : (X : Finset (ℕ × ℕ))) = e (π a) := by
            apply Subtype.ext
            exact congrArg (fun idx : Fin m => (e (π idx)).1) ha'
          rw [hsub]; simp
    rw [hbij]
    simp_rw [hmk_prod]
    rw [Fintype.sum_prod_type]
    have hsumR : ∑ pR : Perm (Fin k), ∏ a : Fin k, ∏ b ∈ Ioi a,
        (1 + 1 / ((boxContent (eR' (pR b)).1 : ℚ) - (boxContent (eR' (pR a)).1 : ℚ))) = (k.factorial : ℚ) :=
      sum_perm_sliceProd (z := fun i => (boxContent (eR' i).1 : ℚ)) fun i j h =>
        eR'.injective (Subtype.ext (hInj (hJX (eR' i).2) (hJX (eR' j).2) (Int.cast_injective h)))
    have hsumL : ∑ pL : Perm (Fin l), ∏ a : Fin l, ∏ b ∈ Ioi a,
        (1 + 1 / ((boxContent (eL' (pL b)).1 : ℚ) - (boxContent (eL' (pL a)).1 : ℚ))) = (l.factorial : ℚ) :=
      sum_perm_sliceProd (z := fun i => (boxContent (eL' i).1 : ℚ)) fun i j h =>
        eL'.injective (Subtype.ext (hInj (Finset.mem_sdiff.1 (eL' i).2).1
          (Finset.mem_sdiff.1 (eL' j).2).1 (Int.cast_injective h)))
    simp_rw [← Finset.mul_sum, hsumR, ← Finset.sum_mul, ← Finset.mul_sum, hsumL]
  have htot := sum_perm_sliceProd hc_inj
  rw [← Finset.sum_fiberwise_of_maps_to (g := lastSet) (t := X.powersetCard k)
    (fun π _ => hlast_mem π)] at htot
  rw [Finset.sum_congr rfl hfiber] at htot
  simp_rw [← Finset.sum_mul] at htot
  have hden : (l.factorial : ℚ) * (k.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  refine mul_right_cancel₀ hden ?_
  rw [← mul_assoc, htot]
  have hch := Nat.choose_mul_factorial_mul_factorial hk
  have : ((m.choose k : ℕ) : ℚ) * ((k.factorial : ℚ) * (l.factorial : ℚ)) = (m.factorial : ℚ) := by
    exact_mod_cast (by rw [← hch, mul_assoc] : m.choose k * (k.factorial * (m - k).factorial) = m.factorial)
  linarith

/-- The coherent branching matrix `C_{R, S}`. -/
@[expose] def cohMatC (q p : ℕ) (R S : Finset (ℕ × ℕ)) : ℚ :=
  if S ⊆ R then
    sliceWeight S R * ((p.descFactorial S.card : ℕ) : ℚ) /
        (∏ x ∈ S, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) *
      ∏ x ∈ R \ S, ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) /
        (((q + p : ℤ) - 1 - (S.card : ℤ) + boxContent x : ℤ) : ℚ))
  else 0

/-- The inverse triangular matrix `B_{S, K}`. -/
@[expose] def cohMatB (q p : ℕ) (S K : Finset (ℕ × ℕ)) : ℚ :=
  if K ⊆ S then
    (-1 : ℚ) ^ (S.card - K.card) * sliceWeight K S / ((p.descFactorial S.card : ℕ) : ℚ) *
      (∏ x ∈ K, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) *
      (∏ x ∈ S \ K, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ))
  else 0

/-- Partial-fraction expansion of `vandProd u / ∏ i, (u i + N)`. -/
private theorem vandProd_div_prod_add_eq_sum {m : ℕ} (u : Fin (m + 1) → ℚ) (N : ℚ)
    (hu : ∀ i, u i + N ≠ 0) :
    vandProd u / (∏ i : Fin (m + 1), (u i + N)) =
      ∑ r : Fin (m + 1), (-1 : ℚ) ^ (r : ℕ) *
        (vandProd (u ∘ r.succAbove) / (u r + N)) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun i j =>
    Fin.cases (1 / (u i + N)) (fun k : Fin m => u i ^ (k : ℕ)) j
  -- Step 1: `diag (u + N) * M = vandermonde u * L` where `L` is upper triangular with `L j j = 1`
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun l j =>
    if l = j then 1
    else if (l : ℕ) + 1 = (j : ℕ) then N
    else 0
  have hML : Matrix.diagonal (fun i => u i + N) * M = Matrix.vandermonde u * L := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.vandermonde_apply, M]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cases_zero, mul_one_div_cancel (hu i)]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [L]
      · intro l _ hl
        have h1 : l ≠ 0 := hl
        simp [L, h1]
      · simp
    · simp only [Fin.cases_succ]
      have hne : k.castSucc ≠ k.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hpair : ∑ l : Fin (m + 1), u i ^ (l : ℕ) * L l k.succ =
          u i ^ (k.succ : ℕ) * L k.succ k.succ + u i ^ (k.castSucc : ℕ) * L k.castSucc k.succ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ k.castSucc⟩)]
        have h0 : ∑ l ∈ (univ.erase k.succ).erase k.castSucc, u i ^ (l : ℕ) * L l k.succ = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          obtain ⟨hl1, hl2⟩ := Finset.mem_erase.1 hl
          have hl2' := (Finset.mem_erase.1 hl2).1
          have h1 : (l : ℕ) ≠ (k : ℕ) := fun h => hl1 (Fin.ext h)
          have hL0 : L l k.succ = 0 := by simp [L, hl2', h1]
          rw [hL0, mul_zero]
        rw [h0, add_zero, add_comm]
      rw [hpair]
      have hL1 : L k.succ k.succ = 1 := by simp [L]
      have hL2 : L k.castSucc k.succ = N := by
        have h1 : ¬ k.castSucc = k.succ := hne
        simp [L, h1]
      rw [hL1, hL2]; simp [pow_succ]; ring
  have hL_tri : L.BlockTriangular id := by
    intro l j hlj
    simp only [id_eq] at hlj
    have h1 : l ≠ j := hlj.ne'
    have h2 : ¬ (l : ℕ) + 1 = (j : ℕ) := by have := Fin.lt_def.1 hlj; omega
    simp [L, h1, h2]
  have hM_det : M.det = vandProd u / (∏ i : Fin (m + 1), (u i + N)) := by
    have hprod_ne : ∏ i : Fin (m + 1), (u i + N) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => hu i
    have hd := congrArg Matrix.det hML
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul, Matrix.det_vandermonde,
      Matrix.det_of_isUpperTriangular hL_tri] at hd
    have hLdiag : ∏ j : Fin (m + 1), L j j = 1 := Finset.prod_eq_one fun j _ => by simp [L]
    rw [hLdiag, mul_one] at hd
    exact (eq_div_iff hprod_ne).2 (by rw [mul_comm]; exact hd)
  -- Step 2: Expand `M.det` along column 0
  rw [← hM_det, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hM0 : M r 0 = 1 / (u r + N) := by simp [M]
  have hsub : M.submatrix r.succAbove Fin.succ = Matrix.vandermonde (u ∘ r.succAbove) := by
    ext i j; rw [Matrix.submatrix_apply, Matrix.vandermonde_apply]; simp [M]
  rw [hM0, hsub, Matrix.det_vandermonde]
  unfold vandProd
  ring

/-- **Triangular inversion `C * B = I`**:
for `K ⊆ R` with injective `boxContent`, `R.card ≤ p`, and `∀ x ∈ R, 0 < q - 1 + c(x)`,
`∑_{S ⊆ R} C_{R, S} * B_{S, K} = δ_{R, K}`. -/
theorem cohMatC_mul_cohMatB (q p : ℕ) {R K : Finset (ℕ × ℕ)} (hKR : K ⊆ R)
    (hInj : Set.InjOn boxContent (R : Set (ℕ × ℕ))) (hRp : R.card ≤ p)
    (hpos : ∀ x ∈ R, (0 : ℤ) < (q : ℤ) - 1 + boxContent x) :
    ∑ S ∈ R.powerset, cohMatC q p R S * cohMatB q p S K = if R = K then 1 else 0 := by
  by_cases hRK : R = K
  · subst hRK
    rw [ite_eq_left rfl, Finset.sum_eq_single R]
    · have hne_desc : ((p.descFactorial R.card : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.2 hRp).ne'
      have hne_prod : ∏ x ∈ R, (((q + p : ℤ) - (R.card : ℤ) + boxContent x : ℤ) : ℚ) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
        have := hpos x hx
        have : (0 : ℤ) < (q + p : ℤ) - (R.card : ℤ) + boxContent x := by omega
        exact_mod_cast this.ne'
      simp only [cohMatC, cohMatB, Subset.refl, ↓reduceIte, Finset.sdiff_self, Finset.prod_empty,
        Nat.sub_self, pow_zero, one_mul, mul_one]
      have hsw : sliceWeight R R = 1 := by simp [sliceWeight]
      rw [hsw]
      field_simp
    · intro S hS hSR
      have hSR' : S ⊆ R := Finset.mem_powerset.1 hS
      have hnot : ¬ R ⊆ S := fun h => hSR (Finset.Subset.antisymm hSR' h)
      simp [cohMatB, hnot]
    · intro h; exact absurd (Finset.mem_powerset.2 (Subset.refl R)) h
  · rw [ite_eq_right hRK]
    set Y := R \ K
    have hYne : Y.Nonempty := Finset.sdiff_nonempty.2 fun h => hRK (Finset.Subset.antisymm h hKR)
    obtain ⟨m, hm⟩ : ∃ m, Y.card = m + 1 := ⟨Y.card - 1, by have := hYne.card_pos; omega⟩
    set N : ℕ := p - K.card
    have hNge : Y.card ≤ N := by
      have h1 := Finset.card_sdiff_of_subset hKR
      have h2 := Finset.card_le_card hKR
      change (R \ K).card ≤ p - K.card
      omega
    -- Restrict sum to `S` with `K ⊆ S ⊆ R`, reindexed by `J = S \ K ∈ Y.powerset`
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => K ⊆ S)]
    have hzero : ∑ S ∈ R.powerset.filter (fun S => ¬ K ⊆ S), cohMatC q p R S * cohMatB q p S K = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [cohMatB, (Finset.mem_filter.1 hS).2]
    rw [hzero, add_zero]
    have hreindex : ∑ S ∈ R.powerset.filter (fun S => K ⊆ S), cohMatC q p R S * cohMatB q p S K =
        sliceWeight K R * (∏ x ∈ Y, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) *
        ∑ J ∈ Y.powerset,
          (-1 : ℚ) ^ J.card * sliceWeight J Y /
            ((∏ x ∈ J, (((q : ℤ) - 1 + boxContent x + N + 1 - J.card : ℤ) : ℚ)) *
             (∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x + N - J.card : ℤ) : ℚ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S \ K) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1) (Subset.refl K)
      · intro S₁ hS₁ S₂ hS₂ h
        have h1 := (Finset.mem_filter.1 hS₁).2
        have h2 := (Finset.mem_filter.1 hS₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h]
      · intro J hJ
        have hJY : J ⊆ Y := Finset.mem_powerset.1 hJ
        have hdisj : Disjoint K J := by
          rw [Finset.disjoint_left]; intro x hxK hxJ
          exact (Finset.mem_sdiff.1 (hJY hxJ)).2 hxK
        refine ⟨K ∪ J, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.union_subset hKR (hJY.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
        rw [Finset.union_sdiff_cancel_left hdisj]
      · intro S hS
        obtain ⟨hSR', hKS⟩ := Finset.mem_filter.1 hS
        have hSR : S ⊆ R := Finset.mem_powerset.1 hSR'
        set J := S \ K
        have hcardS : S.card = K.card + J.card := by
          have h1 := Finset.card_sdiff_add_card_eq_card hKS
          change S.card = K.card + (S \ K).card
          omega
        have hJY : J ⊆ Y := Finset.sdiff_subset_sdiff hSR (Subset.refl K)
        have hRS_eq : R \ S = Y \ J := by
          ext x; simp only [Y, J, Finset.mem_sdiff]
          exact ⟨fun ⟨hxR, hxS⟩ => ⟨⟨hxR, fun hxK => hxS (hKS hxK)⟩, fun h => hxS h.1⟩,
            fun ⟨⟨hxR, hxK⟩, hnot⟩ => ⟨hxR, fun hxS => hnot ⟨hxS, hxK⟩⟩⟩
        have hY_split : Y = J ∪ (Y \ J) := (Finset.union_sdiff_of_subset hJY).symm
        have hS_split : S = K ∪ J := (Finset.union_sdiff_of_subset hKS).symm
        have hdisjKJ : Disjoint K J := Finset.disjoint_sdiff
        have hdisjYJ : Disjoint J (Y \ J) := Finset.disjoint_sdiff
        have hdesc_ne : ((p.descFactorial S.card : ℕ) : ℚ) ≠ 0 := by
          have hSp : S.card ≤ p := (Finset.card_le_card hSR).trans hRp
          exact_mod_cast (Nat.descFactorial_pos.2 hSp).ne'
        have hKprod_ne : ∏ x ∈ K, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
          have h1 := hpos x (hKR hx)
          have hSp : S.card ≤ p := (Finset.card_le_card hSR).trans hRp
          have : (0 : ℤ) < (q + p : ℤ) - (S.card : ℤ) + boxContent x := by omega
          exact_mod_cast this.ne'
        simp only [cohMatC, cohMatB, hSR, hKS, ↓reduceIte, hRS_eq]
        rw [show S.card - K.card = J.card by omega]
        -- Split `∏ x ∈ S` into `K` and `J`, and `∏ x ∈ Y` into `J` and `Y \ J`
        have hP_S : ∏ x ∈ S, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ) =
            (∏ x ∈ K, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) *
            (∏ x ∈ J, (((q : ℤ) - 1 + boxContent x + N + 1 - J.card : ℤ) : ℚ)) := by
          have h := Finset.prod_union (f := fun x => (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) hdisjKJ
          rw [← hS_split] at h
          rw [h]; congr 1
          refine Finset.prod_congr rfl fun x _ => ?_
          have : (q + p : ℤ) - (S.card : ℤ) + boxContent x = (q : ℤ) - 1 + boxContent x + N + 1 - J.card := by
            have hKp : K.card ≤ p := (Finset.card_le_card hKR).trans hRp
            omega
          rw [this]
        have hP_YJ : ∏ x ∈ Y \ J, ((((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) /
            (((q + p : ℤ) - 1 - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) =
            (∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) /
            (∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x + N - J.card : ℤ) : ℚ)) := by
          rw [Finset.prod_div_distrib]; congr 1
          refine Finset.prod_congr rfl fun x _ => ?_
          have : (q + p : ℤ) - 1 - (S.card : ℤ) + boxContent x = (q : ℤ) - 1 + boxContent x + N - J.card := by
            have hKp : K.card ≤ p := (Finset.card_le_card hKR).trans hRp
            omega
          rw [this]
        have hP_Y : ∏ x ∈ Y, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ) =
            (∏ x ∈ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) *
            (∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) := by
          have h := Finset.prod_union (f := fun x => (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) hdisjYJ
          rwa [← hY_split] at h
        have hsw := sliceWeight_mul_sliceWeight hKS hSR
        rw [hP_S, hP_YJ, hP_Y]
        have h1 : sliceWeight S R * ((p.descFactorial S.card : ℕ) : ℚ) /
              ((∏ x ∈ K, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) *
               ∏ x ∈ J, (((q : ℤ) - 1 + boxContent x + N + 1 - J.card : ℤ) : ℚ)) *
              ((∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) /
               ∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x + N - J.card : ℤ) : ℚ)) *
              ((-1 : ℚ) ^ J.card * sliceWeight K S / ((p.descFactorial S.card : ℕ) : ℚ) *
               (∏ x ∈ K, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) *
               ∏ x ∈ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) =
            (sliceWeight K S * sliceWeight S R) *
              ((∏ x ∈ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) *
               ∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) *
              ((-1 : ℚ) ^ J.card /
               ((∏ x ∈ J, (((q : ℤ) - 1 + boxContent x + N + 1 - J.card : ℤ) : ℚ)) *
                ∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x + N - J.card : ℤ) : ℚ))) := by
          field_simp
        rw [h1, hsw]
        change sliceWeight K R * sliceWeight J Y *
            ((∏ x ∈ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) *
             ∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) * _ = _
        ring
    rw [hreindex]
    suffices hsum0 : ∑ J ∈ Y.powerset,
        (-1 : ℚ) ^ J.card * sliceWeight J Y /
          ((∏ x ∈ J, (((q : ℤ) - 1 + boxContent x + N + 1 - J.card : ℤ) : ℚ)) *
           (∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x + N - J.card : ℤ) : ℚ))) = 0 by
      rw [hsum0, mul_zero]
    -- Enumerate `Y` by `e : Fin (m + 1) ≃ Y` and apply `vandProd_div_prod_add_eq_sum`!
    let e : Fin (m + 1) ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm])).symm
    set z : Fin (m + 1) → ℚ := fun i => (((q : ℤ) - 1 + boxContent (e i).1 : ℤ) : ℚ)
    have hz_inj : Function.Injective z := fun i j h => by
      have h1 : (q : ℤ) - 1 + boxContent (e i).1 = (q : ℤ) - 1 + boxContent (e j).1 := Int.cast_injective h
      have h2 : boxContent (e i).1 = boxContent (e j).1 := by omega
      exact e.injective (Subtype.ext (hInj (Finset.mem_sdiff.1 (e i).2).1 (Finset.mem_sdiff.1 (e j).2).1 h2))
    have hv_ne : vandProd z ≠ 0 := vandProd_ne_zero_of_inj hz_inj
    refine mul_right_cancel₀ hv_ne ?_
    rw [zero_mul, Finset.sum_mul]
    -- Reindex `J ∈ Y.powerset` to `I : Finset (Fin (m + 1))`
    let uJ (I : Finset (Fin (m + 1))) : Fin (m + 1) → ℚ :=
      fun i => z i + (if i ∈ I then 1 else 0) - (I.card : ℚ)
    have hreI : ∑ J ∈ Y.powerset,
          (-1 : ℚ) ^ J.card * sliceWeight J Y /
            ((∏ x ∈ J, (((q : ℤ) - 1 + boxContent x + N + 1 - J.card : ℤ) : ℚ)) *
             (∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x + N - J.card : ℤ) : ℚ))) * vandProd z =
        ∑ I : Finset (Fin (m + 1)),
          (-1 : ℚ) ^ I.card * (vandProd (uJ I) / ∏ i : Fin (m + 1), (uJ I i + (N : ℚ))) := by
      refine (Finset.sum_bij (fun (I : Finset (Fin (m + 1))) _ => I.image fun i => (e i).1) ?_ ?_ ?_ ?_).symm
      · intro I _; rw [Finset.mem_powerset]
        intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact (e i).2
      · intro I₁ _ I₂ _ h
        ext i; have := congrArg (fun J => (e i).1 ∈ J) h
        simpa [Finset.mem_image] using this
      · intro J hJ
        have hJY : J ⊆ Y := Finset.mem_powerset.1 hJ
        refine ⟨univ.filter (fun i : Fin (m + 1) => (e i).1 ∈ J), Finset.mem_univ _, ?_⟩
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hx => ⟨e.symm ⟨x, hJY hx⟩, by simpa using hx, by simp⟩⟩
      · intro I _
        set J := I.image fun i => (e i).1
        have hJY : J ⊆ Y := fun x hx => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact (e i).2
        have hcardJ : J.card = I.card := Finset.card_image_of_injective _ (Subtype.val_injective.comp e.injective)
        have hmemJ : ∀ i : Fin (m + 1), (e i).1 ∈ J ↔ i ∈ I := fun i => by simp [J, Finset.mem_image]
        -- `vandProd (uJ I) = sliceWeight J Y * vandProd z`
        have hvI : vandProd (uJ I) = sliceWeight J Y * vandProd z := by
          have hshift : vandProd (uJ I) =
              vandProd (fun i : Fin (m + 1) => (boxContent (e i).1 : ℚ) + if (e i).1 ∈ J then 1 else 0) := by
            unfold vandProd
            refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
            simp only [uJ, z, hmemJ]
            push_cast; ring
          have hvz : vandProd z = vandProd (fun i : Fin (m + 1) => (boxContent (e i).1 : ℚ)) := by
            unfold vandProd
            refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
            simp only [z]; push_cast; ring
          rw [hshift, hvz]
          exact vandProd_shift_eq_sliceWeight_mul hJY (hInj.mono (Finset.coe_subset.2 Finset.sdiff_subset)) e
        -- Denominator matches
        have hdenI : ∏ i : Fin (m + 1), (uJ I i + (N : ℚ)) =
            (∏ x ∈ J, (((q : ℤ) - 1 + boxContent x + N + 1 - J.card : ℤ) : ℚ)) *
            (∏ x ∈ Y \ J, (((q : ℤ) - 1 + boxContent x + N - J.card : ℤ) : ℚ)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin (m + 1) => i ∈ I)]
          congr 1
          · refine Finset.prod_bij (fun i _ => (e i).1) ?_ ?_ ?_ ?_
            · intro i hi; exact (hmemJ i).2 (Finset.mem_filter.1 hi).2
            · intro i₁ _ i₂ _ h; exact e.injective (Subtype.ext h)
            · intro x hx
              have hxY := hJY hx
              refine ⟨e.symm ⟨x, hxY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              exact (hmemJ _).1 (by simpa using hx)
            · intro i hi
              have hiI := (Finset.mem_filter.1 hi).2
              simp only [uJ, z, hiI, ↓reduceIte, hcardJ]; push_cast; ring
          · refine Finset.prod_bij (fun i _ => (e i).1) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_sdiff.2 ⟨(e i).2, fun h => (Finset.mem_filter.1 hi).2 ((hmemJ i).1 h)⟩
            · intro i₁ _ i₂ _ h; exact e.injective (Subtype.ext h)
            · intro x hx
              obtain ⟨hxY, hxJ⟩ := Finset.mem_sdiff.1 hx
              refine ⟨e.symm ⟨x, hxY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hxJ ?_⟩, by simp⟩
              have := (hmemJ (e.symm ⟨x, hxY⟩)).2 h; simpa using this
            · intro i hi
              have hiI := (Finset.mem_filter.1 hi).2
              simp only [uJ, z, hiI, ↓reduceIte, hcardJ]; push_cast; ring
        rw [hvI, hdenI, hcardJ]; ring
    rw [hreI]
    -- Apply partial fractions `vandProd_div_prod_add_eq_sum` to each `uJ I`, swap sums, and cancel `I` vs `insert r I`
    have hpf : ∀ I : Finset (Fin (m + 1)),
        vandProd (uJ I) / ∏ i : Fin (m + 1), (uJ I i + (N : ℚ)) =
        ∑ r : Fin (m + 1), (-1 : ℚ) ^ (r : ℕ) * (vandProd (uJ I ∘ r.succAbove) / (uJ I r + (N : ℚ))) := by
      intro I
      refine vandProd_div_prod_add_eq_sum (uJ I) (N : ℚ) fun i => ?_
      have hpi : (0 : ℤ) < (q : ℤ) - 1 + boxContent (e i).1 := hpos (e i).1 (Finset.mem_sdiff.1 (e i).2).1
      have hIc : I.card ≤ m + 1 := by simpa using Finset.card_le_univ I
      have : (0 : ℚ) < uJ I i + (N : ℚ) := by
        simp only [uJ, z]
        have h1 : (1 : ℚ) ≤ (((q : ℤ) - 1 + boxContent (e i).1 : ℤ) : ℚ) := by exact_mod_cast hpi
        have h2 : (I.card : ℚ) ≤ (N : ℚ) := by exact_mod_cast (show I.card ≤ N by omega)
        split_ifs <;> linarith
      exact this.ne'
    simp_rw [hpf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    -- Split `I` by `r ∉ I` vs `r ∈ I`, pair `I` with `insert r I`
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun I : Finset (Fin (m + 1)) => r ∉ I)]
    have hpair : ∑ I ∈ univ.filter (fun I : Finset (Fin (m + 1)) => ¬ r ∉ I),
          (-1 : ℚ) ^ I.card * ((-1 : ℚ) ^ (r : ℕ) * (vandProd (uJ I ∘ r.succAbove) / (uJ I r + (N : ℚ)))) =
        -(∑ I ∈ univ.filter (fun I : Finset (Fin (m + 1)) => r ∉ I),
          (-1 : ℚ) ^ I.card * ((-1 : ℚ) ^ (r : ℕ) * (vandProd (uJ I ∘ r.succAbove) / (uJ I r + (N : ℚ))))) := by
      rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_bij (fun I _ => insert r I) ?_ ?_ ?_ ?_).symm
      · intro I hI; simp
      · intro I₁ hI₁ I₂ hI₂ h
        have hr1 := (Finset.mem_filter.1 hI₁).2
        have hr2 := (Finset.mem_filter.1 hI₂).2
        have := congrArg (fun S => S.erase r) h
        rwa [Finset.erase_insert hr1, Finset.erase_insert hr2] at this
      · intro I hI
        have hrI : r ∈ I := not_not.1 (Finset.mem_filter.1 hI).2
        exact ⟨I.erase r, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.notMem_erase r I⟩,
          Finset.insert_erase hrI⟩
      · intro I hI
        have hrI : r ∉ I := (Finset.mem_filter.1 hI).2
        rw [Finset.card_insert_of_notMem hrI, pow_succ]
        have hu_r : uJ (insert r I) r = uJ I r := by
          simp only [uJ, Finset.mem_insert_self, hrI, ↓reduceIte, Finset.card_insert_of_notMem hrI]
          push_cast; ring
        have hv_eq : vandProd (uJ (insert r I) ∘ r.succAbove) = vandProd (uJ I ∘ r.succAbove) := by
          unfold vandProd
          refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
          have hna : r.succAbove a ≠ r := Fin.succAbove_ne r a
          have hnb : r.succAbove b ≠ r := Fin.succAbove_ne r b
          simp only [Function.comp_apply, uJ, Finset.mem_insert, hna, hnb, false_or,
            Finset.card_insert_of_notMem hrI]
          push_cast; ring
        rw [hu_r, hv_eq]; ring
    rw [hpair, add_neg_cancel]

/-- **Action of `cohMatB` on `1_{J ⊆ K} w(J, K)`**:
`∑_{K ⊆ S} B_{S, K} (1_{J ⊆ K} w(J, K)) = 1_{J ⊆ S} w(J, S) (∏_{x ∈ J} (q + p - |S| + c(x))) / p^{\underline{|J|}}`. -/
theorem sum_cohMatB_mul_sliceWeight (q p : ℕ) {J S : Finset (ℕ × ℕ)}
    (hInj : Set.InjOn boxContent (S : Set (ℕ × ℕ))) (hSp : S.card ≤ p) :
    ∑ K ∈ S.powerset, cohMatB q p S K * (if J ⊆ K then sliceWeight J K else 0) =
      if J ⊆ S then
        sliceWeight J S * (∏ x ∈ J, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) /
          ((p.descFactorial J.card : ℕ) : ℚ)
      else 0 := by
  by_cases hJS : J ⊆ S
  · rw [ite_eq_left hJS, ← Finset.sum_filter_add_sum_filter_not _ (fun K => J ⊆ K)]
    have h0 : ∑ K ∈ S.powerset.filter (fun K => ¬ J ⊆ K),
        cohMatB q p S K * (if J ⊆ K then sliceWeight J K else 0) = 0 :=
      Finset.sum_eq_zero fun K hK => by simp [(Finset.mem_filter.1 hK).2]
    rw [h0, add_zero]
    set S' := S \ J
    set p' := p - J.card
    have hJleS : J.card ≤ S.card := Finset.card_le_card hJS
    have hS'card : S'.card = S.card - J.card := Finset.card_sdiff_of_subset hJS
    have hS'p' : S'.card ≤ p' := by omega
    have hdesc_split : p.descFactorial S.card = p.descFactorial J.card * p'.descFactorial S'.card := by
      have hadd : ∀ a b, p.descFactorial (a + b) = p.descFactorial a * (p - a).descFactorial b := by
        intro a b
        induction b with
        | zero => simp
        | succ b ih =>
          rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
          have : p - (a + b) = p - a - b := by omega
          rw [this]; ring
      have h1 := hadd J.card S'.card
      rw [show J.card + S'.card = S.card by omega] at h1
      exact h1
    have hdesc_ne : ((p.descFactorial S.card : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hSp).ne'
    have hdescJ_ne : ((p.descFactorial J.card : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 (hJleS.trans hSp)).ne'
    have hreindex : ∑ K ∈ S.powerset.filter (fun K => J ⊆ K),
          cohMatB q p S K * (if J ⊆ K then sliceWeight J K else 0) =
        (sliceWeight J S * (∏ x ∈ J, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) /
          ((p.descFactorial S.card : ℕ) : ℚ)) *
        ∑ L ∈ S'.powerset,
          (-1 : ℚ) ^ (S'.card - L.card) * sliceWeight L S' *
            (∏ x ∈ L, (((q + p' : ℤ) - (S'.card : ℤ) + boxContent x : ℤ) : ℚ)) *
            (∏ x ∈ S' \ L, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun K _ => K \ J) ?_ ?_ ?_ ?_
      · intro K hK
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.1 (Finset.mem_filter.1 hK).1) (Subset.refl J)
      · intro K₁ hK₁ K₂ hK₂ h
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.1 hK₁).2,
          ← Finset.union_sdiff_of_subset (Finset.mem_filter.1 hK₂).2, h]
      · intro L hL
        have hLS' : L ⊆ S' := Finset.mem_powerset.1 hL
        have hdisj : Disjoint J L := by
          rw [Finset.disjoint_left]; intro x hxJ hxL
          exact (Finset.mem_sdiff.1 (hLS' hxL)).2 hxJ
        refine ⟨J ∪ L, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.union_subset hJS (hLS'.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
        rw [Finset.union_sdiff_cancel_left hdisj]
      · intro K hK
        obtain ⟨hKS', hJK⟩ := Finset.mem_filter.1 hK
        have hKS : K ⊆ S := Finset.mem_powerset.1 hKS'
        set L := K \ J
        have hKsplit : K = J ∪ L := (Finset.union_sdiff_of_subset hJK).symm
        have hdisjJL : Disjoint J L := Finset.disjoint_sdiff
        have hSK_eq : S \ K = S' \ L := by
          ext x; simp only [S', L, Finset.mem_sdiff]
          exact ⟨fun ⟨hxS, hxK⟩ => ⟨⟨hxS, fun hxJ => hxK (hJK hxJ)⟩, fun h => hxK h.1⟩,
            fun ⟨⟨hxS, hxJ⟩, hnot⟩ => ⟨hxS, fun hxK => hnot ⟨hxK, hxJ⟩⟩⟩
        have hcardL : L.card = K.card - J.card := Finset.card_sdiff_of_subset hJK
        have hcard_sub : S.card - K.card = S'.card - L.card := by
          have := Finset.card_le_card hJK; omega
        simp only [cohMatB, hKS, hJK, ↓reduceIte, hSK_eq, hcard_sub]
        have hP_K : ∏ x ∈ K, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ) =
            (∏ x ∈ J, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) *
            (∏ x ∈ L, (((q + p' : ℤ) - (S'.card : ℤ) + boxContent x : ℤ) : ℚ)) := by
          have h := Finset.prod_union (f := fun x => (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) hdisjJL
          rw [← hKsplit] at h
          rw [h]; congr 1
          refine Finset.prod_congr rfl fun x _ => ?_
          have : (q + p : ℤ) - (S.card : ℤ) + boxContent x = (q + p' : ℤ) - (S'.card : ℤ) + boxContent x := by omega
          rw [this]
        have hsw := sliceWeight_mul_sliceWeight hJK hKS
        rw [hP_K]
        change (-1 : ℚ) ^ (S'.card - L.card) * sliceWeight K S / ((p.descFactorial S.card : ℕ) : ℚ) *
            ((∏ x ∈ J, _) * ∏ x ∈ L, _) * (∏ x ∈ S' \ L, _) * sliceWeight J K = _
        have : sliceWeight K S * sliceWeight J K = sliceWeight J S * sliceWeight L S' := by
          rw [mul_comm, hsw]
        linear_combination (-1 : ℚ) ^ (S'.card - L.card) / ((p.descFactorial S.card : ℕ) : ℚ) *
          (∏ x ∈ J, (((q + p : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) *
          (∏ x ∈ L, (((q + p' : ℤ) - (S'.card : ℤ) + boxContent x : ℤ) : ℚ)) *
          (∏ x ∈ S' \ L, (((q : ℤ) - 1 + boxContent x : ℤ) : ℚ)) * this
    rw [hreindex, sum_cohMatB_num_eq_descFactorial q p'
      (hInj.mono (Finset.coe_subset.2 Finset.sdiff_subset)) hS'p']
    rw [hdesc_split, Nat.cast_mul]
    have hdescS'_ne : ((p'.descFactorial S'.card : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hS'p').ne'
    change (_ / (((p.descFactorial J.card : ℕ) : ℚ) * ((p'.descFactorial S'.card : ℕ) : ℚ))) *
      ((p'.descFactorial S'.card : ℕ) : ℚ) = _
    field_simp
  · rw [ite_eq_right hJS]
    refine Finset.sum_eq_zero fun K hK => ?_
    have hnot : ¬ J ⊆ K := fun h => hJS (h.trans (Finset.mem_powerset.1 hK))
    simp [hnot]

/-- **Dyadic-grid rational lower bound** (`certificates/verifiers/product_input/d12_even/slices.py`): for `γ.rowLen 0 = q`, `γ.colLen 0 < q`,
`Z = fullStrip γ`, `1 ≤ k < q`, and `grid ≥ 1`, `sliceGainRat q k Z grid ≤ sharedSchmidtGain q k Z`. -/
theorem sliceGainRat_le_sharedSchmidtGain {q k grid : ℕ} {γ : YoungDiagram}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hgrid : 1 ≤ grid) :
    (sliceGainRat q k (fullStrip γ) grid : ℝ) ≤ sharedSchmidtGain q k (fullStrip γ) := by
  set Z := fullStrip γ
  have hcontent : ∀ x ∈ Z, (0 : ℤ) < (q : ℤ) + boxContent x ∧ (0 : ℤ) < (q : ℤ) - boxContent x := by
    intro x hx
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have h1 : 0 < γ.colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
    have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
    simp only [boxContent]
    omega
  have hsw_nonneg : ∀ J ∈ Z.powersetCard k, (0 : ℝ) ≤ (sliceWeight J Z : ℝ) := by
    intro J hJ
    obtain ⟨hJZ, _⟩ := Finset.mem_powersetCard.1 hJ
    -- Either `J` has adjacent same-row content `c` with `c + 1 ∈ Z \ J` (so `sliceWeight J Z = 0`),
    -- or every factor `1 + 1/(c - a)` has `c - a ≠ -1` (since `c, a ∈ ℤ` are distinct, `1 + 1/(c - a) ≥ 0`!)
    have hfac : ∀ x ∈ J, ∀ y ∈ Z \ J, (0 : ℚ) ≤ 1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ)) := by
      intro x hx y hy
      have hxZ := hJZ hx
      have hyZ := (Finset.mem_sdiff.1 hy).1
      have hxy : x ≠ y := fun h => (Finset.mem_sdiff.1 hy).2 (h ▸ hx)
      have hcne : boxContent x ≠ boxContent y := fun h => hxy (boxContent_injOn_fullStrip γ hxZ hyZ h)
      set d : ℤ := boxContent x - boxContent y
      have hd : d ≠ 0 := sub_ne_zero.2 hcne
      have h1 : (1 : ℚ) + 1 / (d : ℚ) = ((d + 1 : ℤ) : ℚ) / (d : ℚ) := by
        have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd
        push_cast; field_simp
      have hcast : (d : ℚ) = (boxContent x : ℚ) - (boxContent y : ℚ) := by simp [d]
      rw [← hcast, h1]
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · exact div_nonneg_of_nonpos (by exact_mod_cast (by omega : d + 1 ≤ 0))
          (by exact_mod_cast hlt.le)
      · exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ d + 1)) (by exact_mod_cast hgt.le)
    have hsw_q : (0 : ℚ) ≤ sliceWeight J Z :=
      Finset.prod_nonneg fun x hx => Finset.prod_nonneg fun y hy => hfac x hx y hy
    exact_mod_cast hsw_q
  have hV_nonneg : (0 : ℝ) ≤
      (∏ x ∈ Z, (((q : ℝ) + (boxContent x : ℝ)) / ((q : ℝ) - (boxContent x : ℝ)))) /
        ((q.choose k : ℕ) : ℝ) := by
    refine div_nonneg (Finset.prod_nonneg fun x hx => div_nonneg ?_ ?_) (Nat.cast_nonneg _)
    · exact_mod_cast (hcontent x hx).1.le
    · exact_mod_cast (hcontent x hx).2.le
  unfold sliceGainRat sharedSchmidtGain
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ hV_nonneg
  have hsum_nonneg : (0 : ℝ) ≤ ∑ J ∈ Z.powersetCard k,
      (sliceWeight J Z : ℝ) *
        ∏ x ∈ J, ((Nat.sqrt (grid ^ 2 * ((q : ℤ) - boxContent x).toNat) : ℝ) / (grid : ℝ)) :=
    Finset.sum_nonneg fun J hJ => mul_nonneg (hsw_nonneg J hJ)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hsum_le : ∑ J ∈ Z.powersetCard k,
        (sliceWeight J Z : ℝ) *
          ∏ x ∈ J, ((Nat.sqrt (grid ^ 2 * ((q : ℤ) - boxContent x).toNat) : ℝ) / (grid : ℝ)) ≤
      ∑ J ∈ Z.powersetCard k,
        (sliceWeight J Z : ℝ) * Real.sqrt (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ))) := by
    refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left ?_ (hsw_nonneg J hJ)
    obtain ⟨hJZ, _⟩ := Finset.mem_powersetCard.1 hJ
    rw [Real.sqrt_prod _ fun x hx => by exact_mod_cast (hcontent x (hJZ hx)).2.le]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x hx => ?_
    have hqcx : (0 : ℤ) < (q : ℤ) - boxContent x := (hcontent x (hJZ hx)).2
    have hgrid_pos : (0 : ℝ) < (grid : ℝ) := Nat.cast_pos.2 hgrid
    rw [div_le_iff₀ hgrid_pos]
    have hsq : (Nat.sqrt (grid ^ 2 * ((q : ℤ) - boxContent x).toNat) : ℝ) ^ 2 ≤
        ((q : ℝ) - (boxContent x : ℝ)) * (grid : ℝ) ^ 2 := by
      have hnat := Nat.sqrt_le (grid ^ 2 * ((q : ℤ) - boxContent x).toNat)
      have hcast : ((Nat.sqrt (grid ^ 2 * ((q : ℤ) - boxContent x).toNat) : ℝ)) ^ 2 ≤
          ((grid ^ 2 * ((q : ℤ) - boxContent x).toNat : ℕ) : ℝ) := by
        rw [sq]; exact_mod_cast hnat
      have htoNat : (((((q : ℤ) - boxContent x).toNat : ℕ) : ℝ)) = (q : ℝ) - (boxContent x : ℝ) := by
        have h1 : (((q : ℤ) - boxContent x).toNat : ℤ) = (q : ℤ) - boxContent x :=
          Int.toNat_of_nonneg hqcx.le
        exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, htoNat] at hcast
      linarith
    have hsq2 : (Real.sqrt ((q : ℝ) - (boxContent x : ℝ)) * (grid : ℝ)) ^ 2 =
        ((q : ℝ) - (boxContent x : ℝ)) * (grid : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hqcx.le)]
    have hnn1 : 0 ≤ Real.sqrt ((q : ℝ) - (boxContent x : ℝ)) * (grid : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) hgrid_pos.le
    have hnn2 : 0 ≤ (Nat.sqrt (grid ^ 2 * ((q : ℤ) - boxContent x).toNat) : ℝ) :=
      Nat.cast_nonneg _
    nlinarith
  exact pow_le_pow_left₀ hsum_nonneg hsum_le 2

end AlgebraicIdentities

/-! ## Section 2C: Factorial hook-content ratio, dual sector bijection, and `mSum` Hodge expansion -/

section HookContentAndDual

open scoped ComplexOrder

/-- Positive Vandermonde product of a finite set of natural numbers:
`∏_{x ∈ S} ∏_{y ∈ S, x < y} (y - x)`. -/
private def setVand (S : Finset ℕ) : ℚ :=
  ∏ x ∈ S, ∏ y ∈ S.filter (fun y => x < y), ((y : ℚ) - (x : ℚ))

private theorem setVand_pos (S : Finset ℕ) : (0 : ℚ) < setVand S := by
  refine Finset.prod_pos fun x _ => Finset.prod_pos fun y hy => ?_
  have hlt : x < y := (Finset.mem_filter.1 hy).2
  have : (x : ℚ) < (y : ℚ) := Nat.cast_lt.2 hlt
  linarith

private theorem setVand_sq (S : Finset ℕ) :
    setVand S ^ 2 = ∏ x ∈ S, ∏ y ∈ S.erase x, |(y : ℚ) - (x : ℚ)| := by
  have hsplit : ∀ x ∈ S,
      ∏ y ∈ S.erase x, |(y : ℚ) - (x : ℚ)| =
        (∏ y ∈ S.filter (fun y => x < y), ((y : ℚ) - (x : ℚ))) *
        (∏ y ∈ S.filter (fun y => y < x), ((x : ℚ) - (y : ℚ))) := by
    intro x _
    rw [← Finset.prod_filter_mul_prod_filter_not (S.erase x) (fun y => x < y)]
    congr 1
    · have h1 : (S.erase x).filter (fun y => x < y) = S.filter (fun y => x < y) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hy⟩, hlt⟩ => ⟨hy, hlt⟩, fun ⟨hy, hlt⟩ => ⟨⟨hlt.ne', hy⟩, hlt⟩⟩
      rw [h1]
      refine Finset.prod_congr rfl fun y hy => ?_
      have hlt : (x : ℚ) < (y : ℚ) := Nat.cast_lt.2 (Finset.mem_filter.1 hy).2
      rw [abs_of_pos (by linarith)]
    · have h2 : (S.erase x).filter (fun y => ¬ x < y) = S.filter (fun y => y < x) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, hy⟩, hnot⟩ => ⟨hy, lt_of_le_of_ne (not_lt.1 hnot) hne⟩,
          fun ⟨hy, hlt⟩ => ⟨⟨hlt.ne, hy⟩, not_lt.2 hlt.le⟩⟩
      rw [h2]
      refine Finset.prod_congr rfl fun y hy => ?_
      have hlt : (y : ℚ) < (x : ℚ) := Nat.cast_lt.2 (Finset.mem_filter.1 hy).2
      rw [abs_of_neg (by linarith)]; ring
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, sq]
  congr 1
  -- Swap `x` and `y` in the second product
  have hswap : ∏ x ∈ S, ∏ y ∈ S.filter (fun y => y < x), ((x : ℚ) - (y : ℚ)) =
      ∏ y ∈ S, ∏ x ∈ S.filter (fun x => y < x), ((x : ℚ) - (y : ℚ)) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg Sigma.snd h
      simp only at h1 h2; subst h1; subst h2; rfl
    · rintro ⟨y, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp
      exact ⟨⟨x, y⟩, Finset.mem_sigma.2 ⟨hp.2.1, Finset.mem_filter.2 ⟨hp.1, hp.2.2⟩⟩, rfl⟩
  exact hswap.symm

private theorem prod_abs_range_erase (N x : ℕ) (hx : x < N) :
    ∏ y ∈ (range N).erase x, |(y : ℚ) - (x : ℚ)| =
      (x.factorial : ℚ) * ((N - 1 - x).factorial : ℚ) := by
  have hdisj : Disjoint (range x) (Ioo x N) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    have := Finset.mem_range.1 hy1; have := (Finset.mem_Ioo.1 hy2).1; omega
  have hunion : (range N).erase x = range x ∪ Ioo x N := by
    ext y; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]; omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      ← Finset.prod_range_reflect (fun k : ℕ => ((k + 1 : ℕ) : ℚ)) x]
    refine Finset.prod_congr rfl fun y hy => ?_
    have hy' := Finset.mem_range.1 hy
    have hlt : (y : ℚ) < (x : ℚ) := Nat.cast_lt.2 hy'
    rw [abs_of_neg (by linarith)]
    have hsub : x - 1 - y + 1 = x - y := by omega
    rw [hsub, Nat.cast_sub hy'.le]; ring
  · rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine (Finset.prod_bij (fun k _ => x + 1 + k) ?_ ?_ ?_ ?_).symm
    · intro k hk; rw [Finset.mem_Ioo]; have := Finset.mem_range.1 hk; omega
    · intro k₁ _ k₂ _ h; omega
    · intro y hy; obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hy
      exact ⟨y - x - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro k _
      have hpos : (0 : ℚ) < ((x + 1 + k : ℕ) : ℚ) - (x : ℚ) := by
        have : (x : ℚ) < ((x + 1 + k : ℕ) : ℚ) := Nat.cast_lt.2 (by omega)
        linarith
      rw [abs_of_pos hpos]; push_cast; ring

/-- Complementary-subsets Vandermonde-factorial identity in `{0, …, N - 1}`:
for any `S ⊆ range N`,
`setVand S * ∏_{y ∈ range N \ S} y! (N - 1 - y)! = setVand (range N \ S) * ∏_{u < N} u!`. -/
private theorem setVand_mul_prod_compl (N : ℕ) (S : Finset ℕ) (hS : S ⊆ range N) :
    setVand S * (∏ y ∈ range N \ S, (y.factorial : ℚ) * ((N - 1 - y).factorial : ℚ)) =
      setVand (range N \ S) * ∏ u ∈ range N, (u.factorial : ℚ) := by
  set T := range N \ S
  have hdisj : Disjoint S T := Finset.disjoint_sdiff
  have hunion : S ∪ T = range N := Finset.union_sdiff_of_subset hS
  have hfactor : ∀ A B : Finset ℕ, Disjoint A B → A ∪ B = range N →
      ∏ x ∈ A, ((x.factorial : ℚ) * ((N - 1 - x).factorial : ℚ)) =
        setVand A ^ 2 * ∏ x ∈ A, ∏ y ∈ B, |(y : ℚ) - (x : ℚ)| := by
    intro A B hAB hU
    have hA : ∀ x ∈ A, x < N := fun x hx => Finset.mem_range.1 (hU ▸ Finset.mem_union_left B hx)
    have h1 : ∏ x ∈ A, ((x.factorial : ℚ) * ((N - 1 - x).factorial : ℚ)) =
        ∏ x ∈ A, ∏ y ∈ (range N).erase x, |(y : ℚ) - (x : ℚ)| :=
      Finset.prod_congr rfl fun x hx => (prod_abs_range_erase N x (hA x hx)).symm
    rw [h1, setVand_sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have heq : (range N).erase x = A.erase x ∪ B := by
      ext y; simp only [Finset.mem_erase, Finset.mem_union, ← hU]
      constructor
      · rintro ⟨hne, hy | hy⟩
        · exact Or.inl ⟨hne, hy⟩
        · exact Or.inr hy
      · rintro (⟨hne, hy⟩ | hy)
        · exact ⟨hne, Or.inl hy⟩
        · exact ⟨fun h => Finset.disjoint_left.1 hAB hx (h ▸ hy), Or.inr hy⟩
    have hd : Disjoint (A.erase x) B := Finset.disjoint_of_subset_left (Finset.erase_subset x A) hAB
    rw [heq, Finset.prod_union hd]
  have h1 := hfactor S T hdisj hunion
  have h2 := hfactor T S hdisj.symm (by rw [Finset.union_comm, hunion])
  have hcross_eq : ∏ x ∈ S, ∏ y ∈ T, |(y : ℚ) - (x : ℚ)| =
      ∏ y ∈ T, ∏ x ∈ S, |(x : ℚ) - (y : ℚ)| := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun x _ => abs_sub_comm _ _
  have hcross_pos : (0 : ℚ) < ∏ x ∈ S, ∏ y ∈ T, |(y : ℚ) - (x : ℚ)| := by
    refine Finset.prod_pos fun x hx => Finset.prod_pos fun y hy => abs_pos.2 ?_
    have hne : y ≠ x := fun h => Finset.disjoint_left.1 hdisj hx (h ▸ hy)
    exact sub_ne_zero.2 fun h => hne (Nat.cast_injective h)
  set PS := ∏ x ∈ S, ((x.factorial : ℚ) * ((N - 1 - x).factorial : ℚ))
  set PT := ∏ y ∈ T, ((y.factorial : ℚ) * ((N - 1 - y).factorial : ℚ))
  have hratio : setVand S ^ 2 * PT = setVand T ^ 2 * PS := by
    have hmul : setVand S ^ 2 * PT * (∏ x ∈ S, ∏ y ∈ T, |(y : ℚ) - (x : ℚ)|) =
        setVand T ^ 2 * PS * (∏ x ∈ S, ∏ y ∈ T, |(y : ℚ) - (x : ℚ)|) := by
      calc setVand S ^ 2 * PT * (∏ x ∈ S, ∏ y ∈ T, |(y : ℚ) - (x : ℚ)|)
          = (setVand S ^ 2 * (∏ x ∈ S, ∏ y ∈ T, |(y : ℚ) - (x : ℚ)|)) * PT := by ring
        _ = PS * PT := by rw [← h1]
        _ = PT * PS := mul_comm PS PT
        _ = (setVand T ^ 2 * (∏ y ∈ T, ∏ x ∈ S, |(x : ℚ) - (y : ℚ)|)) * PS := by rw [h2]
        _ = setVand T ^ 2 * PS * (∏ x ∈ S, ∏ y ∈ T, |(y : ℚ) - (x : ℚ)|) := by
            rw [← hcross_eq]; ring
    exact mul_right_cancel₀ hcross_pos.ne' hmul
  have hPSPT : PS * PT = (∏ u ∈ range N, (u.factorial : ℚ)) ^ 2 := by
    change (∏ x ∈ S, _) * (∏ y ∈ T, _) = _
    rw [← Finset.prod_union hdisj, hunion, Finset.prod_mul_distrib,
      Finset.prod_range_reflect (fun u : ℕ => (u.factorial : ℚ)) N, sq]
  have hsq : (setVand S * PT) ^ 2 = (setVand T * ∏ u ∈ range N, (u.factorial : ℚ)) ^ 2 := by
    calc (setVand S * PT) ^ 2 = (setVand S ^ 2 * PT) * PT := by ring
      _ = (setVand T ^ 2 * PS) * PT := by rw [hratio]
      _ = setVand T ^ 2 * (PS * PT) := by ring
      _ = setVand T ^ 2 * (∏ u ∈ range N, (u.factorial : ℚ)) ^ 2 := by rw [hPSPT]
      _ = (setVand T * ∏ u ∈ range N, (u.factorial : ℚ)) ^ 2 := by ring
  have hLpos : (0 : ℚ) < setVand S * PT :=
    mul_pos (setVand_pos S) (Finset.prod_pos fun _ _ => mul_pos
      (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_pos.2 (Nat.factorial_pos _)))
  have hRpos : (0 : ℚ) < setVand T * ∏ u ∈ range N, (u.factorial : ℚ) :=
    mul_pos (setVand_pos T) (Finset.prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _))
  nlinarith

/-- Maya row-set `{γ.rowLen i + q - 1 - i | i < q}` and column-set `{q + j - γ.colLen j | j < q}`
partition `range (2 * q)` for every `γ` inside the `q × q` box. -/
private theorem maya_compl_eq (γ : YoungDiagram) {q : ℕ}
    (hrow : γ.rowLen 0 ≤ q) (hcol : γ.colLen 0 ≤ q) :
    range (2 * q) \ (univ : Finset (Fin q)).image (shiftedRowLen γ q) =
      (range q).image (fun j => q + j - γ.colLen j) := by
  set A := (univ : Finset (Fin q)).image (shiftedRowLen γ q)
  set C := (range q).image (fun j => q + j - γ.colLen j)
  have hA_sub : A ⊆ range (2 * q) := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range]; unfold shiftedRowLen
    have := γ.rowLen_anti 0 i.1 (Nat.zero_le _); omega
  have hC_sub : C ⊆ range (2 * q) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range] at hj ⊢; omega
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro u huA huC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 huA
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.1 huC
    rw [Finset.mem_range] at hj
    have hci : γ.colLen j ≤ q := (γ.colLen_anti 0 j (Nat.zero_le _)).trans hcol
    have heq' : γ.rowLen i.1 + γ.colLen j = i.1 + j + 1 := by
      unfold shiftedRowLen at hEq; omega
    by_cases hmem : (i.1, j) ∈ γ
    · have h1 : j < γ.rowLen i.1 := (YoungDiagram.mem_iff_lt_rowLen).1 hmem
      have h2 : i.1 < γ.colLen j := (YoungDiagram.mem_iff_lt_colLen).1 hmem
      omega
    · have h1 : γ.rowLen i.1 ≤ j := not_lt.1 fun h => hmem ((YoungDiagram.mem_iff_lt_rowLen).2 h)
      have h2 : γ.colLen j ≤ i.1 := not_lt.1 fun h => hmem ((YoungDiagram.mem_iff_lt_colLen).2 h)
      omega
  have hA_inj : Function.Injective (shiftedRowLen γ q) := fun i₁ i₂ h => by
    unfold shiftedRowLen at h
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · have := γ.rowLen_anti i₁.1 i₂.1 hlt.le; omega
    · exact Fin.ext heq
    · have := γ.rowLen_anti i₂.1 i₁.1 hgt.le; omega
  have hC_inj : Set.InjOn (fun j => q + j - γ.colLen j) (range q : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    dsimp only at h
    have hc1 : γ.colLen j₁ ≤ q := (γ.colLen_anti 0 j₁ (Nat.zero_le _)).trans hcol
    have hc2 : γ.colLen j₂ ≤ q := (γ.colLen_anti 0 j₂ (Nat.zero_le _)).trans hcol
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · have := γ.colLen_anti j₁ j₂ hlt.le; omega
    · exact heq
    · have := γ.colLen_anti j₂ j₁ hgt.le; omega
  have hcardA : A.card = q := by
    rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_fin]
  have hcardC : C.card = q := by
    rw [Finset.card_image_of_injOn hC_inj, Finset.card_range]
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro u hu
    exact Finset.mem_sdiff.2 ⟨hC_sub hu, fun huA => Finset.disjoint_left.1 hdisj huA hu⟩
  · rw [Finset.card_sdiff_of_subset hA_sub, Finset.card_range, hcardA, hcardC]; omega

private theorem setVand_mayaRows_eq (γ : YoungDiagram) (q : ℕ) :
    setVand ((univ : Finset (Fin q)).image (shiftedRowLen γ q)) =
      ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen γ q i - shiftedRowLen γ q j : ℕ) : ℚ) := by
  have hstrict : ∀ i j : Fin q, i < j → shiftedRowLen γ q j < shiftedRowLen γ q i := fun i j h => by
    unfold shiftedRowLen
    have := γ.rowLen_anti i.1 j.1 (Fin.lt_def.1 h).le
    have := Fin.lt_def.1 h; omega
  have hinj : Function.Injective (shiftedRowLen γ q) := fun i j h => by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd h (hstrict i j hlt).ne'
    · exact heq
    · exact absurd h (hstrict j i hgt).ne
  unfold setVand
  rw [Finset.prod_image (fun _ _ _ _ h => hinj h)]
  -- Match each `j : Fin q` with `i < j`
  have hinner : ∀ j : Fin q,
      ∏ u ∈ ((univ : Finset (Fin q)).image (shiftedRowLen γ q)).filter (fun u => shiftedRowLen γ q j < u),
        ((u : ℚ) - (shiftedRowLen γ q j : ℚ)) =
      ∏ i ∈ Iio j, ((shiftedRowLen γ q i - shiftedRowLen γ q j : ℕ) : ℚ) := by
    intro j
    refine (Finset.prod_bij (fun (i : Fin q) _ => shiftedRowLen γ q i) ?_ ?_ ?_ ?_).symm
    · intro i hi; exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩,
        hstrict i j (Finset.mem_Iio.1 hi)⟩
    · intro i₁ _ i₂ _ h; exact hinj h
    · intro u hu
      obtain ⟨hu_img, hlt⟩ := Finset.mem_filter.1 hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu_img
      have hij : i < j := by
        by_contra h
        rcases eq_or_lt_of_le (not_lt.1 h) with rfl | hji
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hstrict j i hji)
      exact ⟨i, Finset.mem_Iio.2 hij, rfl⟩
    · intro i hi
      exact Nat.cast_sub (R := ℚ) (hstrict i j (Finset.mem_Iio.1 hi)).le
  rw [Finset.prod_congr rfl fun j _ => hinner j, Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_Ioi] at hp ⊢
    exact hp
  · rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
    have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h
    simp only at h1 h2; subst h1; subst h2; rfl
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hp
    exact ⟨⟨j, i⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ j, Finset.mem_Iio.2 hp⟩, rfl⟩

/-- **Factorial hook-content ratio**:
for `γ.rowLen 0 = q`, `γ.colLen 0 < q`, and a legal horizontal removal `J` of `γ`,
`w(J, Z) * s_γ(1^q) / s_{γ \ J}(1^q) = ∏_{x ∈ J} (q + c(x)) / (q - c(x))`. -/
theorem sliceWeight_mul_schurPoly_ratio {q : ℕ} {γ : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hJ : IsLegalRemoval γ J) :
    (sliceWeight J (fullStrip γ) : ℝ) *
      (schurPoly γ (fun _ : Fin q => (1 : ℝ)) /
        schurPoly (removeDiag γ J) (fun _ : Fin q => (1 : ℝ))) =
      ∏ x ∈ J, (((q : ℝ) + (boxContent x : ℝ)) / ((q : ℝ) - (boxContent x : ℝ))) := by
  set Z := fullStrip γ
  set μ := removeDiag γ J
  have hJZ : J ⊆ Z := subset_fullStrip_of_isLegalRemoval hJ
  have hμle : μ ≤ γ := (isHorizStripOver_removeDiag hJ).1
  have hμrow : μ.rowLen 0 ≤ q := ((le_iff_rowLen_le _ _).1 hμle 0).trans hrow.le
  have hμcol : μ.colLen 0 < q := (Nat.lt_of_le_of_lt (by
    rw [← YoungAux.rowLen_eq_zero_iff]
    have h1 := (le_iff_rowLen_le _ _).1 hμle (γ.colLen 0)
    rw [(YoungAux.rowLen_eq_zero_iff _ _).2 le_rfl] at h1
    omega) hcol)
  have hμcol_j : ∀ j < q, μ.colLen j =
      if (γ.colLen j - 1, j) ∈ J then γ.colLen j - 1 else γ.colLen j := by
    intro j hj
    have hpos : 0 < γ.colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 (hrow ▸ hj))
    by_cases hmem : (γ.colLen j - 1, j) ∈ J
    · rw [ite_eq_left hmem]
      apply le_antisymm
      · by_contra hgt
        have hlt : γ.colLen j - 1 < μ.colLen j := by omega
        have hinμ : (γ.colLen j - 1, j) ∈ μ.cells :=
          (YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 hlt)
        rw [removeDiag_cells hJ] at hinμ
        exact (Finset.mem_sdiff.1 hinμ).2 hmem
      · by_cases h0 : γ.colLen j - 1 = 0
        · omega
        · have hprev : (γ.colLen j - 2, j) ∈ μ.cells := by
            rw [removeDiag_cells hJ, Finset.mem_sdiff]
            refine ⟨(YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 (by omega)), fun hJ' => ?_⟩
            have hsd := sdiff_removeDiag_cells hJ
            have hcol_eq : (γ.colLen j - 2, j) = (γ.colLen j - 1, j) :=
              (isHorizStripOver_removeDiag hJ).2 _ (hsd.symm ▸ hJ') _
                (hsd.symm ▸ hmem) rfl
            have := (Prod.mk.inj hcol_eq).1; omega
          have := (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hprev)
          omega
    · rw [ite_eq_right hmem]
      apply le_antisymm
      · by_contra hgt
        have hlt : γ.colLen j < μ.colLen j := by omega
        have hinμ : (γ.colLen j, j) ∈ μ := (YoungDiagram.mem_iff_lt_colLen).2 hlt
        have hinγ : (γ.colLen j, j) ∈ γ := hμle hinμ
        have := (YoungDiagram.mem_iff_lt_colLen).1 hinγ; omega
      · have hbot : (γ.colLen j - 1, j) ∈ μ.cells := by
          rw [removeDiag_cells hJ, Finset.mem_sdiff]
          exact ⟨(YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 (by omega)), hmem⟩
        have := (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hbot)
        omega
  -- Express `C(γ)` and `C(μ)` via `b : Z → ℕ` and `b' : Z → ℕ`
  let b : ℕ × ℕ → ℕ := fun x => ((q : ℤ) - 1 + boxContent x).toNat
  let b' : ℕ × ℕ → ℕ := fun x => if x ∈ J then b x + 1 else b x
  have hb_eq : ∀ x ∈ Z, (b x : ℤ) = (q : ℤ) - 1 + boxContent x ∧ b x + 1 < 2 * q := by
    intro x hx
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have h1 : 0 < γ.colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
    have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
    have hpos : (0 : ℤ) ≤ (q : ℤ) - 1 + boxContent (γ.colLen j - 1, j) := by
      simp only [boxContent]; omega
    have hval : (b (γ.colLen j - 1, j) : ℤ) = (q : ℤ) - 1 + boxContent (γ.colLen j - 1, j) :=
      Int.toNat_of_nonneg hpos
    refine ⟨hval, ?_⟩
    simp only [boxContent] at hval; omega
  have hb_inj : Set.InjOn b (Z : Set (ℕ × ℕ)) := fun x hx y hy h => by
    have h1 := (hb_eq x hx).1
    have h2 := (hb_eq y hy).1
    have hcast : (b x : ℤ) = (b y : ℤ) := congrArg Nat.cast h
    exact boxContent_injOn_fullStrip γ hx hy (by omega)
  have hCγ : (range q).image (fun j => q + j - γ.colLen j) = Z.image b := by
    ext u
    simp only [Finset.mem_image, Finset.mem_range, Z, fullStrip]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < γ.rowLen 0 := hrow.symm ▸ hj
      have h1 : 0 < γ.colLen j :=
        (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj')
      have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
      refine ⟨(γ.colLen j - 1, j), ⟨j, hj', rfl⟩, ?_⟩
      have hval := (hb_eq (γ.colLen j - 1, j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj', rfl⟩)).1
      simp only [boxContent] at hval; omega
    · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
      have h1 : 0 < γ.colLen j :=
        (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
      have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
      refine ⟨j, hrow ▸ hj, ?_⟩
      have hval := (hb_eq (γ.colLen j - 1, j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)).1
      simp only [boxContent] at hval; omega
  have hCμ : (range q).image (fun j => q + j - μ.colLen j) = Z.image b' := by
    ext u
    simp only [Finset.mem_image, Finset.mem_range, Z, fullStrip]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < γ.rowLen 0 := hrow.symm ▸ hj
      have h1 : 0 < γ.colLen j :=
        (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj')
      have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
      refine ⟨(γ.colLen j - 1, j), ⟨j, hj', rfl⟩, ?_⟩
      have hval := (hb_eq (γ.colLen j - 1, j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj', rfl⟩)).1
      simp only [boxContent] at hval
      rw [hμcol_j j hj]
      simp only [b']
      split_ifs <;> omega
    · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
      have h1 : 0 < γ.colLen j :=
        (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
      have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
      refine ⟨j, hrow ▸ hj, ?_⟩
      have hval := (hb_eq (γ.colLen j - 1, j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)).1
      simp only [boxContent] at hval
      rw [hμcol_j j (hrow ▸ hj)]
      simp only [b']
      split_ifs <;> omega
  have hb'_inj : Set.InjOn b' (Z : Set (ℕ × ℕ)) := by
    have hcard_eq : (Z.image b').card = Z.card := by
      rw [← hCμ, Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h => by
        have hc1 : μ.colLen j₁ ≤ q := (μ.colLen_anti 0 j₁ (Nat.zero_le _)).trans hμcol.le
        have hc2 : μ.colLen j₂ ≤ q := (μ.colLen_anti 0 j₂ (Nat.zero_le _)).trans hμcol.le
        rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
        · have := μ.colLen_anti j₁ j₂ hlt.le; omega
        · exact heq
        · have := μ.colLen_anti j₂ j₁ hgt.le; omega), Finset.card_range, card_fullStrip, hrow]
    exact Finset.injOn_of_card_image_eq hcard_eq
  -- Ratio of `setVand (Z.image b') / setVand (Z.image b) = sliceWeight J Z`
  have hV_ratio : setVand (Z.image b') = sliceWeight J Z * setVand (Z.image b) := by
    have hsq_eq : setVand (Z.image b') ^ 2 = sliceWeight J Z ^ 2 * setVand (Z.image b) ^ 2 := by
      rw [setVand_sq, setVand_sq,
        Finset.prod_image (fun x hx y hy h => hb'_inj hx hy h),
        Finset.prod_image (fun x hx y hy h => hb_inj hx hy h)]
      have hinner : ∀ (f : ℕ × ℕ → ℕ), Set.InjOn f (Z : Set (ℕ × ℕ)) →
          ∏ x ∈ Z, ∏ y ∈ (Z.image f).erase (f x), |(y : ℚ) - (f x : ℚ)| =
            ∏ x ∈ Z, ∏ y ∈ Z.erase x, |(f y : ℚ) - (f x : ℚ)| := by
        intro f hf
        refine Finset.prod_congr rfl fun x hx => ?_
        have himg : (Z.image f).erase (f x) = (Z.erase x).image f := by
          ext u; simp only [Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨hne, y, hy, rfl⟩; exact ⟨y, ⟨fun h => hne (h ▸ rfl), hy⟩, rfl⟩
          · rintro ⟨y, ⟨hne, hy⟩, rfl⟩; exact ⟨fun h => hne (hf hy hx h), y, hy, rfl⟩
        rw [himg, Finset.prod_image (fun y₁ hy₁ y₂ hy₂ h =>
          hf (Finset.mem_erase.1 hy₁).2 (Finset.mem_erase.1 hy₂).2 h)]
      rw [hinner b' hb'_inj, hinner b hb_inj]
      -- Split `x ∈ Z` into `J` and `Z \ J`, and `y ∈ Z.erase x` into `J` and `Z \ J`
      have hsplit2 : ∀ (f : ℕ × ℕ → ℕ),
          ∏ x ∈ Z, ∏ y ∈ Z.erase x, |(f y : ℚ) - (f x : ℚ)| =
            (∏ x ∈ J, ∏ y ∈ J.erase x, |(f y : ℚ) - (f x : ℚ)|) *
            (∏ x ∈ Z \ J, ∏ y ∈ (Z \ J).erase x, |(f y : ℚ) - (f x : ℚ)|) *
            (∏ x ∈ J, ∏ y ∈ Z \ J, |(f y : ℚ) - (f x : ℚ)|) ^ 2 := by
        intro f
        rw [← Finset.prod_sdiff hJZ, mul_comm (∏ x ∈ Z \ J, _)]
        have hJ_split : ∀ x ∈ J,
            ∏ y ∈ Z.erase x, |(f y : ℚ) - (f x : ℚ)| =
              (∏ y ∈ J.erase x, |(f y : ℚ) - (f x : ℚ)|) *
              (∏ y ∈ Z \ J, |(f y : ℚ) - (f x : ℚ)|) := by
          intro x hx
          have heq : Z.erase x = J.erase x ∪ (Z \ J) := by
            ext y; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hne, hyZ⟩; by_cases hyJ : y ∈ J
              · exact Or.inl ⟨hne, hyJ⟩
              · exact Or.inr ⟨hyZ, hyJ⟩
            · rintro (⟨hne, hyJ⟩ | ⟨hyZ, hyJ⟩)
              · exact ⟨hne, hJZ hyJ⟩
              · exact ⟨fun h => hyJ (h ▸ hx), hyZ⟩
          have hd : Disjoint (J.erase x) (Z \ J) :=
            Finset.disjoint_of_subset_left (Finset.erase_subset _ _) Finset.disjoint_sdiff
          rw [heq, Finset.prod_union hd]
        have hZJ_split : ∀ x ∈ Z \ J,
            ∏ y ∈ Z.erase x, |(f y : ℚ) - (f x : ℚ)| =
              (∏ y ∈ (Z \ J).erase x, |(f y : ℚ) - (f x : ℚ)|) *
              (∏ y ∈ J, |(f y : ℚ) - (f x : ℚ)|) := by
          intro x hx
          have hxJ : x ∉ J := (Finset.mem_sdiff.1 hx).2
          have heq : Z.erase x = (Z \ J).erase x ∪ J := by
            ext y; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hne, hyZ⟩; by_cases hyJ : y ∈ J
              · exact Or.inr hyJ
              · exact Or.inl ⟨hne, hyZ, hyJ⟩
            · rintro (⟨hne, hyZ, _⟩ | hyJ)
              · exact ⟨hne, hyZ⟩
              · exact ⟨fun h => hxJ (h ▸ hyJ), hJZ hyJ⟩
          have hd : Disjoint ((Z \ J).erase x) J :=
            Finset.disjoint_of_subset_left (Finset.erase_subset _ _) Finset.disjoint_sdiff.symm
          rw [heq, Finset.prod_union hd]
        rw [Finset.prod_congr rfl hJ_split, Finset.prod_congr rfl hZJ_split,
          Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hcomm : ∏ x ∈ Z \ J, ∏ y ∈ J, |(f y : ℚ) - (f x : ℚ)| =
            ∏ x ∈ J, ∏ y ∈ Z \ J, |(f y : ℚ) - (f x : ℚ)| := by
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => abs_sub_comm _ _
        rw [hcomm]; ring
      rw [hsplit2 b', hsplit2 b]
      have hJJ : ∏ x ∈ J, ∏ y ∈ J.erase x, |(b' y : ℚ) - (b' x : ℚ)| =
          ∏ x ∈ J, ∏ y ∈ J.erase x, |(b y : ℚ) - (b x : ℚ)| := by
        refine Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun y hy => ?_
        have hyJ := (Finset.mem_erase.1 hy).2
        simp only [b', hx, hyJ, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        congr 1; ring
      have hZZ : ∏ x ∈ Z \ J, ∏ y ∈ (Z \ J).erase x, |(b' y : ℚ) - (b' x : ℚ)| =
          ∏ x ∈ Z \ J, ∏ y ∈ (Z \ J).erase x, |(b y : ℚ) - (b x : ℚ)| := by
        refine Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun y hy => ?_
        have hxJ := (Finset.mem_sdiff.1 hx).2
        have hyJ := (Finset.mem_sdiff.1 (Finset.mem_erase.1 hy).2).2
        simp only [b', hxJ, hyJ, ↓reduceIte]
      have hcross : ∏ x ∈ J, ∏ y ∈ Z \ J, |(b' y : ℚ) - (b' x : ℚ)| =
          sliceWeight J Z * ∏ x ∈ J, ∏ y ∈ Z \ J, |(b y : ℚ) - (b x : ℚ)| := by
        unfold sliceWeight
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun y hy => ?_
        have hxZ := hJZ hx
        have hyZ := (Finset.mem_sdiff.1 hy).1
        have hyJ := (Finset.mem_sdiff.1 hy).2
        simp only [b', hx, hyJ, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hbx := (hb_eq x hxZ).1
        have hby := (hb_eq y hyZ).1
        set d : ℤ := boxContent x - boxContent y
        have hd_eq : (b x : ℚ) - (b y : ℚ) = (d : ℚ) := by
          have : (b x : ℤ) - (b y : ℤ) = d := by omega
          exact_mod_cast this
        have hc_eq : (boxContent x : ℚ) - (boxContent y : ℚ) = (d : ℚ) := by
          simp [d]
        have hd_ne : d ≠ 0 := sub_ne_zero.2 fun h =>
          hyJ ((boxContent_injOn_fullStrip γ hxZ hyZ h) ▸ hx)
        have hleft : |(b y : ℚ) - ((b x : ℚ) + 1)| = |((d + 1 : ℤ) : ℚ)| := by
          have : (b y : ℚ) - ((b x : ℚ) + 1) = -((d + 1 : ℤ) : ℚ) := by push_cast; linarith
          rw [this, abs_neg]
        have hright : |(b y : ℚ) - (b x : ℚ)| = |(d : ℚ)| := by
          have : (b y : ℚ) - (b x : ℚ) = -(d : ℚ) := by linarith
          rw [this, abs_neg]
        rw [hleft, hright, hc_eq]
        have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd_ne
        have hfrac : (1 + 1 / (d : ℚ)) * |(d : ℚ)| = |((d + 1 : ℤ) : ℚ)| := by
          rcases lt_or_gt_of_ne hd_ne with hlt | hgt
          · have h1 : (d : ℚ) < 0 := Int.cast_lt_zero.2 hlt
            have h2 : ((d + 1 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast (by omega : d + 1 ≤ 0)
            rw [abs_of_neg h1, abs_of_nonpos h2]; push_cast; field_simp
          · have h1 : (0 : ℚ) < (d : ℚ) := Int.cast_pos.2 hgt
            have h2 : (0 : ℚ) ≤ ((d + 1 : ℤ) : ℚ) := by exact_mod_cast (by omega : 0 ≤ d + 1)
            rw [abs_of_pos h1, abs_of_nonneg h2]; push_cast; field_simp
        exact hfrac.symm
      rw [hJJ, hZZ, hcross]; ring
    have hsw_nn : (0 : ℚ) ≤ sliceWeight J Z := by
      refine Finset.prod_nonneg fun x hx => Finset.prod_nonneg fun y hy => ?_
      have hxZ := hJZ hx
      have hyZ := (Finset.mem_sdiff.1 hy).1
      have hyJ := (Finset.mem_sdiff.1 hy).2
      set d : ℤ := boxContent x - boxContent y
      have hd : d ≠ 0 := sub_ne_zero.2 fun h => hyJ ((boxContent_injOn_fullStrip γ hxZ hyZ h) ▸ hx)
      have hcast : (d : ℚ) = (boxContent x : ℚ) - (boxContent y : ℚ) := by simp [d]
      rw [← hcast]
      have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd
      have h1 : (1 : ℚ) + 1 / (d : ℚ) = ((d + 1 : ℤ) : ℚ) / (d : ℚ) := by push_cast; field_simp
      rw [h1]
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · exact div_nonneg_of_nonpos (by exact_mod_cast (by omega : d + 1 ≤ 0)) (by exact_mod_cast hlt.le)
      · exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ d + 1)) (by exact_mod_cast hgt.le)
    have hLpos := setVand_pos (Z.image b')
    have hRnn : (0 : ℚ) ≤ sliceWeight J Z * setVand (Z.image b) :=
      mul_nonneg hsw_nn (setVand_pos _).le
    nlinarith
  -- Ratio of factorial products `P(Z.image b') / P(Z.image b)`
  have hP_ratio :
      (∏ u ∈ Z.image b', ((u.factorial : ℚ) * ((2 * q - 1 - u).factorial : ℚ))) *
        (∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) =
      (∏ u ∈ Z.image b, ((u.factorial : ℚ) * ((2 * q - 1 - u).factorial : ℚ))) *
        (∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) := by
    rw [Finset.prod_image (fun x hx y hy h => hb'_inj hx hy h),
      Finset.prod_image (fun x hx y hy h => hb_inj hx hy h),
      ← Finset.prod_sdiff hJZ, ← Finset.prod_sdiff hJZ]
    have hZJ_eq : ∏ x ∈ Z \ J, ((b' x).factorial : ℚ) * ((2 * q - 1 - b' x).factorial : ℚ) =
        ∏ x ∈ Z \ J, ((b x).factorial : ℚ) * ((2 * q - 1 - b x).factorial : ℚ) :=
      Finset.prod_congr rfl fun x hx => by simp [b', (Finset.mem_sdiff.1 hx).2]
    rw [hZJ_eq, mul_assoc, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [b', hx, ↓reduceIte]
    have hbx := hb_eq x (hJZ hx)
    have hsub : 2 * q - 1 - b x = (2 * q - 1 - (b x + 1)) + 1 := by omega
    rw [Nat.factorial_succ (b x), hsub, Nat.factorial_succ (2 * q - 1 - (b x + 1))]
    have h1 : ((b x + 1 : ℕ) : ℚ) = (q : ℚ) + (boxContent x : ℚ) := by
      have : ((b x : ℤ) + 1) = (q : ℤ) + boxContent x := by omega
      exact_mod_cast this
    have h2 : ((2 * q - 1 - (b x + 1) + 1 : ℕ) : ℚ) = (q : ℚ) - (boxContent x : ℚ) := by
      have : ((2 * q - 1 - (b x + 1) + 1 : ℕ) : ℤ) = (q : ℤ) - boxContent x := by omega
      exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_mul, h1, h2]
    ring
  -- Put everything together via `setVand_mul_prod_compl` and `schurPoly_ones_mul_prod`
  have hAγ_sub : (univ : Finset (Fin q)).image (shiftedRowLen γ q) ⊆ range (2 * q) := by
    intro u hu; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range]; unfold shiftedRowLen
    have := γ.rowLen_anti 0 i.1 (Nat.zero_le _); omega
  have hAμ_sub : (univ : Finset (Fin q)).image (shiftedRowLen μ q) ⊆ range (2 * q) := by
    intro u hu; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range]; unfold shiftedRowLen
    have := μ.rowLen_anti 0 i.1 (Nat.zero_le _); omega
  have hMγ := setVand_mul_prod_compl (2 * q) _ hAγ_sub
  rw [maya_compl_eq γ hrow.le hcol.le, hCγ, setVand_mayaRows_eq] at hMγ
  have hMμ := setVand_mul_prod_compl (2 * q) _ hAμ_sub
  rw [maya_compl_eq μ hμrow hμcol.le, hCμ, setVand_mayaRows_eq] at hMμ
  set Vγ : ℚ := ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen γ q i - shiftedRowLen γ q j : ℕ) : ℚ)
  set Vμ : ℚ := ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen μ q i - shiftedRowLen μ q j : ℕ) : ℚ)
  set Pγ : ℚ := ∏ u ∈ Z.image b, ((u.factorial : ℚ) * ((2 * q - 1 - u).factorial : ℚ))
  set Pμ : ℚ := ∏ u ∈ Z.image b', ((u.factorial : ℚ) * ((2 * q - 1 - u).factorial : ℚ))
  set U : ℚ := ∏ u ∈ range (2 * q), (u.factorial : ℚ)
  have hUpos : (0 : ℚ) < U := Finset.prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)
  have hPγ_pos : (0 : ℚ) < Pγ := Finset.prod_pos fun _ _ =>
    mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hVμ_pos : (0 : ℚ) < Vμ := by
    change (0 : ℚ) < ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen μ q i - shiftedRowLen μ q j : ℕ) : ℚ)
    rw [← setVand_mayaRows_eq μ q]; exact setVand_pos _
  -- From `Vγ * Pγ = setVand (Z.image b) * U` and `Vμ * Pμ = setVand (Z.image b') * U = sliceWeight * setVand (Z.image b) * U`:
  have hQ_id : sliceWeight J Z * Vγ * (∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) =
      Vμ * (∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) := by
    have h1 : sliceWeight J Z * (Vγ * Pγ) = Vμ * Pμ := by
      rw [hMγ, hMμ, hV_ratio]; ring
    have h2 : (sliceWeight J Z * Vγ * ∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) * Pγ =
        (Vμ * ∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) * Pγ := by
      calc (sliceWeight J Z * Vγ * ∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) * Pγ
          = (sliceWeight J Z * (Vγ * Pγ)) * ∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ)) := by ring
        _ = (Vμ * Pμ) * ∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ)) := by rw [h1]
        _ = Vμ * (Pμ * ∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) := by ring
        _ = Vμ * (Pγ * ∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) := by rw [hP_ratio]
        _ = (Vμ * ∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) * Pγ := by ring
    exact mul_right_cancel₀ hPγ_pos.ne' h2
  -- Cast `hQ_id` to `ℝ` and use `schurPoly_ones_mul_prod`
  have hWγ := schurPoly_ones_mul_prod γ hcol.le
  have hWμ := schurPoly_ones_mul_prod μ hμcol.le
  set Vbot : ℝ := ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen ⊥ q i - shiftedRowLen ⊥ q j : ℕ) : ℝ)
  have hVbot_pos : (0 : ℝ) < Vbot := by
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => Nat.cast_pos.2 ?_
    have hlt := Fin.lt_def.1 (Finset.mem_Ioi.1 hj)
    simp only [shiftedRowLen, YoungAux.rowLen_bot, zero_add]; omega
  have hR_id : (sliceWeight J Z : ℝ) * (Vγ : ℝ) * (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ))) =
      (Vμ : ℝ) * (∏ x ∈ J, ((q : ℝ) + (boxContent x : ℝ))) := by
    have := congrArg (fun r : ℚ => (r : ℝ)) hQ_id
    simpa [Vγ, Vμ] using this
  have hVγ_eq : (Vγ : ℝ) = schurPoly γ (fun _ : Fin q => (1 : ℝ)) * Vbot := by
    have : (Vγ : ℝ) = ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen γ q i - shiftedRowLen γ q j : ℕ) : ℝ) := by
      simp [Vγ]
    rw [this, ← hWγ]
  have hVμ_eq : (Vμ : ℝ) = schurPoly μ (fun _ : Fin q => (1 : ℝ)) * Vbot := by
    have : (Vμ : ℝ) = ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen μ q i - shiftedRowLen μ q j : ℕ) : ℝ) := by
      simp [Vμ]
    rw [this, ← hWμ]
  have hSμ_pos : (0 : ℝ) < schurPoly μ (fun _ : Fin q => (1 : ℝ)) := by
    have hVμR : (0 : ℝ) < (Vμ : ℝ) := by exact_mod_cast hVμ_pos
    rw [hVμ_eq] at hVμR
    exact pos_of_mul_pos_left hVμR hVbot_pos.le
  have hden_pos : (0 : ℝ) < ∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ)) := by
    refine Finset.prod_pos fun x hx => ?_
    have hbx := hb_eq x (hJZ hx)
    have : (0 : ℤ) < (q : ℤ) - boxContent x := by omega
    exact_mod_cast this
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_div_iff hSμ_pos.ne' hden_pos.ne']
  rw [hVγ_eq, hVμ_eq] at hR_id
  refine mul_right_cancel₀ hVbot_pos.ne' ?_
  linarith

/-- **Specht-dimension hook-content ratio**:
for `γ.rowLen 0 = q`, `γ.colLen 0 < q`, and a legal horizontal removal `J` of `γ`,
`w(J, Z) * hookDimQ γ / (|γ|^{\underline{|J|}} * hookDimQ (removeDiag γ J)) = ∏_{x ∈ J} (q - c(x))⁻¹`. -/
theorem sliceWeight_mul_hookDimQ_ratio {q : ℕ} {γ : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hJ : IsLegalRemoval γ J) :
    sliceWeight J (fullStrip γ) *
      (hookDimQ γ / (((γ.card.descFactorial J.card : ℕ) : ℚ) * hookDimQ (removeDiag γ J))) =
      ∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))⁻¹ := by
  set Z := fullStrip γ
  set μ := removeDiag γ J
  have hJZ : J ⊆ Z := subset_fullStrip_of_isLegalRemoval hJ
  have hμle : μ ≤ γ := (isHorizStripOver_removeDiag hJ).1
  have hμcol : μ.colLen 0 < q := Nat.lt_of_le_of_lt (by
    rw [← YoungAux.rowLen_eq_zero_iff]
    have h1 := (le_iff_rowLen_le _ _).1 hμle (γ.colLen 0)
    rw [(YoungAux.rowLen_eq_zero_iff _ _).2 le_rfl] at h1; omega) hcol
  have hS := sliceWeight_mul_schurPoly_ratio hrow hcol hJ
  have hHCγ := schurPoly_ones_eq_hookContent γ hcol.le
  have hHCμ := schurPoly_ones_eq_hookContent μ hμcol.le
  have hHγ : (0 : ℝ) < ∏ c ∈ γ.cells, (hookLength γ c : ℝ) := prod_hookLength_pos γ
  have hHμ : (0 : ℝ) < ∏ c ∈ μ.cells, (hookLength μ c : ℝ) := prod_hookLength_pos μ
  have hcard : μ.card + J.card = γ.card := removeDiag_card hJ
  have hJle : J.card ≤ γ.card := by omega
  have hfact : ((γ.card.factorial : ℝ)) = ((μ.card.factorial : ℝ)) * ((γ.card.descFactorial J.card : ℕ) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial hJle
    rw [show γ.card - J.card = μ.card by omega] at h
    exact_mod_cast h.symm
  have hSγ : schurPoly γ (fun _ : Fin q => (1 : ℝ)) =
      (hookDimQ γ : ℝ) / (γ.card.factorial : ℝ) * ∏ c ∈ γ.cells, ((q : ℝ) + (boxContent c : ℝ)) := by
    have hh : (hookDimQ γ : ℝ) = (γ.card.factorial : ℝ) / ∏ c ∈ γ.cells, (hookLength γ c : ℝ) := by
      simp [hookDimQ]
    rw [hh, div_div_cancel_left' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
      inv_mul_eq_div, eq_div_iff hHγ.ne', hHCγ]
  have hSμ : schurPoly μ (fun _ : Fin q => (1 : ℝ)) =
      (hookDimQ μ : ℝ) / (μ.card.factorial : ℝ) * ∏ c ∈ μ.cells, ((q : ℝ) + (boxContent c : ℝ)) := by
    have hh : (hookDimQ μ : ℝ) = (μ.card.factorial : ℝ) / ∏ c ∈ μ.cells, (hookLength μ c : ℝ) := by
      simp [hookDimQ]
    rw [hh, div_div_cancel_left' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
      inv_mul_eq_div, eq_div_iff hHμ.ne', hHCμ]
  have hCsplit : ∏ c ∈ γ.cells, ((q : ℝ) + (boxContent c : ℝ)) =
      (∏ c ∈ J, ((q : ℝ) + (boxContent c : ℝ))) * ∏ c ∈ μ.cells, ((q : ℝ) + (boxContent c : ℝ)) := by
    have hsub : μ.cells ⊆ γ.cells := YoungDiagram.cells_subset_iff.2 hμle
    rw [← Finset.prod_sdiff hsub, sdiff_removeDiag_cells hJ]
  have hCμ_pos : (0 : ℝ) < ∏ c ∈ μ.cells, ((q : ℝ) + (boxContent c : ℝ)) := by
    refine Finset.prod_pos fun c hc => ?_
    have h1 : c.1 < μ.colLen c.2 := (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hc)
    have h2 : μ.colLen c.2 ≤ μ.colLen 0 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
    have : (0 : ℤ) < (q : ℤ) + boxContent c := by simp [boxContent]; omega
    exact_mod_cast this
  have hCJ_pos : (0 : ℝ) < ∏ c ∈ J, ((q : ℝ) + (boxContent c : ℝ)) := by
    refine Finset.prod_pos fun c hc => ?_
    have hcγ : c ∈ γ.cells := by
      have := sdiff_removeDiag_cells hJ; exact (Finset.mem_sdiff.1 (this.symm ▸ hc)).1
    have h1 : c.1 < γ.colLen c.2 := (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hcγ)
    have h2 : γ.colLen c.2 ≤ γ.colLen 0 := γ.colLen_anti 0 c.2 (Nat.zero_le _)
    have : (0 : ℤ) < (q : ℤ) + boxContent c := by simp [boxContent]; omega
    exact_mod_cast this
  have hhdμ_pos : (0 : ℝ) < (hookDimQ μ : ℝ) := by
    have hh : (hookDimQ μ : ℝ) = (μ.card.factorial : ℝ) / ∏ c ∈ μ.cells, (hookLength μ c : ℝ) := by
      simp [hookDimQ]
    rw [hh]; exact div_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) hHμ
  have hdesc_pos : (0 : ℝ) < ((γ.card.descFactorial J.card : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 hJle)
  have hratioR : (sliceWeight J Z : ℝ) *
      ((hookDimQ γ : ℝ) / (((γ.card.descFactorial J.card : ℕ) : ℝ) * (hookDimQ μ : ℝ))) =
      ∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ))⁻¹ := by
    rw [hSγ, hSμ, hCsplit, hfact] at hS
    have hmf : (μ.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hdiv : ((hookDimQ γ : ℝ) / ((μ.card.factorial : ℝ) * ((γ.card.descFactorial J.card : ℕ) : ℝ)) *
          ((∏ c ∈ J, ((q : ℝ) + (boxContent c : ℝ))) * ∏ c ∈ μ.cells, ((q : ℝ) + (boxContent c : ℝ)))) /
        ((hookDimQ μ : ℝ) / (μ.card.factorial : ℝ) * ∏ c ∈ μ.cells, ((q : ℝ) + (boxContent c : ℝ))) =
        ((hookDimQ γ : ℝ) / (((γ.card.descFactorial J.card : ℕ) : ℝ) * (hookDimQ μ : ℝ))) *
          ∏ c ∈ J, ((q : ℝ) + (boxContent c : ℝ)) := by
      field_simp [hmf, hCμ_pos.ne', hhdμ_pos.ne', hdesc_pos.ne']
    rw [hdiv, ← mul_assoc, Finset.prod_div_distrib] at hS
    rw [div_eq_mul_inv (∏ x ∈ J, _), ← Finset.prod_inv_distrib] at hS
    exact mul_right_cancel₀ hCJ_pos.ne' (by linarith)
  have hcast : ((sliceWeight J Z *
      (hookDimQ γ / (((γ.card.descFactorial J.card : ℕ) : ℚ) * hookDimQ μ)) : ℚ) : ℝ) =
      ((∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))⁻¹ : ℚ) : ℝ) := by
    simpa using hratioR
  exact Rat.cast_injective hcast

/-! ### Dual sector bijection (`compDiag γ s q ↔ IsLegalRemoval γ S`) -/

theorem rowLen_le_card (γ : YoungDiagram) (k : ℕ) : γ.rowLen k ≤ γ.card := by
  have h1 := γ.rowLen_anti 0 k (Nat.zero_le _)
  have h2 : γ.rowLen 0 ≤ γ.card := by
    rw [YoungDiagram.card]
    have : (range (γ.rowLen 0)).image (fun j => (0, j)) ⊆ γ.cells := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact (YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_rowLen).2 (Finset.mem_range.1 hj))
    calc γ.rowLen 0 = ((range (γ.rowLen 0)).image (fun j => (0, j))).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
      _ ≤ γ.cells.card := Finset.card_le_card this
  omega

/-- The row lengths of the dual horizontal `q`-strip `ν / compDiag γ s q` for `S`. -/
@[expose] noncomputable def dualStripRows (γ : YoungDiagram) (s q : ℕ)
    (S : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  if i < q then (if i = 0 then s + (q - S.card) else s - (removeDiag γ S).rowLen (q - 1 - i))
  else 0

theorem dualStripRows_antitone (γ : YoungDiagram) (s q : ℕ) (S : Finset (ℕ × ℕ)) :
    Antitone (dualStripRows γ s q S) := by
  intro i j hij
  unfold dualStripRows
  by_cases hj : j < q
  · have hi : i < q := lt_of_le_of_lt hij hj
    rw [ite_eq_left hi, ite_eq_left hj]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; exact le_rfl
      · simp only [↓reduceIte, hj0]; omega
    · have hj0 : j ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceIte]
      have := (removeDiag γ S).rowLen_anti (q - 1 - j) (q - 1 - i) (by omega)
      omega
  · rw [ite_eq_right hj]; exact Nat.zero_le _

/-- The dual horizontal `q`-strip addition `ν / compDiag γ s q` corresponding to a legal horizontal
removal `S` of `γ` (with `γ.card = s`, `γ.colLen 0 < q`, `γ.rowLen 0 ≤ q`). -/
@[expose] noncomputable def dualStripDiag (γ : YoungDiagram) (s q : ℕ)
    (S : Finset (ℕ × ℕ)) : YoungDiagram :=
  YoungAux.ofRowFun (dualStripRows γ s q S) (dualStripRows_antitone γ s q S) q
    (by simp [dualStripRows])

theorem dualStripDiag_rowLen (γ : YoungDiagram) (s q : ℕ) (S : Finset (ℕ × ℕ)) (i : ℕ) :
    (dualStripDiag γ s q S).rowLen i =
      if i < q then (if i = 0 then s + (q - S.card) else s - (removeDiag γ S).rowLen (q - 1 - i))
      else 0 :=
  YoungAux.rowLen_ofRowFun _ _ _ _ i

theorem dualStripDiag_colLen_le (γ : YoungDiagram) (s q : ℕ) (S : Finset (ℕ × ℕ)) :
    (dualStripDiag γ s q S).colLen 0 ≤ q := by
  rw [← YoungAux.rowLen_eq_zero_iff, dualStripDiag_rowLen]
  simp

theorem dualStripDiag_isHorizStripOver {γ : YoungDiagram} {s q : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : γ.card = s) (hcol : γ.colLen 0 < q) (_hrow : γ.rowLen 0 ≤ q) (hS : IsLegalRemoval γ S) :
    IsHorizStripOver (compDiag γ s q) (dualStripDiag γ s q S) := by
  have hhor' := (isHorizStripOver_iff_rowLen (removeDiag γ S) γ).1 (isHorizStripOver_removeDiag hS)
  have hγs : ∀ k, γ.rowLen k ≤ s := fun k => hs ▸ rowLen_le_card γ k
  rw [isHorizStripOver_iff_rowLen]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [compDiag_rowLen, compRows, dualStripDiag_rowLen]
    by_cases hi : i < q
    · simp only [hi, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : γ.rowLen (q - 1) = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
        simp [h0]
      · simp only [hi0, ↓reduceIte]
        have := hhor'.1 (q - 1 - i); omega
    · simp [hi]
  · rw [compDiag_rowLen, compRows, dualStripDiag_rowLen]
    by_cases hi1 : i + 1 < q
    · have hi : i < q := by omega
      simp only [hi1, hi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : γ.rowLen (q - 1) = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
        rw [Nat.sub_zero, h0, Nat.sub_zero]; omega
      · have hstep := hhor'.2 (q - 1 - (i + 1))
        have hidx : q - 1 - (i + 1) + 1 = q - 1 - i := by omega
        rw [hidx] at hstep
        have := hγs (q - 1 - i); omega
    · simp [hi1]

theorem dualStripDiag_sdiff {γ : YoungDiagram} {s q : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : γ.card = s) (hcol : γ.colLen 0 < q) (hrow : γ.rowLen 0 ≤ q) (hS : IsLegalRemoval γ S) :
    (dualStripDiag γ s q S).cells \ (compDiag γ s q).cells =
      (range (q - S.card)).image (fun k => ((0 : ℕ), s + k)) ∪
        S.image (fun x => (q - 1 - x.1, s - 1 - x.2)) := by
  have hhor' := (isHorizStripOver_iff_rowLen (removeDiag γ S) γ).1 (isHorizStripOver_removeDiag hS)
  have hγs : ∀ k, γ.rowLen k ≤ s := fun k => hs ▸ rowLen_le_card γ k
  have hSq : S.card ≤ q := (card_le_rowLen_of_isLegalRemoval hS).trans hrow
  have hγlast : γ.rowLen (q - 1) = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
  have hSmem : ∀ x, x ∈ S ↔ x.2 < γ.rowLen x.1 ∧ (removeDiag γ S).rowLen x.1 ≤ x.2 := fun x => by
    have hsd := sdiff_removeDiag_cells hS
    constructor
    · intro hx
      have hx' : x ∈ γ.cells \ (removeDiag γ S).cells := hsd.symm ▸ hx
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt] at hx'
      exact hx'
    · intro hx
      have hx' : x ∈ γ.cells \ (removeDiag γ S).cells := by
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
          YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
        exact hx
      exact hsd ▸ hx'
  ext ⟨i, j⟩
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    dualStripDiag_rowLen, compDiag_rowLen, compRows, Finset.mem_union, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hiq : i < q := by by_contra hc; simp [hc] at h1
    simp only [hiq, ↓reduceIte] at h1 h2
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Nat.sub_zero, hγlast] at h1 h2
      exact Or.inl ⟨j - s, by omega, rfl, by omega⟩
    · simp only [hi0, ↓reduceIte] at h1 h2
      have hlen := hγs (q - 1 - i)
      have hlen' := hhor'.1 (q - 1 - i)
      refine Or.inr ⟨(q - 1 - i, s - 1 - j), (hSmem (q - 1 - i, s - 1 - j)).2 ⟨by dsimp; omega, by dsimp; omega⟩,
        by omega, by omega⟩
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨x, hxS, rfl, rfl⟩)
    · have hq0 : 0 < q := by omega
      simp [hq0, hγlast]; omega
    · obtain ⟨hx1, hx2⟩ := (hSmem x).1 hxS
      have hxi : x.1 < γ.colLen 0 := by
        by_contra hc
        have : γ.rowLen x.1 = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
        omega
      have hlen := hγs x.1
      have hlen' := hhor'.1 x.1
      have hiq : q - 1 - x.1 < q := by omega
      have hi0 : q - 1 - x.1 ≠ 0 := by omega
      have hinv : q - 1 - (q - 1 - x.1) = x.1 := by omega
      simp only [hiq, hi0, ↓reduceIte, hinv]
      omega

theorem dualStripDiag_card_sdiff {γ : YoungDiagram} {s q : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : γ.card = s) (hcol : γ.colLen 0 < q) (hrow : γ.rowLen 0 ≤ q) (hS : IsLegalRemoval γ S) :
    ((dualStripDiag γ s q S).cells \ (compDiag γ s q).cells).card = q := by
  have hSq : S.card ≤ q := (card_le_rowLen_of_isLegalRemoval hS).trans hrow
  have hSmem : ∀ x ∈ S, x.1 < q - 1 ∧ x.2 < s := by
    intro x hx
    have hxγ : x ∈ γ.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hS).symm ▸ hx)).1
    have h1 : x.1 < γ.colLen 0 :=
      lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hxγ))
        (γ.colLen_anti 0 x.2 (Nat.zero_le _))
    have h2 : x.2 < γ.rowLen 0 :=
      lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).1 ((YoungDiagram.mem_cells _).1 hxγ))
        (γ.rowLen_anti 0 x.1 (Nat.zero_le _))
    have h3 : γ.rowLen 0 ≤ s := hs ▸ rowLen_le_card γ 0
    omega
  rw [dualStripDiag_sdiff hs hcol hrow hS]
  have hdisj : Disjoint ((range (q - S.card)).image (fun k => ((0 : ℕ), s + k)))
      (S.image (fun x => (q - 1 - x.1, s - 1 - x.2))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy1
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.1 hy2
    have := (Prod.mk.inj heq).1; have := (hSmem x hx).1; omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by have := (Prod.mk.inj h).2; omega),
    Finset.card_range, Finset.card_image_of_injOn (fun x hx y hy h => by
      have hx' := hSmem x hx; have hy' := hSmem y hy
      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
      exact Prod.ext (by omega) (by omega))]
  omega

/-- The inverse map: from a dual horizontal `q`-strip `ν / compDiag γ s q` to a legal horizontal
removal `S` of `γ`. -/
@[expose] def stripOfDualDiag (γ : YoungDiagram) (s q : ℕ) (ν : YoungDiagram) :
    Finset (ℕ × ℕ) :=
  ((ν.cells \ (compDiag γ s q).cells).filter (fun x => x.1 ≠ 0)).image
    (fun x => (q - 1 - x.1, s - 1 - x.2))

theorem stripOfDualDiag_isLegalRemoval {γ : YoungDiagram} {s q : ℕ} {ν : YoungDiagram}
    (hs : γ.card = s) (hcol : γ.colLen 0 < q) (_hrow : γ.rowLen 0 ≤ q)
    (hhor : IsHorizStripOver (compDiag γ s q) ν)
    (hνcol : ν.colLen 0 ≤ q) :
    IsLegalRemoval γ (stripOfDualDiag γ s q ν) := by
  set μ := compDiag γ s q
  obtain ⟨hμν, hhor_row⟩ := (isHorizStripOver_iff_rowLen μ ν).1 hhor
  have hγlast : γ.rowLen (q - 1) = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
  have hμ0 : μ.rowLen 0 = s := by
    rw [compDiag_rowLen, compRows, ite_eq_left (by omega), Nat.sub_zero, hγlast, Nat.sub_zero]
  have hν_le_s : ∀ i, 1 ≤ i → ν.rowLen i ≤ s := fun i hi => by
    have h1 := hhor_row (i - 1)
    rw [show i - 1 + 1 = i by omega] at h1
    have h2 := μ.rowLen_anti 0 (i - 1) (Nat.zero_le _)
    rw [hμ0] at h2; omega
  have hγs : ∀ k, γ.rowLen k ≤ s := fun k => hs ▸ rowLen_le_card γ k
  let ηRows : ℕ → ℕ := fun k => if k < q - 1 then s - ν.rowLen (q - 1 - k) else 0
  have hηAnti : Antitone ηRows := fun a b hab => by
    simp only [ηRows]
    by_cases hb : b < q - 1
    · have ha : a < q - 1 := lt_of_le_of_lt hab hb
      rw [ite_eq_left ha, ite_eq_left hb]
      have := ν.rowLen_anti (q - 1 - b) (q - 1 - a) (by omega); omega
    · rw [ite_eq_right hb]; exact Nat.zero_le _
  let η : YoungDiagram := YoungAux.ofRowFun ηRows hηAnti (q - 1) (by simp [ηRows])
  have hηrow : ∀ k, η.rowLen k = if k < q - 1 then s - ν.rowLen (q - 1 - k) else 0 := fun k =>
    YoungAux.rowLen_ofRowFun ηRows hηAnti (q - 1) _ k
  refine ⟨η, ?_, ?_⟩
  · rw [isHorizStripOver_iff_rowLen]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [hηrow]
      by_cases hk : k < q - 1
      · rw [ite_eq_left hk]
        have h1 := hμν (q - 1 - k)
        rw [compDiag_rowLen, compRows, ite_eq_left (by omega)] at h1
        have hidx : q - 1 - (q - 1 - k) = k := by omega
        rw [hidx] at h1
        have := hγs k; omega
      · rw [ite_eq_right hk]; exact Nat.zero_le _
    · rw [hηrow]
      by_cases hk : k < q - 1
      · rw [ite_eq_left hk]
        by_cases hk1 : k + 1 < q - 1
        · have h1 := hhor_row (q - 1 - (k + 1))
          rw [compDiag_rowLen, compRows, ite_eq_left (by omega)] at h1
          have hidx1 : q - 1 - (k + 1) + 1 = q - 1 - k := by omega
          have hidx2 : q - 1 - (q - 1 - (k + 1)) = k + 1 := by omega
          rw [hidx1, hidx2] at h1
          have := hγs (k + 1); omega
        · have h0 : γ.rowLen (k + 1) = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
          omega
      · rw [ite_eq_right hk]
        have h0 : γ.rowLen (k + 1) = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
        omega
  · ext ⟨i, j⟩
    simp only [stripOfDualDiag, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hηrow, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ha0⟩, rfl, rfl⟩
      simp only at h1 h2 ha0 ⊢
      rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
      have haq : a < q := by
        by_contra hc
        have : ν.rowLen a = 0 := (YoungAux.rowLen_eq_zero_iff ν _).2 (by omega)
        omega
      rw [compDiag_rowLen, compRows, ite_eq_left haq] at h2
      have hlen := hγs (q - 1 - a)
      have hνb : ν.rowLen a ≤ s := hν_le_s a (by omega)
      have hiq : q - 1 - a < q - 1 := by omega
      have hinv : q - 1 - (q - 1 - a) = a := by omega
      rw [ite_eq_left hiq, hinv]; omega
    · rintro ⟨h1, h2⟩
      have hiq : i < q - 1 := by
        by_contra hc
        have : γ.rowLen i = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
        omega
      rw [ite_eq_left hiq] at h2
      have hlen := hγs i
      have hνs := hν_le_s (q - 1 - i) (by omega)
      refine ⟨(q - 1 - i, s - 1 - j), ⟨⟨(YoungDiagram.mem_iff_lt_rowLen).2 (by omega), ?_⟩,
        by omega⟩, by omega, by omega⟩
      rw [YoungDiagram.mem_iff_lt_rowLen]
      rw [compDiag_rowLen, compRows, ite_eq_left (by omega)]
      have hinv : q - 1 - (q - 1 - i) = i := by omega
      rw [hinv]; omega

theorem dualStripDiag_stripOfDualDiag {γ : YoungDiagram} {s q : ℕ} {ν : YoungDiagram}
    (hs : γ.card = s) (hcol : γ.colLen 0 < q) (hrow : γ.rowLen 0 ≤ q)
    (hhor : IsHorizStripOver (compDiag γ s q) ν)
    (hcard : (ν.cells \ (compDiag γ s q).cells).card = q) (hνcol : ν.colLen 0 ≤ q) :
    dualStripDiag γ s q (stripOfDualDiag γ s q ν) = ν := by
  set S := stripOfDualDiag γ s q ν
  have hS := stripOfDualDiag_isLegalRemoval hs hcol hrow hhor hνcol
  set μ := compDiag γ s q
  have hγlast : γ.rowLen (q - 1) = 0 := (YoungAux.rowLen_eq_zero_iff γ _).2 (by omega)
  have hμ0 : μ.rowLen 0 = s := by
    rw [compDiag_rowLen, compRows, ite_eq_left (by omega), Nat.sub_zero, hγlast, Nat.sub_zero]
  obtain ⟨hμν, hhor_row⟩ := (isHorizStripOver_iff_rowLen μ ν).1 hhor
  have hν_le_s : ∀ i, 1 ≤ i → ν.rowLen i ≤ s := fun i hi => by
    have h1 := hhor_row (i - 1)
    rw [show i - 1 + 1 = i by omega] at h1
    have h2 := μ.rowLen_anti 0 (i - 1) (Nat.zero_le _)
    rw [hμ0] at h2; omega
  have hS_lower_card : S.card = ((ν.cells \ μ.cells).filter (fun x => x.1 ≠ 0)).card := by
    unfold S stripOfDualDiag
    refine Finset.card_image_of_injOn fun x hx y hy h => ?_
    have hx' := Finset.mem_filter.1 hx
    have hy' := Finset.mem_filter.1 hy
    have hx1 : x.1 < q := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx'.1).1)) ((ν.colLen_anti 0 x.2 (Nat.zero_le _)).trans hνcol)
    have hy1 : y.1 < q := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hy'.1).1)) ((ν.colLen_anti 0 y.2 (Nat.zero_le _)).trans hνcol)
    have hx2 : x.2 < s := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).1
      ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx'.1).1)) (hν_le_s x.1 (by omega))
    have hy2 : y.2 < s := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).1
      ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hy'.1).1)) (hν_le_s y.1 (by omega))
    have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
    exact Prod.ext (by omega) (by omega)
  have hrow0_card : ((ν.cells \ μ.cells).filter (fun x => x.1 = 0)).card = ν.rowLen 0 - s := by
    have hfilt : (ν.cells \ μ.cells).filter (fun x => x.1 = 0) =
        (range (ν.rowLen 0 - s)).image (fun k => ((0 : ℕ), s + k)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        rw [hμ0] at h2; exact ⟨j - s, by omega, rfl, by omega⟩
      · rintro ⟨k, hk, rfl, rfl⟩
        refine ⟨⟨by omega, by rw [hμ0]; omega⟩, rfl⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by have := (Prod.mk.inj h).2; omega),
      Finset.card_range]
  have hrow0_eq : ν.rowLen 0 = s + (q - S.card) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := ν.cells \ μ.cells) (fun x : ℕ × ℕ => x.1 = 0)
    rw [hcard, hrow0_card, ← hS_lower_card] at hsplit
    have h0 := hμν 0; rw [hμ0] at h0; omega
  refine YoungAux.ext_rowLen fun i => ?_
  rw [dualStripDiag_rowLen]
  by_cases hi : i < q
  · rw [ite_eq_left hi]
    by_cases hi0 : i = 0
    · subst hi0; simp [hrow0_eq]
    · rw [ite_eq_right hi0]
      have hμi : μ.rowLen i = s - γ.rowLen (q - 1 - i) := by
        rw [compDiag_rowLen, compRows, ite_eq_left hi]
      have hνi_le := hν_le_s i (by omega)
      have hμνi := hμν i
      have hrl : (removeDiag γ S).rowLen (q - 1 - i) = s - ν.rowLen i := by
        have hγi : γ.rowLen (q - 1 - i) ≤ s := hs ▸ rowLen_le_card γ (q - 1 - i)
        have hrm : (removeDiag γ S).rowLen (q - 1 - i) ≤ γ.rowLen (q - 1 - i) :=
          ((isHorizStripOver_iff_rowLen _ _).1 (isHorizStripOver_removeDiag hS)).1 _
        apply le_antisymm
        · by_contra hgt
          have hmem : (q - 1 - i, s - ν.rowLen i) ∈ (removeDiag γ S).cells :=
            (YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_rowLen).2 (by omega))
          rw [removeDiag_cells hS, Finset.mem_sdiff] at hmem
          apply hmem.2
          refine Finset.mem_image.2 ⟨(i, ν.rowLen i - 1), ?_, Prod.ext (by omega) (by omega)⟩
          have hνpos : 0 < ν.rowLen i := by omega
          refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2
            ((YoungDiagram.mem_iff_lt_rowLen).2 (by omega)), fun h => ?_⟩, hi0⟩
          have h1 := (YoungDiagram.mem_iff_lt_rowLen).1 ((YoungDiagram.mem_cells _).1 h)
          have h2 := (YoungDiagram.mem_iff_lt_rowLen).1 ((YoungDiagram.mem_cells _).1 hmem.1)
          rw [hμi] at h1; omega
        · by_cases h0 : s - ν.rowLen i = 0
          · omega
          · have hmem : (q - 1 - i, s - ν.rowLen i - 1) ∈ (removeDiag γ S).cells := by
              rw [removeDiag_cells hS, Finset.mem_sdiff]
              refine ⟨(YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_rowLen).2 (by omega)), fun h => ?_⟩
              obtain ⟨x, hx, heq⟩ := Finset.mem_image.1 h
              have hx1 := Finset.mem_filter.1 hx
              have hxν := (YoungDiagram.mem_iff_lt_rowLen).1 ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx1.1).1)
              have hxi : x.1 < q := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).1
                ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx1.1).1))
                ((ν.colLen_anti 0 x.2 (Nat.zero_le _)).trans hνcol)
              have hxj : x.2 < s := lt_of_lt_of_le hxν (hν_le_s x.1 (by omega))
              have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
              have hxeqi : x.1 = i := by omega
              rw [hxeqi] at hxν; omega
            have := (YoungDiagram.mem_iff_lt_rowLen).1 ((YoungDiagram.mem_cells _).1 hmem)
            omega
      rw [hrl]; omega
  · rw [ite_eq_right hi]
    exact ((YoungAux.rowLen_eq_zero_iff ν i).2 (by omega)).symm

theorem stripOfDualDiag_dualStripDiag {γ : YoungDiagram} {s q : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : γ.card = s) (hcol : γ.colLen 0 < q) (hrow : γ.rowLen 0 ≤ q) (hS : IsLegalRemoval γ S) :
    stripOfDualDiag γ s q (dualStripDiag γ s q S) = S := by
  have hSmem : ∀ x ∈ S, x.1 < q - 1 ∧ x.2 < s := by
    intro x hx
    have hxγ : x ∈ γ.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hS).symm ▸ hx)).1
    have h1 : x.1 < γ.colLen 0 :=
      lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hxγ))
        (γ.colLen_anti 0 x.2 (Nat.zero_le _))
    have h2 : x.2 < γ.rowLen 0 :=
      lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).1 ((YoungDiagram.mem_cells _).1 hxγ))
        (γ.rowLen_anti 0 x.1 (Nat.zero_le _))
    have h3 : γ.rowLen 0 ≤ s := hs ▸ rowLen_le_card γ 0
    omega
  unfold stripOfDualDiag
  rw [dualStripDiag_sdiff hs hcol hrow hS]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union, Finset.mem_range]
  constructor
  · rintro ⟨y, ⟨⟨k, _, rfl⟩ | ⟨x', hx', rfl⟩, hy0⟩, rfl⟩
    · exact absurd rfl hy0
    · have := hSmem x' hx'
      have h1 : (q - 1 - (q - 1 - x'.1), s - 1 - (s - 1 - x'.2)) = x' :=
        Prod.ext (by omega) (by omega)
      rwa [h1]
  · intro hx
    have := hSmem x hx
    refine ⟨(q - 1 - x.1, s - 1 - x.2), ⟨Or.inr ⟨x, hx, rfl⟩, by omega⟩,
      Prod.ext (by omega) (by omega)⟩

/-- **Dual content polynomial identity**: on `ν = dualStripDiag γ s q S`,
`(-1)^q * skewContentProd (compDiag γ s q) ν (1 - z - s - q) = (∏_{j ∈ Ico |S| q} (z + j)) * ∏_{x ∈ S} (z + 2q - 1 + c(x))`. -/
theorem dual_skewContentProd_eq {γ : YoungDiagram} {s q : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : γ.card = s) (hcol : γ.colLen 0 < q) (hrow : γ.rowLen 0 ≤ q) (hS : IsLegalRemoval γ S)
    (z : ℂ) :
    (-1 : ℂ) ^ q * skewContentProd (compDiag γ s q) (dualStripDiag γ s q S) (1 - z - s - q) =
      (∏ j ∈ Ico S.card q, (z + (j : ℂ))) *
        ∏ x ∈ S, (z + 2 * (q : ℂ) - 1 + (boxContent x : ℂ)) := by
  have hSq : S.card ≤ q := (card_le_rowLen_of_isLegalRemoval hS).trans hrow
  have hcard := dualStripDiag_card_sdiff hs hcol hrow hS
  have hSmem : ∀ x ∈ S, x.1 < q - 1 ∧ x.2 < s := by
    intro x hx
    have hxγ : x ∈ γ.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hS).symm ▸ hx)).1
    have h1 : x.1 < γ.colLen 0 :=
      lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hxγ))
        (γ.colLen_anti 0 x.2 (Nat.zero_le _))
    have h2 : x.2 < γ.rowLen 0 :=
      lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).1 ((YoungDiagram.mem_cells _).1 hxγ))
        (γ.rowLen_anti 0 x.1 (Nat.zero_le _))
    have h3 : γ.rowLen 0 ≤ s := hs ▸ rowLen_le_card γ 0
    omega
  have hpow : (-1 : ℂ) ^ q = ∏ _x ∈ (dualStripDiag γ s q S).cells \ (compDiag γ s q).cells, (-1 : ℂ) := by
    rw [Finset.prod_const, hcard]
  unfold skewContentProd
  rw [hpow, ← Finset.prod_mul_distrib, dualStripDiag_sdiff hs hcol hrow hS]
  have hdisj : Disjoint ((range (q - S.card)).image (fun k => ((0 : ℕ), s + k)))
      (S.image (fun x => (q - 1 - x.1, s - 1 - x.2))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy1
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.1 hy2
    have := (Prod.mk.inj heq).1; have := (hSmem x hx).1; omega
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h => by have := (Prod.mk.inj h).2; omega),
    Finset.prod_image (fun x hx y hy h => by
      have hx' := hSmem x hx; have hy' := hSmem y hy
      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
      exact Prod.ext (by omega) (by omega))]
  congr 1
  · rw [Finset.prod_Ico_eq_prod_range, ← Finset.prod_range_reflect (fun k : ℕ => z + ((S.card + k : ℕ) : ℂ)) (q - S.card)]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have hidx : S.card + (q - S.card - 1 - k) = q - 1 - k := by omega
    rw [hidx, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  · refine Finset.prod_congr rfl fun x hx => ?_
    have hx' := hSmem x hx
    simp only [boxContent]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring

/-- **Dual gap equals `mixedGap q r S`**. -/
theorem dual_gap_eq_mixedGap {γ : YoungDiagram} {r s q : ℕ} {S : Finset (ℕ × ℕ)}
    (hr : 1 ≤ r) (hs : γ.card = s) (hcol : γ.colLen 0 < q) (hrow : γ.rowLen 0 ≤ q)
    (hS : IsLegalRemoval γ S) :
    ((-1 : ℂ) ^ q * skewContentProd (compDiag γ s q) (dualStripDiag γ s q S) (1 - (r : ℂ) - s - q)) /
        (∏ k ∈ range q, ((r : ℂ) + k)) -
      ((-1 : ℂ) ^ q * skewContentProd (compDiag γ s q) (dualStripDiag γ s q S) (1 - (-(q : ℂ)) - s - q)) /
        (∏ k ∈ range q, (-(q : ℂ) + k)) =
      ((mixedGap q r S : ℚ) : ℂ) := by
  have hSq : S.card ≤ q := (card_le_rowLen_of_isLegalRemoval hS).trans hrow
  rw [dual_skewContentProd_eq hs hcol hrow hS (r : ℂ),
    dual_skewContentProd_eq hs hcol hrow hS (-(q : ℂ))]
  have hsplitR : ∏ k ∈ range q, ((r : ℂ) + k) =
      (∏ k ∈ range S.card, ((r : ℂ) + k)) * ∏ j ∈ Ico S.card q, ((r : ℂ) + j) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hSq]
  have hsplitQ : ∏ k ∈ range q, (-(q : ℂ) + k) =
      (∏ k ∈ range S.card, (-(q : ℂ) + k)) * ∏ j ∈ Ico S.card q, (-(q : ℂ) + j) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hSq]
  have hIcoR_ne : ∏ j ∈ Ico S.card q, ((r : ℂ) + j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    have : (0 : ℝ) < (r : ℝ) + (j : ℝ) := by positivity
    exact_mod_cast this.ne'
  have hIcoQ_ne : ∏ j ∈ Ico S.card q, (-(q : ℂ) + j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have hjq : j < q := (Finset.mem_Ico.1 hj).2
    have : (-(q : ℝ)) + (j : ℝ) ≠ 0 := by
      have : (j : ℝ) < (q : ℝ) := Nat.cast_lt.2 hjq; linarith
    exact_mod_cast this
  rw [hsplitR, hsplitQ,
    mul_comm (∏ j ∈ Ico S.card q, ((r : ℂ) + j)),
    mul_comm (∏ j ∈ Ico S.card q, (-(q : ℂ) + j)),
    mul_div_mul_right _ _ hIcoR_ne, mul_div_mul_right _ _ hIcoQ_ne]
  unfold mixedGap
  push_cast
  congr 1
  congr 1
  exact Finset.prod_congr rfl fun x _ => by ring

/-- **Newton forward-difference polynomial identity**: for any finite set `S` and shifts `a : α → ℚ`,
`∏_{x ∈ S} (t + a x) = ∑_{d = 0}^{|S|} (Δ^d P(0) / d!) * ∏_{j < d} (t - j)` for all `t : ℂ`. -/
private theorem prod_add_eq_newton_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (a : α → ℚ) (t : ℂ) :
    ∏ x ∈ S, (t + (a x : ℂ)) =
      ∑ d ∈ range (S.card + 1),
        (((1 / (d.factorial : ℚ)) *
          ∑ r ∈ range (d + 1), (-1 : ℚ) ^ (d - r) * ((d.choose r : ℕ) : ℚ) *
            ∏ x ∈ S, ((r : ℚ) + a x) : ℚ) : ℂ) *
        ∏ j ∈ range d, (t - (j : ℂ)) := by
  -- Define both sides as polynomials in `Polynomial ℂ` of degree ≤ `S.card`
  let P : Polynomial ℂ := ∏ x ∈ S, (X + C (a x : ℂ))
  let Q : Polynomial ℂ := ∑ d ∈ range (S.card + 1),
    C (((1 / (d.factorial : ℚ)) *
      ∑ r ∈ range (d + 1), (-1 : ℚ) ^ (d - r) * ((d.choose r : ℕ) : ℚ) *
        ∏ x ∈ S, ((r : ℚ) + a x) : ℚ) : ℂ) *
    ∏ j ∈ range d, (X - C (j : ℂ))
  suffices hPQ : P = Q by
    have hev := congrArg (Polynomial.eval t) hPQ
    simpa [P, Q, Polynomial.eval_prod, Polynomial.eval_finsetSum] using hev
  have hdegP : P.natDegree ≤ S.card := by
    refine (Polynomial.natDegree_prod_le S _).trans ?_
    have h1 : ∑ x ∈ S, (X + C (a x : ℂ)).natDegree ≤ ∑ _x ∈ S, (1 : ℕ) :=
      Finset.sum_le_sum fun x _ => (Polynomial.natDegree_add_le _ _).trans (by simp)
    exact h1.trans (by simp)
  have hdegQ : Q.natDegree ≤ S.card := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun d hd => ?_⟩
    have hd' : d ≤ S.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h1 : ∑ j ∈ range d, (X - C (j : ℂ)).natDegree ≤ ∑ _j ∈ range d, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ => (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simpa using h1.trans (by simpa using hd')
  have hdiff_deg : (P - Q).natDegree < ((range (S.card + 1)).image (fun m : ℕ => (m : ℂ))).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (by omega)
  refine sub_eq_zero.1 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q)
    ((range (S.card + 1)).image (fun m : ℕ => (m : ℂ))) (fun z hz => ?_) hdiff_deg)
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
  have hm' : m ≤ S.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [Polynomial.eval_sub, sub_eq_zero]
  simp only [P, Q, Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  -- Evaluate RHS at `m : ℕ`: terms with `d > m` vanish, and `∏_{j < d} (m - j) = m.descFactorial d = d! * m.choose d`
  have hQ_m : ∑ d ∈ range (S.card + 1),
      (((1 / (d.factorial : ℚ)) *
        ∑ r ∈ range (d + 1), (-1 : ℚ) ^ (d - r) * ((d.choose r : ℕ) : ℚ) *
          ∏ x ∈ S, ((r : ℚ) + a x) : ℚ) : ℂ) *
      ∏ j ∈ range d, ((m : ℂ) - (j : ℂ)) =
      ∑ d ∈ range (m + 1),
        (((m.choose d : ℕ) : ℂ) * ∑ r ∈ range (d + 1),
          (-1 : ℂ) ^ (d - r) * ((d.choose r : ℕ) : ℂ) * ∏ x ∈ S, ((r : ℂ) + (a x : ℂ))) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm'))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdm : d ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      have hfall : ∏ j ∈ range d, ((m : ℂ) - (j : ℂ)) = ((m.descFactorial d : ℕ) : ℂ) := by
        have hR := descFactorial_cast m d hdm
        have hC := congrArg (fun x : ℝ => (x : ℂ)) hR
        simpa using hC.symm
      rw [hfall, Nat.descFactorial_eq_factorial_mul_choose]
      have hdf : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
      push_cast
      field_simp
    · intro d hd hdm
      have hmd : m < d := by
        have := Finset.mem_range.1 hd; simp only [Finset.mem_range] at hdm; omega
      rw [Finset.prod_eq_zero (i := m) (Finset.mem_range.2 hmd) (sub_self _), mul_zero]
  rw [hQ_m]
  -- Swap sums over `d ≤ m` and `r ≤ d`, use alternating binomial sum
  have hswap : ∑ d ∈ range (m + 1),
      ((m.choose d : ℕ) : ℂ) * ∑ r ∈ range (d + 1),
        (-1 : ℂ) ^ (d - r) * ((d.choose r : ℕ) : ℂ) * ∏ x ∈ S, ((r : ℂ) + (a x : ℂ)) =
      ∑ r ∈ range (m + 1), (∏ x ∈ S, ((r : ℂ) + (a x : ℂ))) *
        ∑ d ∈ Ico r (m + 1), (-1 : ℂ) ^ (d - r) * ((m.choose d : ℕ) : ℂ) * ((d.choose r : ℕ) : ℂ) := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ d ∈ range (m + 1),
        ∑ r ∈ range (d + 1), ((m.choose d : ℕ) : ℂ) * ((-1 : ℂ) ^ (d - r) * ((d.choose r : ℕ) : ℂ) *
          ∏ x ∈ S, ((r : ℂ) + (a x : ℂ))) =
        ∑ r ∈ range (m + 1), if r ≤ d then (∏ x ∈ S, ((r : ℂ) + (a x : ℂ))) *
          ((-1 : ℂ) ^ (d - r) * ((m.choose d : ℕ) : ℂ) * ((d.choose r : ℕ) : ℂ)) else 0 := by
      intro d hd
      have hdm : d ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdm))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))]; ring
      · intro r hr hrd
        simp only [Finset.mem_range] at hrd
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter]
    have hset : (range (m + 1)).filter (fun d => r ≤ d) = Ico r (m + 1) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hset, ← Finset.mul_sum]
  rw [hswap, Finset.sum_eq_single m]
  · simp
  · intro r hr hrm
    have hrm' : r < m := by have := Finset.mem_range.1 hr; omega
    have hbin : ∑ d ∈ Ico r (m + 1),
        (-1 : ℂ) ^ (d - r) * ((m.choose d : ℕ) : ℂ) * ((d.choose r : ℕ) : ℂ) = 0 := by
      have hre : ∑ d ∈ Ico r (m + 1),
          (-1 : ℂ) ^ (d - r) * ((m.choose d : ℕ) : ℂ) * ((d.choose r : ℕ) : ℂ) =
          ((m.choose r : ℕ) : ℂ) * ∑ s ∈ range (m - r + 1),
            (-1 : ℂ) ^ s * (((m - r).choose s : ℕ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ => d - r) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_range]; have := Finset.mem_Ico.1 hd; omega
        · intro d₁ hd₁ d₂ hd₂ h
          have := (Finset.mem_Ico.1 hd₁).1; have := (Finset.mem_Ico.1 hd₂).1; omega
        · intro s hs; refine ⟨r + s, Finset.mem_Ico.2 ⟨by omega, by have := Finset.mem_range.1 hs; omega⟩, by omega⟩
        · intro d hd
          obtain ⟨hrd, hdm⟩ := Finset.mem_Ico.1 hd
          have hch : m.choose d * d.choose r = m.choose r * (m - r).choose (d - r) :=
            Nat.choose_mul (n := m) (k := d) (s := r) (by omega)
          have hchC : ((m.choose d : ℕ) : ℂ) * ((d.choose r : ℕ) : ℂ) =
              ((m.choose r : ℕ) : ℂ) * (((m - r).choose (d - r) : ℕ) : ℂ) := by
            exact_mod_cast hch
          linear_combination (-1 : ℂ) ^ (d - r) * hchC
      rw [hre]
      have halt : ∑ s ∈ range (m - r + 1), (-1 : ℂ) ^ s * (((m - r).choose s : ℕ) : ℂ) = 0 := by
        have h := add_pow (-1 : ℂ) 1 (m - r)
        have hne : m - r ≠ 0 := by omega
        rw [neg_add_cancel, zero_pow hne] at h
        simpa using h.symm
      rw [halt, mul_zero]
    rw [hbin, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) h

/-- **Expansion of the dual content product in the falling-factorial basis `∏_{j ∈ Ico k q} (z + j)`**:
coefficients are `newtonCoeff q k S`. -/
theorem dual_skewContentProd_eq_sum_newtonCoeff {γ : YoungDiagram} {s q : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : γ.card = s) (hcol : γ.colLen 0 < q) (hrow : γ.rowLen 0 ≤ q) (hS : IsLegalRemoval γ S)
    (z : ℂ) :
    (-1 : ℂ) ^ q * skewContentProd (compDiag γ s q) (dualStripDiag γ s q S) (1 - z - s - q) =
      ∑ k ∈ range (q + 1), (∏ j ∈ Ico k q, (z + (j : ℂ))) * ((newtonCoeff q k S : ℚ) : ℂ) := by
  have hSq : S.card ≤ q := (card_le_rowLen_of_isLegalRemoval hS).trans hrow
  rw [dual_skewContentProd_eq hs hcol hrow hS z]
  -- Apply `prod_add_eq_newton_sum` at `t = z + |S| - 1` and `a x = 2q - |S| + c(x)`
  have hnewt := prod_add_eq_newton_sum S
    (fun x => (((2 * q : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) (z + (S.card : ℂ) - 1)
  have hLHS : ∏ x ∈ S, (z + 2 * (q : ℂ) - 1 + (boxContent x : ℂ)) =
      ∏ x ∈ S, (z + (S.card : ℂ) - 1 + ((((2 * q : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ)) :=
    Finset.prod_congr rfl fun x _ => by push_cast; ring
  rw [hLHS, hnewt, Finset.mul_sum]
  -- Reindex `d ∈ range (S.card + 1)` by `k = S.card - d ∈ range (S.card + 1)`
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hSq))]
  · refine Finset.sum_bij (fun d _ => S.card - d) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_range]; have := Finset.mem_range.1 hd; omega
    · intro d₁ hd₁ d₂ hd₂ h
      have := Finset.mem_range.1 hd₁; have := Finset.mem_range.1 hd₂; omega
    · intro k hk
      have hk' := Finset.mem_range.1 hk
      exact ⟨S.card - k, Finset.mem_range.2 (by omega), by omega⟩
    · intro d hd
      have hd' : d ≤ S.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      set k := S.card - d
      have hkd : S.card - k = d := by omega
      have hkle : k ≤ S.card := by omega
      have hprod_eq : (∏ j ∈ Ico S.card q, (z + (j : ℂ))) *
          ∏ j ∈ range d, (z + (S.card : ℂ) - 1 - (j : ℂ)) =
          ∏ j ∈ Ico k q, (z + (j : ℂ)) := by
        have h1 : ∏ j ∈ range d, (z + (S.card : ℂ) - 1 - (j : ℂ)) =
            ∏ j ∈ Ico k S.card, (z + (j : ℂ)) := by
          rw [Finset.prod_Ico_eq_prod_range, show S.card - k = d by omega,
            ← Finset.prod_range_reflect (fun r : ℕ => z + ((k + r : ℕ) : ℂ)) d]
          refine Finset.prod_congr rfl fun r hr => ?_
          have hr' := Finset.mem_range.1 hr
          have hidx : k + (d - 1 - r) = S.card - 1 - r := by omega
          rw [hidx, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        rw [h1, mul_comm, Finset.prod_Ico_consecutive _ hkle hSq]
      have hnc : newtonCoeff q k S =
          (1 / (d.factorial : ℚ)) *
            ∑ r ∈ range (d + 1), (-1 : ℚ) ^ (d - r) * ((d.choose r : ℕ) : ℚ) *
              ∏ x ∈ S, ((r : ℚ) + (((2 * q : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) := by
        unfold newtonCoeff
        rw [ite_eq_left hkle, hkd]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun x _ => by push_cast; ring
      rw [hnc]
      linear_combination (((1 / (d.factorial : ℚ)) *
          ∑ r ∈ range (d + 1), (-1 : ℚ) ^ (d - r) * ((d.choose r : ℕ) : ℚ) *
            ∏ x ∈ S, ((r : ℚ) + (((2 * q : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℚ)) : ℚ) : ℂ) * hprod_eq
  · intro k hk hkS
    simp only [Finset.mem_range] at hk hkS
    have hnot : ¬ k ≤ S.card := by omega
    simp [newtonCoeff, hnot]

/-- The sum of `mVal a w M` over all partial injections `M : Fin s ⇀ Fin q` of size `k`. -/
@[expose] noncomputable def mSumK {s q : ℕ} (k : ℕ) (a : (Fin s → Fin q) → ℂ)
    (w : (Fin q → Fin q) → ℂ) : ℂ :=
  ∑ M ∈ univ.filter (fun M : Fin s → Option (Fin q) => IsPInj M ∧ (msupp M).card = k),
    mVal a w M

/-- **General `mSumK k` Hodge expansion**:
for `a'` in the `γ`-isotypic component (`γ.colLen 0 < n + 2`, `γ.rowLen 0 ≤ n + 2`), `IsSymT w`,
and every `0 ≤ k ≤ n + 2`,
`mSumK k a' w = ((n + 1)!^s)⁻¹ * ∑_{μ, ν} eigenW (dualTN a') w μ ν * newtonCoeff (n + 2) k (stripOfDualDiag γ s (n + 2) ν)`. -/
theorem mSumK_eq_sum_eigenW_newtonCoeff {n s : ℕ} (γ : Nat.Partition s)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    ∀ k ≤ n + 2,
      mSumK k a w = (((n + 1).factorial : ℂ) ^ s)⁻¹ *
        ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN a) w μ ν *
            ((newtonCoeff (n + 2) k
              (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n + 2) (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) := by
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  set RHS : ℕ → ℂ := fun k => c⁻¹ *
    ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
      eigenW (dualTN a) w μ ν *
        ((newtonCoeff (n + 2) k
          (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n + 2) (YoungDiagram.ofPartition ν)) : ℚ) : ℂ)
  have hpoly : ∀ z : ℂ,
      ∑ k ∈ range (n + 2 + 1), (∏ j ∈ Ico k (n + 2), (z + (j : ℂ))) * mSumK k a w =
      ∑ k ∈ range (n + 2 + 1), (∏ j ∈ Ico k (n + 2), (z + (j : ℂ))) * RHS k := by
    intro z
    have hL : mPhi a w z = ∑ k ∈ range (n + 2 + 1), (∏ j ∈ Ico k (n + 2), (z + (j : ℂ))) * mSumK k a w := by
      unfold mPhi
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun M => (msupp M).card) (t := range (n + 2 + 1))
        (fun M hM => Finset.mem_range.2 (Nat.lt_succ_of_le (card_msupp_le_q (Finset.mem_filter.1 hM).2)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold mSumK
      rw [Finset.mul_sum]
      refine Finset.sum_congr ?_ fun M hM => by rw [(Finset.mem_filter.1 hM).2.2]
      ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hL]
    have hH : mPhi a w z = c⁻¹ * ((-1) ^ (n + 2) * ∑ μ : Nat.Partition (s * (n + 1)),
        ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
            (1 - z - s - (n + 2)) * eigenW (dualTN a) w μ ν) := by
      rw [eq_inv_mul_iff_mul_eq₀ hc, ← mPhi_eq_sum_eigenW _ w hw]
      have h := mPhi_hodge a w hw z
      rw [Fintype.card_fin] at h
      rw [h]; congr 1
      exact (mPhi_relabel eB (dualT a) w _).symm
    have hswap : ∑ k ∈ range (n + 2 + 1), (∏ j ∈ Ico k (n + 2), (z + (j : ℂ))) * RHS k =
        c⁻¹ * ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN a) w μ ν *
            ∑ k ∈ range (n + 2 + 1), (∏ j ∈ Ico k (n + 2), (z + (j : ℂ))) *
              ((newtonCoeff (n + 2) k (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n + 2)
                (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) := by
      simp only [RHS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hH, hswap]
    have hpull : c⁻¹ * ((-1) ^ (n + 2) * ∑ μ : Nat.Partition (s * (n + 1)),
        ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
            (1 - z - s - (n + 2)) * eigenW (dualTN a) w μ ν) =
        c⁻¹ * ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN a) w μ ν *
            ((-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
              (YoungDiagram.ofPartition ν) (1 - z - s - (n + 2))) := by
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hpull]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases hE0 : eigenW (dualTN a) w μ ν = 0
    · rw [hE0, zero_mul, zero_mul]
    have hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
      by_contra h; exact hE0 (eigenW_eq_zero_of_not_le _ w h)
    have hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) := by
      by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hw h)
    have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 := by
      by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
    have hproj : centralProj (d := n + 2) μ *ᵥ dualTN a ≠ 0 := fun h =>
      hE0 (eigenW_eq_zero_of_proj _ w ν h)
    obtain ⟨γ', hγ'a, hμγ'⟩ := exists_of_centralProj_dualTN_ne_zero a μ hproj
    have hγeq : γ' = γ := by
      by_contra hne
      apply hγ'a
      rw [← ha, Matrix.mulVec_mulVec, centralProj, centralProj, ← map_mul,
        centralIdempotent_mul_of_ne hne, map_zero, Matrix.zero_mulVec]
    rw [hγeq] at hμγ'
    have hcard : ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card =
        n + 2 := by
      rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hle)]
      have h1 := YoungDiagram.card_ofPartition ν
      have h2 := YoungDiagram.card_ofPartition μ
      simp only [YoungDiagram.card] at h1 h2; omega
    have hS := stripOfDualDiag_isLegalRemoval (YoungDiagram.card_ofPartition γ) hcol hrow
      (hμγ' ▸ hhor) hνcol
    have hνeq := dualStripDiag_stripOfDualDiag (YoungDiagram.card_ofPartition γ) hcol hrow
      (hμγ' ▸ hhor) (hμγ' ▸ hcard) hνcol
    have harg : (1 : ℂ) - z - (s : ℂ) - ((n : ℂ) + 2) = 1 - z - (s : ℂ) - ((n + 2 : ℕ) : ℂ) := by
      push_cast; ring
    have hsc := dual_skewContentProd_eq_sum_newtonCoeff (YoungDiagram.card_ofPartition γ)
      hcol hrow hS z
    rw [hνeq] at hsc
    rw [hμγ', harg, hsc]
  -- Strong downward induction on `d = n + 2 - k` (i.e. `k = n + 2, n + 1, …, 0`) evaluating at `z = 1 - k`
  suffices hdown : ∀ d, d ≤ n + 2 → mSumK (n + 2 - d) a w = RHS (n + 2 - d) by
    intro k hk
    have := hdown (n + 2 - k) (by omega)
    rwa [show n + 2 - (n + 2 - k) = k by omega] at this
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    set k := n + 2 - d with hk_def
    have h := hpoly (1 - (k : ℂ))
    have hsplit : ∀ f : ℕ → ℂ,
        ∑ m ∈ range (n + 2 + 1), (∏ j ∈ Ico m (n + 2), (1 - (k : ℂ) + (j : ℂ))) * f m =
        (∏ j ∈ Ico k (n + 2), (1 - (k : ℂ) + (j : ℂ))) * f k +
          ∑ m ∈ Ico (k + 1) (n + 2 + 1), (∏ j ∈ Ico m (n + 2), (1 - (k : ℂ) + (j : ℂ))) * f m := by
      intro f
      rw [← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ n + 2 + 1 by omega),
        Finset.sum_range_succ, Finset.sum_eq_zero (fun m hm => ?_), zero_add]
      have hlt : m < k := Finset.mem_range.1 hm
      have hk1 : 1 ≤ k := by omega
      have hkm : k - 1 ∈ Ico m (n + 2) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hzero : (1 : ℂ) - (k : ℂ) + ((k - 1 : ℕ) : ℂ) = 0 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      rw [Finset.prod_eq_zero hkm hzero, zero_mul]
    rw [hsplit, hsplit] at h
    have hhi : ∑ m ∈ Ico (k + 1) (n + 2 + 1),
        (∏ j ∈ Ico m (n + 2), (1 - (k : ℂ) + (j : ℂ))) * mSumK m a w =
      ∑ m ∈ Ico (k + 1) (n + 2 + 1),
        (∏ j ∈ Ico m (n + 2), (1 - (k : ℂ) + (j : ℂ))) * RHS m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
      have heq := ih (n + 2 - m) (by omega) (by omega)
      rw [show n + 2 - (n + 2 - m) = m by omega] at heq
      rw [heq]
    rw [hhi] at h
    have hdiag_ne : ∏ j ∈ Ico k (n + 2), (1 - (k : ℂ) + (j : ℂ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have hkj : k ≤ j := (Finset.mem_Ico.1 hj).1
      have : (0 : ℝ) < 1 - (k : ℝ) + (j : ℝ) := by
        have : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hkj; linarith
      exact_mod_cast this.ne'
    exact mul_left_cancel₀ hdiag_ne (add_right_cancel h)

end HookContentAndDual

/-! ## Section 3A: Exact symmetric-line slice law in `ℂ[S_{m+p}]` via Jucys–Murphy -/

section SymmetricLineSliceLaw

open scoped ComplexOrder

/-- Conjugate-linear involution `x^* = ∑_σ star(x_σ) σ⁻¹` on `ℂ[S_N]`. -/
@[expose] noncomputable def starAlg {N : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    MonoidAlgebra ℂ (Perm (Fin N)) :=
  ∑ σ : Perm (Fin N), star (x.coeff σ) • single σ⁻¹ (1 : ℂ)

private theorem coeff_starAlg {N : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin N))) (σ : Perm (Fin N)) :
    (starAlg x).coeff σ = star (x.coeff σ⁻¹) := by
  unfold starAlg
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single σ⁻¹]
  · simp
  · intro τ _ hτ
    rw [ite_eq_right fun h => hτ (by rw [← h, inv_inv])]
  · simp

private theorem starAlg_zero {N : ℕ} : starAlg (0 : MonoidAlgebra ℂ (Perm (Fin N))) = 0 := by
  ext σ; simp [coeff_starAlg]

theorem starAlg_single {N : ℕ} (σ : Perm (Fin N)) (c : ℂ) :
    starAlg (single σ c) = single σ⁻¹ (star c) := by
  ext τ
  rw [coeff_starAlg, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
  by_cases h : σ = τ⁻¹
  · subst h; simp
  · have h' : σ⁻¹ ≠ τ := fun he => h (by rw [← he, inv_inv])
    simp [h, h']

theorem starAlg_add {N : ℕ} (x y : MonoidAlgebra ℂ (Perm (Fin N))) :
    starAlg (x + y) = starAlg x + starAlg y := by
  ext σ; simp [coeff_starAlg]

private theorem starAlg_sub {N : ℕ} (x y : MonoidAlgebra ℂ (Perm (Fin N))) :
    starAlg (x - y) = starAlg x - starAlg y := by
  ext σ; simp [coeff_starAlg]

theorem starAlg_smul {N : ℕ} (c : ℂ) (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    starAlg (c • x) = star c • starAlg x := by
  ext σ; simp [coeff_starAlg]

theorem starAlg_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra ℂ (Perm (Fin N))) :
    starAlg (∑ i ∈ s, f i) = ∑ i ∈ s, starAlg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact starAlg_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, starAlg_add, ih]

private theorem starAlg_one {N : ℕ} : starAlg (1 : MonoidAlgebra ℂ (Perm (Fin N))) = 1 := by
  rw [MonoidAlgebra.one_def, starAlg_single, inv_one, star_one]

theorem starAlg_mul {N : ℕ} (x y : MonoidAlgebra ℂ (Perm (Fin N))) :
    starAlg (x * y) = starAlg y * starAlg x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, starAlg_zero, mul_zero]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, starAlg_add, h₁, h₂, starAlg_add, mul_add]
  | single σ a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, starAlg_zero, zero_mul]
    | add y₁ y₂ h₁ h₂ => rw [mul_add, starAlg_add, h₁, h₂, starAlg_add, add_mul]
    | single τ b =>
      rw [MonoidAlgebra.single_mul_single, starAlg_single, starAlg_single, starAlg_single,
        MonoidAlgebra.single_mul_single, _root_.mul_inv_rev, star_mul]

private theorem starAlg_starAlg {N : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    starAlg (starAlg x) = x := by
  ext σ; simp [coeff_starAlg]

theorem starAlg_centralIdempotent {N : ℕ} (γ : Nat.Partition N) :
    starAlg (centralIdempotent γ) = centralIdempotent γ := by
  ext σ
  rw [coeff_starAlg, coeff_centralIdempotent, coeff_centralIdempotent]
  simp only [star_mul', star_div₀, star_natCast, star_spechtChar, spechtChar_inv]

theorem starAlg_blockLeftAlg {m N : ℕ} (hm : m ≤ N)
    (x : MonoidAlgebra ℂ (Perm (Fin m))) :
    starAlg (blockLeftAlg hm x) = blockLeftAlg hm (starAlg x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, starAlg_zero, starAlg_zero, map_zero]
  | add x₁ x₂ h₁ h₂ => rw [map_add, starAlg_add, h₁, h₂, starAlg_add, map_add]
  | single σ a =>
    rw [blockLeftAlg_single, starAlg_single, starAlg_single, blockLeftAlg_single]
    have hinv : (blockPerm hm σ 1)⁻¹ = blockPerm hm σ⁻¹ 1 := by
      rw [← blockHom_apply hm (σ, 1), ← blockHom_apply hm (σ⁻¹, 1), ← map_inv]
      simp
    rw [hinv]

private theorem starAlg_symIdemRight (m p : ℕ) :
    starAlg (symIdemRight m p) = symIdemRight m p := by
  rw [symIdemRight_eq, starAlg_smul, starAlg_sum, star_inv₀, star_natCast]
  congr 1
  simp_rw [starAlg_single, star_one, lrPerm_inv, inv_one]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl

private theorem starAlg_jucysMurphy (N : ℕ) (j : Fin N) :
    starAlg (jucysMurphy N j) = jucysMurphy N j := by
  unfold jucysMurphy
  rw [starAlg_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [starAlg_single, swap_inv, star_one]

theorem tensorAction_starAlg {N D : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    (tensorAction (d := D) x)ᴴ = tensorAction (d := D) (starAlg x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, Matrix.conjTranspose_zero, starAlg_zero, map_zero]
  | add x₁ x₂ h₁ h₂ => rw [map_add, Matrix.conjTranspose_add, h₁, h₂, starAlg_add, map_add]
  | single σ a =>
    rw [starAlg_single, tensorAction_single, tensorAction_single, Matrix.conjTranspose_smul,
      permTensorMat_conjTranspose]

/-- Standard `ℓ²` inner product `⟨x, y⟩ = ∑_σ star(x_σ) y_σ` on `ℂ[S_N]`. -/
private noncomputable def algInner {N : ℕ} (x y : MonoidAlgebra ℂ (Perm (Fin N))) : ℂ :=
  ∑ σ : Perm (Fin N), star (x.coeff σ) * y.coeff σ

theorem algInner_eq_coeff_one {N : ℕ} (x y : MonoidAlgebra ℂ (Perm (Fin N))) :
    algInner x y = (starAlg x * y).coeff 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [algInner, starAlg_zero]
  | add x₁ x₂ h₁ h₂ =>
    simp only [algInner, MonoidAlgebra.coeff_add, Finsupp.add_apply, star_add, add_mul,
      Finset.sum_add_distrib, starAlg_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | single σ a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [algInner]
    | add y₁ y₂ h₁ h₂ =>
      simp only [algInner, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add,
        Finset.sum_add_distrib] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | single τ b =>
      rw [starAlg_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, algInner]
      rw [Finset.sum_eq_single σ]
      · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte, inv_mul_eq_one]
        by_cases h : σ = τ
        · subst h; simp
        · have h' : τ ≠ σ := Ne.symm h
          simp [h, h']
      · intro ρ _ hρ; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, hρ]
      · simp

theorem coeff_mul_one {N : ℕ} (x y : MonoidAlgebra ℂ (Perm (Fin N))) :
    (x * y).coeff 1 = ∑ σ : Perm (Fin N), x.coeff σ * y.coeff σ⁻¹ := by
  have h := algInner_eq_coeff_one (starAlg x) y
  rw [starAlg_starAlg] at h
  rw [← h, algInner]
  simp_rw [coeff_starAlg, star_star]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => by simp

private theorem algInner_mul_left {N : ℕ} (a x y : MonoidAlgebra ℂ (Perm (Fin N))) :
    algInner x (a * y) = algInner (starAlg a * x) y := by
  rw [algInner_eq_coeff_one, algInner_eq_coeff_one, starAlg_mul, starAlg_starAlg, mul_assoc]

private theorem algInner_add_left {N : ℕ} (x₁ x₂ y : MonoidAlgebra ℂ (Perm (Fin N))) :
    algInner (x₁ + x₂) y = algInner x₁ y + algInner x₂ y := by
  simp [algInner, add_mul, Finset.sum_add_distrib]

private theorem algInner_add_right {N : ℕ} (x y₁ y₂ : MonoidAlgebra ℂ (Perm (Fin N))) :
    algInner x (y₁ + y₂) = algInner x y₁ + algInner x y₂ := by
  simp [algInner, mul_add, Finset.sum_add_distrib]

private theorem algInner_smul_left {N : ℕ} (c : ℂ) (x y : MonoidAlgebra ℂ (Perm (Fin N))) :
    algInner (c • x) y = star c * algInner x y := by
  simp only [algInner, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem algInner_smul_right {N : ℕ} (c : ℂ) (x y : MonoidAlgebra ℂ (Perm (Fin N))) :
    algInner x (c • y) = c * algInner x y := by
  simp only [algInner, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem algInner_self_eq_zero_iff {N : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    algInner x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    rw [Complex.zero_re, algInner, Complex.re_sum] at hre
    have hterm : ∀ σ : Perm (Fin N), (star (x.coeff σ) * x.coeff σ).re = ‖x.coeff σ‖ ^ 2 := fun σ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at hre
    ext σ
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => sq_nonneg ‖x.coeff τ‖).1 hre σ (Finset.mem_univ σ)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)
  · rintro rfl; simp [algInner]

private theorem eq_zero_of_starAlg_eq_self_of_algInner_zero {N : ℕ}
    (D : MonoidAlgebra ℂ (Perm (Fin N))) (_hD : starAlg D = D)
    (h0 : ∀ v : MonoidAlgebra ℂ (Perm (Fin N)), algInner v (D * v) = 0) : D = 0 := by
  have hbil : ∀ u v : MonoidAlgebra ℂ (Perm (Fin N)), algInner u (D * v) = 0 := by
    intro u v
    have h1 := h0 (u + v)
    have h2 := h0 (u + Complex.I • v)
    rw [mul_add, algInner_add_left, algInner_add_right, algInner_add_right, h0 u, h0 v,
      zero_add, add_zero] at h1
    rw [mul_add, mul_smul_comm, algInner_add_left, algInner_add_right, algInner_add_right,
      algInner_smul_left, algInner_smul_right, algInner_smul_left, algInner_smul_right,
      h0 u, h0 v, mul_zero, mul_zero, zero_add, add_zero, Complex.star_def, Complex.conj_I] at h2
    have h3 : (2 : ℂ) * Complex.I * algInner u (D * v) = 0 := by
      linear_combination Complex.I * h1 + h2
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact (mul_eq_zero.1 h3).resolve_left h2I
  have hD1 : algInner (D * 1) (D * 1) = 0 := hbil (D * 1) 1
  rw [mul_one, algInner_self_eq_zero_iff] at hD1
  exact hD1

/-- `x.coeff 1 = (N!)⁻¹ ∑_ν f^ν Tr_{V^ν}(x)` in `ℂ[S_N]`. -/
theorem coeff_one_eq_sum_trace_spechtAct {N : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    x.coeff 1 = (N.factorial : ℂ)⁻¹ *
      ∑ ν : Nat.Partition N, spechtChar ν 1 * LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν x) := by
  have hx : x = ∑ ν : Nat.Partition N, x * centralIdempotent ν := by
    rw [← Finset.mul_sum, sum_centralIdempotent, mul_one]
  have hsum_coeff : x.coeff 1 = ∑ ν : Nat.Partition N, (x * centralIdempotent ν).coeff 1 := by
    conv_lhs => rw [hx]
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [hsum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [coeff_mul_one, trace_spechtAct]
  simp_rw [coeff_centralIdempotent, spechtChar_inv]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by ring

theorem eq_zero_of_herm_idem_of_trace_zero {N : ℕ}
    (P : MonoidAlgebra ℂ (Perm (Fin N))) (hP2 : P * P = P) (hPstar : starAlg P = P)
    (htr : ∀ ν : Nat.Partition N, LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν P) = 0) :
    P = 0 := by
  rw [← algInner_self_eq_zero_iff, algInner_eq_coeff_one, hPstar, hP2,
    coeff_one_eq_sum_trace_spechtAct]
  simp [htr]

private theorem blockPerm_one_apply_castLE {m N : ℕ} (hm : m ≤ N) (σ : Perm (Fin m)) (j : Fin m) :
    blockPerm hm σ 1 (Fin.castLE hm j) = Fin.castLE hm (σ j) := by
  have hcast : Fin.castLE hm j = blockEquiv hm (Sum.inl j) := by
    ext; simp [blockEquiv]
  have hcast2 : Fin.castLE hm (σ j) = blockEquiv hm (Sum.inl (σ j)) := by
    ext; simp [blockEquiv]
  rw [hcast, hcast2, blockPerm, Equiv.permCongr_apply]
  simp

private theorem blockPerm_one_apply_of_le {m N : ℕ} (hm : m ≤ N) (σ : Perm (Fin m)) (x : Fin N)
    (hx : m ≤ (x : ℕ)) :
    blockPerm hm σ 1 x = x := by
  have hx' : x = blockEquiv hm (Sum.inr ⟨x.1 - m, by omega⟩) := by
    ext; simp [blockEquiv]; omega
  rw [hx', blockPerm, Equiv.permCongr_apply]
  simp

private theorem blockPerm_comp {k m N : ℕ} (hkm : k ≤ m) (hmN : m ≤ N) (σ : Perm (Fin k)) :
    blockPerm hmN (blockPerm hkm σ 1) 1 = blockPerm (hkm.trans hmN) σ 1 := by
  ext x
  by_cases hxk : (x : ℕ) < k
  · have h1 : x = Fin.castLE (hkm.trans hmN) ⟨x.1, hxk⟩ := Fin.ext rfl
    have h2 : Fin.castLE (hkm.trans hmN) ⟨x.1, hxk⟩ =
        Fin.castLE hmN (Fin.castLE hkm ⟨x.1, hxk⟩) := Fin.ext rfl
    conv_lhs => rw [h1, h2]
    rw [blockPerm_one_apply_castLE, blockPerm_one_apply_castLE]
    conv_rhs => rw [h1]
    rw [blockPerm_one_apply_castLE]
    rfl
  · by_cases hxm : (x : ℕ) < m
    · have h1 : x = Fin.castLE hmN ⟨x.1, hxm⟩ := Fin.ext rfl
      rw [h1, blockPerm_one_apply_castLE, blockPerm_one_apply_of_le hkm σ ⟨x.1, hxm⟩ (by simp; omega),
        blockPerm_one_apply_of_le (hkm.trans hmN) σ _ (by simp; omega)]
    · rw [blockPerm_one_apply_of_le hmN _ x (by omega),
        blockPerm_one_apply_of_le (hkm.trans hmN) _ x (by omega)]

theorem blockLeftAlg_comp {k m N : ℕ} (hkm : k ≤ m) (hmN : m ≤ N)
    (x : MonoidAlgebra ℂ (Perm (Fin k))) :
    blockLeftAlg hmN (blockLeftAlg hkm x) = blockLeftAlg (hkm.trans hmN) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | single σ a => rw [blockLeftAlg_single, blockLeftAlg_single, blockLeftAlg_single, blockPerm_comp]

private theorem blockLeftAlg_centralIdempotent_mul_comm {k m N : ℕ} (hkm : k ≤ m) (hmN : m ≤ N)
    (x : MonoidAlgebra ℂ (Perm (Fin k))) (μ : Nat.Partition m) :
    blockLeftAlg (hkm.trans hmN) x * blockLeftAlg hmN (centralIdempotent μ) =
      blockLeftAlg hmN (centralIdempotent μ) * blockLeftAlg (hkm.trans hmN) x := by
  rw [← blockLeftAlg_comp hkm hmN, ← map_mul, ← map_mul, centralIdempotent_mul_comm]

private theorem blockLeftAlg_centralIdempotent_comm_all {k m N : ℕ} (hk : k ≤ N) (hm : m ≤ N)
    (lam₁ : Nat.Partition k) (lam₂ : Nat.Partition m) :
    blockLeftAlg hk (centralIdempotent lam₁) * blockLeftAlg hm (centralIdempotent lam₂) =
      blockLeftAlg hm (centralIdempotent lam₂) * blockLeftAlg hk (centralIdempotent lam₁) := by
  rcases le_total k m with h | h
  · exact blockLeftAlg_centralIdempotent_mul_comm h hm _ lam₂
  · exact (blockLeftAlg_centralIdempotent_mul_comm h hk _ lam₁).symm

private theorem symIdemRight_one (m : ℕ) : symIdemRight m 1 = 1 := by
  rw [symIdemRight_eq]
  have h1 : (1 : ℕ).factorial = 1 := rfl
  rw [h1, Nat.cast_one, inv_one, one_smul]
  have huniv : (univ : Finset (Perm (Fin 1))) = {1} := by
    ext τ; simp [Subsingleton.elim τ 1]
  rw [huniv, Finset.sum_singleton]
  have hlr : lrPerm (1 : Perm (Fin m)) (1 : Perm (Fin 1)) = 1 := by
    ext x; simp [lrPerm]
  rw [hlr, MonoidAlgebra.one_def]

/-- Branching vanishing: if `β ≰ γ` (`|γ| = |β| + 1`), then `e_β * e_γ = 0` in `ℂ[S_{m+1}]`. -/
private theorem blockLeftAlg_centralIdempotent_mul_eq_zero_of_not_le {m : ℕ}
    (β : Nat.Partition m) (γ : Nat.Partition (m + 1))
    (hnot : ¬ YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition γ) :
    blockLeftAlg (Nat.le_succ m) (centralIdempotent β) * centralIdempotent γ = 0 := by
  set P := blockLeftAlg (Nat.le_succ m) (centralIdempotent β) * centralIdempotent γ
  refine eq_zero_of_herm_idem_of_trace_zero P ?_ ?_ fun ν => ?_
  · simp only [P]
    calc blockLeftAlg (Nat.le_succ m) (centralIdempotent β) * centralIdempotent γ *
          (blockLeftAlg (Nat.le_succ m) (centralIdempotent β) * centralIdempotent γ)
        = (blockLeftAlg (Nat.le_succ m) (centralIdempotent β) *
            blockLeftAlg (Nat.le_succ m) (centralIdempotent β)) *
          (centralIdempotent γ * centralIdempotent γ) := by
          rw [mul_assoc, ← mul_assoc (centralIdempotent γ),
            ← centralIdempotent_mul_comm γ (blockLeftAlg (Nat.le_succ m) (centralIdempotent β)),
            mul_assoc, ← mul_assoc (blockLeftAlg (Nat.le_succ m) (centralIdempotent β))]
      _ = P := by rw [← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self]
  · simp only [P, starAlg_mul, starAlg_centralIdempotent, starAlg_blockLeftAlg,
      centralIdempotent_mul_comm]
  · by_cases hν : ν = γ
    · subst hν
      have h1 : P = (blockLeftAlg (Nat.le_add_right m 1) (centralIdempotent β) * symIdemRight m 1) *
          centralIdempotent ν := by
        rw [symIdemRight_one, mul_one]
      rw [h1, spechtAct_mul, spechtAct_centralIdempotent, ite_eq_left rfl, one_smul,
        LinearMap.comp_id]
      have htr := trace_centralIdempotent_mul_symIdemRight (t := m) (p := 1) β ν
      rw [htr, ite_eq_right fun h => hnot h.1]
    · rw [show P = blockLeftAlg (Nat.le_succ m) (centralIdempotent β) * centralIdempotent γ from rfl,
        spechtAct_mul, spechtAct_centralIdempotent, ite_eq_right (Ne.symm hν), zero_smul,
        LinearMap.comp_zero, map_zero]

/-- Horizontal-strip Pieri vanishing in `ℂ[S_{m+p}]`: if `α / β` is not a horizontal strip,
then `e_β * e_α * sym_p = 0`. -/
private theorem pieriIdem_eq_zero_of_not_horiz {m p : ℕ}
    (β : Nat.Partition m) (α : Nat.Partition (m + p))
    (hnot : ¬ IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α)) :
    blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * centralIdempotent α *
      symIdemRight m p = 0 := by
  set E := blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * centralIdempotent α *
    symIdemRight m p
  have hcomm : symIdemRight m p * blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) =
      blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * symIdemRight m p :=
    symIdemRight_mul_comm_blockLeftAlg β
  have hEeq : E = (blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * symIdemRight m p) *
      centralIdempotent α := by
    simp only [E, mul_assoc, centralIdempotent_mul_comm]
  refine eq_zero_of_herm_idem_of_trace_zero E ?_ ?_ fun ν => ?_
  · rw [hEeq]
    set B := blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * symIdemRight m p
    calc (B * centralIdempotent α) * (B * centralIdempotent α)
        = (B * B) * (centralIdempotent α * centralIdempotent α) := by
          rw [mul_assoc B, ← mul_assoc (centralIdempotent α) B,
            ← centralIdempotent_mul_comm α B, mul_assoc B (centralIdempotent α), ← mul_assoc B B]
      _ = B * centralIdempotent α := by rw [pieriIdem_mul_self, centralIdempotent_mul_self]
  · rw [hEeq, starAlg_mul, starAlg_mul, starAlg_centralIdempotent, starAlg_symIdemRight,
      starAlg_blockLeftAlg, starAlg_centralIdempotent, hcomm, ← centralIdempotent_mul_comm]
  · rw [hEeq, spechtAct_mul, spechtAct_centralIdempotent]
    by_cases hν : α = ν
    · subst hν
      rw [ite_eq_left rfl, one_smul, LinearMap.comp_id, trace_centralIdempotent_mul_symIdemRight,
        ite_eq_right hnot]
    · rw [ite_eq_right hν, zero_smul, LinearMap.comp_zero, map_zero]

/-- Adjacent Jucys–Murphy commutation relation: for `a + 1 < N`,
`s_a * J_a - J_{a+1} * s_a = -1`. -/
private theorem swap_mul_jucysMurphy_sub {N a : ℕ} (ha : a + 1 < N) :
    let ia : Fin N := ⟨a, by omega⟩
    let ib : Fin N := ⟨a + 1, ha⟩
    single (swap ia ib) (1 : ℂ) * jucysMurphy N ia -
      jucysMurphy N ib * single (swap ia ib) (1 : ℂ) = -1 := by
  intro ia ib
  have hab : ia < ib := Fin.lt_def.2 (Nat.lt_succ_self a)
  have hfilt : (univ.filter fun i : Fin N => i < ib) =
      insert ia (univ.filter fun i : Fin N => i < ia) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, ia, ib]; omega
  have hnotmem : ia ∉ univ.filter (fun i : Fin N => i < ia) := by simp
  have hJ_split : jucysMurphy N ib = single (swap ia ib) 1 +
      ∑ i ∈ univ.filter (fun i : Fin N => i < ia), single (swap i ib) (1 : ℂ) := by
    unfold jucysMurphy; rw [hfilt, Finset.sum_insert hnotmem]
  rw [hJ_split, add_mul, MonoidAlgebra.single_mul_single, swap_mul_self, mul_one,
    ← MonoidAlgebra.one_def, jucysMurphy, Finset.mul_sum, Finset.sum_mul]
  have hsum_eq : (∑ i ∈ univ.filter (fun i : Fin N => i < ia),
      single (swap ia ib) (1 : ℂ) * single (swap i ia) 1) =
      ∑ i ∈ univ.filter (fun i : Fin N => i < ia),
      single (swap i ib) (1 : ℂ) * single (swap ia ib) 1 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < ia := (Finset.mem_filter.1 hi).2
    have h1 : i ≠ ia := hlt.ne
    have h2 : i ≠ ib := (lt_trans hlt hab).ne
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one]
    congr 1
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [swap_apply_of_ne_of_ne h1 h2]
    · by_cases hxa : x = ia
      · subst hxa; simp [swap_apply_of_ne_of_ne h1 h2]
      · by_cases hxb : x = ib
        · subst hxb; simp [swap_apply_of_ne_of_ne h2.symm hab.ne.symm, swap_apply_of_ne_of_ne h1.symm hab.ne]
        · simp [swap_apply_of_ne_of_ne hxi hxa, swap_apply_of_ne_of_ne hxi hxb,
            swap_apply_of_ne_of_ne hxa hxb]
  rw [hsum_eq]; abel

private theorem blockLeftAlg_refl {N : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    blockLeftAlg (le_refl N) x = x := by
  have hbe : ∀ σ : Perm (Fin N), blockPerm (le_refl N) σ 1 = σ := fun σ => by
    ext j; exact congrArg Fin.val (blockPerm_one_apply_castLE (le_refl N) σ j)
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single σ c => rw [blockLeftAlg_single, hbe]

private theorem list_ofFn_comm_mul {N n : ℕ} (f : Fin n → MonoidAlgebra ℂ (Perm (Fin N)))
    (a : MonoidAlgebra ℂ (Perm (Fin N))) (hcomm : ∀ r, a * f r = f r * a) :
    a * (List.ofFn f).prod = (List.ofFn f).prod * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, hcomm 0, mul_assoc,
      ih (fun r => f r.succ) (fun r => hcomm r.succ), mul_assoc]

private theorem list_ofFn_star {N n : ℕ} (f : Fin n → MonoidAlgebra ℂ (Perm (Fin N)))
    (hst : ∀ r, starAlg (f r) = f r) (hcomm : ∀ r₁ r₂, f r₁ * f r₂ = f r₂ * f r₁) :
    starAlg (List.ofFn f).prod = (List.ofFn f).prod := by
  induction n with
  | zero => simp [starAlg_one]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, starAlg_mul, hst 0,
      ih (fun r => f r.succ) (fun r => hst r.succ) (fun r₁ r₂ => hcomm r₁.succ r₂.succ),
      ← list_ofFn_comm_mul (fun r => f r.succ) (f 0) (fun r => hcomm 0 r.succ)]

private theorem list_ofFn_idem {N n : ℕ} (f : Fin n → MonoidAlgebra ℂ (Perm (Fin N)))
    (hid : ∀ r, f r * f r = f r) (hcomm : ∀ r₁ r₂, f r₁ * f r₂ = f r₂ * f r₁) (r₀ : Fin n) :
    f r₀ * (List.ofFn f).prod = (List.ofFn f).prod := by
  induction n with
  | zero => exact r₀.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun r => ?_) r₀
    · rw [← mul_assoc, hid 0]
    · rw [← mul_assoc, hcomm r.succ 0, mul_assoc, ih (fun j => f j.succ) (fun j => hid j.succ)
        (fun j₁ j₂ => hcomm j₁.succ j₂.succ) r]

private theorem list_ofFn_fold_mul {N n : ℕ} (f : Fin n → MonoidAlgebra ℂ (Perm (Fin N)))
    (y : MonoidAlgebra ℂ (Perm (Fin N))) (hf : ∀ r, f r * y = y) :
    (List.ofFn f).prod * y = y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih (fun r => f r.succ) (fun r => hf r.succ), hf 0]

private theorem list_ofFn_replace {N n : ℕ} (k0 : Fin n)
    (g : Fin n → MonoidAlgebra ℂ (Perm (Fin N))) (a : MonoidAlgebra ℂ (Perm (Fin N)))
    (hag : ∀ r, a * g r = g r * a) :
    a * (List.ofFn fun r : Fin n => if r = k0 then 1 else g r).prod =
      (List.ofFn fun r : Fin n => if r = k0 then a else g r).prod := by
  induction n with
  | zero => exact k0.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun k0' => ?_) k0
    · simp only [↓reduceIte, one_mul, Fin.succ_ne_zero]
    · have hne : (0 : Fin (n + 1)) ≠ k0'.succ := (Fin.succ_ne_zero k0').symm
      simp only [hne, ↓reduceIte, Fin.succ_inj]
      rw [← mul_assoc, hag 0, mul_assoc, ih k0' (fun r => g r.succ) (fun r => hag r.succ)]

private def stripCells {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p)) :
    Finset (ℕ × ℕ) :=
  (YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition β).cells

private def stripPrefCells {m p : ℕ} (β : Nat.Partition m) {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (π : Perm (Fin p)) (r : Fin (p + 1)) :
    Finset (ℕ × ℕ) :=
  (YoungDiagram.ofPartition β).cells ∪
    (univ.filter fun j : Fin p => (j : ℕ) < (r : ℕ)).image fun j => (eX (π j)).1

private def stripIsLegal {m p : ℕ} (β : Nat.Partition m) {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (π : Perm (Fin p)) : Prop :=
  ∀ r : Fin (p + 1), ∃ lam : Nat.Partition (m + r.1),
    (YoungDiagram.ofPartition lam).cells = stripPrefCells β eX π r

private noncomputable def stripStepPart {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    {eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))} {π : Perm (Fin p)}
    (hπ : stripIsLegal β eX π) (r : Fin (p + 1)) : Nat.Partition (m + r.1) :=
  (hπ r).choose

private theorem stripStepPart_cells {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    {eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))} {π : Perm (Fin p)}
    (hπ : stripIsLegal β eX π) (r : Fin (p + 1)) :
    (YoungDiagram.ofPartition (stripStepPart hπ r)).cells = stripPrefCells β eX π r :=
  (hπ r).choose_spec

open Classical in
private noncomputable def stripPathIdem {m p : ℕ} (β : Nat.Partition m) {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (π : Perm (Fin p)) :
    MonoidAlgebra ℂ (Perm (Fin (m + p))) :=
  if h : stripIsLegal β eX π then
    (List.ofFn fun r : Fin (p + 1) =>
      blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (stripStepPart h r))).prod
  else 0

private noncomputable def stripWeightL {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (π : Perm (Fin p)) : ℚ :=
  ∏ a : Fin p, ∏ b ∈ Ioi a,
    (1 + 1 / ((boxContent (eX (π b)).1 : ℚ) - (boxContent (eX (π a)).1 : ℚ)))

private noncomputable def pieriE {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p)) :
    MonoidAlgebra ℂ (Perm (Fin (m + p))) :=
  blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * centralIdempotent α *
    symIdemRight m p

private theorem pieriE_eq_right {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p)) :
    pieriE β α =
      (blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * symIdemRight m p) *
        centralIdempotent α := by
  simp only [pieriE, mul_assoc, ← centralIdempotent_mul_comm]

private theorem pieriE_star {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p)) :
    starAlg (pieriE β α) = pieriE β α := by
  have hcomm := symIdemRight_mul_comm_blockLeftAlg (p := p) β
  rw [pieriE_eq_right, starAlg_mul, starAlg_mul, starAlg_centralIdempotent, starAlg_symIdemRight,
    starAlg_blockLeftAlg, starAlg_centralIdempotent, hcomm, ← centralIdempotent_mul_comm]

private theorem pieriE_idem {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p)) :
    pieriE β α * pieriE β α = pieriE β α := by
  rw [pieriE_eq_right]
  set B := blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * symIdemRight m p
  calc (B * centralIdempotent α) * (B * centralIdempotent α)
      = (B * B) * (centralIdempotent α * centralIdempotent α) := by
        rw [mul_assoc B, ← mul_assoc (centralIdempotent α) B,
          ← centralIdempotent_mul_comm α B, mul_assoc B (centralIdempotent α), ← mul_assoc B B]
    _ = B * centralIdempotent α := by rw [pieriIdem_mul_self, centralIdempotent_mul_self]

private theorem pieriE_abs_left {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p)) :
    (blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * centralIdempotent α) *
      pieriE β α = pieriE β α := by
  set B := blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β)
  change (B * centralIdempotent α) * (B * centralIdempotent α * symIdemRight m p) =
    B * centralIdempotent α * symIdemRight m p
  have h1 : (B * centralIdempotent α) * (B * centralIdempotent α) = B * centralIdempotent α := by
    calc (B * centralIdempotent α) * (B * centralIdempotent α)
        = (B * B) * (centralIdempotent α * centralIdempotent α) := by
          rw [mul_assoc B, ← mul_assoc (centralIdempotent α) B,
            ← centralIdempotent_mul_comm α B, mul_assoc B (centralIdempotent α), ← mul_assoc B B]
      _ = B * centralIdempotent α := by
          rw [← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self]
  rw [← mul_assoc (B * centralIdempotent α), h1]

private theorem pieriE_abs_right {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p)) :
    pieriE β α * (blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * centralIdempotent α) =
      pieriE β α := by
  have h1 := congrArg starAlg (pieriE_abs_left β α)
  rw [starAlg_mul, starAlg_mul, pieriE_star, starAlg_centralIdempotent, starAlg_blockLeftAlg,
    starAlg_centralIdempotent, ← centralIdempotent_mul_comm] at h1
  exact h1

private theorem stripPathIdem_star {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (π : Perm (Fin p)) :
    starAlg (stripPathIdem β eX π) = stripPathIdem β eX π := by
  unfold stripPathIdem; split_ifs with h
  · exact list_ofFn_star _
      (fun r => by rw [starAlg_blockLeftAlg, starAlg_centralIdempotent])
      (fun r₁ r₂ => blockLeftAlg_centralIdempotent_comm_all _ _ _ _)
  · exact starAlg_zero

private theorem stripPathIdem_step_mul {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    {eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))} {π : Perm (Fin p)}
    (hπ : stripIsLegal β eX π) (r : Fin (p + 1)) :
    blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (stripStepPart hπ r)) *
      stripPathIdem β eX π = stripPathIdem β eX π := by
  simp only [stripPathIdem, dite_eq_left hπ]
  exact list_ofFn_idem
    (fun j : Fin (p + 1) => blockLeftAlg (show m + j.1 ≤ m + p by omega)
      (centralIdempotent (stripStepPart hπ j)))
    (fun j => by rw [← map_mul, centralIdempotent_mul_self])
    (fun j₁ j₂ => blockLeftAlg_centralIdempotent_comm_all _ _ _ _) r

private theorem stripPathIdem_comm_blk {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (π : Perm (Fin p))
    {r : ℕ} (hr : r ≤ m + p) (lam : Nat.Partition r) :
    blockLeftAlg hr (centralIdempotent lam) * stripPathIdem β eX π =
      stripPathIdem β eX π * blockLeftAlg hr (centralIdempotent lam) := by
  unfold stripPathIdem; split_ifs with h
  · exact list_ofFn_comm_mul _ _ fun j => blockLeftAlg_centralIdempotent_comm_all _ _ _ _
  · simp

private theorem stripPathIdem_mul_self {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (π : Perm (Fin p)) :
    stripPathIdem β eX π * stripPathIdem β eX π = stripPathIdem β eX π := by
  by_cases h : stripIsLegal β eX π
  · have hdef : stripPathIdem β eX π = (List.ofFn fun r : Fin (p + 1) =>
        blockLeftAlg (show m + r.1 ≤ m + p by omega)
          (centralIdempotent (stripStepPart h r))).prod := by
      simp [stripPathIdem, h]
    conv_lhs => lhs; rw [hdef]
    exact list_ofFn_fold_mul
      (fun r : Fin (p + 1) => blockLeftAlg (show m + r.1 ≤ m + p by omega)
        (centralIdempotent (stripStepPart h r)))
      (stripPathIdem β eX π) (fun r => stripPathIdem_step_mul h r)
  · simp [stripPathIdem, h]

private theorem stripPathIdem_mul_of_ne {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) {π₁ π₂ : Perm (Fin p)} (hne : π₁ ≠ π₂) :
    stripPathIdem β eX π₁ * stripPathIdem β eX π₂ = 0 := by
  classical
  by_cases h1 : stripIsLegal β eX π₁
  · by_cases h2 : stripIsLegal β eX π₂
    · have hex : ∃ j : Fin p, π₁ j ≠ π₂ j := by
        by_contra h; push Not at h; exact hne (Equiv.ext h)
      set j₀ := Nat.find (show ∃ n : ℕ, ∃ hn : n < p, π₁ ⟨n, hn⟩ ≠ π₂ ⟨n, hn⟩ from
        let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩)
      obtain ⟨hj₀_lt, hj₀_ne⟩ := Nat.find_spec
        (show ∃ n : ℕ, ∃ hn : n < p, π₁ ⟨n, hn⟩ ≠ π₂ ⟨n, hn⟩ from
          let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩)
      have hprev : ∀ i : Fin p, i.1 < j₀ → π₁ i = π₂ i := fun i hi => by
        by_contra h
        exact Nat.find_min (show ∃ n : ℕ, ∃ hn : n < p, π₁ ⟨n, hn⟩ ≠ π₂ ⟨n, hn⟩ from
          let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩) hi ⟨i.2, h⟩
      set r : Fin (p + 1) := ⟨j₀ + 1, by omega⟩
      have hpart_ne : stripStepPart h1 r ≠ stripStepPart h2 r := by
        intro heq
        have hc := congrArg (fun ν => (YoungDiagram.ofPartition ν).cells) heq
        rw [stripStepPart_cells h1 r, stripStepPart_cells h2 r] at hc
        have hmem : (eX (π₁ ⟨j₀, hj₀_lt⟩)).1 ∈ stripPrefCells β eX π₁ r :=
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨j₀, hj₀_lt⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self j₀⟩, rfl⟩)
        rw [hc] at hmem
        rcases Finset.mem_union.1 hmem with hβ | himg
        · exact (Finset.mem_sdiff.1 (eX (π₁ ⟨j₀, hj₀_lt⟩)).2).2 hβ
        · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.1 himg
          have hjlt : j.1 < j₀ + 1 := (Finset.mem_filter.1 hj).2
          have heq_p : π₁ ⟨j₀, hj₀_lt⟩ = π₂ j := eX.injective (Subtype.ext hj_eq.symm)
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hjlt) with hlt | heqj
          · rw [← hprev j hlt] at heq_p
            have := congrArg Fin.val (π₁.injective heq_p)
            simp at this; omega
          · exact hj₀_ne (heq_p.trans (congrArg π₂ (Fin.ext heqj)))
      rw [← stripPathIdem_step_mul h1 r, ← stripPathIdem_step_mul h2 r, mul_assoc,
        ← mul_assoc (stripPathIdem β eX π₁), ← stripPathIdem_comm_blk eX π₁, mul_assoc,
        ← mul_assoc (blockLeftAlg _ _), ← map_mul, centralIdempotent_mul_of_ne hpart_ne,
        map_zero, zero_mul]
    · simp [stripPathIdem, h2]
  · simp [stripPathIdem, h1]

private theorem sum_stripPathIdem_eq {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p))
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) :
    ∑ π : Perm (Fin p), stripPathIdem β eX π =
      blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * centralIdempotent α := by
  classical
  let chainProd (f : (r : Fin (p + 1)) → Nat.Partition (m + r.1)) :
      MonoidAlgebra ℂ (Perm (Fin (m + p))) :=
    (List.ofFn fun r : Fin (p + 1) =>
      blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (f r))).prod
  have hchain_sum : ∀ t (ht : t ≤ p),
      ∑ f : (r : Fin (t + 1)) → Nat.Partition (m + r.1),
        (if f 0 = β then (List.ofFn fun r : Fin (t + 1) =>
          blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (f r))).prod else 0) =
      blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) := by
    intro t ht
    induction t with
    | zero =>
      let f0 : (r : Fin 1) → Nat.Partition (m + r.1) :=
        fun r => Fin.cases (motive := fun r : Fin 1 => Nat.Partition (m + r.1)) β (fun i => i.elim0) r
      rw [Finset.sum_eq_single_of_mem f0 (Finset.mem_univ _)]
      · simp [f0, List.ofFn_succ]
      · intro f _ hf
        rw [ite_eq_right fun h0 => hf (funext fun r => by
          rw [Subsingleton.elim r 0]; exact h0)]
    | succ t ih =>
      let eF : (((r : Fin (t + 1)) → Nat.Partition (m + r.1)) × Nat.Partition (m + (t + 1))) ≃
          ((r : Fin (t + 2)) → Nat.Partition (m + r.1)) :=
        { toFun := fun gx r =>
            Fin.lastCases (motive := fun r : Fin (t + 2) => Nat.Partition (m + r.1)) gx.2 gx.1 r
          invFun := fun f => (fun r => f r.castSucc, f (Fin.last (t + 1)))
          left_inv := fun ⟨g, x⟩ => Prod.ext (funext fun r => by simp) (by simp)
          right_inv := fun f => funext fun r => by
            refine Fin.lastCases ?_ (fun r' => ?_) r <;> simp }
      rw [← Fintype.sum_equiv eF _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hstep : ∀ (g : (r : Fin (t + 1)) → Nat.Partition (m + r.1))
          (x : Nat.Partition (m + (t + 1))),
          (if eF (g, x) 0 = β then (List.ofFn fun r : Fin (t + 2) =>
            blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (eF (g, x) r))).prod
            else 0) =
          (if g 0 = β then (List.ofFn fun r : Fin (t + 1) =>
            blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (g r))).prod else 0) *
            blockLeftAlg (show m + (t + 1) ≤ m + p by omega) (centralIdempotent x) := by
        intro g x
        have h0 : eF (g, x) 0 = g 0 :=
          Fin.lastCases_castSucc (motive := fun r : Fin (t + 2) => Nat.Partition (m + r.1)) (last := x) (0 : Fin (t + 1))
        by_cases hg : g 0 = β
        · have hL0 : eF (g, x) 0 = β := h0.trans hg
          rw [ite_eq_left hL0, ite_eq_left hg]
          rw [List.ofFn_succ' (f := fun r : Fin (t + 2) =>
            blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (eF (g, x) r))),
            List.prod_concat]
          have hL : (List.ofFn fun r : Fin (t + 1) =>
              blockLeftAlg (show m + r.castSucc.1 ≤ m + p by omega)
                (centralIdempotent (eF (g, x) r.castSucc))) =
              (List.ofFn fun r : Fin (t + 1) =>
              blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (g r))) :=
            List.ofFn_inj.2 (funext fun r => by
              simp only [eF, Equiv.coe_fn_mk, Fin.lastCases_castSucc])
          have hR : blockLeftAlg (show m + (Fin.last (t + 1)).1 ≤ m + p by omega)
              (centralIdempotent (eF (g, x) (Fin.last (t + 1)))) =
              blockLeftAlg (show m + (t + 1) ≤ m + p by omega) (centralIdempotent x) := by
            simp only [eF, Equiv.coe_fn_mk, Fin.lastCases_last]
          rw [hL, hR]
        · have hL0 : eF (g, x) 0 ≠ β := fun h => hg (h0.symm.trans h)
          rw [ite_eq_right hL0, ite_eq_right hg, zero_mul]
      simp_rw [hstep, ← Finset.mul_sum, ← map_sum, sum_centralIdempotent, map_one, mul_one]
      exact ih (by omega)
  have htotal : ∑ f : (r : Fin (p + 1)) → Nat.Partition (m + r.1),
      (if f 0 = β ∧ f (Fin.last p) = α then chainProd f else 0) =
      blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * centralIdempotent α := by
    have h1 := congrArg (· * centralIdempotent α) (hchain_sum p le_rfl)
    rw [Finset.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h0 : f 0 = β
    · by_cases hp : f (Fin.last p) = α
      · rw [ite_eq_left ⟨h0, hp⟩, ite_eq_left h0]
        simp only [chainProd]
        rw [← blockLeftAlg_refl (centralIdempotent α),
          ← list_ofFn_comm_mul _ _ (fun r => blockLeftAlg_centralIdempotent_comm_all _ _ _ _)]
        have hm1 := list_ofFn_idem (fun r : Fin (p + 1) =>
          blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (f r)))
          (fun r => by rw [← map_mul, centralIdempotent_mul_self])
          (fun r₁ r₂ => blockLeftAlg_centralIdempotent_comm_all _ _ _ _) (Fin.last p)
        rw [hp] at hm1
        exact hm1.symm
      · rw [ite_eq_right (fun h => hp h.2), ite_eq_left h0]
        rw [List.ofFn_succ', List.prod_concat, mul_assoc]
        have hcast : blockLeftAlg (show m + (Fin.last p).1 ≤ m + p by omega)
            (centralIdempotent (f (Fin.last p))) = centralIdempotent (f (Fin.last p)) :=
          blockLeftAlg_refl _
        rw [hcast, centralIdempotent_mul_of_ne hp, mul_zero]
    · rw [ite_eq_right (fun h => h0 h.1), ite_eq_right h0, zero_mul]
  rw [← htotal]
  have hchain_zero_of_not_mono : ∀ f : (r : Fin (p + 1)) → Nat.Partition (m + r.1),
      (∃ r : Fin p, ¬ YoungDiagram.ofPartition (f r.castSucc) ≤ YoungDiagram.ofPartition (f r.succ)) →
      chainProd f = 0 := by
    intro f ⟨r₀, hnot⟩
    have hkill : blockLeftAlg (show m + r₀.castSucc.1 ≤ m + p by omega)
        (centralIdempotent (f r₀.castSucc)) *
        blockLeftAlg (show m + r₀.succ.1 ≤ m + p by omega)
        (centralIdempotent (f r₀.succ)) = 0 := by
      have hcomp := blockLeftAlg_comp (Nat.le_succ (m + r₀.1)) (show m + (r₀.1 + 1) ≤ m + p by omega)
        (centralIdempotent (f r₀.castSucc))
      have heq1 : blockLeftAlg (show m + r₀.castSucc.1 ≤ m + p by omega)
          (centralIdempotent (f r₀.castSucc)) =
          blockLeftAlg (show m + (r₀.1 + 1) ≤ m + p by omega)
            (blockLeftAlg (Nat.le_succ (m + r₀.1)) (centralIdempotent (f r₀.castSucc))) := hcomp.symm
      rw [heq1, ← map_mul, blockLeftAlg_centralIdempotent_mul_eq_zero_of_not_le _ _ hnot, map_zero]
    have h1 := list_ofFn_idem (fun r : Fin (p + 1) =>
      blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (f r)))
      (fun r => by rw [← map_mul, centralIdempotent_mul_self])
      (fun r₁ r₂ => blockLeftAlg_centralIdempotent_comm_all _ _ _ _) r₀.castSucc
    have h2 := list_ofFn_idem (fun r : Fin (p + 1) =>
      blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (f r)))
      (fun r => by rw [← map_mul, centralIdempotent_mul_self])
      (fun r₁ r₂ => blockLeftAlg_centralIdempotent_comm_all _ _ _ _) r₀.succ
    change (List.ofFn _).prod = 0
    rw [← h2, ← h1, ← mul_assoc,
      blockLeftAlg_centralIdempotent_comm_all _ _ (f r₀.succ) (f r₀.castSucc), hkill, zero_mul]
  have hL_sub : ∑ π : Perm (Fin p), stripPathIdem β eX π =
      ∑ π ∈ univ.filter (fun π : Perm (Fin p) => stripIsLegal β eX π), stripPathIdem β eX π := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun π : Perm (Fin p) => stripIsLegal β eX π) univ)]
    intro π _ hnot
    have hnl : ¬ stripIsLegal β eX π := fun h => hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simp [stripPathIdem, hnl]
  have hR_sub : ∑ f : (r : Fin (p + 1)) → Nat.Partition (m + r.1),
      (if f 0 = β ∧ f (Fin.last p) = α then chainProd f else 0) =
      ∑ f ∈ univ.filter (fun f : (r : Fin (p + 1)) → Nat.Partition (m + r.1) =>
        f 0 = β ∧ f (Fin.last p) = α ∧
          ∀ r : Fin p, YoungDiagram.ofPartition (f r.castSucc) ≤ YoungDiagram.ofPartition (f r.succ)),
        (if f 0 = β ∧ f (Fin.last p) = α then chainProd f else 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ univ) ?_).symm
    intro f _ hnot
    have hnf : ¬ (f 0 = β ∧ f (Fin.last p) = α ∧
        ∀ r : Fin p, YoungDiagram.ofPartition (f r.castSucc) ≤ YoungDiagram.ofPartition (f r.succ)) :=
      fun h => hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    by_cases h0 : f 0 = β ∧ f (Fin.last p) = α
    · rw [ite_eq_left h0]
      have hex : ∃ r : Fin p, ¬ YoungDiagram.ofPartition (f r.castSucc) ≤ YoungDiagram.ofPartition (f r.succ) := by
        by_contra hall; push Not at hall; exact hnf ⟨h0.1, h0.2, hall⟩
      exact hchain_zero_of_not_mono f hex
    · rw [ite_eq_right h0]
  rw [hL_sub, hR_sub]
  refine Finset.sum_bij (fun π hπ => stripStepPart (Finset.mem_filter.1 hπ).2) ?_ ?_ ?_ ?_
  · intro π hπ
    have hL : stripIsLegal β eX π := (Finset.mem_filter.1 hπ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, fun r => ?_⟩
    · refine ofPartition_injective (YoungDiagram.ext ?_)
      rw [stripStepPart_cells hL 0]; simp [stripPrefCells]
    · refine ofPartition_injective (YoungDiagram.ext ?_)
      rw [stripStepPart_cells hL (Fin.last p), stripPrefCells]
      have himg : (univ.filter fun j : Fin p => (j : ℕ) < (Fin.last p : ℕ)).image (fun j => (eX (π j)).1) =
          stripCells β α := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_last, Fin.is_lt, and_true]
        exact ⟨fun ⟨j, hj⟩ => hj ▸ (eX (π j)).2, fun hx => ⟨π.symm (eX.symm ⟨x, hx⟩), by simp⟩⟩
      rw [himg, stripCells, Finset.union_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor.1)]
    · rw [← YoungDiagram.cells_subset_iff, stripStepPart_cells hL r.castSucc, stripStepPart_cells hL r.succ]
      refine Finset.union_subset_union_right (Finset.image_subset_image ?_)
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ] at hj ⊢; omega
  · intro π₁ hπ₁ π₂ hπ₂ h
    have hL1 : stripIsLegal β eX π₁ := (Finset.mem_filter.1 hπ₁).2
    have hL2 : stripIsLegal β eX π₂ := (Finset.mem_filter.1 hπ₂).2
    by_contra hne
    have hex : ∃ j : Fin p, π₁ j ≠ π₂ j := by
      by_contra hc; push Not at hc; exact hne (Equiv.ext hc)
    set j₀ := Nat.find (show ∃ n : ℕ, ∃ hn : n < p, π₁ ⟨n, hn⟩ ≠ π₂ ⟨n, hn⟩ from
      let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩)
    obtain ⟨hj₀_lt, hj₀_ne⟩ := Nat.find_spec
      (show ∃ n : ℕ, ∃ hn : n < p, π₁ ⟨n, hn⟩ ≠ π₂ ⟨n, hn⟩ from
        let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩)
    have hprev : ∀ i : Fin p, i.1 < j₀ → π₁ i = π₂ i := fun i hi => by
      by_contra hc
      exact Nat.find_min (show ∃ n : ℕ, ∃ hn : n < p, π₁ ⟨n, hn⟩ ≠ π₂ ⟨n, hn⟩ from
        let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩) hi ⟨i.2, hc⟩
    have heqr := congrFun h ⟨j₀ + 1, by omega⟩
    have hc := congrArg (fun ν => (YoungDiagram.ofPartition ν).cells) heqr
    rw [stripStepPart_cells hL1, stripStepPart_cells hL2] at hc
    have hmem : (eX (π₁ ⟨j₀, hj₀_lt⟩)).1 ∈ stripPrefCells β eX π₁ ⟨j₀ + 1, by omega⟩ :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨j₀, hj₀_lt⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self j₀⟩, rfl⟩)
    rw [hc] at hmem
    rcases Finset.mem_union.1 hmem with hβ | himg
    · exact (Finset.mem_sdiff.1 (eX (π₁ ⟨j₀, hj₀_lt⟩)).2).2 hβ
    · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.1 himg
      have hjlt : j.1 < j₀ + 1 := (Finset.mem_filter.1 hj).2
      have heq_p : π₁ ⟨j₀, hj₀_lt⟩ = π₂ j := eX.injective (Subtype.ext hj_eq.symm)
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hjlt) with hlt | heqj
      · rw [← hprev j hlt] at heq_p
        have := congrArg Fin.val (π₁.injective heq_p); simp at this; omega
      · exact hj₀_ne (heq_p.trans (congrArg π₂ (Fin.ext heqj)))
  · intro f hf
    obtain ⟨h0, hp, hmono⟩ := (Finset.mem_filter.1 hf).2
    have hle_chain : ∀ a b : Fin (p + 1), a ≤ b →
        (YoungDiagram.ofPartition (f a)).cells ⊆ (YoungDiagram.ofPartition (f b)).cells := by
      intro a b hab
      have : ∀ d : ℕ, ∀ a' : Fin (p + 1), ∀ hd : a'.1 + d ≤ p,
          (YoungDiagram.ofPartition (f a')).cells ⊆
            (YoungDiagram.ofPartition (f ⟨a'.1 + d, by omega⟩)).cells := by
        intro d
        induction d with
        | zero => intro a' _ _; simp
        | succ d ih =>
          intro a' hd
          have hm : (YoungDiagram.ofPartition (f ⟨a'.1 + d, by omega⟩)).cells ⊆
              (YoungDiagram.ofPartition (f ⟨a'.1 + (d + 1), by omega⟩)).cells :=
            YoungDiagram.cells_subset_iff.2 (hmono ⟨a'.1 + d, by omega⟩)
          exact (ih a' (by omega)).trans hm
      have h := this (b.1 - a.1) a (by have := Fin.le_def.1 hab; omega)
      have hb : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (p + 1)) = b := Fin.ext (by have := Fin.le_def.1 hab; simp; omega)
      rwa [hb] at h
    have hstep_card : ∀ r : Fin p,
        ((YoungDiagram.ofPartition (f r.succ)).cells \ (YoungDiagram.ofPartition (f r.castSucc)).cells).card = 1 := by
      intro r
      rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 (hmono r))]
      have h1 := YoungDiagram.card_ofPartition (f r.succ)
      have h2 := YoungDiagram.card_ofPartition (f r.castSucc)
      simp only [YoungDiagram.card, Fin.val_succ, Fin.val_castSucc] at h1 h2; omega
    choose cell hcell using fun r : Fin p => Finset.card_eq_one.1 (hstep_card r)
    have hcell_mem : ∀ r : Fin p, cell r ∈ stripCells β α := fun r => by
      have hmem : cell r ∈ (YoungDiagram.ofPartition (f r.succ)).cells \
          (YoungDiagram.ofPartition (f r.castSucc)).cells := by rw [hcell r]; simp
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hmem
      refine Finset.mem_sdiff.2 ⟨?_, fun hβ => h2 ?_⟩
      · have := hle_chain r.succ (Fin.last p) (Fin.le_last _) h1; rwa [hp] at this
      · have := hle_chain 0 r.castSucc (Fin.zero_le _); rw [h0] at this; exact this hβ
    have hcell_inj : Function.Injective cell := by
      intro r₁ r₂ heq
      by_contra hne
      wlog hlt : r₁ < r₂ generalizing r₁ r₂
      · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
      have h1 : cell r₁ ∈ (YoungDiagram.ofPartition (f r₁.succ)).cells := by
        have : cell r₁ ∈ (YoungDiagram.ofPartition (f r₁.succ)).cells \
            (YoungDiagram.ofPartition (f r₁.castSucc)).cells := by rw [hcell r₁]; simp
        exact (Finset.mem_sdiff.1 this).1
      have h2 : cell r₂ ∉ (YoungDiagram.ofPartition (f r₂.castSucc)).cells := by
        have : cell r₂ ∈ (YoungDiagram.ofPartition (f r₂.succ)).cells \
            (YoungDiagram.ofPartition (f r₂.castSucc)).cells := by rw [hcell r₂]; simp
        exact (Finset.mem_sdiff.1 this).2
      have hsub := hle_chain r₁.succ r₂.castSucc (Fin.le_def.2 (by have := Fin.lt_def.1 hlt; simp; omega))
      exact h2 (heq ▸ hsub h1)
    let π : Perm (Fin p) := Equiv.ofBijective (fun r => eX.symm ⟨cell r, hcell_mem r⟩) <|
      (Finite.injective_iff_bijective).1 fun r₁ r₂ h =>
        hcell_inj (congrArg Subtype.val (eX.symm.injective h))
    have hπ_cells : ∀ r : Fin (p + 1), (YoungDiagram.ofPartition (f r)).cells = stripPrefCells β eX π r := by
      intro ⟨k, hk⟩
      induction k with
      | zero => simp [stripPrefCells, h0]
      | succ k ih =>
        have ih' := ih (by omega)
        have hsd : (YoungDiagram.ofPartition (f ⟨k + 1, hk⟩)).cells \
            (YoungDiagram.ofPartition (f ⟨k, by omega⟩)).cells = {cell ⟨k, by omega⟩} := hcell ⟨k, by omega⟩
        have hsub : (YoungDiagram.ofPartition (f ⟨k, by omega⟩)).cells ⊆
            (YoungDiagram.ofPartition (f ⟨k + 1, hk⟩)).cells :=
          YoungDiagram.cells_subset_iff.2 (hmono ⟨k, by omega⟩)
        have hun : (YoungDiagram.ofPartition (f ⟨k + 1, hk⟩)).cells =
            (YoungDiagram.ofPartition (f ⟨k, by omega⟩)).cells ∪ {cell ⟨k, by omega⟩} := by
          rw [← hsd, Finset.union_sdiff_of_subset hsub]
        rw [hun, ih']
        ext x; simp only [stripPrefCells, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        have hπk : (eX (π ⟨k, by omega⟩)).1 = cell ⟨k, by omega⟩ := by
          simp [π, Equiv.ofBijective_apply]
        constructor
        · rintro ((hx | ⟨j, hj, rfl⟩) | rfl)
          · exact Or.inl hx
          · exact Or.inr ⟨j, by omega, rfl⟩
          · exact Or.inr ⟨⟨k, by omega⟩, by simp, hπk⟩
        · rintro (hx | ⟨j, hj, rfl⟩)
          · exact Or.inl (Or.inl hx)
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
            · exact Or.inl (Or.inr ⟨j, hlt, rfl⟩)
            · right; have hj' : j = ⟨k, by omega⟩ := Fin.ext heq; rw [hj', hπk]
    have hL : stripIsLegal β eX π := fun r => ⟨f r, hπ_cells r⟩
    refine ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩, funext fun r => ?_⟩
    exact ofPartition_injective (YoungDiagram.ext ((stripStepPart_cells hL r).trans (hπ_cells r).symm))
  · intro π hπ
    have hL : stripIsLegal β eX π := (Finset.mem_filter.1 hπ).2
    have h0 : stripStepPart hL 0 = β := ofPartition_injective (YoungDiagram.ext (by
      rw [stripStepPart_cells hL 0]; simp [stripPrefCells]))
    have hp : stripStepPart hL (Fin.last p) = α := ofPartition_injective (YoungDiagram.ext (by
      rw [stripStepPart_cells hL (Fin.last p), stripPrefCells]
      have himg : (univ.filter fun j : Fin p => (j : ℕ) < (Fin.last p : ℕ)).image (fun j => (eX (π j)).1) =
          stripCells β α := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_last, Fin.is_lt, and_true]
        exact ⟨fun ⟨j, hj⟩ => hj ▸ (eX (π j)).2, fun hx => ⟨π.symm (eX.symm ⟨x, hx⟩), by simp⟩⟩
      rw [himg, stripCells, Finset.union_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor.1)]))
    simp [stripPathIdem, hL, chainProd, h0, hp]
private theorem jucysMurphy_mul_stripPathIdem {m p : ℕ} {β : Nat.Partition m}
    {α : Nat.Partition (m + p)} {eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))}
    {π : Perm (Fin p)} (hπ : stripIsLegal β eX π) (j : Fin p) :
    jucysMurphy (m + p) (Fin.natAdd m j) * stripPathIdem β eX π =
      ((boxContent (eX (π j)).1 : ℤ) : ℂ) • stripPathIdem β eX π := by
  have hlt : m + j.1 < m + p := Nat.add_lt_add_left j.2 m
  have h1 := jucysMurphy_mul_eq_smul hlt (stripStepPart hπ j.castSucc) (stripStepPart hπ j.succ)
    (stripPathIdem_step_mul hπ j.castSucc) (stripPathIdem_step_mul hπ j.succ)
  have hnotmem : (eX (π j)).1 ∉ (YoungDiagram.ofPartition (stripStepPart hπ j.castSucc)).cells := by
    rw [stripStepPart_cells hπ j.castSucc, stripPrefCells, Finset.mem_union]
    rintro (hβ | himg)
    · exact (Finset.mem_sdiff.1 (eX (π j)).2).2 hβ
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 himg
      have hilt : i.1 < j.1 := (Finset.mem_filter.1 hi).2
      have := congrArg Fin.val (π.injective (eX.injective (Subtype.ext heq)))
      omega
  have hins : (YoungDiagram.ofPartition (stripStepPart hπ j.succ)).cells =
      insert (eX (π j)).1 (YoungDiagram.ofPartition (stripStepPart hπ j.castSucc)).cells := by
    rw [stripStepPart_cells hπ j.succ, stripStepPart_cells hπ j.castSucc]
    ext x; simp only [stripPrefCells, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hβ | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hβ)
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt' | heq
        · exact Or.inr (Or.inr ⟨i, hlt', rfl⟩)
        · exact Or.inl (by rw [show i = j from Fin.ext heq])
    · rintro (rfl | hβ | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨j, Nat.lt_succ_self j.1, rfl⟩
      · exact Or.inl hβ
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
  have hcs := contentSum_sub_contentSum_of_cells_eq_insert (stripStepPart hπ j.castSucc)
    (stripStepPart hπ j.succ) hnotmem hins
  have hcsC : ((contentSum (stripStepPart hπ j.succ) : ℂ) -
      (contentSum (stripStepPart hπ j.castSucc) : ℂ)) =
      ((boxContent (eX (π j)).1 : ℤ) : ℂ) := by
    have : (contentSum (stripStepPart hπ j.succ) : ℤ) -
        (contentSum (stripStepPart hπ j.castSucc) : ℤ) = boxContent (eX (π j)).1 := hcs
    exact_mod_cast this
  rw [hcsC] at h1
  exact h1

private theorem stripPathIdem_mul_jucysMurphy {m p : ℕ} {β : Nat.Partition m}
    {α : Nat.Partition (m + p)} {eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))}
    {π : Perm (Fin p)} (hπ : stripIsLegal β eX π) (j : Fin p) :
    stripPathIdem β eX π * jucysMurphy (m + p) (Fin.natAdd m j) =
      ((boxContent (eX (π j)).1 : ℤ) : ℂ) • stripPathIdem β eX π := by
  have h := congrArg starAlg (jucysMurphy_mul_stripPathIdem hπ j)
  rw [starAlg_mul, stripPathIdem_star, starAlg_jucysMurphy, starAlg_smul, stripPathIdem_star] at h
  simpa using h

private theorem horizStrip_adj_of_content_succ {m p : ℕ} {β : Nat.Partition m}
    {α : Nat.Partition (m + p)}
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    {x y : ℕ × ℕ} (hx : x ∈ stripCells β α) (hy : y ∈ stripCells β α)
    (hdiff : boxContent x = boxContent y + 1) :
    y.1 = x.1 ∧ y.2 + 1 = x.2 := by
  have hxα : x ∈ YoungDiagram.ofPartition α := (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx).1
  have hyα : y ∈ YoungDiagram.ofPartition α := (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hy).1
  have hxbot : x.1 + 1 = (YoungDiagram.ofPartition α).colLen x.2 := by
    have h1 : x.1 < (YoungDiagram.ofPartition α).colLen x.2 := (YoungDiagram.mem_iff_lt_colLen).1 hxα
    by_contra hne
    have hbelow : (x.1 + 1, x.2) ∈ YoungDiagram.ofPartition α :=
      (YoungDiagram.mem_iff_lt_colLen).2 (by omega)
    have hnotβ : (x.1 + 1, x.2) ∉ YoungDiagram.ofPartition β := fun hβ =>
      (Finset.mem_sdiff.1 hx).2 ((YoungDiagram.mem_cells _).2
        ((YoungDiagram.ofPartition β).up_left_mem (Nat.le_succ x.1) le_rfl hβ))
    have heq := hhor.2 x hx (x.1 + 1, x.2)
      (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hbelow,
        fun h => hnotβ ((YoungDiagram.mem_cells _).1 h)⟩) rfl
    have := (Prod.mk.inj heq).1; omega
  have hybot : y.1 + 1 = (YoungDiagram.ofPartition α).colLen y.2 := by
    have h1 : y.1 < (YoungDiagram.ofPartition α).colLen y.2 := (YoungDiagram.mem_iff_lt_colLen).1 hyα
    by_contra hne
    have hbelow : (y.1 + 1, y.2) ∈ YoungDiagram.ofPartition α :=
      (YoungDiagram.mem_iff_lt_colLen).2 (by omega)
    have hnotβ : (y.1 + 1, y.2) ∉ YoungDiagram.ofPartition β := fun hβ =>
      (Finset.mem_sdiff.1 hy).2 ((YoungDiagram.mem_cells _).2
        ((YoungDiagram.ofPartition β).up_left_mem (Nat.le_succ y.1) le_rfl hβ))
    have heq := hhor.2 y hy (y.1 + 1, y.2)
      (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hbelow,
        fun h => hnotβ ((YoungDiagram.mem_cells _).1 h)⟩) rfl
    have := (Prod.mk.inj heq).1; omega
  have hcol_ne : x.2 ≠ y.2 := fun h => by
    have := hhor.2 x hx y hy h; subst this; simp [boxContent] at hdiff
  rcases lt_or_gt_of_ne hcol_ne with hlt | hgt
  · have hanti := (YoungDiagram.ofPartition α).colLen_anti x.2 y.2 hlt.le
    simp only [boxContent] at hdiff; omega
  · have hanti := (YoungDiagram.ofPartition α).colLen_anti y.2 x.2 hgt.le
    simp only [boxContent] at hdiff; omega

private theorem stripIsLegal_mul_swap {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    {eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))} {π : Perm (Fin p)}
    (hπ : stripIsLegal β eX π) {i : Fin p} (hi : i.1 + 1 < p)
    (hd1 : boxContent (eX (π ⟨i.1 + 1, hi⟩)).1 - boxContent (eX (π i)).1 ≠ 1) :
    stripIsLegal β eX (π * swap i ⟨i.1 + 1, hi⟩) := by
  set i' : Fin p := ⟨i.1 + 1, hi⟩
  set π' : Perm (Fin p) := π * swap i i'
  have hii' : i ≠ i' := fun h => by have := congrArg Fin.val h; simp [i'] at this
  intro r
  by_cases hr : r.1 = i.1 + 1
  · set x1 := (eX (π i)).1
    set x2 := (eX (π i')).1
    have hx12_ne : x1 ≠ x2 := fun h => hii' (π.injective (eX.injective (Subtype.ext h)))
    have hS_eq : stripPrefCells β eX π' r =
        insert x2 (YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).cells := by
      rw [stripStepPart_cells hπ i.castSucc]
      ext y; simp only [stripPrefCells, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, hr]
      constructor
      · rintro (hβ | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inl hβ)
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
          · have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
            have hji' : j ≠ i' := fun h => by subst h; simp [i'] at hlt
            exact Or.inr (Or.inr ⟨j, hlt, by simp [π', Perm.mul_apply, swap_apply_of_ne_of_ne hji hji']⟩)
          · exact Or.inl (by rw [show j = i from Fin.ext heq]; simp [π', Perm.mul_apply, x2])
      · rintro (rfl | hβ | ⟨j, hj, rfl⟩)
        · exact Or.inr ⟨i, Nat.lt_succ_self i.1, by simp [π', Perm.mul_apply, x2]⟩
        · exact Or.inl hβ
        · have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
          have hji' : j ≠ i' := fun h => by subst h; simp [i'] at hj
          exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, by simp [π', Perm.mul_apply, swap_apply_of_ne_of_ne hji hji']⟩
    have hx2_notmem : x2 ∉ (YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).cells := by
      rw [stripStepPart_cells hπ i.castSucc, stripPrefCells, Finset.mem_union]
      rintro (hβ | himg)
      · exact (Finset.mem_sdiff.1 (eX (π i')).2).2 hβ
      · obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 himg
        have h1 := congrArg Fin.val (π.injective (eX.injective (Subtype.ext heq)))
        have h2 := (Finset.mem_filter.1 hj).2; simp [i', Fin.val_castSucc] at h1 h2; omega
    have hlower : IsLowerSet (stripPrefCells β eX π' r : Set (ℕ × ℕ)) := by
      intro a b hab ha
      simp only [Finset.mem_coe, hS_eq, Finset.mem_insert] at ha ⊢
      rcases ha with rfl | ha'
      · by_cases hba : b = x2
        · exact Or.inl hba
        · right
          have hx2_in : x2 ∈ (YoungDiagram.ofPartition (stripStepPart hπ ⟨i.1 + 2, by omega⟩)).cells := by
            rw [stripStepPart_cells hπ ⟨i.1 + 2, by omega⟩]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i',
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [i']⟩, rfl⟩)
          have hb_in : b ∈ (YoungDiagram.ofPartition (stripStepPart hπ ⟨i.1 + 2, by omega⟩)).cells :=
            (YoungDiagram.mem_cells _).2
              ((YoungDiagram.ofPartition (stripStepPart hπ ⟨i.1 + 2, by omega⟩)).up_left_mem
                hab.1 hab.2 ((YoungDiagram.mem_cells _).1 hx2_in))
          rw [stripStepPart_cells hπ ⟨i.1 + 2, by omega⟩, stripPrefCells, Finset.mem_union] at hb_in
          rw [stripStepPart_cells hπ i.castSucc, stripPrefCells, Finset.mem_union]
          rcases hb_in with hβ | himg
          · exact Or.inl hβ
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 himg
            have hjlt : j.1 < i.1 + 2 := (Finset.mem_filter.1 hj).2
            by_cases hji' : j = i'
            · rw [hji'] at hba; exact absurd rfl hba
            · by_cases hji : j = i
              · rw [hji] at hab ⊢
                have hcol_ne : x1.2 ≠ x2.2 := fun h => hx12_ne (hhor.2 x1 (eX (π i)).2 x2 (eX (π i')).2 h)
                have hx1_lt_col : x1.2 < x2.2 := lt_of_le_of_ne hab.2 hcol_ne
                have hx1_le_row : x1.1 ≤ x2.1 := hab.1
                have hx2_le_row : x2.1 ≤ x1.1 := by
                  have hx1α : x1 ∈ YoungDiagram.ofPartition α :=
                    (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 (eX (π i)).2).1
                  have hx2α : x2 ∈ YoungDiagram.ofPartition α :=
                    (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 (eX (π i')).2).1
                  have hbot1 : x1.1 + 1 = (YoungDiagram.ofPartition α).colLen x1.2 := by
                    have hlt1 : x1.1 < (YoungDiagram.ofPartition α).colLen x1.2 :=
                      (YoungDiagram.mem_iff_lt_colLen).1 hx1α
                    by_contra hne1
                    have hbel : (x1.1 + 1, x1.2) ∈ YoungDiagram.ofPartition α :=
                      (YoungDiagram.mem_iff_lt_colLen).2 (by omega)
                    have hnb : (x1.1 + 1, x1.2) ∉ YoungDiagram.ofPartition β := fun hβ =>
                      (Finset.mem_sdiff.1 (eX (π i)).2).2 ((YoungDiagram.mem_cells _).2
                        ((YoungDiagram.ofPartition β).up_left_mem (Nat.le_succ x1.1) le_rfl hβ))
                    have heq := hhor.2 x1 (eX (π i)).2 (x1.1 + 1, x1.2)
                      (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hbel,
                        fun h => hnb ((YoungDiagram.mem_cells _).1 h)⟩) rfl
                    have h1 := congrArg Prod.fst heq; simp at h1
                  have h2 : x2.1 < (YoungDiagram.ofPartition α).colLen x2.2 :=
                    (YoungDiagram.mem_iff_lt_colLen).1 hx2α
                  have hanti := (YoungDiagram.ofPartition α).colLen_anti x1.2 x2.2 hx1_lt_col.le
                  omega
                have hrow_eq : x1.1 = x2.1 := le_antisymm hx1_le_row hx2_le_row
                by_cases hadj : x1.2 + 1 = x2.2
                · exfalso; apply hd1
                  simp only [x1, x2, i', boxContent] at hrow_eq hadj ⊢; omega
                · exfalso
                  have hmid_le : (x1.1, x1.2 + 1) ≤ x2 := ⟨by omega, by omega⟩
                  have hmid_in : (x1.1, x1.2 + 1) ∈
                      (YoungDiagram.ofPartition (stripStepPart hπ ⟨i.1 + 2, by omega⟩)).cells :=
                    (YoungDiagram.mem_cells _).2
                      ((YoungDiagram.ofPartition (stripStepPart hπ ⟨i.1 + 2, by omega⟩)).up_left_mem
                        hmid_le.1 hmid_le.2 ((YoungDiagram.mem_cells _).1 hx2_in))
                  have hmid_ne1 : (x1.1, x1.2 + 1) ≠ x1 := fun h => by
                    have h1 := congrArg Prod.snd h; simp at h1
                  have hmid_ne2 : (x1.1, x1.2 + 1) ≠ x2 := fun h => by
                    have h1 := congrArg Prod.snd h; simp at h1; omega
                  rw [stripStepPart_cells hπ ⟨i.1 + 2, by omega⟩, stripPrefCells, Finset.mem_union] at hmid_in
                  have hmid_early : (x1.1, x1.2 + 1) ∈
                      (YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).cells := by
                    rw [stripStepPart_cells hπ i.castSucc, stripPrefCells, Finset.mem_union]
                    rcases hmid_in with hβ | himg'
                    · exact Or.inl hβ
                    · obtain ⟨j', hj', hj'eq⟩ := Finset.mem_image.1 himg'
                      have hj'lt : j'.1 < i.1 + 2 := (Finset.mem_filter.1 hj').2
                      have hne_i : j' ≠ i := fun h => hmid_ne1 (by rw [← hj'eq, h])
                      have hne_i' : j' ≠ i' := fun h => hmid_ne2 (by rw [← hj'eq, h])
                      have hj'lt' : j'.1 < i.1 := by
                        have : j'.1 ≠ i.1 := fun h => hne_i (Fin.ext h)
                        have : j'.1 ≠ i.1 + 1 := fun h => hne_i' (Fin.ext (by simpa [i'] using h))
                        omega
                      exact Or.inr (Finset.mem_image.2 ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'lt'⟩, hj'eq⟩)
                  have hx1_early : x1 ∈ (YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).cells :=
                    (YoungDiagram.mem_cells _).2
                      ((YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).up_left_mem
                        le_rfl (Nat.le_succ x1.2) ((YoungDiagram.mem_cells _).1 hmid_early))
                  rw [stripStepPart_cells hπ i.castSucc, stripPrefCells, Finset.mem_union] at hx1_early
                  rcases hx1_early with hβ | himg'
                  · exact (Finset.mem_sdiff.1 (eX (π i)).2).2 hβ
                  · obtain ⟨j', hj', hj'eq⟩ := Finset.mem_image.1 himg'
                    have h1 := congrArg Fin.val (π.injective (eX.injective (Subtype.ext hj'eq)))
                    have h2 := (Finset.mem_filter.1 hj').2; simp only [Fin.val_castSucc] at h2; omega
              · have hjlt' : j.1 < i.1 := by
                  have : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
                  have : j.1 ≠ i.1 + 1 := fun h => hji' (Fin.ext (by simpa [i'] using h))
                  omega
                exact Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjlt'⟩, rfl⟩)
      · exact Or.inr ((YoungDiagram.mem_cells _).2
          ((YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).up_left_mem
            hab.1 hab.2 ((YoungDiagram.mem_cells _).1 ha')))
    let YD : YoungDiagram := ⟨stripPrefCells β eX π' r, hlower⟩
    have hYD_card : YD.card = m + r.1 := by
      change (stripPrefCells β eX π' r).card = m + r.1
      rw [hS_eq, Finset.card_insert_of_notMem hx2_notmem]
      have hcard := YoungDiagram.card_ofPartition (stripStepPart hπ i.castSucc)
      simp only [YoungDiagram.card, Fin.val_castSucc] at hcard; omega
    exact ⟨YD.toPartition hYD_card, by rw [YoungDiagram.ofPartition_toPartition]⟩
  · refine ⟨stripStepPart hπ r, ?_⟩
    rw [stripStepPart_cells hπ r]
    ext y; simp only [stripPrefCells, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hlt_iff : ∀ j : Fin p, ((swap i i' j : Fin p) : ℕ) < r.1 ↔ (j : ℕ) < r.1 := by
      intro j
      by_cases h1 : j = i
      · subst h1; simp only [swap_apply_left, i']; omega
      · by_cases h2 : j = i'
        · subst h2; simp only [swap_apply_right, i']; omega
        · rw [swap_apply_of_ne_of_ne h1 h2]
    constructor
    · rintro (hβ | ⟨j, hj, rfl⟩)
      · exact Or.inl hβ
      · exact Or.inr ⟨swap i i' j, (hlt_iff j).2 hj, by simp [π', Perm.mul_apply]⟩
    · rintro (hβ | ⟨j, hj, rfl⟩)
      · exact Or.inl hβ
      · exact Or.inr ⟨swap i i' j, (hlt_iff j).2 hj, by simp [π', Perm.mul_apply]⟩

private theorem stripPathIdem_swap_ratio {m p : ℕ} {β : Nat.Partition m}
    {α : Nat.Partition (m + p)}
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ)))
    (u : MonoidAlgebra ℂ (Perm (Fin (m + p)))) {π : Perm (Fin p)}
    (hπ : stripIsLegal β eX π) {i : Fin p} (hi : i.1 + 1 < p)
    (hd : let d : ℤ := boxContent (eX (π ⟨i.1 + 1, hi⟩)).1 - boxContent (eX (π i)).1
          d ≠ 1 ∧ d ≠ -1) :
    let i' : Fin p := ⟨i.1 + 1, hi⟩
    let d : ℤ := boxContent (eX (π i')).1 - boxContent (eX (π i)).1
    let E := pieriE β α
    ∃ _hπ' : stripIsLegal β eX (π * swap i i'),
      algInner (stripPathIdem β eX π * (E * u)) (stripPathIdem β eX π * (E * u)) *
          (1 - ((d : ℚ)⁻¹ : ℂ)) =
        algInner (stripPathIdem β eX (π * swap i i') * (E * u))
            (stripPathIdem β eX (π * swap i i') * (E * u)) *
          (1 + ((d : ℚ)⁻¹ : ℂ)) := by
  intro i' d E
  set π' : Perm (Fin p) := π * swap i i'
  have hii' : i ≠ i' := fun h => by have := congrArg Fin.val h; simp [i'] at this
  have hXinj : Set.InjOn boxContent (stripCells β α : Set (ℕ × ℕ)) :=
    boxContent_injOn_of_isLegalRemoval ⟨YoungDiagram.ofPartition β, hhor, rfl⟩
  have hd0 : d ≠ 0 := sub_ne_zero.2 fun h =>
    hii' (π.injective (eX.injective (Subtype.ext (hXinj (eX (π i')).2 (eX (π i)).2 h)))).symm
  have hπ'_legal : stripIsLegal β eX π' := stripIsLegal_mul_swap hhor hπ hi hd.1
  refine ⟨hπ'_legal, ?_⟩
  set ia : Fin (m + p) := Fin.natAdd m i
  set ib : Fin (m + p) := Fin.natAdd m i'
  set s : MonoidAlgebra ℂ (Perm (Fin (m + p))) := single (swap ia ib) 1
  have hs_star : starAlg s = s := by simp [s, starAlg_single, swap_inv]
  have hs_sq : s * s = 1 := by simp [s, MonoidAlgebra.single_mul_single, swap_mul_self, MonoidAlgebra.one_def]
  have hcomm_JM : s * jucysMurphy (m + p) ia - jucysMurphy (m + p) ib * s = -1 :=
    swap_mul_jucysMurphy_sub (N := m + p) (a := m + i.1) (by omega)
  have hPsP : stripPathIdem β eX π * s * stripPathIdem β eX π =
      ((d : ℚ)⁻¹ : ℂ) • stripPathIdem β eX π := by
    have h1 := congrArg (fun x => stripPathIdem β eX π * x * stripPathIdem β eX π) hcomm_JM
    rw [mul_sub, sub_mul, mul_neg, neg_mul, mul_one, stripPathIdem_mul_self] at h1
    have hL1 : stripPathIdem β eX π * (s * jucysMurphy (m + p) ia) * stripPathIdem β eX π =
        ((boxContent (eX (π i)).1 : ℤ) : ℂ) • (stripPathIdem β eX π * s * stripPathIdem β eX π) := by
      rw [← mul_assoc (stripPathIdem β eX π) s, mul_assoc (stripPathIdem β eX π * s),
        jucysMurphy_mul_stripPathIdem hπ i, mul_smul_comm]
    have hL2 : stripPathIdem β eX π * (jucysMurphy (m + p) ib * s) * stripPathIdem β eX π =
        ((boxContent (eX (π i')).1 : ℤ) : ℂ) • (stripPathIdem β eX π * s * stripPathIdem β eX π) := by
      rw [← mul_assoc (stripPathIdem β eX π) (jucysMurphy _ _),
        stripPathIdem_mul_jucysMurphy hπ i', smul_mul_assoc, smul_mul_assoc]
    rw [hL1, hL2, ← sub_smul] at h1
    have hsub : ((boxContent (eX (π i)).1 : ℤ) : ℂ) - ((boxContent (eX (π i')).1 : ℤ) : ℂ) =
        -((d : ℚ) : ℂ) := by
      simp only [d]; push_cast; ring
    rw [hsub, neg_smul, neg_inj] at h1
    have hdC : ((d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hd0
    calc stripPathIdem β eX π * s * stripPathIdem β eX π
        = ((d : ℚ)⁻¹ : ℂ) • (((d : ℚ) : ℂ) • (stripPathIdem β eX π * s * stripPathIdem β eX π)) := by
          rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ hdC, one_smul]
      _ = ((d : ℚ)⁻¹ : ℂ) • stripPathIdem β eX π := by rw [h1]
  have hP'sP' : stripPathIdem β eX π' * s * stripPathIdem β eX π' =
      -(((d : ℚ)⁻¹ : ℂ) • stripPathIdem β eX π') := by
    have h1 := congrArg (fun x => stripPathIdem β eX π' * x * stripPathIdem β eX π') hcomm_JM
    rw [mul_sub, sub_mul, mul_neg, neg_mul, mul_one, stripPathIdem_mul_self] at h1
    have hL1 : stripPathIdem β eX π' * (s * jucysMurphy (m + p) ia) * stripPathIdem β eX π' =
        ((boxContent (eX (π' i)).1 : ℤ) : ℂ) • (stripPathIdem β eX π' * s * stripPathIdem β eX π') := by
      rw [← mul_assoc (stripPathIdem β eX π') s, mul_assoc (stripPathIdem β eX π' * s),
        jucysMurphy_mul_stripPathIdem hπ'_legal i, mul_smul_comm]
    have hL2 : stripPathIdem β eX π' * (jucysMurphy (m + p) ib * s) * stripPathIdem β eX π' =
        ((boxContent (eX (π' i')).1 : ℤ) : ℂ) • (stripPathIdem β eX π' * s * stripPathIdem β eX π') := by
      rw [← mul_assoc (stripPathIdem β eX π') (jucysMurphy _ _),
        stripPathIdem_mul_jucysMurphy hπ'_legal i', smul_mul_assoc, smul_mul_assoc]
    rw [hL1, hL2, ← sub_smul] at h1
    have hsub : ((boxContent (eX (π' i)).1 : ℤ) : ℂ) - ((boxContent (eX (π' i')).1 : ℤ) : ℂ) =
        ((d : ℚ) : ℂ) := by
      simp only [d, π', Perm.mul_apply, swap_apply_left, swap_apply_right]; push_cast; ring
    rw [hsub] at h1
    have hdC : ((d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hd0
    calc stripPathIdem β eX π' * s * stripPathIdem β eX π'
        = ((d : ℚ)⁻¹ : ℂ) • (((d : ℚ) : ℂ) • (stripPathIdem β eX π' * s * stripPathIdem β eX π')) := by
          rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ hdC, one_smul]
      _ = ((d : ℚ)⁻¹ : ℂ) • (-stripPathIdem β eX π') := by rw [h1]
      _ = -(((d : ℚ)⁻¹ : ℂ) • stripPathIdem β eX π') := smul_neg _ _
  set r0 : Fin (p + 1) := ⟨i.1 + 1, by omega⟩
  let Q : MonoidAlgebra ℂ (Perm (Fin (m + p))) :=
    (List.ofFn fun r : Fin (p + 1) =>
      if r = r0 then (1 : MonoidAlgebra ℂ (Perm (Fin (m + p))))
      else blockLeftAlg (show m + r.1 ≤ m + p by omega)
        (centralIdempotent (stripStepPart hπ r))).prod
  have hQ_comm : s * Q = Q * s := by
    refine list_ofFn_comm_mul _ s fun r => ?_
    split_ifs with hr
    · rw [mul_one, one_mul]
    · have hr_ne : r.1 ≠ i.1 + 1 := fun h => hr (Fin.ext h)
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · have hcomm_perm : ∀ τ : Perm (Fin (m + r.1)),
            swap ia ib * blockPerm (show m + r.1 ≤ m + p by omega) τ 1 =
              blockPerm (show m + r.1 ≤ m + p by omega) τ 1 * swap ia ib := fun τ => by
          ext x
          have hia_fix : blockPerm (show m + r.1 ≤ m + p by omega) τ 1 ia = ia :=
            blockPerm_one_apply_of_le _ τ ia (by simp [ia]; omega)
          have hib_fix : blockPerm (show m + r.1 ≤ m + p by omega) τ 1 ib = ib :=
            blockPerm_one_apply_of_le _ τ ib (by simp [ib, i']; omega)
          by_cases hxa : x = ia
          · subst hxa; simp [hia_fix, hib_fix]
          · by_cases hxb : x = ib
            · subst hxb; simp [hia_fix, hib_fix]
            · have htxa : blockPerm (show m + r.1 ≤ m + p by omega) τ 1 x ≠ ia := fun h =>
                hxa ((blockPerm _ τ 1).injective (h.trans hia_fix.symm))
              have htxb : blockPerm (show m + r.1 ≤ m + p by omega) τ 1 x ≠ ib := fun h =>
                hxb ((blockPerm _ τ 1).injective (h.trans hib_fix.symm))
              simp [swap_apply_of_ne_of_ne hxa hxb, swap_apply_of_ne_of_ne htxa htxb]
        have hcomm_alg : ∀ y : MonoidAlgebra ℂ (Perm (Fin (m + r.1))),
            s * blockLeftAlg (show m + r.1 ≤ m + p by omega) y =
              blockLeftAlg (show m + r.1 ≤ m + p by omega) y * s := by
          intro y
          induction y using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
          | single τ c =>
            simp only [s, blockLeftAlg_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
              hcomm_perm τ]
        exact hcomm_alg _
      · let ia' : Fin (m + r.1) := ⟨m + i.1, by omega⟩
        let ib' : Fin (m + r.1) := ⟨m + i.1 + 1, by omega⟩
        have hswap_eq : blockPerm (show m + r.1 ≤ m + p by omega) (swap ia' ib') 1 = swap ia ib := by
          ext x
          by_cases hxa : x = ia
          · subst hxa
            have h1 : ia = Fin.castLE (show m + r.1 ≤ m + p by omega) ia' := Fin.ext rfl
            conv_lhs => rw [h1]
            rw [blockPerm_one_apply_castLE, swap_apply_left, swap_apply_left]
            simp only [Fin.val_castLE, ib, ib', i', Fin.val_natAdd]; omega
          · by_cases hxb : x = ib
            · subst hxb
              have h1 : ib = Fin.castLE (show m + r.1 ≤ m + p by omega) ib' :=
                Fin.ext (by simp only [Fin.val_castLE, ib, ib', i', Fin.val_natAdd]; omega)
              conv_lhs => rw [h1]
              rw [blockPerm_one_apply_castLE, swap_apply_right, swap_apply_right]
              rfl
            · rw [swap_apply_of_ne_of_ne hxa hxb]
              by_cases hxr : x.1 < m + r.1
              · have h1 : x = Fin.castLE (show m + r.1 ≤ m + p by omega) ⟨x.1, hxr⟩ := Fin.ext rfl
                have hna : (⟨x.1, hxr⟩ : Fin (m + r.1)) ≠ ia' := fun h => hxa (Fin.ext (by
                  have := congrArg Fin.val h; simp [ia, ia'] at this ⊢; exact this))
                have hnb : (⟨x.1, hxr⟩ : Fin (m + r.1)) ≠ ib' := fun h => hxb (Fin.ext (by
                  have := congrArg Fin.val h; simp [ib, ib', i'] at this ⊢; exact this))
                conv_lhs => rw [h1]
                rw [blockPerm_one_apply_castLE, swap_apply_of_ne_of_ne hna hnb]; rfl
              · exact congrArg Fin.val (blockPerm_one_apply_of_le _ _ x (by omega))
        have hs_eq : s = blockLeftAlg (show m + r.1 ≤ m + p by omega) (single (swap ia' ib') 1) := by
          rw [blockLeftAlg_single, hswap_eq]
        rw [hs_eq, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
  have hQ_eq : Q = stripPathIdem β eX π + stripPathIdem β eX π' := by
    have hQ_sum : Q = ∑ ν : Nat.Partition (m + r0.1),
        blockLeftAlg (show m + r0.1 ≤ m + p by omega) (centralIdempotent ν) * Q := by
      rw [← Finset.sum_mul, ← map_sum, sum_centralIdempotent, map_one, one_mul]
    rw [hQ_sum]
    have hne_parts : stripStepPart hπ r0 ≠ stripStepPart hπ'_legal r0 := by
      intro heq
      have hc := congrArg (fun ν => (YoungDiagram.ofPartition ν).cells) heq
      rw [stripStepPart_cells hπ r0, stripStepPart_cells hπ'_legal r0] at hc
      have hmem : (eX (π i)).1 ∈ stripPrefCells β eX π r0 :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [r0]⟩, rfl⟩)
      rw [hc] at hmem
      rcases Finset.mem_union.1 hmem with hβ | himg
      · exact (Finset.mem_sdiff.1 (eX (π i)).2).2 hβ
      · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.1 himg
        have hjlt : j.1 < i.1 + 1 := (Finset.mem_filter.1 hj).2
        have h1 := π.injective (eX.injective (Subtype.ext hj_eq))
        by_cases hji : j = i
        · subst hji; simp at h1; exact hii' h1.symm
        · have hji' : j ≠ i' := fun h => by subst h; simp [i'] at hjlt
          simp [swap_apply_of_ne_of_ne hji hji'] at h1
          exact hji h1
    have hterm_π : blockLeftAlg (show m + r0.1 ≤ m + p by omega)
        (centralIdempotent (stripStepPart hπ r0)) * Q = stripPathIdem β eX π := by
      simp only [Q, stripPathIdem, dite_eq_left hπ]
      rw [list_ofFn_replace r0 _ _ (fun _ => blockLeftAlg_centralIdempotent_comm_all _ _ _ _)]
      congr 1
      refine List.ofFn_inj.2 (funext fun r => ?_)
      by_cases h : r = r0
      · subst h; simp
      · simp [h]
    have hstep_agree : ∀ r : Fin (p + 1), r ≠ r0 → stripStepPart hπ'_legal r = stripStepPart hπ r := by
      intro r hr
      refine ofPartition_injective (YoungDiagram.ext ?_)
      rw [stripStepPart_cells hπ'_legal r, stripStepPart_cells hπ r]
      have hr_ne : r.1 ≠ i.1 + 1 := fun h => hr (Fin.ext h)
      have hlt_iff : ∀ j : Fin p, ((swap i i' j : Fin p) : ℕ) < r.1 ↔ (j : ℕ) < r.1 := by
        intro j
        by_cases h1 : j = i
        · subst h1; simp only [swap_apply_left, i']; omega
        · by_cases h2 : j = i'
          · subst h2; simp only [swap_apply_right, i']; omega
          · rw [swap_apply_of_ne_of_ne h1 h2]
      ext y; simp only [stripPrefCells, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (hβ | ⟨j, hj, rfl⟩)
        · exact Or.inl hβ
        · exact Or.inr ⟨swap i i' j, (hlt_iff j).2 hj, by simp [π', Perm.mul_apply]⟩
      · rintro (hβ | ⟨j, hj, rfl⟩)
        · exact Or.inl hβ
        · exact Or.inr ⟨swap i i' j, (hlt_iff j).2 hj, by simp [π', Perm.mul_apply]⟩
    have hterm_π' : blockLeftAlg (show m + r0.1 ≤ m + p by omega)
        (centralIdempotent (stripStepPart hπ'_legal r0)) * Q = stripPathIdem β eX π' := by
      simp only [Q, stripPathIdem, dite_eq_left hπ'_legal]
      rw [list_ofFn_replace r0 _ _ (fun _ => blockLeftAlg_centralIdempotent_comm_all _ _ _ _)]
      congr 1
      refine List.ofFn_inj.2 (funext fun r => ?_)
      split_ifs with h
      · subst h; rfl
      · rw [hstep_agree r h]
    rw [Fintype.sum_eq_add (stripStepPart hπ r0) (stripStepPart hπ'_legal r0) hne_parts,
      hterm_π, hterm_π']
    intro ν ⟨hν1, hν2⟩
    have hbad : ¬ YoungDiagram.ofPartition (stripStepPart hπ i.castSucc) ≤ YoungDiagram.ofPartition ν ∨
        ¬ YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition (stripStepPart hπ ⟨i.1 + 2, by omega⟩) := by
      by_contra hgood; push Not at hgood
      obtain ⟨hle1, hle2⟩ := hgood
      have hsub1 := YoungDiagram.cells_subset_iff.2 hle1
      have hsub2 := YoungDiagram.cells_subset_iff.2 hle2
      have hcard1 : ((YoungDiagram.ofPartition ν).cells \
          (YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).cells).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub1]
        have c1 := YoungDiagram.card_ofPartition ν
        have c2 := YoungDiagram.card_ofPartition (stripStepPart hπ i.castSucc)
        simp only [YoungDiagram.card, Fin.val_castSucc, r0] at c1 c2; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
      have hx_mem : x ∈ (YoungDiagram.ofPartition (stripStepPart hπ ⟨i.1 + 2, by omega⟩)).cells \
          (YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).cells := by
        have : x ∈ (YoungDiagram.ofPartition ν).cells \
            (YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).cells := by
          rw [hx]; simp
        exact Finset.mem_sdiff.2 ⟨hsub2 (Finset.mem_sdiff.1 this).1, (Finset.mem_sdiff.1 this).2⟩
      rw [stripStepPart_cells hπ ⟨i.1 + 2, by omega⟩, stripStepPart_cells hπ i.castSucc] at hx_mem
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx_mem
      rcases Finset.mem_union.1 hx1 with hβ | himg
      · exact hx2 (Finset.mem_union_left _ hβ)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 himg
        have hjlt : j.1 < i.1 + 2 := (Finset.mem_filter.1 hj).2
        have hnotlt : ¬ j.1 < i.1 := fun hlt => hx2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩))
        have hν_eq : (YoungDiagram.ofPartition ν).cells =
            (YoungDiagram.ofPartition (stripStepPart hπ i.castSucc)).cells ∪ {(eX (π j)).1} := by
          rw [← hx, Finset.union_sdiff_of_subset hsub1]
        by_cases hji : j = i
        · subst j; apply hν1
          refine ofPartition_injective (YoungDiagram.ext ?_)
          rw [hν_eq, stripStepPart_cells hπ r0, stripStepPart_cells hπ i.castSucc]
          ext y; simp only [stripPrefCells, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, r0, Fin.val_castSucc]
          constructor
          · rintro ((hβ | ⟨j', hj', rfl⟩) | rfl)
            · exact Or.inl hβ
            · exact Or.inr ⟨j', by omega, rfl⟩
            · exact Or.inr ⟨i, Nat.lt_succ_self i.1, rfl⟩
          · rintro (hβ | ⟨j', hj', rfl⟩)
            · exact Or.inl (Or.inl hβ)
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj') with hlt' | heq'
              · exact Or.inl (Or.inr ⟨j', hlt', rfl⟩)
              · exact Or.inr (by rw [show j' = i from Fin.ext heq'])
        · have hji' : j = i' := Fin.ext (by have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); simp [i']; omega)
          subst j; apply hν2
          refine ofPartition_injective (YoungDiagram.ext ?_)
          rw [hν_eq, stripStepPart_cells hπ'_legal r0, stripStepPart_cells hπ i.castSucc]
          ext y; simp only [stripPrefCells, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, r0, Fin.val_castSucc]
          constructor
          · rintro ((hβ | ⟨j', hj', rfl⟩) | rfl)
            · exact Or.inl hβ
            · have h1 : j' ≠ i := fun h => by subst h; exact lt_irrefl _ hj'
              have h2 : j' ≠ i' := fun h => by subst h; simp [i'] at hj'
              exact Or.inr ⟨j', by omega, by simp [π', Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]⟩
            · exact Or.inr ⟨i, Nat.lt_succ_self i.1, by simp [π', Perm.mul_apply]⟩
          · rintro (hβ | ⟨j', hj', rfl⟩)
            · exact Or.inl (Or.inl hβ)
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj') with hlt' | heq'
              · have h1 : j' ≠ i := fun h => by subst h; exact lt_irrefl _ hlt'
                have h2 : j' ≠ i' := fun h => by subst h; simp [i'] at hlt'
                exact Or.inl (Or.inr ⟨j', hlt', by simp [π', Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]⟩)
              · exact Or.inr (by rw [show j' = i from Fin.ext heq']; simp [π', Perm.mul_apply])
    have hQ_idem : ∀ r : Fin (p + 1), r ≠ r0 →
        blockLeftAlg (show m + r.1 ≤ m + p by omega) (centralIdempotent (stripStepPart hπ r)) * Q = Q := by
      intro r hr
      have h := list_ofFn_idem (fun j : Fin (p + 1) =>
        if j = r0 then (1 : MonoidAlgebra ℂ (Perm (Fin (m + p))))
        else blockLeftAlg (show m + j.1 ≤ m + p by omega) (centralIdempotent (stripStepPart hπ j)))
        (fun j => by split_ifs <;> simp [← map_mul, centralIdempotent_mul_self])
        (fun j₁ j₂ => by
          by_cases h1 : j₁ = r0 <;> by_cases h2 : j₂ = r0 <;>
          simp [h1, h2, blockLeftAlg_centralIdempotent_comm_all]) r
      simpa [Q, hr] using h
    rcases hbad with hnot1 | hnot2
    · have hne0 : i.castSucc ≠ r0 := fun h => by have := congrArg Fin.val h; simp [r0] at this
      have hkill : blockLeftAlg (show m + i.castSucc.1 ≤ m + p by omega)
          (centralIdempotent (stripStepPart hπ i.castSucc)) *
          blockLeftAlg (show m + r0.1 ≤ m + p by omega) (centralIdempotent ν) = 0 := by
        rw [← blockLeftAlg_comp (Nat.le_succ (m + i.1)) (show m + r0.1 ≤ m + p by omega),
          ← map_mul, blockLeftAlg_centralIdempotent_mul_eq_zero_of_not_le _ _ hnot1, map_zero]
      rw [← hQ_idem i.castSucc hne0, ← mul_assoc, blockLeftAlg_centralIdempotent_comm_all, hkill, zero_mul]
    · set r2 : Fin (p + 1) := ⟨i.1 + 2, by omega⟩
      have hne2 : r2 ≠ r0 := fun h => by have := congrArg Fin.val h; simp [r2, r0] at this
      have hkill : blockLeftAlg (show m + r0.1 ≤ m + p by omega) (centralIdempotent ν) *
          blockLeftAlg (show m + r2.1 ≤ m + p by omega) (centralIdempotent (stripStepPart hπ r2)) = 0 := by
        rw [← blockLeftAlg_comp (Nat.le_succ (m + r0.1)) (show m + r2.1 ≤ m + p by omega),
          ← map_mul, blockLeftAlg_centralIdempotent_mul_eq_zero_of_not_le _ _ hnot2, map_zero]
      rw [← hQ_idem r2 hne2, ← mul_assoc, hkill, zero_mul]
  have hs_E : s * E = E := by
    have hlr : swap ia ib = lrPerm (1 : Perm (Fin m)) (swap i i') := by
      ext x
      by_cases hx : (x : ℕ) < m
      · have hx' : x = Fin.castAdd p ⟨x.1, hx⟩ := Fin.ext rfl
        have hna : x ≠ ia := fun h => by rw [h] at hx; simp [ia] at hx
        have hnb : x ≠ ib := fun h => by rw [h] at hx; simp [ib] at hx
        rw [swap_apply_of_ne_of_ne hna hnb, hx', lrPerm_castAdd]; rfl
      · have hx' : x = Fin.natAdd m ⟨x.1 - m, by omega⟩ := Fin.ext (by simp; omega)
        rw [hx', lrPerm_natAdd]
        by_cases h1 : (⟨x.1 - m, by omega⟩ : Fin p) = i
        · rw [h1, swap_apply_left]; simp [ib]
        · by_cases h2 : (⟨x.1 - m, by omega⟩ : Fin p) = i'
          · rw [h2, swap_apply_right]; simp [ia]
          · rw [swap_apply_of_ne_of_ne h1 h2,
              swap_apply_of_ne_of_ne (fun h => h1 (Fin.ext (by have := congrArg Fin.val h; simp [ia] at this; omega)))
                (fun h => h2 (Fin.ext (by have := congrArg Fin.val h; simp [ib, i'] at this; omega)))]
    have hs_sym : s * symIdemRight m p = symIdemRight m p := by
      rw [symIdemRight_eq, mul_smul_comm, Finset.mul_sum]
      congr 1
      simp_rw [s, hlr, MonoidAlgebra.single_mul_single, one_mul, lrPerm_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft (swap i i')) _ _ fun τ => by simp
    have hs_blk : s * blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) =
        blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) * s := by
      have hcomm_perm : ∀ τ : Perm (Fin m),
          swap ia ib * blockPerm (Nat.le_add_right m p) τ 1 =
            blockPerm (Nat.le_add_right m p) τ 1 * swap ia ib := fun τ => by
        ext x
        have hia_fix : blockPerm (Nat.le_add_right m p) τ 1 ia = ia :=
          blockPerm_one_apply_of_le _ τ ia (by simp [ia])
        have hib_fix : blockPerm (Nat.le_add_right m p) τ 1 ib = ib :=
          blockPerm_one_apply_of_le _ τ ib (by simp [ib])
        by_cases hxa : x = ia
        · subst hxa; simp [hia_fix, hib_fix]
        · by_cases hxb : x = ib
          · subst hxb; simp [hia_fix, hib_fix]
          · have htxa : blockPerm (Nat.le_add_right m p) τ 1 x ≠ ia := fun h =>
              hxa ((blockPerm _ τ 1).injective (h.trans hia_fix.symm))
            have htxb : blockPerm (Nat.le_add_right m p) τ 1 x ≠ ib := fun h =>
              hxb ((blockPerm _ τ 1).injective (h.trans hib_fix.symm))
            simp [swap_apply_of_ne_of_ne hxa hxb, swap_apply_of_ne_of_ne htxa htxb]
      have hcomm_alg : ∀ y : MonoidAlgebra ℂ (Perm (Fin m)),
          s * blockLeftAlg (Nat.le_add_right m p) y = blockLeftAlg (Nat.le_add_right m p) y * s := by
        intro y
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
        | single τ c => simp only [s, blockLeftAlg_single, MonoidAlgebra.single_mul_single, one_mul, mul_one, hcomm_perm τ]
      exact hcomm_alg _
    simp only [E, pieriE]
    rw [← mul_assoc, ← mul_assoc, hs_blk, mul_assoc (blockLeftAlg _ _), centralIdempotent_mul_comm,
      mul_assoc, mul_assoc, hs_sym, ← mul_assoc]
  set v := E * u
  have hsv : s * v = v := by simp only [v, ← mul_assoc, hs_E]
  have hlin : (1 - ((d : ℚ)⁻¹ : ℂ)) • (stripPathIdem β eX π * v) =
      stripPathIdem β eX π * s * stripPathIdem β eX π' * v := by
    have h1 : stripPathIdem β eX π * v = stripPathIdem β eX π * s * Q * v := by
      have hPQ : stripPathIdem β eX π * Q = stripPathIdem β eX π := by
        rw [hQ_eq, mul_add, stripPathIdem_mul_self, stripPathIdem_mul_of_ne eX (by
          intro h; have := congrArg (fun σ : Perm (Fin p) => σ i) h
          simp [π', Perm.mul_apply] at this; exact hii' this), add_zero]
      calc stripPathIdem β eX π * v = stripPathIdem β eX π * Q * (s * v) := by rw [hPQ, hsv]
        _ = stripPathIdem β eX π * (Q * s) * v := by simp only [mul_assoc]
        _ = stripPathIdem β eX π * (s * Q) * v := by rw [hQ_comm]
        _ = stripPathIdem β eX π * s * Q * v := by simp only [mul_assoc]
    rw [hQ_eq, mul_add, add_mul] at h1
    rw [hPsP, smul_mul_assoc] at h1
    rw [sub_smul, one_smul]
    conv_lhs => lhs; rw [h1]
    rw [add_sub_cancel_left]
  have hnorm_rhs : algInner (stripPathIdem β eX π * s * stripPathIdem β eX π' * v)
      (stripPathIdem β eX π * s * stripPathIdem β eX π' * v) =
      (1 - ((d : ℚ)⁻¹ : ℂ) ^ 2) * algInner (stripPathIdem β eX π' * v) (stripPathIdem β eX π' * v) := by
    have hop : stripPathIdem β eX π' * s * stripPathIdem β eX π * s * stripPathIdem β eX π' =
        (1 - ((d : ℚ)⁻¹ : ℂ) ^ 2) • stripPathIdem β eX π' := by
      have hP_sub : stripPathIdem β eX π = Q - stripPathIdem β eX π' := by rw [hQ_eq]; abel
      have hP'Q : stripPathIdem β eX π' * Q = stripPathIdem β eX π' := by
        rw [hQ_eq, mul_add, stripPathIdem_mul_of_ne eX (by
          intro h; have := congrArg (fun σ : Perm (Fin p) => σ i) h
          simp [π', Perm.mul_apply] at this; exact hii' this.symm),
          stripPathIdem_mul_self, zero_add]
      calc stripPathIdem β eX π' * s * stripPathIdem β eX π * s * stripPathIdem β eX π'
          = stripPathIdem β eX π' * s * (Q - stripPathIdem β eX π') * s * stripPathIdem β eX π' := by
            rw [hP_sub]
        _ = stripPathIdem β eX π' * (s * Q) * s * stripPathIdem β eX π' -
            (stripPathIdem β eX π' * s * stripPathIdem β eX π') *
              (stripPathIdem β eX π' * s * stripPathIdem β eX π') := by
            rw [mul_sub, sub_mul, sub_mul]
            congr 1
            · simp [mul_assoc]
            · simp only [mul_assoc]; rw [← mul_assoc (stripPathIdem β eX π') (stripPathIdem β eX π'),
                stripPathIdem_mul_self]
        _ = stripPathIdem β eX π' - (((d : ℚ)⁻¹ : ℂ) ^ 2) • stripPathIdem β eX π' := by
            have h1 : stripPathIdem β eX π' * (s * Q) * s * stripPathIdem β eX π' = stripPathIdem β eX π' := by
              calc stripPathIdem β eX π' * (s * Q) * s * stripPathIdem β eX π'
                  = (stripPathIdem β eX π' * Q) * (s * s) * stripPathIdem β eX π' := by
                    rw [hQ_comm]; simp only [mul_assoc]
                _ = stripPathIdem β eX π' * 1 * stripPathIdem β eX π' := by rw [hP'Q, hs_sq]
                _ = stripPathIdem β eX π' := by rw [mul_one, stripPathIdem_mul_self]
            rw [h1, hP'sP', neg_mul_neg, smul_mul_assoc, mul_smul_comm, stripPathIdem_mul_self, smul_smul, sq]
        _ = (1 - ((d : ℚ)⁻¹ : ℂ) ^ 2) • stripPathIdem β eX π' := by rw [sub_smul, one_smul]
    rw [algInner_mul_left, starAlg_mul, starAlg_mul, stripPathIdem_star, hs_star, stripPathIdem_star,
      ← mul_assoc (stripPathIdem β eX π') s]
    have hre : stripPathIdem β eX π' * s * stripPathIdem β eX π *
        (stripPathIdem β eX π * s * stripPathIdem β eX π' * v) =
        (stripPathIdem β eX π' * s * stripPathIdem β eX π * s * stripPathIdem β eX π') * v := by
      simp only [mul_assoc]; rw [← mul_assoc (stripPathIdem β eX π) (stripPathIdem β eX π),
        stripPathIdem_mul_self]
    rw [hre, hop, smul_mul_assoc, algInner_smul_left]
    have hconj : star (1 - ((d : ℚ)⁻¹ : ℂ) ^ 2) = 1 - ((d : ℚ)⁻¹ : ℂ) ^ 2 := by simp
    rw [hconj]
    congr 1
    symm
    calc algInner (stripPathIdem β eX π' * v) (stripPathIdem β eX π' * v)
        = algInner (starAlg (stripPathIdem β eX π') * (stripPathIdem β eX π' * v)) v := by
          rw [← algInner_mul_left]
      _ = algInner (stripPathIdem β eX π' * v) v := by
          rw [stripPathIdem_star, ← mul_assoc, stripPathIdem_mul_self]
  have hnorm_lhs : algInner ((1 - ((d : ℚ)⁻¹ : ℂ)) • (stripPathIdem β eX π * v))
      ((1 - ((d : ℚ)⁻¹ : ℂ)) • (stripPathIdem β eX π * v)) =
      (1 - ((d : ℚ)⁻¹ : ℂ)) ^ 2 * algInner (stripPathIdem β eX π * v) (stripPathIdem β eX π * v) := by
    rw [algInner_smul_left, algInner_smul_right]
    have hconj : star (1 - ((d : ℚ)⁻¹ : ℂ)) = 1 - ((d : ℚ)⁻¹ : ℂ) := by simp
    rw [hconj, ← mul_assoc, sq]
  rw [hlin] at hnorm_lhs
  rw [hnorm_rhs] at hnorm_lhs
  have hne1 : (1 : ℂ) - ((d : ℚ)⁻¹ : ℂ) ≠ 0 := by
    have : (1 : ℚ) - (d : ℚ)⁻¹ ≠ 0 := by
      intro h
      have h1 : (d : ℚ)⁻¹ = 1 := by linarith
      have h2 : (d : ℚ) = 1 := inv_eq_one.1 h1
      exact hd.1 (Int.cast_injective h2)
    exact_mod_cast this
  have hfact : (1 - ((d : ℚ)⁻¹ : ℂ)) *
      (algInner (stripPathIdem β eX π * v) (stripPathIdem β eX π * v) * (1 - ((d : ℚ)⁻¹ : ℂ))) =
      (1 - ((d : ℚ)⁻¹ : ℂ)) *
      (algInner (stripPathIdem β eX π' * v) (stripPathIdem β eX π' * v) * (1 + ((d : ℚ)⁻¹ : ℂ))) := by
    calc (1 - ((d : ℚ)⁻¹ : ℂ)) *
          (algInner (stripPathIdem β eX π * v) (stripPathIdem β eX π * v) * (1 - ((d : ℚ)⁻¹ : ℂ)))
        = (1 - ((d : ℚ)⁻¹ : ℂ)) ^ 2 * algInner (stripPathIdem β eX π * v) (stripPathIdem β eX π * v) := by ring
      _ = (1 - ((d : ℚ)⁻¹ : ℂ) ^ 2) * algInner (stripPathIdem β eX π' * v) (stripPathIdem β eX π' * v) := hnorm_lhs.symm
      _ = (1 - ((d : ℚ)⁻¹ : ℂ)) *
          (algInner (stripPathIdem β eX π' * v) (stripPathIdem β eX π' * v) * (1 + ((d : ℚ)⁻¹ : ℂ))) := by ring
  exact mul_left_cancel₀ hne1 hfact
private theorem stripWeightL_zero_of_not_legal {m p : ℕ} {β : Nat.Partition m}
    {α : Nat.Partition (m + p)}
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) {π : Perm (Fin p)}
    (hnot : ¬ stripIsLegal β eX π) :
    stripWeightL eX π = 0 := by
  have hnot_lower : ∃ r : Fin (p + 1), ¬ IsLowerSet (stripPrefCells β eX π r : Set (ℕ × ℕ)) := by
    by_contra hall; push Not at hall
    apply hnot; intro r
    let YD : YoungDiagram := ⟨stripPrefCells β eX π r, hall r⟩
    have hcard : YD.card = m + r.1 := by
      change (stripPrefCells β eX π r).card = m + r.1
      have hdisj : Disjoint (YoungDiagram.ofPartition β).cells
          ((univ.filter fun j : Fin p => (j : ℕ) < (r : ℕ)).image fun j => (eX (π j)).1) := by
        rw [Finset.disjoint_right]
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        exact (Finset.mem_sdiff.1 (eX (π j)).2).2
      rw [stripPrefCells, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => π.injective (eX.injective (Subtype.ext h)))]
      have hcf : (univ.filter fun j : Fin p => (j : ℕ) < (r : ℕ)).card = r.1 := by
        have hbij : (univ.filter fun j : Fin p => (j : ℕ) < (r : ℕ)).card = (range r.1).card := by
          refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn; exact ⟨⟨n, by have := Finset.mem_range.1 hn; omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hn⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [hcf]
      have hc := YoungDiagram.card_ofPartition β
      simp only [YoungDiagram.card] at hc; omega
    exact ⟨YD.toPartition hcard, by rw [YoungDiagram.ofPartition_toPartition]⟩
  obtain ⟨r, hr⟩ := hnot_lower
  simp only [IsLowerSet, not_forall] at hr
  obtain ⟨a, b, hab, ha_mem, hb_not⟩ := hr
  simp only [Finset.mem_coe, stripPrefCells, Finset.mem_union] at ha_mem hb_not
  push Not at hb_not
  rcases ha_mem with haβ | ha_img
  · exact absurd ((YoungDiagram.mem_cells _).2
      ((YoungDiagram.ofPartition β).up_left_mem hab.1 hab.2 ((YoungDiagram.mem_cells _).1 haβ))) hb_not.1
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha_img
    set x := (eX (π j)).1
    have hxα : x ∈ YoungDiagram.ofPartition α := (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 (eX (π j)).2).1
    have hbα : b ∈ YoungDiagram.ofPartition α := (YoungDiagram.ofPartition α).up_left_mem hab.1 hab.2 hxα
    have hbX : b ∈ stripCells β α := Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hbα, hb_not.1⟩
    have hb_row : b.1 = x.1 := by
      have h1 : b.1 ≤ x.1 := hab.1
      by_contra hlt
      have hxbot : x.1 + 1 = (YoungDiagram.ofPartition α).colLen x.2 := by
        have hlt1 : x.1 < (YoungDiagram.ofPartition α).colLen x.2 := (YoungDiagram.mem_iff_lt_colLen).1 hxα
        by_contra hne1
        have hbel : (x.1 + 1, x.2) ∈ YoungDiagram.ofPartition α := (YoungDiagram.mem_iff_lt_colLen).2 (by omega)
        have hnb : (x.1 + 1, x.2) ∉ YoungDiagram.ofPartition β := fun hβ =>
          (Finset.mem_sdiff.1 (eX (π j)).2).2 ((YoungDiagram.mem_cells _).2
            ((YoungDiagram.ofPartition β).up_left_mem (Nat.le_succ x.1) le_rfl hβ))
        have heq := hhor.2 x (eX (π j)).2 (x.1 + 1, x.2)
          (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hbel, fun h => hnb ((YoungDiagram.mem_cells _).1 h)⟩) rfl
        have h2 := congrArg Prod.fst heq; simp at h2
      have hbbot : b.1 + 1 = (YoungDiagram.ofPartition α).colLen b.2 := by
        have hlt1 : b.1 < (YoungDiagram.ofPartition α).colLen b.2 := (YoungDiagram.mem_iff_lt_colLen).1 hbα
        by_contra hne1
        have hbel : (b.1 + 1, b.2) ∈ YoungDiagram.ofPartition α := (YoungDiagram.mem_iff_lt_colLen).2 (by omega)
        have hnb : (b.1 + 1, b.2) ∉ YoungDiagram.ofPartition β := fun hβ =>
          hb_not.1 ((YoungDiagram.mem_cells _).2
            ((YoungDiagram.ofPartition β).up_left_mem (Nat.le_succ b.1) le_rfl hβ))
        have heq := hhor.2 b hbX (b.1 + 1, b.2)
          (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hbel, fun h => hnb ((YoungDiagram.mem_cells _).1 h)⟩) rfl
        have h2 := congrArg Prod.fst heq; simp at h2
      have hanti := (YoungDiagram.ofPartition α).colLen_anti b.2 x.2 hab.2
      omega
    have hb_col_lt : b.2 < x.2 := lt_of_le_of_ne hab.2 fun h => by
      have : b = x := Prod.ext hb_row h
      exact hb_not.2 (Finset.mem_image.2 ⟨j, hj, this.symm⟩)
    have hseg_X : ∀ c, b.2 ≤ c → c ≤ x.2 → (x.1, c) ∈ stripCells β α := fun c h1 h2 =>
      Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2
        ((YoungDiagram.ofPartition α).up_left_mem le_rfl h2 hxα), fun hβ =>
        hb_not.1 ((YoungDiagram.mem_cells _).2
          ((YoungDiagram.ofPartition β).up_left_mem (by omega) h1 ((YoungDiagram.mem_cells _).1 hβ)))⟩
    have hpos_x : (π.symm (eX.symm ⟨(x.1, x.2), hseg_X x.2 hb_col_lt.le le_rfl⟩) : ℕ) < r.1 := by
      have : π.symm (eX.symm ⟨(x.1, x.2), hseg_X x.2 hb_col_lt.le le_rfl⟩) = j := by
        have : (⟨(x.1, x.2), hseg_X x.2 hb_col_lt.le le_rfl⟩ : (stripCells β α : Finset (ℕ × ℕ))) = eX (π j) :=
          Subtype.ext rfl
        rw [this]; simp
      rw [this]; exact (Finset.mem_filter.1 hj).2
    have hpos_b : r.1 ≤ (π.symm (eX.symm ⟨(x.1, b.2), hseg_X b.2 le_rfl hb_col_lt.le⟩) : ℕ) := by
      by_contra hlt
      apply hb_not.2
      refine Finset.mem_image.2 ⟨π.symm (eX.symm ⟨(x.1, b.2), hseg_X b.2 le_rfl hb_col_lt.le⟩),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hlt⟩, ?_⟩
      simp [Prod.ext_iff, hb_row]
    have hex_adj : ∃ c, ∃ hc : b.2 ≤ c ∧ c < x.2,
        π.symm (eX.symm ⟨(x.1, c + 1), hseg_X (c + 1) (by omega) (by omega)⟩) <
        π.symm (eX.symm ⟨(x.1, c), hseg_X c (by omega) (by omega)⟩) := by
      by_contra hall; push Not at hall
      have hmono : ∀ d, ∀ hd : b.2 + d ≤ x.2,
          (π.symm (eX.symm ⟨(x.1, b.2), hseg_X b.2 le_rfl hb_col_lt.le⟩) : ℕ) ≤
          (π.symm (eX.symm ⟨(x.1, b.2 + d), hseg_X (b.2 + d) (by omega) (by omega)⟩) : ℕ) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (Fin.le_def.1 (hall (b.2 + d) ⟨by omega, by omega⟩))
      have hmx := hmono (x.2 - b.2) (by omega)
      have hsub : b.2 + (x.2 - b.2) = x.2 := by omega
      have heq : π.symm (eX.symm ⟨(x.1, b.2 + (x.2 - b.2)), hseg_X (b.2 + (x.2 - b.2)) (by omega) (by omega)⟩) =
          π.symm (eX.symm ⟨(x.1, x.2), hseg_X x.2 hb_col_lt.le le_rfl⟩) := by
        congr 2; exact Subtype.ext (Prod.ext rfl hsub)
      rw [heq] at hmx; omega
    obtain ⟨c, ⟨hc1, hc2⟩, hlt_pos⟩ := hex_adj
    set a1 := π.symm (eX.symm ⟨(x.1, c + 1), hseg_X (c + 1) (by omega) (by omega)⟩)
    set b1 := π.symm (eX.symm ⟨(x.1, c), hseg_X c (by omega) (by omega)⟩)
    have hzero_fac : (1 : ℚ) + 1 / ((boxContent (eX (π b1)).1 : ℚ) - (boxContent (eX (π a1)).1 : ℚ)) = 0 := by
      have h1 : (eX (π a1)).1 = (x.1, c + 1) := by simp [a1]
      have h2 : (eX (π b1)).1 = (x.1, c) := by simp [b1]
      simp only [h1, h2, boxContent]
      push_cast; norm_num
    refine Finset.prod_eq_zero (Finset.mem_univ a1) ?_
    exact Finset.prod_eq_zero (Finset.mem_Ioi.2 hlt_pos) hzero_fac

private theorem swap_adj_lt {p : ℕ} {i : Fin p} (hi : i.1 + 1 < p)
    {a b : Fin p} (hltab : a < b) (hne : (a, b) ≠ (i, ⟨i.1 + 1, hi⟩)) :
    swap i ⟨i.1 + 1, hi⟩ a < swap i ⟨i.1 + 1, hi⟩ b := by
  set i' : Fin p := ⟨i.1 + 1, hi⟩
  have hii' : i' ≠ i := fun h => by have := congrArg Fin.val h; simp [i'] at this
  have hltv : a.1 < b.1 := Fin.lt_def.1 hltab
  have hval : ∀ x : Fin p, (swap i i' x : ℕ) =
      if x = i then i.1 + 1 else if x = i' then i.1 else x.1 := fun x => by
    by_cases h1 : x = i
    · subst h1; simp [i']
    · by_cases h2 : x = i'
      · subst h2; simp [i', h1]
      · rw [swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
  rw [Fin.lt_def, hval a, hval b]
  by_cases ha1 : a = i
  · have hb2 : b ≠ i' := fun h => hne (Prod.ext ha1 h)
    have hb1 : b ≠ i := fun h => by subst ha1; subst h; omega
    have hav : a.1 = i.1 := congrArg Fin.val ha1
    have hbv : b.1 ≠ i.1 + 1 := fun h => hb2 (Fin.ext (by simp [i', h]))
    simp [ha1, hb1, hb2]; omega
  · by_cases ha2 : a = i'
    · have hb1 : b ≠ i := fun h => by subst ha2; subst h; simp [i'] at hltv
      have hb2 : b ≠ i' := fun h => by subst ha2; subst h; exact lt_irrefl _ hltv
      have hav : a.1 = i.1 + 1 := by rw [ha2]
      simp [ha2, hb1, hb2, hii']; omega
    · by_cases hb1 : b = i
      · have hbv : b.1 = i.1 := congrArg Fin.val hb1
        simp [ha1, ha2, hb1]; omega
      · by_cases hb2 : b = i'
        · have hav : a.1 ≠ i.1 := fun h => ha1 (Fin.ext h)
          have hbv : b.1 = i.1 + 1 := by rw [hb2]
          simp [ha1, ha2, hb2, hii']; omega
        · simp [ha1, ha2, hb1, hb2]; exact hltv

private theorem swap_adj_ne {p : ℕ} {i : Fin p} (hi : i.1 + 1 < p)
    {a b : Fin p} (hltab : a < b) :
    (swap i ⟨i.1 + 1, hi⟩ a, swap i ⟨i.1 + 1, hi⟩ b) ≠ (i, ⟨i.1 + 1, hi⟩) := by
  set i' : Fin p := ⟨i.1 + 1, hi⟩
  intro h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have ha : a = i' := by have := congrArg (swap i i') h1; simpa using this
  have hb : b = i := by have := congrArg (swap i i') h2; simpa using this
  rw [ha, hb] at hltab; have := Fin.lt_def.1 hltab; simp [i'] at this

private theorem stripWeightL_mul_swap {m p : ℕ} {β : Nat.Partition m} {α : Nat.Partition (m + p)}
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (σ : Perm (Fin p))
    {i : Fin p} (hi : i.1 + 1 < p) :
    let i' : Fin p := ⟨i.1 + 1, hi⟩
    let d : ℤ := boxContent (eX (σ i')).1 - boxContent (eX (σ i)).1
    stripWeightL eX σ * (1 - (d : ℚ)⁻¹) = stripWeightL eX (σ * swap i i') * (1 + (d : ℚ)⁻¹) := by
  intro i' d
  set σ' := σ * swap i i'
  let cnt : Fin p → ℤ := fun j => boxContent (eX j).1
  have hii'_lt : i < i' := Fin.lt_def.2 (Nat.lt_succ_self i.1)
  set S : Finset (Fin p × Fin p) := (univ : Finset (Fin p × Fin p)).filter fun ab => ab.1 < ab.2
  have hmemS : (i, i') ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hii'_lt⟩
  have hpair_prod : ∀ τ : Perm (Fin p),
      stripWeightL eX τ = (1 + 1 / ((cnt (τ i') : ℚ) - (cnt (τ i) : ℚ))) *
        ∏ ab ∈ S.erase (i, i'), (1 + 1 / ((cnt (τ ab.2) : ℚ) - (cnt (τ ab.1) : ℚ))) := by
    intro τ
    have h1 : stripWeightL eX τ = ∏ ab ∈ S, (1 + 1 / ((cnt (τ ab.2) : ℚ) - (cnt (τ ab.1) : ℚ))) := by
      unfold stripWeightL; rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨a, b⟩ hp; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.1 (Finset.mem_sigma.1 hp).2⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · rintro ⟨a, b⟩ hp; exact ⟨⟨a, b⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ a, Finset.mem_Ioi.2 (Finset.mem_filter.1 hp).2⟩, rfl⟩
    rw [h1, ← Finset.mul_prod_erase S _ hmemS]
  rw [hpair_prod σ, hpair_prod σ']
  have hrest : ∏ ab ∈ S.erase (i, i'), (1 + 1 / ((cnt (σ' ab.2) : ℚ) - (cnt (σ' ab.1) : ℚ))) =
      ∏ ab ∈ S.erase (i, i'), (1 + 1 / ((cnt (σ ab.2) : ℚ) - (cnt (σ ab.1) : ℚ))) := by
    refine Finset.prod_bij (fun ab _ => (swap i i' ab.1, swap i i' ab.2)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hab
      have hltab := (Finset.mem_filter.1 hmem).2
      exact Finset.mem_erase.2 ⟨swap_adj_ne hi hltab, Finset.mem_filter.2 ⟨Finset.mem_univ _, swap_adj_lt hi hltab hne⟩⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext ((swap i i').injective h1) ((swap i i').injective h2)
    · intro ⟨a, b⟩ hab
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hab
      have hltab := (Finset.mem_filter.1 hmem).2
      exact ⟨(swap i i' a, swap i i' b),
        Finset.mem_erase.2 ⟨swap_adj_ne hi hltab, Finset.mem_filter.2 ⟨Finset.mem_univ _, swap_adj_lt hi hltab hne⟩⟩,
        Prod.ext (by simp) (by simp)⟩
    · intro ⟨a, b⟩ _; simp [σ', Perm.mul_apply]
  rw [hrest]
  have hfac1 : (1 : ℚ) + 1 / ((cnt (σ i') : ℚ) - (cnt (σ i) : ℚ)) = 1 + (d : ℚ)⁻¹ := by
    simp [d, cnt, one_div]
  have hfac2 : (1 : ℚ) + 1 / ((cnt (σ' i') : ℚ) - (cnt (σ' i) : ℚ)) = 1 - (d : ℚ)⁻¹ := by
    simp only [σ', Perm.mul_apply, swap_apply_left, swap_apply_right, d, cnt]
    have : (boxContent (eX (σ i)).1 : ℚ) - (boxContent (eX (σ i')).1 : ℚ) =
        -((boxContent (eX (σ i')).1 : ℚ) - (boxContent (eX (σ i)).1 : ℚ)) := by ring
    rw [this, div_neg, one_div, sub_eq_add_neg]; push_cast; ring
  rw [hfac1, hfac2]; ring

private theorem stripPathIdem_algInner_ratio {m p : ℕ} {β : Nat.Partition m}
    {α : Nat.Partition (m + p)}
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ)))
    (π0 : Perm (Fin p))
    (hπ0_mono : ∀ a b : Fin p, a < b → boxContent (eX (π0 a)).1 < boxContent (eX (π0 b)).1)
    (u : MonoidAlgebra ℂ (Perm (Fin (m + p)))) (π : Perm (Fin p)) :
    algInner (stripPathIdem β eX π * (pieriE β α * u)) (stripPathIdem β eX π * (pieriE β α * u)) *
        (stripWeightL eX π0 : ℂ) =
      algInner (stripPathIdem β eX π0 * (pieriE β α * u)) (stripPathIdem β eX π0 * (pieriE β α * u)) *
        (stripWeightL eX π : ℂ) := by
  let cnt : Fin p → ℤ := fun j => boxContent (eX j).1
  have hXinj : Set.InjOn boxContent (stripCells β α : Set (ℕ × ℕ)) :=
    boxContent_injOn_of_isLegalRemoval ⟨YoungDiagram.ofPartition β, hhor, rfl⟩
  have hcnt_inj : Function.Injective cnt := fun j₁ j₂ h =>
    eX.injective (Subtype.ext (hXinj (eX j₁).2 (eX j₂).2 h))
  let invCnt (σ : Perm (Fin p)) : ℕ :=
    ((univ : Finset (Fin p × Fin p)).filter fun ab => ab.1 < ab.2 ∧ cnt (σ ab.2) < cnt (σ ab.1)).card
  have hπ_eq_π0_of_invZero : ∀ σ : Perm (Fin p), invCnt σ = 0 → σ = π0 := by
    intro σ h0
    have hinc : ∀ a b : Fin p, a < b → cnt (σ a) < cnt (σ b) := by
      intro a b hab
      by_contra hle
      have hgt : cnt (σ b) < cnt (σ a) := lt_of_le_of_ne (not_lt.1 hle) fun h =>
        hab.ne' (σ.injective (hcnt_inj h))
      have hmem : (a, b) ∈ (univ : Finset (Fin p × Fin p)).filter
          (fun ab => ab.1 < ab.2 ∧ cnt (σ ab.2) < cnt (σ ab.1)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hgt⟩
      have hpos : 0 < invCnt σ := Finset.card_pos.2 ⟨(a, b), hmem⟩
      omega
    have heq_cnt : ∀ j : Fin p, cnt (σ j) = cnt (π0 j) := by
      suffices h : ∀ k : ℕ, ∀ hk : k < p, cnt (σ ⟨k, hk⟩) = cnt (π0 ⟨k, hk⟩) from fun j => h j.1 j.2
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        set jk : Fin p := ⟨k, hk⟩
        have hprev : ∀ j : Fin p, j < jk → σ j = π0 j := fun j hj =>
          hcnt_inj (ih j.1 (Fin.lt_def.1 hj) j.2)
        have hlt1 : ∀ j : Fin p, j < jk → cnt (σ j) < cnt (π0 jk) := fun j hj => by
          rw [hprev j hj]; exact hπ0_mono j jk hj
        have hlt2 : ∀ j : Fin p, j < jk → cnt (π0 j) < cnt (σ jk) := fun j hj => by
          rw [← hprev j hj]; exact hinc j jk hj
        have hle1 : cnt (σ jk) ≤ cnt (π0 jk) := by
          set j := σ.symm (π0 jk)
          by_cases hlt : j < jk
          · exfalso; have := hlt1 j hlt; simp [j] at this
          · rcases eq_or_lt_of_le (not_lt.1 hlt) with heq | hgt
            · have : σ jk = π0 jk := ((Equiv.symm_apply_eq σ).1 heq.symm).symm
              rw [this]
            · exact (hinc jk j hgt).le.trans (by simp [j])
        have hle2 : cnt (π0 jk) ≤ cnt (σ jk) := by
          set j := π0.symm (σ jk)
          by_cases hlt : j < jk
          · exfalso; have := hlt2 j hlt; simp [j] at this
          · rcases eq_or_lt_of_le (not_lt.1 hlt) with heq | hgt
            · have : π0 jk = σ jk := ((Equiv.symm_apply_eq π0).1 heq.symm).symm
              rw [this]
            · exact (hπ0_mono jk j hgt).le.trans (by change boxContent (eX (π0 j)).1 ≤ cnt (σ jk); simp [j, cnt])
        exact le_antisymm hle1 hle2
    exact Equiv.ext fun j => hcnt_inj (heq_cnt j)
  by_cases hL : stripIsLegal β eX π
  · suffices hind : ∀ n : ℕ, ∀ σ : Perm (Fin p), stripIsLegal β eX σ → invCnt σ = n →
        algInner (stripPathIdem β eX σ * (pieriE β α * u)) (stripPathIdem β eX σ * (pieriE β α * u)) *
            (stripWeightL eX π0 : ℂ) =
          algInner (stripPathIdem β eX π0 * (pieriE β α * u)) (stripPathIdem β eX π0 * (pieriE β α * u)) *
            (stripWeightL eX σ : ℂ) by
      exact hind (invCnt π) π hL rfl
    intro n
    induction n with
    | zero =>
      intro σ _ h0
      rw [hπ_eq_π0_of_invZero σ h0]
    | succ n ih =>
      intro σ hσ hinv
      have hex_adj : ∃ i : Fin p, ∃ hi : i.1 + 1 < p, cnt (σ ⟨i.1 + 1, hi⟩) < cnt (σ i) := by
        by_contra hall; push Not at hall
        have hmono : ∀ a b : Fin p, a ≤ b → cnt (σ a) ≤ cnt (σ b) := by
          intro a b hab
          have : ∀ d : ℕ, ∀ a' : Fin p, ∀ hd : a'.1 + d < p, cnt (σ a') ≤ cnt (σ ⟨a'.1 + d, hd⟩) := by
            intro d
            induction d with
            | zero => intro a' _; exact le_rfl
            | succ d ihd =>
              intro a' hd
              have hstep : cnt (σ ⟨a'.1 + d, by omega⟩) ≤ cnt (σ ⟨a'.1 + d + 1, by omega⟩) :=
                hall ⟨a'.1 + d, by omega⟩ (by omega)
              exact (ihd a' (by omega)).trans hstep
          have h := this (b.1 - a.1) a (by have := Fin.le_def.1 hab; omega)
          have hb : (⟨a.1 + (b.1 - a.1), by have := Fin.le_def.1 hab; omega⟩ : Fin p) = b :=
            Fin.ext (by have := Fin.le_def.1 hab; simp; omega)
          rwa [hb] at h
        have h0 : invCnt σ = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ab _; rintro ⟨hlt, hgt⟩
          exact not_lt.2 (hmono ab.1 ab.2 hlt.le) hgt
        omega
      obtain ⟨i, hi, hlt⟩ := hex_adj
      set i' : Fin p := ⟨i.1 + 1, hi⟩
      set d : ℤ := cnt (σ i') - cnt (σ i)
      have hd_neg : d < 0 := sub_lt_zero.2 hlt
      have hd_ne_neg1 : d ≠ -1 := by
        intro hneg1
        have hdiff : boxContent (eX (σ i)).1 = boxContent (eX (σ i')).1 + 1 := by
          simp only [d, cnt] at hneg1; omega
        obtain ⟨hrow_eq, hcol_adj⟩ := horizStrip_adj_of_content_succ hhor (eX (σ i)).2 (eX (σ i')).2 hdiff
        have hmem_i : (eX (σ i)).1 ∈ (YoungDiagram.ofPartition (stripStepPart hσ i.succ)).cells := by
          rw [stripStepPart_cells hσ i.succ]
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self i.1⟩, rfl⟩)
        have hmem_i' : (eX (σ i')).1 ∈ (YoungDiagram.ofPartition (stripStepPart hσ i.succ)).cells :=
          (YoungDiagram.mem_cells _).2 ((YoungDiagram.ofPartition (stripStepPart hσ i.succ)).up_left_mem
            hrow_eq.le ((Nat.le_succ _).trans hcol_adj.le) ((YoungDiagram.mem_cells _).1 hmem_i))
        rw [stripStepPart_cells hσ i.succ, stripPrefCells, Finset.mem_union] at hmem_i'
        rcases hmem_i' with hβ | himg
        · exact (Finset.mem_sdiff.1 (eX (σ i')).2).2 hβ
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 himg
          have h1 := congrArg Fin.val (σ.injective (eX.injective (Subtype.ext heq)))
          have h2 := (Finset.mem_filter.1 hj).2; simp [i', Fin.val_succ] at h1 h2; omega
      have hd_ne_1 : boxContent (eX (σ ⟨i.1 + 1, hi⟩)).1 - boxContent (eX (σ i)).1 ≠ 1 := by
        change d ≠ 1; omega
      obtain ⟨hσ', hrat⟩ := stripPathIdem_swap_ratio hhor eX u hσ hi ⟨hd_ne_1, hd_ne_neg1⟩
      set σ' := σ * swap i i'
      have hinv' : invCnt σ' = n := by
        have hpair_mem : (i, i') ∈ (univ : Finset (Fin p × Fin p)).filter
            (fun ab => ab.1 < ab.2 ∧ cnt (σ ab.2) < cnt (σ ab.1)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 (Nat.lt_succ_self i.1), hlt⟩
        have hcard_eq : ((univ : Finset (Fin p × Fin p)).filter
            (fun ab => ab.1 < ab.2 ∧ cnt (σ' ab.2) < cnt (σ' ab.1))).card =
            (((univ : Finset (Fin p × Fin p)).filter
              (fun ab => ab.1 < ab.2 ∧ cnt (σ ab.2) < cnt (σ ab.1))).erase (i, i')).card := by
          refine Finset.card_bij (fun ab _ => (swap i i' ab.1, swap i i' ab.2)) ?_ ?_ ?_
          · intro ⟨a, b⟩ hab
            obtain ⟨hltab, hgtab⟩ := (Finset.mem_filter.1 hab).2
            have hnotii' : (a, b) ≠ (i, i') := by
              rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              simp [σ', Perm.mul_apply] at hgtab; omega
            refine Finset.mem_erase.2 ⟨swap_adj_ne hi hltab,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, swap_adj_lt hi hltab hnotii', ?_⟩⟩
            simpa [σ', Perm.mul_apply] using hgtab
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
            obtain ⟨h1, h2⟩ := Prod.mk.inj h
            exact Prod.ext ((swap i i').injective h1) ((swap i i').injective h2)
          · intro ⟨a, b⟩ hab
            obtain ⟨hne_ii', hmem⟩ := Finset.mem_erase.1 hab
            obtain ⟨hltab, hgtab⟩ := (Finset.mem_filter.1 hmem).2
            refine ⟨(swap i i' a, swap i i' b),
              Finset.mem_filter.2 ⟨Finset.mem_univ _, swap_adj_lt hi hltab hne_ii', ?_⟩,
              Prod.ext (by simp) (by simp)⟩
            simpa [σ', Perm.mul_apply] using hgtab
        change ((univ : Finset (Fin p × Fin p)).filter _).card = n
        rw [hcard_eq, Finset.card_erase_of_mem hpair_mem]; change invCnt σ - 1 = n; omega
      have hL_ratio : stripWeightL eX σ * (1 - (d : ℚ)⁻¹) = stripWeightL eX σ' * (1 + (d : ℚ)⁻¹) :=
        stripWeightL_mul_swap eX σ hi
      have hih := ih σ' hσ' hinv'
      have hL_ratioC : (stripWeightL eX σ : ℂ) * (1 - ((d : ℚ)⁻¹ : ℂ)) =
          (stripWeightL eX σ' : ℂ) * (1 + ((d : ℚ)⁻¹ : ℂ)) := by exact_mod_cast hL_ratio
      have hne1 : (1 : ℂ) - ((d : ℚ)⁻¹ : ℂ) ≠ 0 := by
        have : (1 : ℚ) - (d : ℚ)⁻¹ ≠ 0 := by
          intro h
          have h1 : (d : ℚ) = 1 := inv_eq_one.1 (by linarith)
          have h2 : d = 1 := Int.cast_injective h1
          omega
        exact_mod_cast this
      refine mul_right_cancel₀ hne1 ?_
      calc algInner (stripPathIdem β eX σ * (pieriE β α * u)) (stripPathIdem β eX σ * (pieriE β α * u)) *
            (stripWeightL eX π0 : ℂ) * (1 - ((d : ℚ)⁻¹ : ℂ))
          = (algInner (stripPathIdem β eX σ * (pieriE β α * u)) (stripPathIdem β eX σ * (pieriE β α * u)) *
              (1 - ((d : ℚ)⁻¹ : ℂ))) * (stripWeightL eX π0 : ℂ) := by ring
        _ = (algInner (stripPathIdem β eX σ' * (pieriE β α * u)) (stripPathIdem β eX σ' * (pieriE β α * u)) *
              (1 + ((d : ℚ)⁻¹ : ℂ))) * (stripWeightL eX π0 : ℂ) := by rw [hrat]
        _ = (algInner (stripPathIdem β eX σ' * (pieriE β α * u)) (stripPathIdem β eX σ' * (pieriE β α * u)) *
              (stripWeightL eX π0 : ℂ)) * (1 + ((d : ℚ)⁻¹ : ℂ)) := by ring
        _ = (algInner (stripPathIdem β eX π0 * (pieriE β α * u)) (stripPathIdem β eX π0 * (pieriE β α * u)) *
              (stripWeightL eX σ' : ℂ)) * (1 + ((d : ℚ)⁻¹ : ℂ)) := by rw [hih]
        _ = algInner (stripPathIdem β eX π0 * (pieriE β α * u)) (stripPathIdem β eX π0 * (pieriE β α * u)) *
              ((stripWeightL eX σ' : ℂ) * (1 + ((d : ℚ)⁻¹ : ℂ))) := by ring
        _ = algInner (stripPathIdem β eX π0 * (pieriE β α * u)) (stripPathIdem β eX π0 * (pieriE β α * u)) *
              ((stripWeightL eX σ : ℂ) * (1 - ((d : ℚ)⁻¹ : ℂ))) := by rw [← hL_ratioC]
        _ = algInner (stripPathIdem β eX π0 * (pieriE β α * u)) (stripPathIdem β eX π0 * (pieriE β α * u)) *
              (stripWeightL eX σ : ℂ) * (1 - ((d : ℚ)⁻¹ : ℂ)) := by ring
  · rw [stripWeightL_zero_of_not_legal hhor eX hL]; simp [stripPathIdem, hL, algInner]

private theorem pieriE_mul_stripPathIdem_mul {m p : ℕ} {β : Nat.Partition m}
    {α : Nat.Partition (m + p)}
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ))) (π : Perm (Fin p)) :
    pieriE β α * stripPathIdem β eX π * pieriE β α =
      ((stripWeightL eX π / (p.factorial : ℚ) : ℚ) : ℂ) • pieriE β α := by
  let cnt : Fin p → ℤ := fun j => boxContent (eX j).1
  have hXinj : Set.InjOn boxContent (stripCells β α : Set (ℕ × ℕ)) :=
    boxContent_injOn_of_isLegalRemoval ⟨YoungDiagram.ofPartition β, hhor, rfl⟩
  have hcnt_inj : Function.Injective cnt := fun j₁ j₂ h =>
    eX.injective (Subtype.ext (hXinj (eX j₁).2 (eX j₂).2 h))
  have hsorted_exists : ∃ π0 : Perm (Fin p), ∀ a b : Fin p, a < b → cnt (π0 a) < cnt (π0 b) := by
    let S := (univ : Finset (Fin p)).image cnt
    have hScard : S.card = p := by
      rw [Finset.card_image_of_injective _ hcnt_inj, Finset.card_univ, Fintype.card_fin]
    let emb := S.orderEmbOfFin hScard
    have hmem : ∀ j : Fin p, ∃ x : Fin p, cnt x = emb j := fun j =>
      let ⟨x, _, hx⟩ := Finset.mem_image.1 (S.orderEmbOfFin_mem hScard j)
      ⟨x, hx⟩
    choose f hf using hmem
    have hfinj : Function.Injective f := fun i j h => emb.injective (by rw [← hf i, ← hf j, h])
    refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hfinj), fun a b hab => ?_⟩
    simp only [Equiv.ofBijective_apply, hf]
    exact emb.strictMono hab
  obtain ⟨π0, hπ0_mono⟩ := hsorted_exists
  have hL_π0_pos : (0 : ℚ) < stripWeightL eX π0 := by
    refine Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => ?_
    have hlt : cnt (π0 a) < cnt (π0 b) := hπ0_mono a b (Finset.mem_Ioi.1 hb)
    have hpos : (0 : ℚ) < (cnt (π0 b) : ℚ) - (cnt (π0 a) : ℚ) := by
      have : (cnt (π0 a) : ℚ) < (cnt (π0 b) : ℚ) := Int.cast_lt.2 hlt; linarith
    positivity
  have hsum_L : ∑ σ : Perm (Fin p), (stripWeightL eX σ : ℂ) = (p.factorial : ℂ) := by
    have hQ := sum_perm_sliceProd (z := fun j : Fin p => (cnt j : ℚ)) fun i j h =>
      hcnt_inj (Int.cast_injective h)
    have hQ' : ∑ σ : Perm (Fin p), stripWeightL eX σ = (p.factorial : ℚ) := hQ
    exact_mod_cast hQ'
  have hsum_path_E : ∀ u,
      ∑ σ : Perm (Fin p), algInner (stripPathIdem β eX σ * (pieriE β α * u))
        (stripPathIdem β eX σ * (pieriE β α * u)) = algInner (pieriE β α * u) (pieriE β α * u) := by
    intro u
    have h1 : ∀ σ : Perm (Fin p),
        algInner (stripPathIdem β eX σ * (pieriE β α * u)) (stripPathIdem β eX σ * (pieriE β α * u)) =
        algInner (pieriE β α * u) (stripPathIdem β eX σ * (pieriE β α * u)) := fun σ => by
      symm
      calc algInner (pieriE β α * u) (stripPathIdem β eX σ * (pieriE β α * u))
          = algInner (pieriE β α * u) ((stripPathIdem β eX σ * stripPathIdem β eX σ) * (pieriE β α * u)) := by
            rw [stripPathIdem_mul_self]
        _ = algInner (starAlg (stripPathIdem β eX σ) * (pieriE β α * u))
              (stripPathIdem β eX σ * (pieriE β α * u)) := by
            rw [mul_assoc, algInner_mul_left]
        _ = algInner (stripPathIdem β eX σ * (pieriE β α * u))
              (stripPathIdem β eX σ * (pieriE β α * u)) := by
            rw [stripPathIdem_star]
    simp_rw [h1]
    have hsum_in : ∑ σ : Perm (Fin p), algInner (pieriE β α * u) (stripPathIdem β eX σ * (pieriE β α * u)) =
        algInner (pieriE β α * u) ((∑ σ : Perm (Fin p), stripPathIdem β eX σ) * (pieriE β α * u)) := by
      rw [Finset.sum_mul]
      have : ∀ (s : Finset (Perm (Fin p))) (f : Perm (Fin p) → MonoidAlgebra ℂ (Perm (Fin (m + p)))),
          ∑ σ ∈ s, algInner (pieriE β α * u) (f σ) = algInner (pieriE β α * u) (∑ σ ∈ s, f σ) := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp [algInner]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algInner_add_right, ih]
      exact this _ _
    rw [hsum_in, sum_stripPathIdem_eq β α hhor eX, ← mul_assoc, pieriE_abs_left]
  refine sub_eq_zero.1 (eq_zero_of_starAlg_eq_self_of_algInner_zero _ ?_ fun u => ?_)
  · rw [starAlg_sub, starAlg_mul, starAlg_mul, pieriE_star, stripPathIdem_star, starAlg_smul,
      pieriE_star, mul_assoc]
    congr 1; simp
  · have hLHS : algInner u ((pieriE β α * stripPathIdem β eX π * pieriE β α) * u) =
        algInner (stripPathIdem β eX π * (pieriE β α * u)) (stripPathIdem β eX π * (pieriE β α * u)) := by
      calc algInner u ((pieriE β α * stripPathIdem β eX π * pieriE β α) * u)
          = algInner u (pieriE β α * (stripPathIdem β eX π * (pieriE β α * u))) := by simp only [mul_assoc]
        _ = algInner (pieriE β α * u) (stripPathIdem β eX π * (pieriE β α * u)) := by
            rw [algInner_mul_left, pieriE_star]
        _ = algInner (pieriE β α * u) ((stripPathIdem β eX π * stripPathIdem β eX π) * (pieriE β α * u)) := by
            rw [stripPathIdem_mul_self]
        _ = algInner (stripPathIdem β eX π * (pieriE β α * u))
              (stripPathIdem β eX π * (pieriE β α * u)) := by
            rw [mul_assoc, algInner_mul_left, stripPathIdem_star]
    have hRHS : algInner u ((((stripWeightL eX π / (p.factorial : ℚ) : ℚ) : ℂ) • pieriE β α) * u) =
        ((stripWeightL eX π / (p.factorial : ℚ) : ℚ) : ℂ) * algInner (pieriE β α * u) (pieriE β α * u) := by
      rw [smul_mul_assoc, algInner_smul_right]
      congr 1
      calc algInner u (pieriE β α * u)
          = algInner u ((pieriE β α * pieriE β α) * u) := by rw [pieriE_idem]
        _ = algInner (pieriE β α * u) (pieriE β α * u) := by
            rw [mul_assoc, algInner_mul_left, pieriE_star]
    have hsub : algInner u ((pieriE β α * stripPathIdem β eX π * pieriE β α -
          ((stripWeightL eX π / (p.factorial : ℚ) : ℚ) : ℂ) • pieriE β α) * u) =
        algInner u ((pieriE β α * stripPathIdem β eX π * pieriE β α) * u) -
          algInner u ((((stripWeightL eX π / (p.factorial : ℚ) : ℚ) : ℂ) • pieriE β α) * u) := by
      rw [sub_mul, sub_eq_add_neg, algInner_add_right, sub_eq_add_neg]
      congr 1; simp [algInner, Finset.sum_neg_distrib]
    rw [hsub, sub_eq_zero, hLHS, hRHS]
    have hsum_all : ∑ σ : Perm (Fin p),
        algInner (stripPathIdem β eX σ * (pieriE β α * u)) (stripPathIdem β eX σ * (pieriE β α * u)) *
          (stripWeightL eX π0 : ℂ) =
        ∑ σ : Perm (Fin p),
        algInner (stripPathIdem β eX π0 * (pieriE β α * u)) (stripPathIdem β eX π0 * (pieriE β α * u)) *
          (stripWeightL eX σ : ℂ) :=
      Finset.sum_congr rfl fun σ _ => stripPathIdem_algInner_ratio hhor eX π0 hπ0_mono u σ
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_path_E u, hsum_L] at hsum_all
    have hL0_ne : (stripWeightL eX π0 : ℂ) ≠ 0 := by exact_mod_cast hL_π0_pos.ne'
    have hpf_ne : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)
    have hspec := stripPathIdem_algInner_ratio hhor eX π0 hπ0_mono u π
    have hmul : algInner (stripPathIdem β eX π * (pieriE β α * u)) (stripPathIdem β eX π * (pieriE β α * u)) *
        ((stripWeightL eX π0 : ℂ) * (p.factorial : ℂ)) =
        (stripWeightL eX π : ℂ) * algInner (pieriE β α * u) (pieriE β α * u) * (stripWeightL eX π0 : ℂ) := by
      calc algInner (stripPathIdem β eX π * (pieriE β α * u)) (stripPathIdem β eX π * (pieriE β α * u)) *
            ((stripWeightL eX π0 : ℂ) * (p.factorial : ℂ))
          = (algInner (stripPathIdem β eX π * (pieriE β α * u)) (stripPathIdem β eX π * (pieriE β α * u)) *
              (stripWeightL eX π0 : ℂ)) * (p.factorial : ℂ) := by ring
        _ = (algInner (stripPathIdem β eX π0 * (pieriE β α * u)) (stripPathIdem β eX π0 * (pieriE β α * u)) *
              (stripWeightL eX π : ℂ)) * (p.factorial : ℂ) := by rw [hspec]
        _ = (stripWeightL eX π : ℂ) * (algInner (stripPathIdem β eX π0 * (pieriE β α * u))
              (stripPathIdem β eX π0 * (pieriE β α * u)) * (p.factorial : ℂ)) := by ring
        _ = (stripWeightL eX π : ℂ) * (algInner (pieriE β α * u) (pieriE β α * u) * (stripWeightL eX π0 : ℂ)) := by
            rw [← hsum_all]
        _ = (stripWeightL eX π : ℂ) * algInner (pieriE β α * u) (pieriE β α * u) * (stripWeightL eX π0 : ℂ) := by ring
    have hdiv : algInner (stripPathIdem β eX π * (pieriE β α * u)) (stripPathIdem β eX π * (pieriE β α * u)) *
        (p.factorial : ℂ) = (stripWeightL eX π : ℂ) * algInner (pieriE β α * u) (pieriE β α * u) :=
      mul_right_cancel₀ hL0_ne (by linear_combination hmul)
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hpf_ne]
    exact hdiv

private theorem sum_stripWeightL_lastSet {m p k : ℕ} {β : Nat.Partition m}
    {α : Nat.Partition (m + p)}
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    (eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ)))
    (hk : k ≤ p) {J : Finset (ℕ × ℕ)} (hJX : J ⊆ stripCells β α) (hJk : J.card = k) :
    let l := p - k
    let lastSet (π : Perm (Fin p)) : Finset (ℕ × ℕ) :=
      (univ.filter fun a : Fin p => l ≤ (a : ℕ)).image fun a => (eX (π a)).1
    ∑ π ∈ univ.filter (fun π : Perm (Fin p) => lastSet π = J), stripWeightL eX π =
      sliceWeight J (stripCells β α) * (l.factorial : ℚ) * (k.factorial : ℚ) := by
  intro l lastSet
  have hXcard : (stripCells β α).card = p := by
    rw [stripCells, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor.1)]
    have h1 := YoungDiagram.card_ofPartition α
    have h2 := YoungDiagram.card_ofPartition β
    simp only [YoungDiagram.card] at h1 h2; omega
  have hXinj : Set.InjOn boxContent (stripCells β α : Set (ℕ × ℕ)) :=
    boxContent_injOn_of_isLegalRemoval ⟨YoungDiagram.ofPartition β, hhor, rfl⟩
  have hcompl_card : (stripCells β α \ J).card = l := by
    rw [Finset.card_sdiff_of_subset hJX, hXcard, hJk]
  let eL' : Fin l ≃ (stripCells β α \ J : Finset (ℕ × ℕ)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
  let eR' : Fin k ≃ (J : Finset (ℕ × ℕ)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJk])).symm
  let mkP (pq : Perm (Fin l) × Perm (Fin k)) : Perm (Fin p) :=
    Equiv.ofBijective (fun a : Fin p =>
      if h : (a : ℕ) < l then eX.symm ⟨(eL' (pq.1 ⟨a.1, h⟩)).1, (Finset.mem_sdiff.1 (eL' (pq.1 ⟨a.1, h⟩)).2).1⟩
      else eX.symm ⟨(eR' (pq.2 ⟨a.1 - l, by omega⟩)).1, hJX (eR' (pq.2 ⟨a.1 - l, by omega⟩)).2⟩) <| by
      refine (Finite.injective_iff_bijective).1 fun a b hab => ?_
      by_cases ha : (a : ℕ) < l <;> by_cases hb : (b : ℕ) < l
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h1 := congrArg Subtype.val (eX.symm.injective hab)
        exact Fin.ext (by simpa using congrArg Fin.val (pq.1.injective (eL'.injective (Subtype.ext h1))))
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h1 := congrArg Subtype.val (eX.symm.injective hab)
        exact absurd (h1 ▸ (eR' (pq.2 ⟨b.1 - l, by omega⟩)).2) (Finset.mem_sdiff.1 (eL' (pq.1 ⟨a.1, ha⟩)).2).2
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h1 := congrArg Subtype.val (eX.symm.injective hab)
        exact absurd (h1.symm ▸ (eR' (pq.2 ⟨a.1 - l, by omega⟩)).2) (Finset.mem_sdiff.1 (eL' (pq.1 ⟨b.1, hb⟩)).2).2
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h1 := congrArg Subtype.val (eX.symm.injective hab)
        have h2 := congrArg Fin.val (pq.2.injective (eR'.injective (Subtype.ext h1)))
        simp only at h2; exact Fin.ext (by omega)
  have hmk_last : ∀ pq, lastSet (mkP pq) = J := fun pq => by
    ext x; simp only [lastSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hnot : ¬ (a : ℕ) < l := by omega
      simp only [mkP, Equiv.ofBijective_apply, hnot, ↓reduceDIte, Equiv.apply_symm_apply]
      exact (eR' (pq.2 ⟨a.1 - l, by omega⟩)).2
    · intro hxJ
      set idx : Fin k := pq.2.symm (eR'.symm ⟨x, hxJ⟩)
      refine ⟨⟨l + idx.1, by omega⟩, by simp, ?_⟩
      have hnot : ¬ l + idx.1 < l := by omega
      simp only [mkP, Equiv.ofBijective_apply, hnot, ↓reduceDIte, Equiv.apply_symm_apply]
      have hsub : (⟨l + idx.1 - l, by omega⟩ : Fin k) = idx := Fin.ext (by simp)
      rw [hsub]; simp [idx]
  have hbij : ∑ π ∈ univ.filter (fun π : Perm (Fin p) => lastSet π = J), stripWeightL eX π =
      ∑ pq : Perm (Fin l) × Perm (Fin k), stripWeightL eX (mkP pq) := by
    refine (Finset.sum_bij (fun pq _ => mkP pq) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro pq _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmk_last pq⟩
    · intro pq₁ _ pq₂ _ h
      ext a
      · have h1 := congrArg (fun π : Perm (Fin p) => π ⟨a.1, by omega⟩) h
        simp only [mkP, Equiv.ofBijective_apply, a.2, ↓reduceDIte] at h1
        have h2 : (eL' (pq₁.1 a)).1 = (eL' (pq₂.1 a)).1 := by simpa using congrArg Subtype.val (eX.symm.injective h1)
        exact congrArg Fin.val (eL'.injective (Subtype.ext h2))
      · have h1 := congrArg (fun π : Perm (Fin p) => π ⟨l + a.1, by omega⟩) h
        have hnot : ¬ l + a.1 < l := by omega
        simp only [mkP, Equiv.ofBijective_apply, hnot, ↓reduceDIte] at h1
        have ha' : (⟨l + a.1 - l, by omega⟩ : Fin k) = a := Fin.ext (by simp)
        rw [ha'] at h1
        have h2 : (eR' (pq₁.2 a)).1 = (eR' (pq₂.2 a)).1 := by simpa using congrArg Subtype.val (eX.symm.injective h1)
        exact congrArg Fin.val (eR'.injective (Subtype.ext h2))
    · intro π hπ
      have hlast := (Finset.mem_filter.1 hπ).2
      have hmemR : ∀ a : Fin k, (eX (π ⟨l + a.1, by omega⟩)).1 ∈ J := fun a => by
        have hm : (eX (π ⟨l + a.1, by omega⟩)).1 ∈ lastSet π :=
          Finset.mem_image.2 ⟨⟨l + a.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, rfl⟩
        rwa [hlast] at hm
      have hmemL : ∀ a : Fin l, (eX (π ⟨a.1, by omega⟩)).1 ∈ stripCells β α \ J := fun a => by
        refine Finset.mem_sdiff.2 ⟨(eX (π ⟨a.1, by omega⟩)).2, fun hJ' => ?_⟩
        have hm : (eX (π ⟨a.1, by omega⟩)).1 ∈ lastSet π := hlast.symm ▸ hJ'
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hm
        have hge : l ≤ (b : ℕ) := (Finset.mem_filter.1 hb).2
        have := congrArg Fin.val (π.injective (eX.injective (Subtype.ext hbe)))
        simp at this; omega
      let pL : Perm (Fin l) := Equiv.ofBijective (fun a => eL'.symm ⟨(eX (π ⟨a.1, by omega⟩)).1, hmemL a⟩) <|
        (Finite.injective_iff_bijective).1 fun a₁ a₂ h => by
          have h1 := congrArg Subtype.val (eL'.symm.injective h)
          exact Fin.ext (by simpa using congrArg Fin.val (π.injective (eX.injective (Subtype.ext h1))))
      let pR : Perm (Fin k) := Equiv.ofBijective (fun a => eR'.symm ⟨(eX (π ⟨l + a.1, by omega⟩)).1, hmemR a⟩) <|
        (Finite.injective_iff_bijective).1 fun a₁ a₂ h => by
          have h1 := congrArg Subtype.val (eR'.symm.injective h)
          have h2 := congrArg Fin.val (π.injective (eX.injective (Subtype.ext h1)))
          simp at h2; exact Fin.ext (by omega)
      refine ⟨(pL, pR), Finset.mem_univ _, ?_⟩
      ext a
      by_cases ha : (a : ℕ) < l
      · simp only [mkP, Equiv.ofBijective_apply, ha, ↓reduceDIte, pL, Equiv.apply_symm_apply, Subtype.coe_eta]
        have ha' : (⟨a.1, by omega⟩ : Fin p) = a := Fin.ext rfl; simp [ha']
      · simp only [mkP, Equiv.ofBijective_apply, ha, ↓reduceDIte, pR, Equiv.apply_symm_apply]
        have ha' : (⟨l + (a.1 - l), by omega⟩ : Fin p) = a := Fin.ext (by simp; omega)
        have hsub : (⟨(eX (π ⟨l + (a.1 - l), by omega⟩)).1,
            hJX (hmemR ⟨a.1 - l, by omega⟩)⟩ : (stripCells β α : Finset (ℕ × ℕ))) = eX (π a) :=
          Subtype.ext (congrArg (fun idx : Fin p => (eX (π idx)).1) ha')
        rw [hsub]; simp
  have hmk_prod : ∀ pq : Perm (Fin l) × Perm (Fin k),
      stripWeightL eX (mkP pq) = sliceWeight J (stripCells β α) *
        (∏ a : Fin l, ∏ b ∈ Ioi a, (1 + 1 / ((boxContent (eL' (pq.1 b)).1 : ℚ) - (boxContent (eL' (pq.1 a)).1 : ℚ)))) *
        (∏ a : Fin k, ∏ b ∈ Ioi a, (1 + 1 / ((boxContent (eR' (pq.2 b)).1 : ℚ) - (boxContent (eR' (pq.2 a)).1 : ℚ)))) := by
    intro pq; unfold stripWeightL
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun a : Fin p => (a : ℕ) < l)]
    have hRR : ∏ a ∈ univ.filter (fun a : Fin p => ¬ (a : ℕ) < l),
        ∏ b ∈ Ioi a, (1 + 1 / ((boxContent (eX (mkP pq b)).1 : ℚ) - (boxContent (eX (mkP pq a)).1 : ℚ))) =
        ∏ a : Fin k, ∏ b ∈ Ioi a,
          (1 + 1 / ((boxContent (eR' (pq.2 b)).1 : ℚ) - (boxContent (eR' (pq.2 a)).1 : ℚ))) := by
      refine (Finset.prod_bij (fun (a : Fin k) _ => (⟨l + a.1, by omega⟩ : Fin p)) ?_ ?_ ?_ ?_).symm
      · intro a _; simp
      · intro a₁ _ a₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      · intro a ha; have := not_lt.1 (Finset.mem_filter.1 ha).2
        exact ⟨⟨a.1 - l, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
      · intro a _
        refine Finset.prod_bij (fun (b : Fin k) _ => (⟨l + b.1, by omega⟩ : Fin p)) ?_ ?_ ?_ ?_
        · intro b hb; exact Finset.mem_Ioi.2 (Fin.lt_def.2 (by simp; exact Fin.lt_def.1 (Finset.mem_Ioi.1 hb)))
        · intro b₁ _ b₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        · intro b hb; have hlt := Fin.lt_def.1 (Finset.mem_Ioi.1 hb); simp at hlt
          exact ⟨⟨b.1 - l, by omega⟩, Finset.mem_Ioi.2 (Fin.lt_def.2 (by simp; omega)), Fin.ext (by simp; omega)⟩
        · intro b _
          have hna : ¬ l + a.1 < l := by omega
          have hnb : ¬ l + b.1 < l := by omega
          simp only [mkP, Equiv.ofBijective_apply, hna, hnb, ↓reduceDIte, Equiv.apply_symm_apply]
          rw [show (⟨l + a.1 - l, by omega⟩ : Fin k) = a from Fin.ext (by simp),
            show (⟨l + b.1 - l, by omega⟩ : Fin k) = b from Fin.ext (by simp)]
    have hLL_LR : ∏ a ∈ univ.filter (fun a : Fin p => (a : ℕ) < l),
        ∏ b ∈ Ioi a, (1 + 1 / ((boxContent (eX (mkP pq b)).1 : ℚ) - (boxContent (eX (mkP pq a)).1 : ℚ))) =
        sliceWeight J (stripCells β α) *
        ∏ a : Fin l, ∏ b ∈ Ioi a,
          (1 + 1 / ((boxContent (eL' (pq.1 b)).1 : ℚ) - (boxContent (eL' (pq.1 a)).1 : ℚ))) := by
      have hsp : ∀ a ∈ univ.filter (fun a : Fin p => (a : ℕ) < l),
          ∏ b ∈ Ioi a, (1 + 1 / ((boxContent (eX (mkP pq b)).1 : ℚ) - (boxContent (eX (mkP pq a)).1 : ℚ))) =
          (∏ b ∈ (Ioi a).filter (fun b : Fin p => ¬ (b : ℕ) < l),
            (1 + 1 / ((boxContent (eX (mkP pq b)).1 : ℚ) - (boxContent (eX (mkP pq a)).1 : ℚ)))) *
          (∏ b ∈ (Ioi a).filter (fun b : Fin p => (b : ℕ) < l),
            (1 + 1 / ((boxContent (eX (mkP pq b)).1 : ℚ) - (boxContent (eX (mkP pq a)).1 : ℚ)))) := fun a _ => by
        rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
      rw [Finset.prod_congr rfl hsp, Finset.prod_mul_distrib]
      congr 1
      · have hcross : ∏ a ∈ univ.filter (fun a : Fin p => (a : ℕ) < l),
            ∏ b ∈ (Ioi a).filter (fun b : Fin p => ¬ (b : ℕ) < l),
              (1 + 1 / ((boxContent (eX (mkP pq b)).1 : ℚ) - (boxContent (eX (mkP pq a)).1 : ℚ))) =
            ∏ y ∈ stripCells β α \ J, ∏ x ∈ J, (1 + 1 / ((boxContent x : ℚ) - (boxContent y : ℚ))) := by
          calc _ = ∏ a : Fin l, ∏ b : Fin k,
                  (1 + 1 / ((boxContent (eR' (pq.2 b)).1 : ℚ) - (boxContent (eL' (pq.1 a)).1 : ℚ))) := by
                refine (Finset.prod_bij (fun (a : Fin l) _ => (⟨a.1, by omega⟩ : Fin p)) ?_ ?_ ?_ ?_).symm
                · intro a _; simp
                · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro a ha; exact ⟨⟨a.1, (Finset.mem_filter.1 ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
                · intro a _
                  refine Finset.prod_bij (fun (b : Fin k) _ => (⟨l + b.1, by omega⟩ : Fin p)) ?_ ?_ ?_ ?_
                  · intro b _; exact Finset.mem_filter.2 ⟨Finset.mem_Ioi.2 (Fin.lt_def.2 (by simp; omega)), by simp⟩
                  · intro b₁ _ b₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
                  · intro b hb; have := not_lt.1 (Finset.mem_filter.1 hb).2
                    exact ⟨⟨b.1 - l, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
                  · intro b _
                    have ha' : (a : ℕ) < l := a.2; have hnb : ¬ l + b.1 < l := by omega
                    simp only [mkP, Equiv.ofBijective_apply, ha', hnb, ↓reduceDIte, Equiv.apply_symm_apply]
                    rw [show (⟨l + b.1 - l, by omega⟩ : Fin k) = b from Fin.ext (by simp)]
            _ = _ := by
                refine Finset.prod_bij (fun (a : Fin l) _ => (eL' (pq.1 a)).1) ?_ ?_ ?_ ?_
                · intro a _; exact (eL' (pq.1 a)).2
                · intro a₁ _ a₂ _ h; exact pq.1.injective (eL'.injective (Subtype.ext h))
                · intro y hy; exact ⟨pq.1.symm (eL'.symm ⟨y, hy⟩), Finset.mem_univ _, by simp⟩
                · intro a _
                  refine Finset.prod_bij (fun (b : Fin k) _ => (eR' (pq.2 b)).1) ?_ ?_ ?_ (fun _ _ => rfl)
                  · intro b _; exact (eR' (pq.2 b)).2
                  · intro b₁ _ b₂ _ h; exact pq.2.injective (eR'.injective (Subtype.ext h))
                  · intro x hx; exact ⟨pq.2.symm (eR'.symm ⟨x, hx⟩), Finset.mem_univ _, by simp⟩
        rw [hcross, Finset.prod_comm]; rfl
      · refine (Finset.prod_bij (fun (a : Fin l) _ => (⟨a.1, by omega⟩ : Fin p)) ?_ ?_ ?_ ?_).symm
        · intro a _; simp
        · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro a ha; exact ⟨⟨a.1, (Finset.mem_filter.1 ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro a _
          refine Finset.prod_bij (fun (b : Fin l) _ => (⟨b.1, by omega⟩ : Fin p)) ?_ ?_ ?_ ?_
          · intro b hb
            have hab : a < b := Finset.mem_Ioi.1 hb
            exact Finset.mem_filter.2 ⟨Finset.mem_Ioi.2 (Fin.lt_def.2 (Fin.lt_def.1 hab)), b.2⟩
          · intro b₁ _ b₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b hb; obtain ⟨hba, hbl⟩ := Finset.mem_filter.1 hb
            have hab : (⟨a.1, by omega⟩ : Fin p) < b := Finset.mem_Ioi.1 hba
            exact ⟨⟨b.1, hbl⟩, Finset.mem_Ioi.2 (Fin.lt_def.2 (Fin.lt_def.1 hab)), Fin.ext rfl⟩
          · intro b _; simp only [mkP, Equiv.ofBijective_apply, a.2, b.2, ↓reduceDIte, Equiv.apply_symm_apply]
    rw [hLL_LR, hRR]
  rw [hbij]; simp_rw [hmk_prod]; rw [Fintype.sum_prod_type]
  have hsumR : ∑ pR : Perm (Fin k), ∏ a : Fin k, ∏ b ∈ Ioi a,
      (1 + 1 / ((boxContent (eR' (pR b)).1 : ℚ) - (boxContent (eR' (pR a)).1 : ℚ))) = (k.factorial : ℚ) :=
    sum_perm_sliceProd (z := fun i => (boxContent (eR' i).1 : ℚ)) fun i j h =>
      eR'.injective (Subtype.ext (hXinj (hJX (eR' i).2) (hJX (eR' j).2) (Int.cast_injective h)))
  have hsumL : ∑ pL : Perm (Fin l), ∏ a : Fin l, ∏ b ∈ Ioi a,
      (1 + 1 / ((boxContent (eL' (pL b)).1 : ℚ) - (boxContent (eL' (pL a)).1 : ℚ))) = (l.factorial : ℚ) :=
    sum_perm_sliceProd (z := fun i => (boxContent (eL' i).1 : ℚ)) fun i j h =>
      eL'.injective (Subtype.ext (hXinj (Finset.mem_sdiff.1 (eL' i).2).1
        (Finset.mem_sdiff.1 (eL' j).2).1 (Int.cast_injective h)))
  simp_rw [← Finset.mul_sum, hsumR, ← Finset.sum_mul, ← Finset.mul_sum, hsumL]

/-- **Exact symmetric-line slice law in `ℂ[S_{m+p}]`**:
for `β : Nat.Partition m`, `α : Nat.Partition (m + p)` with `IsHorizStripOver β α`,
`E = blockLeftAlg (centralIdempotent β) * centralIdempotent α * symIdemRight m p`,
`k ≤ p`, and `μ : Nat.Partition (m + p - k)` with `β ≤ μ ≤ α`:
`E * blockLeftAlg (centralIdempotent μ) * E = (w(α \ μ, α \ β) / C(p, k)) • E`. -/
theorem pieri_slice_alg_id {m p : ℕ} (β : Nat.Partition m) (α : Nat.Partition (m + p))
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    {k : ℕ} (hk : k ≤ p) (μ : Nat.Partition (m + p - k))
    (hβμ : YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition μ)
    (hμα : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition α) :
    let E := blockLeftAlg (Nat.le_add_right m p) (centralIdempotent β) *
      centralIdempotent α * symIdemRight m p
    E * blockLeftAlg (show m + p - k ≤ m + p by omega) (centralIdempotent μ) * E =
      ((sliceWeight ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition μ).cells)
          ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition β).cells) /
          ((p.choose k : ℕ) : ℚ) : ℚ) : ℂ) • E := by
  classical
  change pieriE β α * blockLeftAlg (show m + p - k ≤ m + p by omega) (centralIdempotent μ) * pieriE β α =
    ((sliceWeight ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition μ).cells)
        (stripCells β α) / ((p.choose k : ℕ) : ℚ) : ℚ) : ℂ) • pieriE β α
  have hXcard : (stripCells β α).card = p := by
    rw [stripCells, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor.1)]
    have h1 := YoungDiagram.card_ofPartition α
    have h2 := YoungDiagram.card_ofPartition β
    simp only [YoungDiagram.card] at h1 h2; omega
  let eX : Fin p ≃ (stripCells β α : Finset (ℕ × ℕ)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXcard])).symm
  set J := (YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition μ).cells
  set l := p - k
  have hJX : J ⊆ stripCells β α := Finset.sdiff_subset_sdiff (Subset.refl _) (YoungDiagram.cells_subset_iff.2 hβμ)
  have hJk : J.card = k := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hμα)]
    have h1 := YoungDiagram.card_ofPartition α
    have h2 := YoungDiagram.card_ofPartition μ
    simp only [YoungDiagram.card] at h1 h2; omega
  let lastSet (π : Perm (Fin p)) : Finset (ℕ × ℕ) :=
    (univ.filter fun a : Fin p => l ≤ (a : ℕ)).image fun a => (eX (π a)).1
  have hμ_mul_path : ∀ π : Perm (Fin p),
      blockLeftAlg (show m + p - k ≤ m + p by omega) (centralIdempotent μ) * stripPathIdem β eX π =
        if lastSet π = J then stripPathIdem β eX π else 0 := by
    intro π
    by_cases hL : stripIsLegal β eX π
    · set rl : Fin (p + 1) := ⟨l, by omega⟩
      have hml : m + rl.1 = m + p - k := by simp [rl, l]; omega
      have hcompl_eq : lastSet π = J ↔
          (YoungDiagram.ofPartition (stripStepPart hL rl)).cells = (YoungDiagram.ofPartition μ).cells := by
        rw [stripStepPart_cells hL rl]
        have hpart_X : (univ.filter fun j : Fin p => (j : ℕ) < l).image (fun j => (eX (π j)).1) ∪ lastSet π =
            stripCells β α := by
          ext x; simp only [lastSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> exact (eX (π j)).2
          · intro hx
            set j := π.symm (eX.symm ⟨x, hx⟩)
            by_cases hj : j.1 < l
            · exact Or.inl ⟨j, hj, by simp [j]⟩
            · exact Or.inr ⟨j, by omega, by simp [j]⟩
        have hdisj_LR : Disjoint ((univ.filter fun j : Fin p => (j : ℕ) < l).image fun j => (eX (π j)).1)
            (lastSet π) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.1 hx1
          obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.1 hx2
          have := congrArg Fin.val (π.injective (eX.injective (Subtype.ext heq)))
          have := (Finset.mem_filter.1 hj1).2; have := (Finset.mem_filter.1 hj2).2; omega
        have hα_split : stripPrefCells β eX π rl ∪ lastSet π = (YoungDiagram.ofPartition α).cells := by
          change (YoungDiagram.ofPartition β).cells ∪ _ ∪ lastSet π = _
          rw [Finset.union_assoc, hpart_X, stripCells,
            Finset.union_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor.1)]
        have hdisj_P : Disjoint (stripPrefCells β eX π rl) (lastSet π) := by
          rw [stripPrefCells, Finset.disjoint_union_left]
          refine ⟨?_, hdisj_LR⟩
          rw [Finset.disjoint_right]; intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_sdiff.1 (eX (π j)).2).2
        have hα_split2 : (YoungDiagram.ofPartition μ).cells ∪ J = (YoungDiagram.ofPartition α).cells :=
          Finset.union_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hμα)
        have hdisj_μJ : Disjoint (YoungDiagram.ofPartition μ).cells J := Finset.disjoint_sdiff
        constructor
        · intro h
          rw [h] at hα_split hdisj_P
          have h1 : stripPrefCells β eX π rl = (YoungDiagram.ofPartition α).cells \ J := by
            rw [← hα_split, Finset.union_sdiff_cancel_right hdisj_P]
          have h2 : (YoungDiagram.ofPartition μ).cells = (YoungDiagram.ofPartition α).cells \ J := by
            rw [← hα_split2, Finset.union_sdiff_cancel_right hdisj_μJ]
          exact h1.trans h2.symm
        · intro h
          rw [h] at hα_split hdisj_P
          show lastSet π = (YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition μ).cells
          rw [← hα_split, Finset.union_sdiff_cancel_left hdisj_P]
      have hcast_eq : ∀ {a b : ℕ} (_hab : a = b) (ha : a ≤ m + p) (hb : b ≤ m + p)
          (p1 : Nat.Partition a) (p2 : Nat.Partition b),
          (YoungDiagram.ofPartition p1).cells = (YoungDiagram.ofPartition p2).cells →
          blockLeftAlg ha (centralIdempotent p1) = blockLeftAlg hb (centralIdempotent p2) := by
        intro a b hab; subst hab; intro ha hb p1 p2 hc
        rw [ofPartition_injective (YoungDiagram.ext hc)]
      have hcast_mul_zero : ∀ {a b : ℕ} (_hab : a = b) (ha : a ≤ m + p) (hb : b ≤ m + p)
          (p1 : Nat.Partition a) (p2 : Nat.Partition b),
          (YoungDiagram.ofPartition p1).cells ≠ (YoungDiagram.ofPartition p2).cells →
          blockLeftAlg ha (centralIdempotent p1) * blockLeftAlg hb (centralIdempotent p2) = 0 := by
        intro a b hab; subst hab; intro ha hb p1 p2 hne
        have hne' : p1 ≠ p2 := fun h => hne (by rw [h])
        rw [← map_mul, centralIdempotent_mul_of_ne hne', map_zero]
      by_cases hlast : lastSet π = J
      · rw [ite_eq_left hlast]
        have hstep_cells_eq := hcompl_eq.1 hlast
        have heq_alg := hcast_eq hml.symm (show m + p - k ≤ m + p by omega)
          (show m + rl.1 ≤ m + p by omega) μ (stripStepPart hL rl) hstep_cells_eq.symm
        rw [heq_alg, stripPathIdem_step_mul hL rl]
      · rw [ite_eq_right hlast]
        rw [← stripPathIdem_step_mul hL rl, ← mul_assoc]
        have hne_cells : (YoungDiagram.ofPartition μ).cells ≠
            (YoungDiagram.ofPartition (stripStepPart hL rl)).cells := fun h =>
          hlast (hcompl_eq.2 h.symm)
        rw [hcast_mul_zero hml.symm (show m + p - k ≤ m + p by omega)
          (show m + rl.1 ≤ m + p by omega) μ (stripStepPart hL rl) hne_cells, zero_mul]
    · simp [stripPathIdem, hL]
  have hE_expand : pieriE β α * blockLeftAlg (show m + p - k ≤ m + p by omega) (centralIdempotent μ) * pieriE β α =
      ∑ π ∈ univ.filter (fun π : Perm (Fin p) => lastSet π = J),
        pieriE β α * stripPathIdem β eX π * pieriE β α := by
    conv_lhs => lhs; lhs; rw [← pieriE_abs_right β α, ← sum_stripPathIdem_eq β α hhor eX]
    rw [mul_assoc (pieriE β α) (∑ π, stripPathIdem β eX π), Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun π : Perm (Fin p) => lastSet π = J)]
    have hrest : ∑ π ∈ univ.filter (fun π : Perm (Fin p) => ¬ lastSet π = J),
        pieriE β α * (stripPathIdem β eX π * blockLeftAlg (show m + p - k ≤ m + p by omega) (centralIdempotent μ)) *
          pieriE β α = 0 := by
      refine Finset.sum_eq_zero fun π hπ => ?_
      rw [← stripPathIdem_comm_blk eX π, hμ_mul_path π, ite_eq_right (Finset.mem_filter.1 hπ).2,
        mul_zero, zero_mul]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [← stripPathIdem_comm_blk eX π, hμ_mul_path π, ite_eq_left (Finset.mem_filter.1 hπ).2]
  rw [hE_expand]
  simp_rw [pieriE_mul_stripPathIdem_mul hhor eX]
  rw [← Finset.sum_smul]
  congr 1
  have hQ_eq : ∑ π ∈ univ.filter (fun π : Perm (Fin p) => lastSet π = J),
      stripWeightL eX π / (p.factorial : ℚ) =
      sliceWeight J (stripCells β α) / ((p.choose k : ℕ) : ℚ) := by
    rw [← Finset.sum_div, sum_stripWeightL_lastSet hhor eX hk hJX hJk]
    have hch := Nat.choose_mul_factorial_mul_factorial hk
    have hpf : (p.factorial : ℚ) = ((p.choose k : ℕ) : ℚ) * ((k.factorial : ℚ) * (l.factorial : ℚ)) := by
      exact_mod_cast (by rw [← hch, mul_assoc] : p.factorial = p.choose k * (k.factorial * (p - k).factorial))
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hl_ne : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hch_ne : ((p.choose k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
    rw [hpf]; simp only [l]; field_simp
  exact_mod_cast hQ_eq

end SymmetricLineSliceLaw

/-! ### Section 3B: Multiplicity-One `S_a`-Averaging Identity in `ℂ[S_N]` -/

end Lieb.Durfee
