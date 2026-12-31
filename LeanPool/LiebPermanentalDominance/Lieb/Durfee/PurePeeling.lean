/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Matrix.PosDef

import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WeakPeeling
import LeanPool.LiebPermanentalDominance.Lieb.PermCap.FlagIntegral
import all LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurPoly
import all LeanPool.LiebPermanentalDominance.Lieb.PermCap.FlagAndSquarefree

/-!
# Pure peeling and iterated reduction to a Durfee core

For a partition `lam = (β, p)` of height `r + 1` with `1 ≤ p ≤ r` and `p ≤ β_{r-1}`, pure
peeling proves the pure normalized
immanant comparison

`Re I_{lam}(A) ≤ Re I_{mu}(A)`

for every positive semidefinite `A`, where `mu = β + (1^p)` moves the bottom row of length `p`
into the first `p` rows. Iterating pure peeling on any partition `p ⊢ n` (`n ≥ 1`) reaches a
Durfee core `mu` of height `d = durfeeRank p` with every row of length at least `d`.

## Main public exports (`namespace Lieb.Durfee`)

* `Lieb.Durfee.durfeeRank`: the Durfee square side length `d(p)`.
* `Lieb.Durfee.lt_durfeeRank_iff`, `Lieb.Durfee.durfeeRank_le_colLen`,
  `Lieb.Durfee.durfeeRank_sq_le`, `Lieb.Durfee.durfeeRank_eq_zero_iff`.
* `Lieb.Durfee.pure_peeling_immanant_le`: pure peeling.
* `Lieb.Durfee.exists_durfee_core_ge`: iterated pure peeling to a Durfee core.
-/

namespace Lieb
namespace Durfee

/-! ### Section 1: Durfee rank API -/

public section

/-- The Durfee rank (Durfee square side length) of a partition `p`: the number of diagonal cells
`(i, i)` in its Young diagram. -/
@[expose] def durfeeRank {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((YoungDiagram.ofPartition p).cells.filter fun c => c.1 = c.2).card

private theorem diag_cells_eq_image {n : ℕ} (p : Nat.Partition n) :
    ((YoungDiagram.ofPartition p).cells.filter fun c => c.1 = c.2) =
      ((Finset.range ((YoungDiagram.ofPartition p).colLen 0)).filter
        fun i => i < (YoungDiagram.ofPartition p).rowLen i).image (fun i => (i, i)) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hij, rfl⟩
    refine ⟨i, ⟨?_, (YoungDiagram.mem_iff_lt_rowLen).1 hij⟩, rfl, rfl⟩
    exact (YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.ofPartition p).up_left_mem le_rfl (Nat.zero_le _) hij)
  · rintro ⟨k, ⟨_, hkr⟩, rfl, rfl⟩
    exact ⟨(YoungDiagram.mem_iff_lt_rowLen).2 hkr, rfl⟩

private theorem diag_filter_eq_range {n : ℕ} (p : Nat.Partition n) :
    ((Finset.range ((YoungDiagram.ofPartition p).colLen 0)).filter
        fun i => i < (YoungDiagram.ofPartition p).rowLen i) =
      Finset.range (durfeeRank p) := by
  set S := (Finset.range ((YoungDiagram.ofPartition p).colLen 0)).filter
    fun i => i < (YoungDiagram.ofPartition p).rowLen i with hS
  have hcard : S.card = durfeeRank p := by
    rw [durfeeRank, diag_cells_eq_image, ← hS, Finset.card_image_of_injective]
    intro a b hab
    exact (Prod.ext_iff.1 hab).1
  have hdown : ∀ x ∈ S, ∀ y < x, y ∈ S := by
    intro x hx y hy
    simp only [S, Finset.mem_filter, Finset.mem_range] at hx ⊢
    have hanti := (YoungDiagram.ofPartition p).rowLen_anti y x hy.le
    exact ⟨lt_trans hy hx.1, by omega⟩
  rw [← hcard]
  refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_range.2 ?_)
    (Finset.card_range _).le
  have hsub : Finset.range (x + 1) ⊆ S := fun y hy => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hy) with h | rfl
    · exact hdown x hx y h
    · exact hx
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

/-- `i < durfeeRank p` iff the diagonal cell `(i, i)` lies in the diagram of `p`. -/
theorem lt_durfeeRank_iff {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    i < durfeeRank p ↔ i < (YoungDiagram.ofPartition p).rowLen i := by
  rw [← Finset.mem_range, ← diag_filter_eq_range p, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hmem : (i, i) ∈ YoungDiagram.ofPartition p := YoungDiagram.mem_iff_lt_rowLen.2 h
  exact YoungDiagram.mem_iff_lt_colLen.1
    ((YoungDiagram.ofPartition p).up_left_mem le_rfl (Nat.zero_le _) hmem)

/-- The Durfee rank is at most the height (number of rows) of `p`. -/
theorem durfeeRank_le_colLen {n : ℕ} (p : Nat.Partition n) :
    durfeeRank p ≤ (YoungDiagram.ofPartition p).colLen 0 := by
  by_cases h0 : durfeeRank p = 0
  · rw [h0]; exact Nat.zero_le _
  · have hlt : durfeeRank p - 1 < durfeeRank p := by omega
    have hrow := (lt_durfeeRank_iff p (durfeeRank p - 1)).1 hlt
    have hmem : (durfeeRank p - 1, durfeeRank p - 1) ∈ YoungDiagram.ofPartition p :=
      YoungDiagram.mem_iff_lt_rowLen.2 hrow
    have hcol : durfeeRank p - 1 < (YoungDiagram.ofPartition p).colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.1
        ((YoungDiagram.ofPartition p).up_left_mem le_rfl (Nat.zero_le _) hmem)
    omega

/-- The Durfee square fits inside the diagram, so `(durfeeRank p)² ≤ n`. -/
theorem durfeeRank_sq_le {n : ℕ} (p : Nat.Partition n) :
    durfeeRank p * durfeeRank p ≤ n := by
  by_cases h0 : durfeeRank p = 0
  · simp [h0]
  · set d := durfeeRank p
    have hsub : Finset.range d ×ˢ Finset.range d ⊆ (YoungDiagram.ofPartition p).cells := by
      intro x hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      rw [YoungDiagram.mem_cells]
      have hd : (d - 1, d - 1) ∈ YoungDiagram.ofPartition p :=
        YoungDiagram.mem_iff_lt_rowLen.2 ((lt_durfeeRank_iff p (d - 1)).1 (by omega))
      exact (YoungDiagram.ofPartition p).up_left_mem (by omega) (by omega) hd
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, ← YoungDiagram.card,
      YoungDiagram.card_ofPartition] at hcard
    exact hcard

/-- The Durfee rank vanishes iff `n = 0`. -/
theorem durfeeRank_eq_zero_iff {n : ℕ} (p : Nat.Partition n) :
    durfeeRank p = 0 ↔ n = 0 := by
  constructor
  · intro h
    have hnot : ¬ (0 < (YoungDiagram.ofPartition p).rowLen 0) := by
      rw [← lt_durfeeRank_iff, h]; exact Nat.not_lt_zero 0
    have hempty : (YoungDiagram.ofPartition p).cells = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h00 : (0, 0) ∈ YoungDiagram.ofPartition p :=
        (YoungDiagram.ofPartition p).up_left_mem (Nat.zero_le _) (Nat.zero_le _)
          ((YoungDiagram.mem_cells _).1 hx)
      exact hnot (YoungDiagram.mem_iff_lt_rowLen.1 h00)
    have hcard := YoungDiagram.card_ofPartition p
    rw [YoungDiagram.card, hempty, Finset.card_empty] at hcard
    exact hcard.symm
  · rintro rfl
    have hsq := durfeeRank_sq_le p
    nlinarith

end

/-! ### Section 2: Generalized peeling certificate for an arbitrary legal initial vertical strip -/

section GenPeel

open Equiv Matrix Lieb.Seminormal Lieb.GZ Lieb.Cone
open scoped ComplexOrder

variable {n : ℕ} (P : PeelData n)

/-- All end cells of the first `P.r` rows of `P.D`. -/
private def allEndCells (P : PeelData n) : Finset (ℕ × ℕ) :=
  (Finset.range P.r).image (zc P.D.rowLen)

/-- Downward-closedness of a subset `S ⊆ Z` within equal-length row runs of `P.D` above row
`P.r`. -/
private def LegalSub (P : PeelData n) (Z S : Finset (ℕ × ℕ)) : Prop :=
  S ⊆ Z ∧ ∀ k k', k ≤ k' → k' < P.r → P.D.rowLen k' = P.D.rowLen k →
    zc P.D.rowLen k ∈ S → zc P.D.rowLen k' ∈ S

/-- A legal initial vertical removal `Z` of size `P.q` from the first `P.r` rows of `P.D`. -/
private def LegalInit (P : PeelData n) (Z : Finset (ℕ × ℕ)) : Prop :=
  LegalSub P (allEndCells P) Z ∧ Z.card = P.q

private theorem allEndCells_sub_stageD (j : ℕ) : allEndCells P ⊆ (stageD P.D P.r j).cells := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.mem_range] at hk
  rw [mem_stageD, mem_D_iff P.hr P.hq]
  have := rowLen_ge P.hq (k := k) (by omega)
  have := P.hq1
  exact ⟨Or.inl ⟨hk, by simp only [zc]; omega⟩, Or.inl hk⟩

private theorem contZ_allEndCells_ge {z : ℕ × ℕ} (hz : z ∈ allEndCells P) :
    (P.q : ℤ) - P.r ≤ contZ z := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
  rw [Finset.mem_range] at hk
  have := rowLen_ge P.hq (k := k) (by omega)
  have := P.hq1
  rw [contZ_zc _ (by omega)]
  omega

private theorem injOn_allEndCells : Set.InjOn contZ (allEndCells P : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_range] at hk hk'
  have h1 := rowLen_ge P.hq (k := k) (by omega)
  have h2 := rowLen_ge P.hq (k := k') (by omega)
  have := P.hq1
  rw [contZ_zc _ (by omega), contZ_zc _ (by omega)] at hxy
  have : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · have := P.D.rowLen_anti k k' h.le; omega
    · exact h
    · have := P.D.rowLen_anti k' k h.le; omega
  rw [this]

private theorem noHoriz_of_sub_allEndCells {S : Finset (ℕ × ℕ)} (hS : S ⊆ allEndCells P) :
    NoHoriz S := by
  intro x hx hx'
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hS hx)
  obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 (hS hx')
  simp only [zc, Prod.mk.injEq] at hk'
  obtain ⟨h1, h2⟩ := hk'
  subst h1
  omega

private theorem Vlist_below_Z {Z : Finset (ℕ × ℕ)} (hZ : Z ⊆ allEndCells P)
    {j : ℕ} (hj : j ≤ P.q) : ∀ v ∈ Vlist P.r j, ∀ y ∈ Z, contZ v < contZ y :=
  fun v hv y hy => by
    have := contZ_Vlist hv
    have := contZ_allEndCells_ge P (hZ hy)
    omega

/-- The shape `(β, j) \ S` for a legal removal `S ⊆ allEndCells P`. -/
private def remDZ (j : ℕ) (S : Finset (ℕ × ℕ)) (hS : LegalSub P (allEndCells P) S)
    (hj : j < P.q) : YoungDiagram where
  cells := (stageD P.D P.r j).cells \ S
  isLowerSet := by
    intro x y hyx hx
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hx ⊢
    refine ⟨(stageD P.D P.r j).isLowerSet hyx hx.1, fun hyS => hx.2 ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hS.1 hyS)
    rw [Finset.mem_range] at hk
    obtain ⟨h1, h2⟩ := hyx
    simp only [zc] at h1 h2
    rw [mem_stageD] at hx
    have hbk : 1 ≤ P.D.rowLen k := le_trans P.hq1 (rowLen_ge P.hq (k := k) (by omega))
    rcases hx.1.2 with h3 | ⟨h3, h4⟩
    · have h5 : x.2 < P.D.rowLen x.1 := YoungDiagram.mem_iff_lt_rowLen.1 hx.1.1
      have h6 := P.D.rowLen_anti k x.1 h1
      have h7 : P.D.rowLen x.1 = P.D.rowLen k := by omega
      have h8 : x = zc P.D.rowLen x.1 := Prod.ext rfl (by simp only [zc]; omega)
      rw [h8]
      exact hS.2 k x.1 h1 h3 h7 hyS
    · have := rowLen_ge P.hq (k := k) (by omega)
      omega

private theorem remDZ_cells {j : ℕ} {S : Finset (ℕ × ℕ)} {hS : LegalSub P (allEndCells P) S}
    {hj : j < P.q} : (remDZ P j S hS hj).cells = (stageD P.D P.r j).cells \ S := rfl

/-- Admissible column index `(j, S)` relative to an initial legal strip `Z`. -/
private def CondZ (P : PeelData n) (Z : Finset (ℕ × ℕ)) (j : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  j < P.q ∧ LegalSub P Z S ∧ S.card = P.q - j

private theorem legalSub_allEndCells {Z S : Finset (ℕ × ℕ)} (hZ : LegalInit P Z)
    (hS : LegalSub P Z S) : LegalSub P (allEndCells P) S :=
  ⟨hS.1.trans hZ.1.1, hS.2⟩

private theorem card_remDZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) {j : ℕ}
    {S : Finset (ℕ × ℕ)} (hc : CondZ P Z j S) :
    (remDZ P j S (legalSub_allEndCells P hZ hc.2.1) hc.1).card = n - 2 * (P.q - j) := by
  have h1 := card_stageD P.hr P.hq j hc.1.le
  have h2 := P.two_t_le hc.1.le
  have h3 := P.hn
  simp only [YoungDiagram.card] at h1 h3 ⊢
  rw [remDZ_cells, Finset.card_sdiff_of_subset
    ((hc.2.1.1.trans hZ.1.1).trans (allEndCells_sub_stageD P j)), hc.2.2]
  omega

/-- The prefix shape `(β, j) \ S` as a partition. -/
private noncomputable def γPZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (j : ℕ)
    (S : Finset (ℕ × ℕ)) (hc : CondZ P Z j S) : Nat.Partition (n - 2 * (P.q - j)) :=
  (remDZ P j S (legalSub_allEndCells P hZ hc.2.1) hc.1).toPartition (card_remDZ P hZ hc)

open Classical in
/-- The refined column of index `(j, S)` for initial strip `Z`. -/
private noncomputable def colZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (j : ℕ)
    (S : Finset (ℕ × ℕ)) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  if hc : CondZ P Z j S then colX (P.hnj hc.1.le) (refT (γPZ P hZ j S hc)) (P.βP j hc.1.le) else 0

open Classical in
/-- Its rational trace in the seminormal representation `ν`. -/
private noncomputable def TJSZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (j : ℕ)
    (S : Finset (ℕ × ℕ)) (ν : Nat.Partition n) : ℚ :=
  if hc : CondZ P Z j S then
    Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν) (dRQ (refT (γPZ P hZ j S hc)))
      (P.βP j hc.1.le) * SQ _ (P.q - j) (P.hnj hc.1.le).le *
      rep n _ (blockSwap (n - 2 * (P.q - j)) (P.q - j)))
  else 0

private theorem tau_colZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (j : ℕ)
    (S : Finset (ℕ × ℕ)) (ν : Nat.Partition n) :
    tau ν (colZ P hZ j S) =
      (spechtChar ν 1 / Fintype.card (SYT n (YoungDiagram.ofPartition ν))) *
        ((TJSZ P hZ j S ν : ℚ) : ℂ) := by
  unfold colZ TJSZ
  split_ifs with hc
  · exact tau_colX _ ν _ _
  · simp [tau]

private theorem Phi_colZ_nonneg {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (j : ℕ)
    (S : Finset (ℕ × ℕ)) (d : ℕ) (v : Fin n → Fin d → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) :
    0 ≤ Phi A (colZ P hZ j S) := by
  unfold colZ
  split_ifs with hc
  · exact Phi_colX_nonneg _ _ _ d v A hA
  · simp [Phi]

private theorem coeff_one_colZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (j : ℕ)
    (S : Finset (ℕ × ℕ)) : (colZ P hZ j S).coeff 1 = 0 := by
  unfold colZ
  split_ifs with hc
  · exact coeff_one_colX _ (by have := hc.1; omega) _ _
  · simp

private theorem Ew_eq_zero_of_not_legalSub {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) {j : ℕ}
    {S : Finset (ℕ × ℕ)} (hSZ : S ⊆ Z) (hS : ¬ LegalSub P Z S) :
    Ew Z (Vlist P.r j) S = 0 := by
  simp only [LegalSub, hSZ, true_and, not_forall] at hS
  obtain ⟨k, k', hkk, hk'r, hb, hkS, hk'S⟩ := hS
  have hfind : ∀ d, zc P.D.rowLen (k + d) ∉ S → k + d < P.r →
      ∃ m, k ≤ m ∧ m + 1 ≤ k + d ∧ zc P.D.rowLen m ∈ S ∧ zc P.D.rowLen (m + 1) ∉ S := by
    intro d
    induction d with
    | zero => intro h; exact absurd hkS h
    | succ d ih =>
      intro hd hdr
      by_cases h : zc P.D.rowLen (k + d) ∈ S
      · exact ⟨k + d, by omega, by omega, h, hd⟩
      · obtain ⟨m, h1, h2, h3, h4⟩ := ih h (by omega)
        exact ⟨m, h1, by omega, h3, h4⟩
  obtain ⟨m, hm1, hm2, hmS, hm1S⟩ := hfind (k' - k) (by rwa [Nat.add_sub_cancel' hkk]) (by omega)
  have hbm : P.D.rowLen (m + 1) = P.D.rowLen m := by
    have := P.D.rowLen_anti k m hm1
    have := P.D.rowLen_anti m (m + 1) (Nat.le_succ m)
    have := P.D.rowLen_anti (m + 1) k' (by omega)
    omega
  have hbm1 : 1 ≤ P.D.rowLen m := le_trans P.hq1 (rowLen_ge P.hq (by omega))
  have hm1Z : zc P.D.rowLen (m + 1) ∈ Z :=
    hZ.1.2 m (m + 1) (Nat.le_succ m) (by omega) hbm (hSZ hmS)
  refine Ew_eq_zero_of_illegal _ _ S (zc P.D.rowLen m) (zc P.D.rowLen (m + 1)) hmS hm1Z hm1S ?_ hSZ
  rw [contZ_zc _ (by omega), contZ_zc _ hbm1, hbm]
  push_cast
  ring

private theorem condZ_of_Ew_ne_zero {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) {j : ℕ}
    (hj : j < P.q) {S : Finset (ℕ × ℕ)} (hSZ : S ⊆ Z) (hne : Ew Z (Vlist P.r j) S ≠ 0) :
    CondZ P Z j S := by
  refine ⟨hj, ?_, ?_⟩
  · by_contra hl
    exact hne (Ew_eq_zero_of_not_legalSub P hZ hSZ hl)
  · have := Ew_card _ _ _ hne
    rw [Vlist, List.length_ofFn, hZ.2] at this
    omega

private theorem TJSZ_eval {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) {j : ℕ} {S : Finset (ℕ × ℕ)}
    (hc : CondZ P Z j S) (ν : Nat.Partition n)
    (hv : Valid P.D P.r j (YoungDiagram.ofPartition ν)) :
    TJSZ P hZ j S ν = Kh S (LNj P.D P.r j (YoungDiagram.ofPartition ν)) := by
  unfold TJSZ
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  have hSst : S ⊆ (stageD P.D P.r j).cells :=
    (hc.2.1.1.trans hZ.1.1).trans (allEndCells_sub_stageD P j)
  have eβ : YoungDiagram.ofPartition (P.βP j hc.1.le) = stageD P.D P.r j :=
    YoungDiagram.ofPartition_toPartition _
  have eγ : YoungDiagram.ofPartition (γPZ P hZ j S hc) =
      remDZ P j S (legalSub_allEndCells P hZ hc.2.1) hc.1 :=
    YoungDiagram.ofPartition_toPartition _
  have eO : (YoungDiagram.ofPartition (P.βP j hc.1.le)).cells \
      (YoungDiagram.ofPartition (γPZ P hZ j S hc)).cells = S := by
    rw [eβ, eγ, remDZ_cells, Finset.sdiff_sdiff_eq_self hSst]
  obtain ⟨hLNn, hLNm, hLNl⟩ := LNj_props P.hr P.hq hc.1 (YoungDiagram.ofPartition ν)
  have h := colX_value (P.hnj hc.1.le) ν (γPZ P hZ j S hc) (P.βP j hc.1.le)
    (by rw [eβ, eγ, remDZ_cells]; exact Finset.sdiff_subset)
    (by rw [eβ]; exact hv.1) (cmList S) (LNj P.D P.r j (YoungDiagram.ofPartition ν))
    (nodup_cmList S) (fun x => by rw [eO]; exact mem_cmList)
    (legal_of_keyLt (pairwise_cmList S)) hLNn (fun x => by rw [eβ]; exact hLNm x) hLNl
    (by rw [eO]; exact noHoriz_of_sub_allEndCells P (hc.2.1.1.trans hZ.1.1))
    (by rw [eβ]; exact hv.2)
  rw [h, eO]

private theorem TJSZ_zero {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) {j : ℕ} {S : Finset (ℕ × ℕ)}
    (ν : Nat.Partition n) (hv : ¬ Valid P.D P.r j (YoungDiagram.ofPartition ν)) :
    TJSZ P hZ j S ν = 0 := by
  unfold TJSZ
  split_ifs with hc
  · have eβ : YoungDiagram.ofPartition (P.βP j hc.1.le) = stageD P.D P.r j :=
      YoungDiagram.ofPartition_toPartition _
    refine colX_zero (P.hnj hc.1.le) ν _ _ fun h => hv ?_
    rw [eβ] at h
    exact h
  · rfl

/-- Stage `j` contribution to `ν` for initial strip `Z`. -/
private noncomputable def kνZ (D : YoungDiagram) (r : ℕ) (Z : Finset (ℕ × ℕ)) (j : ℕ)
    (ν : YoungDiagram) : ℚ :=
  if Valid D r j ν then (-1) ^ j * Kh Z (Vlist r j ++ LNj D r j ν) else 0

/-- Total coefficient of `ν` for initial strip `Z`. -/
private noncomputable def KνZ (D : YoungDiagram) (r q : ℕ) (Z : Finset (ℕ × ℕ))
    (ν : YoungDiagram) : ℚ :=
  ∑ j ∈ Finset.range q, kνZ D r Z j ν

private theorem kνZ_eq_zero {Z : Finset (ℕ × ℕ)} {j : ℕ} (hj : j < P.q) {ν : YoungDiagram}
    (hne : j + 1 ≠ ν.rowLen P.r) (hne' : j ≠ ν.rowLen P.r) : kνZ P.D P.r Z j ν = 0 := by
  unfold kνZ
  split_ifs with hv
  · have := valid_bounds P.hr P.hq hj hv; omega
  · rfl

private theorem inner_sumZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) {j : ℕ} (hj : j < P.q)
    (ν : Nat.Partition n) :
    ∑ S ∈ Z.powerset, (-1) ^ j * Ew Z (Vlist P.r j) S * TJSZ P hZ j S ν =
      kνZ P.D P.r Z j (YoungDiagram.ofPartition ν) := by
  unfold kνZ
  split_ifs with hv
  · rw [Kh_append, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    by_cases hE : Ew Z (Vlist P.r j) S = 0
    · rw [hE]; ring
    · rw [TJSZ_eval P hZ (condZ_of_Ew_ne_zero P hZ hj (Finset.mem_powerset.1 hS) hE) ν hv]
      ring
  · refine Finset.sum_eq_zero fun S _ => ?_
    rw [TJSZ_zero P hZ ν hv, mul_zero]

/-- The generalized peeling certificate `Y_Z` for a legal initial strip `Z`. -/
private noncomputable def YZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) :
    MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ x ∈ Finset.range P.q ×ˢ Z.powerset,
    ((((-1) ^ x.1 * Ew Z (Vlist P.r x.1) x.2 : ℚ)) : ℂ) • colZ P hZ x.1 x.2

private theorem tau_YZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (ν : Nat.Partition n) :
    tau ν (YZ P hZ) =
      (spechtChar ν 1 / Fintype.card (SYT n (YoungDiagram.ofPartition ν))) *
        ((KνZ P.D P.r P.q Z (YoungDiagram.ofPartition ν) : ℚ) : ℂ) := by
  have htau : tau ν (YZ P hZ) = ∑ x ∈ Finset.range P.q ×ˢ Z.powerset,
      ((((-1) ^ x.1 * Ew Z (Vlist P.r x.1) x.2 : ℚ)) : ℂ) * tau ν (colZ P hZ x.1 x.2) := by
    unfold tau YZ
    exact lin_sum_smul _ _ _ _
  rw [htau]
  simp only [tau_colZ]
  rw [KνZ, ← Finset.sum_congr rfl fun j hj => inner_sumZ P hZ (Finset.mem_range.1 hj) ν,
    Finset.sum_product]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

private theorem Phi_YZ_nonneg {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (d : ℕ)
    (v : Fin n → Fin d → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) :
    0 ≤ Phi A (YZ P hZ) := by
  unfold Phi YZ
  rw [lin_sum_smul]
  refine Finset.sum_nonneg fun x hx => mul_nonneg ?_ (Phi_colZ_nonneg P hZ _ _ d v A hA)
  have hj := Finset.mem_range.1 (Finset.mem_product.1 hx).1
  have := Ew_sign (Vlist P.r x.1) Z x.2 (Vlist_below_Z P hZ.1.1 hj.le)
  rw [show (Vlist P.r x.1).length = x.1 by simp [Vlist]] at this
  rw [← Complex.ofReal_ratCast]
  exact Complex.zero_le_real.2 (by exact_mod_cast this)

private theorem coeff_one_YZ {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) :
    (YZ P hZ).coeff 1 = 0 := by
  unfold YZ
  rw [MonoidAlgebra.coeff_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [MonoidAlgebra.coeff_smul_apply, coeff_one_colZ, smul_zero]

/-- For every legal initial strip `Z`, the source `P.D` has strictly negative coefficient. -/
private theorem KνZ_source {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) :
    KνZ P.D P.r P.q Z P.D < 0 := by
  have hq0 : P.q - 1 < P.q := by have := P.hq1; omega
  rw [KνZ, Finset.sum_eq_single (P.q - 1)]
  · have hv : Valid P.D P.r (P.q - 1) P.D := by
      obtain ⟨e1, e2⟩ := stageD_succ P.hr P.hq (j := P.q - 1) hq0
      rw [show P.q - 1 + 1 = P.q by have := P.hq1; omega, stageD_q P.hr P.hq] at e1
      refine ⟨fun x hx => ?_, fun x hx hx' => ?_⟩
      · rw [e1]; exact Finset.mem_insert_of_mem hx
      · rw [e1, Finset.insert_sdiff_of_notMem _ e2, Finset.sdiff_self, insert_empty_eq,
          Finset.mem_singleton] at hx hx'
        rw [hx] at hx'
        simp at hx'
    have hrq : (P.r, P.q - 1) ∈ P.D := by rw [mem_D_iff P.hr P.hq]; exact Or.inr ⟨rfl, hq0⟩
    simp only [kνZ, hv, ite_true]
    rw [LNj_of_mem hrq, show P.q - 1 + 1 = P.q by have := P.hq1; omega, stageD_q P.hr P.hq,
      Finset.sdiff_self, cmList_empty, ← List.singleton_append, ← List.append_assoc, ← Vlist_succ,
      show P.q - 1 + 1 = P.q by have := P.hq1; omega, List.append_nil]
    have hs := Kh_sign (Vlist P.r P.q) Z (Vlist_below_Z P hZ.1.1 le_rfl)
      ((injOn_allEndCells P).mono (Finset.coe_subset.2 hZ.1.1))
      (by rw [hZ.2, Vlist, List.length_ofFn])
    rw [Vlist, List.length_ofFn] at hs
    rw [Vlist]
    have e : ((-1 : ℚ)) ^ P.q = -(-1) ^ (P.q - 1) := by
      rw [show P.q = P.q - 1 + 1 by have := P.hq1; omega, pow_succ]; simp
    rw [e] at hs
    linarith
  · intro j hj hjne
    have hj' := Finset.mem_range.1 hj
    exact kνZ_eq_zero P hj' (by have := P.hq; omega) (by have := P.hq; omega)
  · intro h; exact absurd (Finset.mem_range.2 hq0) h

/-- Every non-source output with a cell in row `P.r` cancels to zero. -/
private theorem KνZ_high {Z : Finset (ℕ × ℕ)} {ν : YoungDiagram} (hcard : ν.card = P.D.card)
    (hne : ν ≠ P.D) (hm1 : 1 ≤ ν.rowLen P.r) : KνZ P.D P.r P.q Z ν = 0 := by
  set m := ν.rowLen P.r with hm
  have hforce : Valid P.D P.r (P.q - 1) ν → m = P.q → False := by
    intro hv hmq
    obtain ⟨e1, e2⟩ := stageD_succ P.hr P.hq (j := P.q - 1) (by have := P.hq1; omega)
    rw [show P.q - 1 + 1 = P.q by have := P.hq1; omega, stageD_q P.hr P.hq] at e1
    have hsub : P.D.cells ⊆ ν.cells := by
      rw [e1]
      exact Finset.insert_subset ((YoungDiagram.mem_cells _).2
        (YoungDiagram.mem_iff_lt_rowLen.2 (by have := P.hq1; omega))) hv.1
    apply hne
    have := Finset.eq_of_subset_of_card_le hsub
      (by rw [← YoungDiagram.card, ← YoungDiagram.card, hcard])
    ext x
    rw [this]
  rcases Nat.lt_or_ge m P.q with hmq | hmq
  · have hK : KνZ P.D P.r P.q Z ν = kνZ P.D P.r Z (m - 1) ν + kνZ P.D P.r Z m ν := by
      rw [KνZ, Finset.sum_eq_add (m - 1) m (by omega)]
      · intro j hj hj'
        have hj'' := Finset.mem_range.1 hj
        exact kνZ_eq_zero P hj'' (by omega) (by omega)
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · intro h; exact absurd (Finset.mem_range.2 hmq) h
    rw [hK]
    have hm' : m - 1 + 1 = m := by omega
    by_cases hv : Valid P.D P.r (m - 1) ν
    · have hv' : Valid P.D P.r m ν := by
        have := valid_up P.hr P.hq (j := m - 1) (by omega) hv (by omega)
        rwa [hm'] at this
      have h1 : (P.r, m - 1) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
      have h2 : (P.r, m) ∉ ν := by rw [YoungDiagram.mem_iff_lt_rowLen]; omega
      simp only [kνZ, hv, hv', ite_true]
      rw [LNj_of_mem h1, LNj_of_notMem h2, hm', ← List.singleton_append, ← List.append_assoc,
        ← Vlist_succ, hm']
      have e : ((-1 : ℚ)) ^ m = -(-1) ^ (m - 1) := by
        rw [show m = m - 1 + 1 by omega, pow_succ]; simp
      rw [e]; ring
    · have hv' : ¬ Valid P.D P.r m ν := by
        intro h
        apply hv
        have h' : Valid P.D P.r (m - 1 + 1) ν := by rwa [hm']
        exact valid_down P.hr P.hq (by omega) h' (by omega)
      simp only [kνZ, hv, hv', ite_false, add_zero]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    unfold kνZ
    split_ifs with hv
    · have hb := valid_bounds P.hr P.hq hj' hv
      exact (hforce (by rwa [show P.q - 1 = j by omega]) (by omega)).elim
    · rfl

/-- On an old-row output (height `≤ P.r`), `KνZ` equals the stage-0 column trace `TJSZ 0 Z`. -/
private theorem KνZ_old {Z : Finset (ℕ × ℕ)} (hZ : LegalInit P Z) (ν : Nat.Partition n)
    (hcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ P.r) :
    KνZ P.D P.r P.q Z (YoungDiagram.ofPartition ν) = TJSZ P hZ 0 Z ν := by
  have hm0 : (YoungDiagram.ofPartition ν).rowLen P.r = 0 := by
    by_contra hne
    have hmem : (P.r, 0) ∈ YoungDiagram.ofPartition ν :=
      YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
    have hlt := YoungDiagram.mem_iff_lt_colLen.1 hmem
    omega
  have hK : KνZ P.D P.r P.q Z (YoungDiagram.ofPartition ν) =
      kνZ P.D P.r Z 0 (YoungDiagram.ofPartition ν) := by
    rw [KνZ, Finset.sum_eq_single 0]
    · intro j hj hj0
      exact kνZ_eq_zero P (Finset.mem_range.1 hj) (by omega) (by omega)
    · intro h; exact absurd (Finset.mem_range.2 (by have := P.hq1; omega)) h
  rw [hK]
  have hc0 : CondZ P Z 0 Z := ⟨by have := P.hq1; omega, ⟨subset_rfl, fun k k' h1 h2 h3 hk =>
    hZ.1.2 k k' h1 h2 h3 hk⟩, by rw [Nat.sub_zero, hZ.2]⟩
  by_cases hv : Valid P.D P.r 0 (YoungDiagram.ofPartition ν)
  · rw [TJSZ_eval P hZ hc0 ν hv]
    simp [kνZ, hv, Vlist]
  · rw [TJSZ_zero P hZ ν hv]
    simp [kνZ, hv]

end GenPeel

/-! ### Section 3: Column partition, `|SYT(p)| = f^p`, tensor traces, and vertical Pieri -/

section Pieri

open Equiv MonoidAlgebra Matrix Lieb.Seminormal Lieb.GZ Lieb.Cone

/-- The single-column partition `(1^k)` of `k`. -/
private def colPart (k : ℕ) : Nat.Partition k :=
  (Nat.Partition.indiscrete k).conjugate

private instance (S : Finset (ℕ × ℕ)) : Decidable (NoHoriz S) := by
  unfold NoHoriz; infer_instance

private theorem spechtChar_colPart (k : ℕ) (σ : Perm (Fin k)) :
    spechtChar (colPart k) σ = ((Perm.sign σ : ℤ) : ℂ) :=
  spechtChar_conjugate_indiscrete k σ

private theorem centralIdempotent_colPart (k : ℕ) :
    centralIdempotent (colPart k) =
      (k.factorial : ℂ)⁻¹ •
        ∑ σ : Perm (Fin k), ((Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ) := by
  rw [centralIdempotent, spechtChar_colPart, map_one, Units.val_one, Int.cast_one, one_div]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [spechtChar_colPart]

private theorem colPart_colLen (k : ℕ) :
    (YoungDiagram.ofPartition (colPart k)).colLen 0 = k := by
  have hμ : YoungDiagram.ofPartition (colPart k) =
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete k)).transpose := by
    simp [colPart, Nat.Partition.conjugate]
  rw [hμ, YoungDiagram.colLen_transpose]
  by_cases hk : k = 0
  · subst hk
    rw [YoungDiagram.rowLen_eq_card]
    have : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 0)).cells = ∅ := by
      rw [← Finset.card_eq_zero, ← YoungDiagram.card, YoungDiagram.card_ofPartition]
    simp [YoungDiagram.row, this]
  · have hparts : (Nat.Partition.indiscrete k).parts = {k} := by
      simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, hk]
    have hrl := YoungDiagram.rowLens_ofPartition_eq_sort_parts (Nat.Partition.indiscrete k)
    rw [hparts] at hrl
    have hin : 0 < (YoungDiagram.ofPartition (Nat.Partition.indiscrete k)).rowLens.length := by
      rw [hrl]
      simp
    have h0 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete k)).rowLens[0]'hin =
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete k)).rowLen 0 :=
      YoungDiagram.get_rowLens (μ := YoungDiagram.ofPartition (Nat.Partition.indiscrete k))
    simp only [hrl] at h0
    simpa using h0.symm

/-- Underlying `SemistandardYoungTableau` of a standard Young tableau `c`. -/
private def sytToSsyt {n : ℕ} {μ : YoungDiagram} (c : SYT n μ) : SemistandardYoungTableau μ where
  entry := fun i j => if h : (i, j) ∈ μ then (c.val.symm ⟨(i, j), (μ.mem_cells _).2 h⟩).val else 0
  row_weak' := by
    intro i j1 j2 hj hc
    have hc1 : (i, j1) ∈ μ := μ.up_left_mem le_rfl hj.le hc
    rw [dite_eq_left hc1, dite_eq_left hc]
    exact Fin.le_def.1 (c.property _ _ (by
      simp only [cellOf, Equiv.apply_symm_apply]
      exact Prod.mk_le_mk.2 ⟨le_rfl, hj.le⟩))
  col_strict' := by
    intro i1 i2 j hi hc
    have hc1 : (i1, j) ∈ μ := μ.up_left_mem hi.le le_rfl hc
    rw [dite_eq_left hc1, dite_eq_left hc]
    have hle : c.val.symm ⟨(i1, j), (μ.mem_cells _).2 hc1⟩ ≤
        c.val.symm ⟨(i2, j), (μ.mem_cells _).2 hc⟩ :=
      c.property _ _ (by
        simp only [cellOf, Equiv.apply_symm_apply]
        exact Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩)
    have hne : c.val.symm ⟨(i1, j), (μ.mem_cells _).2 hc1⟩ ≠
        c.val.symm ⟨(i2, j), (μ.mem_cells _).2 hc⟩ := fun h => by
      have := congrArg (fun x => x.val.1) (c.val.symm.injective h)
      simp at this; omega
    exact lt_of_le_of_ne hle ((Fin.ne_iff_vne _ _).1 hne)
  zeros' := by intro i j hc; exact dite_eq_right hc

private def sytToSsytBounded {n : ℕ} {μ : YoungDiagram} (c : SYT n μ) : ssytBounded μ n :=
  ⟨sytToSsyt c, fun x hx => by
    change (if h : (x.1, x.2) ∈ μ then _ else 0) < n
    rw [dite_eq_left ((μ.mem_cells _).1 hx)]
    exact (c.val.symm _).isLt⟩

private theorem sytToSsytBounded_label {n : ℕ} {μ : YoungDiagram} (c : SYT n μ) (x : μ.cells) :
    (sytToSsytBounded c).label x = c.val.symm x := by
  apply Fin.ext
  change (if h : (x.val.1, x.val.2) ∈ μ then _ else 0) = (c.val.symm x).val
  rw [dite_eq_left ((μ.mem_cells _).1 x.property)]

/-- Standard Young tableaux of shape `p` are in bijection with bounded semistandard tableaux of
shape `p` and weight `(1, …, 1)`. -/
private noncomputable def sytEquivSsytOne {n : ℕ} (p : Nat.Partition n) :
    SYT n (YoungDiagram.ofPartition p) ≃
      { T : ssytBounded (YoungDiagram.ofPartition p) n // T.labelCount = fun _ => 1 } := by
  set μ := YoungDiagram.ofPartition p
  refine
    { toFun := fun c =>
        ⟨sytToSsytBounded c, by
          funext k
          simp only [ssytBounded.labelCount, sytToSsytBounded_label]
          rw [Finset.card_eq_one]
          refine ⟨c.val k, ?_⟩
          ext x
          rw [Finset.mem_filter, Finset.mem_singleton]
          simp only [Finset.mem_univ, true_and]
          constructor
          · intro hx; rw [← hx, Equiv.apply_symm_apply]
          · rintro rfl; simp⟩
      invFun := fun T => by
        have hbij : Function.Bijective T.val.label := by
          refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun k => ?_, ?_⟩
          · have hk : (Finset.univ.filter fun x : μ.cells => T.val.label x = k).card = 1 :=
              congrFun T.property k
            obtain ⟨x, hx⟩ := Finset.card_pos.1
              (by omega : 0 < (Finset.univ.filter fun x : μ.cells => T.val.label x = k).card)
            exact ⟨x, (Finset.mem_filter.1 hx).2⟩
          · rw [Fintype.card_coe, Fintype.card_fin, ← YoungDiagram.card,
              YoungDiagram.card_ofPartition]
        let e : Fin n ≃ μ.cells := (Equiv.ofBijective T.val.label hbij).symm
        refine ⟨e, fun i j hij => ?_⟩
        have he : ∀ a : Fin n, T.val.label (e a) = a := fun a =>
          Equiv.ofBijective_apply_symm_apply T.val.label hbij a
        have h1 : (T.val.label (e i)).val = i.val := congrArg Fin.val (he i)
        have h2 : (T.val.label (e j)).val = j.val := congrArg Fin.val (he j)
        rw [Fin.le_def, ← h1, ← h2]
        simp only [ssytBounded.label]
        have hmem : ((e j).val.1, (e j).val.2) ∈ μ := (μ.mem_cells _).1 (e j).property
        have hmid : ((e i).val.1, (e j).val.2) ∈ μ := μ.up_left_mem hij.1 le_rfl hmem
        exact le_trans (T.val.val.row_weak_of_le hij.2 hmid) (T.val.val.col_weak hij.1 hmem)
      left_inv := fun c => by
        apply Subtype.ext
        apply Equiv.ext
        intro i
        have hlab : (sytToSsytBounded c).label = c.val.symm := funext (sytToSsytBounded_label c)
        have : ∀ (f : μ.cells → Fin n) (hf : Function.Bijective f), f = c.val.symm →
            (Equiv.ofBijective f hf).symm i = c.val i := by
          intro f hf hfc
          subst hfc
          apply c.val.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Equiv.ofBijective_apply_symm_apply c.val.symm hf i
        exact this _ _ hlab
      right_inv := fun T => by
        apply Subtype.ext
        apply ssytBounded.label_injective
        funext x
        rw [sytToSsytBounded_label]
        rfl }

/-- The number of standard Young tableaux of shape `p` equals the Specht dimension `f^p`. -/
private theorem card_SYT_eq_finrank {n : ℕ} (p : Nat.Partition n) :
    Fintype.card (SYT n (YoungDiagram.ofPartition p)) = Module.finrank ℂ (spechtSpace p) := by
  rw [Fintype.card_congr (sytEquivSsytOne p), Fintype.card_subtype]
  rw [← rank_youngWeightMat_one p]
  have hw : (fun _ : Fin n => (1 : ℕ)) ∈ fillWeights n n := by
    rw [← fillContent_eq_one_iff (f := id) |>.2 Function.injective_id]
    exact fillContent_mem_fillWeights id
  exact (rank_youngWeightMat_eq n p hw).symm

private theorem tau_eq_trace_repA {n : ℕ} (ν : Nat.Partition n)
    (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    tau ν x = Matrix.trace (repA n (YoungDiagram.ofPartition ν) x) := by
  rw [tau, sum_coeff_mul_spechtChar, spechtChar_one_eq_finrank', card_SYT_eq_finrank]
  have hne : (Module.finrank ℂ (spechtSpace ν) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (finrank_spechtSpace_pos ν).ne'
  rw [div_self hne, one_mul]

/-- The tensor-space trace of `T(x) Z_ν` equals `s_ν(1^d) τ_ν(x)`. -/
private theorem trace_tensorAction_mul_centralProj {n d : ℕ} (ν : Nat.Partition n)
    (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    Matrix.trace (tensorAction (d := d) x * centralProj (d := d) ν) =
      ((schurPoly (YoungDiagram.ofPartition ν) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) *
        tau ν x := by
  have htr_perm : ∀ σ : Perm (Fin n),
      Matrix.trace (permTensorMat (d := d) σ) =
        ∑ π : Nat.Partition n,
          ((schurPoly (YoungDiagram.ofPartition π) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) *
            spechtChar π σ := by
    intro σ
    rw [classFun_eq_sum_spechtChar (fun g => Matrix.trace (permTensorMat (d := d) g))
      (fun g h => by
        rw [permTensorMat_mul, permTensorMat_mul, Matrix.trace_mul_cycle, ← permTensorMat_mul,
          inv_mul_cancel, permTensorMat_one, Matrix.one_mul]) σ]
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 1
    have hcp : Matrix.trace (centralProj (d := d) π) =
        spechtChar π 1 *
          ((schurPoly (YoungDiagram.ofPartition π) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) := by
      rw [← Matrix.mul_one (centralProj (d := d) π), ← tensorMat_one,
        trace_centralProj_mul_tensorMat_eq, tensorMat_one, Matrix.mul_one,
        trace_tensorAction_youngIdempotent]
    rw [centralProj_eq_sum, Matrix.trace_sum] at hcp
    simp only [Matrix.trace_smul, smul_eq_mul] at hcp
    have hf := spechtChar_one_ne_zero' π
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have hsum : ∑ τ : Perm (Fin n),
        Matrix.trace (permTensorMat (d := d) τ) * spechtChar π τ⁻¹ =
      (n.factorial : ℂ) *
        ((schurPoly (YoungDiagram.ofPartition π) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) := by
      have h1 : spechtChar π 1 / (n.factorial : ℂ) *
          ∑ τ : Perm (Fin n), spechtChar π τ * Matrix.trace (permTensorMat (d := d) τ) =
          spechtChar π 1 *
            ((schurPoly (YoungDiagram.ofPartition π) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) := by
        rw [Finset.mul_sum, ← hcp]
        refine Finset.sum_congr rfl fun τ _ => by ring
      have h2 : (n.factorial : ℂ)⁻¹ *
          ∑ τ : Perm (Fin n), spechtChar π τ * Matrix.trace (permTensorMat (d := d) τ) =
          ((schurPoly (YoungDiagram.ofPartition π) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hf
        have : spechtChar π 1 * ((n.factorial : ℂ)⁻¹ *
            ∑ τ : Perm (Fin n), spechtChar π τ * Matrix.trace (permTensorMat (d := d) τ)) =
            spechtChar π 1 / (n.factorial : ℂ) *
            ∑ τ : Perm (Fin n), spechtChar π τ * Matrix.trace (permTensorMat (d := d) τ) := by
          ring
        rw [this, h1]
      rw [← h2, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      refine Finset.sum_congr rfl fun τ _ => by rw [spechtChar_inv, mul_comm]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have htr_alg : ∀ y : MonoidAlgebra ℂ (Perm (Fin n)),
      Matrix.trace (tensorAction (d := d) y) =
        ∑ π : Nat.Partition n,
          ((schurPoly (YoungDiagram.ofPartition π) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) *
            tau π y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [tau]
    | add a b ha hb =>
      rw [map_add, Matrix.trace_add, ha, hb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← mul_add]
      congr 1
      simp only [tau, MonoidAlgebra.coeff_add, _root_.add_apply, add_mul, Finset.sum_add_distrib]
    | single σ r =>
      rw [tensorAction_single, Matrix.trace_smul, smul_eq_mul, htr_perm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      have : tau π (single σ r) = r * spechtChar π σ := by
        classical
        simp only [tau, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [this]; ring
  rw [centralProj, ← map_mul, htr_alg]
  rw [Finset.sum_eq_single ν]
  · rw [tau_eq_trace_repA, map_mul, repA_centralIdempotent, ite_eq_left rfl, Matrix.mul_one,
      ← tau_eq_trace_repA]
  · intro π _ hπ
    rw [tau_eq_trace_repA, map_mul, repA_centralIdempotent, ite_eq_right hπ.symm,
      Matrix.mul_zero, Matrix.trace_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ ν) h

/-- Trace of the prefix projector times the tail antisymmetrizer for one fixed prefix tableau
`R`. -/
private theorem trace_dRQ_SQ_eq_one {N m k : ℕ} (hmk : m + k = N) {γ : Nat.Partition N}
    {β : Nat.Partition m} (hβγ : (YoungDiagram.ofPartition β).cells ⊆
      (YoungDiagram.ofPartition γ).cells)
    (hnh : NoHoriz ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells))
    (R : SYT m (YoungDiagram.ofPartition β)) :
    Matrix.trace (Matrix.diagonal (dRQ (n := N) (μ := YoungDiagram.ofPartition γ) R) *
      SQ m k hmk.le) = 1 := by
  set μ := YoungDiagram.ofPartition γ
  set LN := cmList (μ.cells \ (YoungDiagram.ofPartition β).cells)
  set L0 := List.ofFn fun i : Fin m => cellOf R.val i
  have hL0_len : L0.length = m := List.length_ofFn
  have hL0_mem : ∀ x, x ∈ L0 ↔ x ∈ (YoungDiagram.ofPartition β).cells := by
    intro x
    simp only [L0, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; exact (YoungDiagram.mem_cells _).2 (cellOf_mem _ i)
    · intro hx; exact exists_cellOf _ ((YoungDiagram.mem_cells _).1 hx)
  have hL0_nd : L0.Nodup := List.nodup_ofFn.2 (cellOf_injective _)
  have hL0_leg : L0.Pairwise fun x y => ¬ y ≤ x :=
    List.pairwise_ofFn.2 fun _ _ hij hle => absurd (R.property _ _ hle) (not_le.2 hij)
  have hLN_len : LN.length = k := by
    rw [length_cmList, Finset.card_sdiff_of_subset hβγ, ← YoungDiagram.card, ← YoungDiagram.card,
      YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]; omega
  set L := L0 ++ LN
  have hlen : L.length = N := by simp [L, hL0_len, hLN_len, hmk]
  have hnd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hL0_nd, nodup_cmList _, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact (Finset.mem_sdiff.1 (mem_cmList.1 hy)).2 ((hL0_mem x).1 hx)
  have hmem : ∀ x, x ∈ L ↔ x ∈ μ := by
    intro x
    rw [← YoungDiagram.mem_cells, List.mem_append, hL0_mem, mem_cmList, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hβγ h
      · exact h
    · intro h; by_cases hx : x ∈ (YoungDiagram.ofPartition β).cells
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  have hleg : L.Pairwise fun x y => ¬ y ≤ x := by
    rw [List.pairwise_append]
    refine ⟨hL0_leg, legal_of_keyLt (pairwise_cmList _), fun x hx y hy hyx => ?_⟩
    have : y ∈ (YoungDiagram.ofPartition β).cells :=
      (YoungDiagram.ofPartition β).isLowerSet hyx ((hL0_mem x).1 hx)
    exact (Finset.mem_sdiff.1 (mem_cmList.1 hy)).2 this
  set c0 : SYT N μ := ⟨filOfList L hlen hnd hmem, isStd_filOfList hleg⟩
  have hPA : PA R c0 m := by
    intro i j hij hj
    change cellOf (filOfList L hlen hnd hmem) i = _
    rw [cellOf_filOfList]
    simp only [L]
    rw [List.getElem_append_left (by omega)]
    simp only [L0, List.getElem_ofFn]
    congr 1; exact Fin.ext hij
  -- Every standard tableau agreeing with `R` on `< m` agrees with `c0` outside `[m, m + k)`.
  have hag : ∀ c : SYT N μ, PA R c m → AgreeOut m k c.val c0.val := by
    intro c hc i hi
    have him : i.val < m := by omega
    apply Subtype.ext
    change cellOf c.val i = cellOf c0.val i
    rw [hc i ⟨i.val, him⟩ rfl him, hPA i ⟨i.val, him⟩ rfl him]
  -- Indicator on the fibre of `R`
  let f0 : SYT N μ → ℚ := dRQ (n := N) (μ := μ) R
  have hf0_sign : ∀ (i : ℕ) (hi : i + 1 < k),
      M (μ := μ) (m + i) (by omega) *ᵥ f0 = -f0 := by
    intro i hi
    funext c'
    rw [M_mulVec, Pi.neg_apply]
    simp only [U, c'.property, ite_true]
    have hpa_sw : ∀ x : Fil N μ, (∀ a : Fin N, ∀ j : Fin m, a.val = j.val → j.val < m →
        cellOf (sw (m + i) (by omega) x) a = cellOf R.val j) ↔
        (∀ a : Fin N, ∀ j : Fin m, a.val = j.val → j.val < m →
        cellOf x a = cellOf R.val j) := by
      intro x
      refine forall₄_congr fun a j haj hjm => ?_
      rw [cellOf_sw, swap_apply_of_ne_of_ne (fun h => by rw [h] at haj; simp at haj; omega)
        (fun h => by rw [h] at haj; simp at haj; omega)]
    by_cases hf : PA R c' m
    · have hext : Seminormal.ext f0 c'.val = 1 := by simp [Seminormal.ext, c'.property, f0, dRQ, hf]
      rw [hext]
      by_cases hs : IsStd (sw (m + i) (by omega) c'.val)
      · have hf' : PA R ⟨sw (m + i) (by omega) c'.val, hs⟩ m := (hpa_sw c'.val).2 hf
        have : Seminormal.ext f0 (sw (m + i) (by omega) c'.val) = 1 := by
          simp [Seminormal.ext, hs, f0, dRQ, hf']
        rw [this, show f0 c' = 1 by simp [f0, dRQ, hf]]
        have hd := c'.property.D_ne_zero (m + i) (by omega)
        field_simp; ring
      · have h0 : Seminormal.ext f0 (sw (m + i) (by omega) c'.val) = 0 := by
          simp [Seminormal.ext, hs]
        rw [h0, show f0 c' = 1 by simp [f0, dRQ, hf]]
        have hle := (isStd_sw_iff c'.property (m + i) (by omega)).not.1 hs
        push Not at hle
        rcases c'.property.adj_of_le (by omega) hle with hadj | hadj
        · exfalso
          have hmem_sdiff : ∀ a : Fin N, m ≤ a.val →
              cellOf c'.val a ∈ μ.cells \ (YoungDiagram.ofPartition β).cells := by
            intro a ha
            refine Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 (cellOf_mem _ a), fun hβ => ?_⟩
            obtain ⟨j, hj⟩ := exists_cellOf R.val ((YoungDiagram.mem_cells _).1 hβ)
            have h1 := hf ⟨j.val, by omega⟩ j rfl j.isLt
            rw [hj] at h1
            have := cellOf_injective c'.val h1
            rw [Fin.ext_iff] at this; simp at this; omega
          exact hnh _ (hmem_sdiff ⟨m + i, by omega⟩ (by simp))
            (by rw [← hadj]; exact hmem_sdiff ⟨m + i + 1, by omega⟩ (by simp; omega))
        · have hD : D (m + i) (by omega) c'.val = -1 := by
            simp only [D, hadj, cont]; push_cast; ring
          rw [hD]; norm_num
    · have h1 : Seminormal.ext f0 c'.val = 0 := by simp [Seminormal.ext, c'.property, f0, dRQ, hf]
      have h2 : Seminormal.ext f0 (sw (m + i) (by omega) c'.val) = 0 := by
        simp only [Seminormal.ext]; split_ifs with hs
        · simp only [f0, dRQ]; exact ite_eq_right_iff.2 fun h => absurd ((hpa_sw c'.val).1 h) hf
        · rfl
      rw [h1, h2, show f0 c' = 0 by simp [f0, dRQ, hf]]; ring
  have hSQf0 : SQ m k hmk.le *ᵥ f0 = f0 := SQ_mulVec_of_neg hmk.le f0 hf0_sign
  -- Compute `trace (diag f0 * SQ m k)` directly from `(SQ m k *ᵥ f0) c0 = 1`.
  have hdiag_eq : ∀ c₁ c₂ : SYT N μ, PA R c₁ m → PA R c₂ m →
      SQ m k hmk.le c₁ c₂ = SQ m k hmk.le c₂ c₂ := by
    intro c₁ c₂ h₁ h₂
    have hs : SignSym m k (Seminormal.ext (SQ m k hmk.le *ᵥ Pi.single c₂ 1)) := by
      refine signSym_of_mat fun j hj hj1 hj2 => ?_
      obtain ⟨i, rfl⟩ : ∃ i, j = m + i := ⟨j - m, by omega⟩
      rw [Matrix.mulVec_mulVec, M_mul_SQ m k hmk.le i (by omega), Matrix.neg_mulVec]
    have hconst := SignSym.const k m hs c₁.property c₂.property ((hag c₁ h₁).trans (hag c₂ h₂).symm)
    simpa [Seminormal.ext, c₁.property, c₂.property, Matrix.mulVec_single] using hconst
  have hsum1 : (SQ m k hmk.le *ᵥ f0) c0 = 1 := by
    rw [hSQf0]; simp [f0, dRQ, hPA]
  rw [Matrix.mulVec, dotProduct] at hsum1
  rw [← hsum1, Matrix.trace]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.diag, Matrix.diagonal_mul]
  by_cases hc : PA R c m
  · rw [show f0 c = 1 by simp [f0, dRQ, hc], show dRQ R c = 1 by simp [dRQ, hc],
      one_mul, mul_one, hdiag_eq c0 c hPA hc]
  · rw [show f0 c = 0 by simp [f0, dRQ, hc], show dRQ R c = 0 by simp [dRQ, hc],
      zero_mul, mul_zero]

private theorem tau_colPart_expression {N m : ℕ} (hm : m ≤ N)
    (γ : Nat.Partition N) (β : Nat.Partition m) :
    let k := N - m
    ∀ (hmk : m + k = N) (x : MonoidAlgebra ℂ (Perm (Fin N))),
      x = E hm β * (∑ τ : Perm (Fin k),
        (((Perm.sign τ : ℤ) : ℂ) / (k.factorial : ℂ)) •
          MonoidAlgebra.single (segHom m k hmk.le τ) (1 : ℂ)) →
      tau γ x = spechtChar β 1 * lrCoeff hm γ β (colPart k) := by
  intro k hmk x hx_def
  have hE : E hm β = ∑ σ : Perm (Fin m),
      (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β σ) •
        MonoidAlgebra.single (blockPerm hm σ 1) (1 : ℂ) := by
    rw [E, centralIdempotent, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, blockLeftAlg_single, smul_smul]
  have hseg : ∀ τ : Perm (Fin k), segHom m k hmk.le τ = blockPerm hm 1 τ := by
    intro τ
    ext i
    by_cases hi : i.val < m
    · have hnot : ¬ InSeg m k i := by simp [InSeg]; omega
      rw [segHom_apply_not _ _ _ _ hnot]
      have he : i = blockEquiv hm (Sum.inl ⟨i.val, hi⟩) :=
        Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_left])
      have hbp : blockPerm hm 1 τ i = i := by
        conv_lhs => rw [he]
        simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl, Perm.coe_one, id_eq]
        exact he.symm
      exact congrArg Fin.val hbp.symm
    · set j : Fin k := ⟨i.val - m, by omega⟩
      have he1 : i = ⟨m + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
      have he2 : i = blockEquiv hm (Sum.inr j) :=
        Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_right, j]; omega)
      have hbp : blockPerm hm 1 τ i = blockEquiv hm (Sum.inr (τ j)) := by
        conv_lhs => rw [he2]
        simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inr]
      rw [hbp]
      conv_lhs => rw [he1]
      rw [segHom_apply_seg]
      simp [blockEquiv, finSumFinEquiv_apply_right]
  have hx_sum : x = ∑ σ : Perm (Fin m), ∑ τ : Perm (Fin k),
      (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β σ *
        (((Perm.sign τ : ℤ) : ℂ) / (k.factorial : ℂ))) •
        MonoidAlgebra.single (blockPerm hm σ τ) (1 : ℂ) := by
    rw [hx_def, hE, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one, hseg]
    congr 1
    have : blockPerm hm σ 1 * blockPerm hm 1 τ = blockPerm hm σ τ := by
      change blockHom hm (σ, 1) * blockHom hm (1, τ) = blockHom hm (σ, τ)
      rw [← map_mul]; simp
    rw [this]
  have htau_single : ∀ (g : Perm (Fin N)) (c : ℂ),
      tau γ (c • MonoidAlgebra.single g (1 : ℂ)) = c * spechtChar γ g := by
    intro g c
    classical
    simp only [tau, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hx_sum]
  have hlin : ∀ (s : Finset (Perm (Fin m))) (F : Perm (Fin m) → MonoidAlgebra ℂ (Perm (Fin N))),
      tau γ (∑ a ∈ s, F a) = ∑ a ∈ s, tau γ (F a) := by
    intro s F
    simp only [tau, MonoidAlgebra.coeff_sum, _root_.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hlin]
  have hlin2 : ∀ (σ : Perm (Fin m)),
      tau γ (∑ τ : Perm (Fin k),
        (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β σ *
          (((Perm.sign τ : ℤ) : ℂ) / (k.factorial : ℂ))) •
          MonoidAlgebra.single (blockPerm hm σ τ) (1 : ℂ)) =
      ∑ τ : Perm (Fin k),
        (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β σ *
          (((Perm.sign τ : ℤ) : ℂ) / (k.factorial : ℂ))) *
          spechtChar γ (blockPerm hm σ τ) := by
    intro σ
    simp only [tau, MonoidAlgebra.coeff_sum, _root_.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => htau_single _ _
  simp_rw [hlin2]
  rw [lrCoeff, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [spechtChar_inv β, spechtChar_colPart, Perm.sign_inv]
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hfac : ((N - m).factorial : ℂ) = (k.factorial : ℂ) := rfl
  rw [hfac]
  field_simp

/-- **Vertical Pieri rule for Littlewood–Richardson coefficients**:
`c^γ_{β, (1^k)} = 1` if `β ⊆ γ` and `γ / β` is a vertical strip, and `0` otherwise. -/
private theorem lrCoeff_colPart {N m : ℕ} (hm : m ≤ N) (γ : Nat.Partition N)
    (β : Nat.Partition m) :
    lrCoeff hm γ β (colPart (N - m)) =
      if (YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition γ).cells ∧
          NoHoriz ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells)
      then 1 else 0 := by
  set k := N - m with hk_def
  have hmk : m + k = N := Nat.add_sub_cancel' hm
  set x : MonoidAlgebra ℂ (Perm (Fin N)) :=
    E hm β * (∑ τ : Perm (Fin k), (((Perm.sign τ : ℤ) : ℂ) / (k.factorial : ℂ)) •
      MonoidAlgebra.single (segHom m k hmk.le τ) (1 : ℂ)) with hx_def
  -- Step 1: `tau γ x = f^β * lrCoeff hm γ β (colPart k)`
  have htau1 := tau_colPart_expression hm γ β hmk x hx_def
  -- Step 2: `tau γ x = Tr(Pr m β * SQ m k)`
  have hrep_x : repA N (YoungDiagram.ofPartition γ) x =
      Pr (n := N) (μ := YoungDiagram.ofPartition γ) m β * (SQ m k hmk.le).map (algebraMap ℚ ℂ) := by
    rw [hx_def, map_mul, repA_E]
    congr 1
    rw [map_sum]
    simp only [map_smul, repA_single, one_smul, SQ]
    ext i j
    simp [Matrix.sum_apply, Matrix.map_apply]
  have htau2 : tau γ x =
      ((Matrix.trace (PrQ (n := N) (μ := YoungDiagram.ofPartition γ) m β *
        SQ m k hmk.le) : ℚ) : ℂ) := by
    rw [tau_eq_trace_repA, hrep_x]
    have hPr : Pr (n := N) (μ := YoungDiagram.ofPartition γ) m β =
        (PrQ (n := N) (μ := YoungDiagram.ofPartition γ) m β).map (algebraMap ℚ ℂ) := by
      ext i j
      simp [Pr, PrQ, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hPr, ← Matrix.map_mul, ← AddMonoidHom.map_trace (algebraMap ℚ ℂ)]
    exact eq_ratCast _ _
  -- Step 3: Evaluate `Tr(PrQ m β * SQ m k)`
  have hfβ := spechtChar_one_ne_zero' β
  apply mul_left_cancel₀ hfβ
  rw [← htau1, htau2]
  split_ifs with hgood
  · -- Vertical strip case: decompose `PrQ m β = ∑_{R ∈ SYT m β} diag (dRQ R)`
    have hPrQ_sum : PrQ (n := N) (μ := YoungDiagram.ofPartition γ) m β =
        ∑ R : SYT m (YoungDiagram.ofPartition β),
          Matrix.diagonal (dRQ (n := N) (μ := YoungDiagram.ofPartition γ) R) := by
      ext c c'
      simp only [PrQ, Matrix.sum_apply, Matrix.diagonal_apply]
      by_cases hcc : c = c'
      · subst hcc
        simp only [ite_true]
        by_cases hsh : Sh c m β
        · simp only [hsh, ite_true]
          let fR : Fin m → (YoungDiagram.ofPartition β).cells := fun j =>
            ⟨cellOf c.val ⟨j.val, by omega⟩, (hsh ⟨j.val, by omega⟩).1 j.isLt⟩
          have hfR_bij : Function.Bijective fR := by
            refine (Fintype.bijective_iff_injective_and_card fR).2 ⟨fun a b hab => ?_, ?_⟩
            · have hce : cellOf c.val ⟨a.val, by omega⟩ = cellOf c.val ⟨b.val, by omega⟩ :=
                congrArg (fun x : (YoungDiagram.ofPartition β).cells => x.val) hab
              have := cellOf_injective c.val hce
              exact Fin.ext (by simpa [Fin.ext_iff] using this)
            · rw [Fintype.card_fin, Fintype.card_coe, ← YoungDiagram.card,
                YoungDiagram.card_ofPartition]
          let R0 : SYT m (YoungDiagram.ofPartition β) :=
            ⟨Equiv.ofBijective fR hfR_bij, fun a b hab => by
              have hle := c.property ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
              exact Fin.le_def.2 (Fin.le_def.1 hle)⟩
          rw [Finset.sum_eq_single R0]
          · simp only [dRQ]
            symm
            refine ite_eq_left fun i j hij _ => ?_
            simp only [R0, cellOf, Equiv.ofBijective_apply, fR]
            exact congrArg (cellOf c.val) (Fin.ext hij)
          · intro R _ hR
            simp only [dRQ]
            refine ite_eq_right fun hPA => hR ?_
            apply Subtype.ext; apply Equiv.ext; intro j; apply Subtype.ext
            change cellOf R.val j = cellOf R0.val j
            have := hPA ⟨j.val, by omega⟩ j rfl j.isLt
            exact this.symm
          · intro h; exact absurd (Finset.mem_univ R0) h
        · simp only [hsh, ite_false]
          symm
          refine Finset.sum_eq_zero fun R _ => ?_
          simp only [dRQ]
          refine ite_eq_right fun hPA => hsh fun i => ⟨fun hi => ?_, fun hi => ?_⟩
          · rw [hPA i ⟨i.val, hi⟩ rfl hi]; exact (YoungDiagram.mem_cells _).2 (cellOf_mem _ _)
          · obtain ⟨j, hj⟩ := exists_cellOf R.val ((YoungDiagram.mem_cells _).1 hi)
            have := hPA ⟨j.val, by omega⟩ j rfl j.isLt
            rw [hj] at this
            have := cellOf_injective c.val this
            rw [← this]; exact j.isLt
      · simp only [hcc, ite_false, Finset.sum_const_zero]
    rw [hPrQ_sum, Finset.sum_mul, Matrix.trace_sum]
    have htr : ∑ R : SYT m (YoungDiagram.ofPartition β),
        Matrix.trace (Matrix.diagonal (dRQ (n := N) (μ := YoungDiagram.ofPartition γ) R) *
          SQ m k hmk.le) = (Fintype.card (SYT m (YoungDiagram.ofPartition β)) : ℚ) := by
      simp_rw [trace_dRQ_SQ_eq_one hmk hgood.1 hgood.2]
      simp
    rw [htr, Rat.cast_natCast, card_SYT_eq_finrank, spechtChar_one_eq_finrank', mul_one]
  · -- Non-vertical-strip case: trace is 0
    have htr0 : Matrix.trace (PrQ (n := N) (μ := YoungDiagram.ofPartition γ) m β *
      SQ m k hmk.le) = 0 := by
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp only [Matrix.diag, PrQ, Matrix.diagonal_mul]
      by_cases hsh : Sh c m β
      · simp only [hsh, ite_true, one_mul]
        have hsub : (YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition γ).cells := by
          intro x hx
          rw [sh_cells hm hsh, mem_prefixDiagram_iff] at hx
          obtain ⟨i, -, rfl⟩ := hx
          exact (YoungDiagram.mem_cells _).2 (cellOf_mem _ i)
        have hnh : ¬ NoHoriz ((YoungDiagram.ofPartition γ).cells \
          (YoungDiagram.ofPartition β).cells) :=
          fun h => hgood ⟨hsub, h⟩
        simp only [NoHoriz, not_forall, not_not] at hnh
        obtain ⟨x, hx, hx'⟩ := hnh
        obtain ⟨i, hi⟩ := exists_cellOf c.val ((YoungDiagram.mem_cells _).1
            (Finset.mem_sdiff.1 hx).1)
        obtain ⟨j, hj⟩ := exists_cellOf c.val ((YoungDiagram.mem_cells _).1
          (Finset.mem_sdiff.1 hx').1)
        have hi1 : m ≤ i.val := by
          by_contra hlt; exact (Finset.mem_sdiff.1 hx).2 (hi ▸ (hsh i).1 (by omega))
        have hj1 : m ≤ j.val := by
          by_contra hlt; exact (Finset.mem_sdiff.1 hx').2 (hj ▸ (hsh j).1 (by omega))
        have hs : SignSym m k (Seminormal.ext (SQ m k hmk.le *ᵥ Pi.single c 1)) := by
          refine signSym_of_mat fun l hl hl1 hl2 => ?_
          obtain ⟨i', rfl⟩ : ∃ i', l = m + i' := ⟨l - m, by omega⟩
          rw [Matrix.mulVec_mulVec, M_mul_SQ m k hmk.le i' (by omega), Matrix.neg_mulVec]
        have hz := SignSym.eq_zero_of_adj (supp_ext _) hs hmk.le c.property (i := i) (j := j)
          ⟨hi1, by omega⟩ ⟨hj1, by omega⟩ (by rw [hi, hj])
        have : SQ m k hmk.le c c = (SQ m k hmk.le *ᵥ Pi.single c 1) c := by
          simp [Matrix.mulVec_single]
        rw [this]
        simpa [Seminormal.ext, c.property] using hz
      · simp [hsh]
    rw [htr0]; simp

end Pieri

/-! ### Section 4: Tensor splitting, partial transpose, Hodge star, and Schur's lemma -/

section TensorTools

open Equiv MonoidAlgebra Matrix MeasureTheory Lieb.Seminormal Lieb.GZ Lieb.Cone
open scoped ComplexOrder

/-- Split `f : Fin N → Fin d` along `blockEquiv hm` into `(Fin m → Fin d) × (Fin (N - m) → Fin
d)`. -/
private def splitFun {N m d : ℕ} (hm : m ≤ N) (f : Fin N → Fin d) :
    (Fin m → Fin d) × (Fin (N - m) → Fin d) :=
  (fun i => f (blockEquiv hm (Sum.inl i)), fun j => f (blockEquiv hm (Sum.inr j)))

/-- Join `a : Fin m → Fin d` and `b : Fin (N - m) → Fin d` along `blockEquiv hm`. -/
private def joinFun {N m d : ℕ} (hm : m ≤ N) (a : Fin m → Fin d) (b : Fin (N - m) → Fin d) :
    Fin N → Fin d :=
  fun i => Sum.elim a b ((blockEquiv hm).symm i)

private theorem splitFun_joinFun {N m d : ℕ} (hm : m ≤ N) (a : Fin m → Fin d)
    (b : Fin (N - m) → Fin d) : splitFun hm (joinFun hm a b) = (a, b) := by
  ext i <;> simp [splitFun, joinFun]

private theorem joinFun_splitFun {N m d : ℕ} (hm : m ≤ N) (f : Fin N → Fin d) :
    joinFun hm (splitFun hm f).1 (splitFun hm f).2 = f := by
  funext i
  simp only [joinFun, splitFun]
  cases h : (blockEquiv hm).symm i with
  | inl a =>
    simp only [Sum.elim_inl]
    have hi : blockEquiv hm (Sum.inl a) = i := by rw [← h, Equiv.apply_symm_apply]
    rw [hi]
  | inr b =>
    simp only [Sum.elim_inr]
    have hi : blockEquiv hm (Sum.inr b) = i := by rw [← h, Equiv.apply_symm_apply]
    rw [hi]

/-- Equivalence `(Fin N → Fin d) ≃ (Fin m → Fin d) × (Fin (N - m) → Fin d)`. -/
private def splitEquiv {N m d : ℕ} (hm : m ≤ N) :
    (Fin N → Fin d) ≃ (Fin m → Fin d) × (Fin (N - m) → Fin d) where
  toFun := splitFun hm
  invFun p := joinFun hm p.1 p.2
  left_inv := joinFun_splitFun hm
  right_inv p := splitFun_joinFun hm p.1 p.2

/-- Kronecker product of vectors `a ⊗ b` on `(Fin N → Fin d)`. -/
private def kronVec {N m d : ℕ} (hm : m ≤ N) (a : (Fin m → Fin d) → ℂ)
    (b : (Fin (N - m) → Fin d) → ℂ) : (Fin N → Fin d) → ℂ :=
  fun f => a (splitFun hm f).1 * b (splitFun hm f).2

/-- Kronecker product of matrices `A ⊗ B` on `(Fin N → Fin d)`. -/
private def kronMat {N m d : ℕ} (hm : m ≤ N)
    (A : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (B : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  fun f g => A (splitFun hm f).1 (splitFun hm g).1 * B (splitFun hm f).2 (splitFun hm g).2

private theorem kronMat_mul {N m d : ℕ} (hm : m ≤ N)
    (A₁ A₂ : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (B₁ B₂ : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ) :
    kronMat hm A₁ B₁ * kronMat hm A₂ B₂ = kronMat hm (A₁ * A₂) (B₁ * B₂) := by
  ext f g
  simp only [Matrix.mul_apply, kronMat]
  rw [← Fintype.sum_equiv (splitEquiv hm).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem kronMat_one {N m d : ℕ} (hm : m ≤ N) :
    kronMat (d := d) hm 1 1 = 1 := by
  ext f g
  simp only [kronMat, Matrix.one_apply]
  have hiff : f = g ↔ (splitFun hm f).1 = (splitFun hm g).1 ∧ (splitFun hm f).2 =
    (splitFun hm g).2 := by
    rw [← Prod.ext_iff]
    exact ((splitEquiv hm).injective.eq_iff).symm
  by_cases h1 : (splitFun hm f).1 = (splitFun hm g).1 <;>
    by_cases h2 : (splitFun hm f).2 = (splitFun hm g).2 <;>
    simp [hiff, h1, h2]

private theorem kronMat_conjTranspose {N m d : ℕ} (hm : m ≤ N)
    (A : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (B : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ) :
    (kronMat hm A B)ᴴ = kronMat hm Aᴴ Bᴴ := by
  ext f g
  simp [kronMat, Matrix.conjTranspose_apply, star_mul']

private theorem kronMat_mulVec_kronVec {N m d : ℕ} (hm : m ≤ N)
    (A : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (B : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ)
    (a : (Fin m → Fin d) → ℂ) (b : (Fin (N - m) → Fin d) → ℂ) :
    kronMat hm A B *ᵥ kronVec hm a b = kronVec hm (A *ᵥ a) (B *ᵥ b) := by
  funext f
  simp only [Matrix.mulVec, dotProduct, kronMat, kronVec]
  rw [← Fintype.sum_equiv (splitEquiv hm).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem kronMat_permTensorMat {N m d : ℕ} (hm : m ≤ N)
    (σ : Perm (Fin m)) (τ : Perm (Fin (N - m))) :
    kronMat (d := d) hm (permTensorMat σ) (permTensorMat τ) =
      permTensorMat (blockPerm hm σ τ) := by
  ext f g
  simp only [kronMat, permTensorMat_apply]
  have hiff : g = f ∘ ⇑(blockPerm hm σ τ) ↔
      (splitFun hm g).1 = (splitFun hm f).1 ∘ ⇑σ ∧ (splitFun hm g).2 = (splitFun hm f).2 ∘ ⇑τ := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun j => ?_⟩
      · simp [splitFun, h, blockPerm, Equiv.permCongr_apply]
      · simp [splitFun, h, blockPerm, Equiv.permCongr_apply]
    · rintro ⟨h1, h2⟩
      funext x
      have hx := congrFun (joinFun_splitFun hm g) x
      rw [← hx]
      simp only [joinFun, Function.comp_apply, blockPerm, Equiv.permCongr_apply]
      cases h : (blockEquiv hm).symm x with
      | inl i => simpa [splitFun] using congrFun h1 i
      | inr j => simpa [splitFun] using congrFun h2 j
  by_cases h1 : (splitFun hm g).1 = (splitFun hm f).1 ∘ ⇑σ <;>
    by_cases h2 : (splitFun hm g).2 = (splitFun hm f).2 ∘ ⇑τ <;>
    simp [hiff, h1, h2]

private theorem kronMat_tensorMat {N m d : ℕ} (hm : m ≤ N) (M : Matrix (Fin d) (Fin d) ℂ) :
    kronMat hm (tensorMat (fun _ : Fin m => M)) (tensorMat (fun _ : Fin (N - m) => M)) =
      tensorMat (fun _ : Fin N => M) := by
  ext f g
  simp only [kronMat, tensorMat, splitFun]
  rw [← Equiv.prod_comp (blockEquiv hm), Fintype.prod_sum_type]

private theorem kronMat_trace {N m d : ℕ} (hm : m ≤ N)
    (A : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (B : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ) :
    Matrix.trace (kronMat hm A B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, kronMat]
  rw [← Fintype.sum_equiv (splitEquiv hm).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Right-block embedding `ℂ[S_{N-m}] → ℂ[S_N]`. -/
private noncomputable def blockRightAlg {N m : ℕ} (hm : m ≤ N) :
    MonoidAlgebra ℂ (Perm (Fin (N - m))) →ₐ[ℂ] MonoidAlgebra ℂ (Perm (Fin N)) :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ ((blockHom hm).comp (MonoidHom.inr _ _))

private theorem blockRightAlg_single {N m : ℕ} (hm : m ≤ N) (τ : Perm (Fin (N - m))) (r : ℂ) :
    blockRightAlg hm (MonoidAlgebra.single τ r) =
      MonoidAlgebra.single (blockPerm hm 1 τ) r := by
  rw [blockRightAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

private theorem tensorAction_blockLeft_mul_blockRight {N m d : ℕ} (hm : m ≤ N)
    (x : MonoidAlgebra ℂ (Perm (Fin m))) (y : MonoidAlgebra ℂ (Perm (Fin (N - m)))) :
    tensorAction (d := d) (blockLeftAlg hm x * blockRightAlg hm y) =
      kronMat hm (tensorAction (d := d) x) (tensorAction (d := d) y) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, zero_mul, map_zero, map_zero]
    ext f g; simp [kronMat]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, add_mul, map_add, hx₁, hx₂]
    ext f g; simp [kronMat, add_mul]
  | single σ r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, mul_zero, map_zero, map_zero]
      ext f g; simp [kronMat]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, mul_add, map_add, hy₁, hy₂]
      ext f g; simp [kronMat, mul_add]
    | single τ s =>
      rw [blockLeftAlg_single, blockRightAlg_single, MonoidAlgebra.single_mul_single,
        tensorAction_single, tensorAction_single, tensorAction_single]
      have hbp : blockPerm hm σ 1 * blockPerm hm 1 τ = blockPerm hm σ τ := by
        change blockHom hm (σ, 1) * blockHom hm (1, τ) = blockHom hm (σ, τ)
        rw [← map_mul]; simp
      rw [hbp, ← kronMat_permTensorMat]
      ext f g; simp [kronMat]; ring

private theorem kronMat_add_left {N m d : ℕ} (hm : m ≤ N)
    (A₁ A₂ : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (B : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ) :
    kronMat hm (A₁ + A₂) B = kronMat hm A₁ B + kronMat hm A₂ B := by
  ext f g; simp [kronMat, add_mul]

private theorem kronMat_smul_left {N m d : ℕ} (hm : m ≤ N) (c : ℂ)
    (A : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (B : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ) :
    kronMat hm (c • A) B = c • kronMat hm A B := by
  ext f g; simp [kronMat, mul_assoc]

private theorem kronMat_smul_right {N m d : ℕ} (hm : m ≤ N) (c : ℂ)
    (A : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (B : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ) :
    kronMat hm A (c • B) = c • kronMat hm A B := by
  ext f g; simp [kronMat]; ring

/-- Partial transpose on the second block `Fin (N - m)`. -/
private def partialTrans {N m d : ℕ} (hm : m ≤ N)
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  fun f g =>
    X (joinFun hm (splitFun hm f).1 (splitFun hm g).2)
      (joinFun hm (splitFun hm g).1 (splitFun hm f).2)

private theorem partialTrans_invol {N m d : ℕ} (hm : m ≤ N)
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    partialTrans hm (partialTrans hm X) = X := by
  ext f g
  simp [partialTrans, splitFun_joinFun, joinFun_splitFun]

private theorem partialTrans_add {N m d : ℕ} (hm : m ≤ N)
    (X Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    partialTrans hm (X + Y) = partialTrans hm X + partialTrans hm Y := by
  ext f g; rfl

private theorem partialTrans_smul {N m d : ℕ} (hm : m ≤ N) (c : ℂ)
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    partialTrans hm (c • X) = c • partialTrans hm X := by
  ext f g; rfl

private theorem partialTrans_sum {N m d : ℕ} {ι : Type*} (hm : m ≤ N) (s : Finset ι)
    (F : ι → Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    partialTrans hm (∑ i ∈ s, F i) = ∑ i ∈ s, partialTrans hm (F i) := by
  ext f g; simp [partialTrans, Matrix.sum_apply]

private theorem partialTrans_conj_left {N m d : ℕ} (hm : m ≤ N)
    (L R : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    partialTrans hm (kronMat hm L 1 * X * kronMat hm R 1) =
      kronMat hm L 1 * partialTrans hm X * kronMat hm R 1 := by
  ext f g
  have h1 : ∀ (Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (u v : Fin N → Fin d),
      (kronMat hm L 1 * Y * kronMat hm R 1) u v =
        ∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
          L (splitFun hm u).1 a * Y (joinFun hm a (splitFun hm u).2) (joinFun hm b
            (splitFun hm v).2) *
            R b (splitFun hm v).1 := by
    intro Y u v
    simp only [Matrix.mul_apply, kronMat, Matrix.one_apply]
    rw [← Fintype.sum_equiv (splitEquiv hm).symm _ _ fun p => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin m → Fin d, ∀ b : Fin (N - m) → Fin d,
        (∑ x : Fin N → Fin d,
          L (splitFun hm u).1 (splitFun hm x).1 *
            (if (splitFun hm u).2 = (splitFun hm x).2 then 1 else 0) *
            Y x (joinFun hm a b)) *
          (R a (splitFun hm v).1 * if b = (splitFun hm v).2 then 1 else 0) =
        (∑ c : Fin m → Fin d, L (splitFun hm u).1 c * Y (joinFun hm c (splitFun hm u).2)
          (joinFun hm a b)) *
          (R a (splitFun hm v).1 * if b = (splitFun hm v).2 then 1 else 0) := by
      intro a b
      congr 1
      rw [← Fintype.sum_equiv (splitEquiv hm).symm _ _ fun p => by
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (splitFun hm u).2]
      · simp
      · intro d _ hd; simp [hd.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    trans ∑ a : Fin m → Fin d,
        (∑ c : Fin m → Fin d, L (splitFun hm u).1 c *
          Y (joinFun hm c (splitFun hm u).2) (joinFun hm a (splitFun hm v).2)) *
        R a (splitFun hm v).1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (splitFun hm v).2]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
  rw [partialTrans, h1, h1]
  simp only [partialTrans, splitFun_joinFun]

private theorem partialTrans_conj_right {N m d : ℕ} (hm : m ≤ N)
    (S T : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ)
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    partialTrans hm (kronMat hm 1 S * X * kronMat hm 1 T) =
      kronMat hm 1 Tᵀ * partialTrans hm X * kronMat hm 1 Sᵀ := by
  ext f g
  have h1 : ∀ (P Q : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ)
      (Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (u v : Fin N → Fin d),
      (kronMat hm 1 P * Y * kronMat hm 1 Q) u v =
        ∑ a : Fin (N - m) → Fin d, ∑ b : Fin (N - m) → Fin d,
          P (splitFun hm u).2 a * Y (joinFun hm (splitFun hm u).1 a) (joinFun hm
            (splitFun hm v).1 b) *
            Q b (splitFun hm v).2 := by
    intro P Q Y u v
    simp only [Matrix.mul_apply, kronMat, Matrix.one_apply]
    rw [← Fintype.sum_equiv (splitEquiv hm).symm _ _ fun p => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (splitFun hm v).1]
    · simp only [ite_true, one_mul]
      have hinner : ∀ b : Fin (N - m) → Fin d,
          (∑ x : Fin N → Fin d,
            (if (splitFun hm u).1 = (splitFun hm x).1 then 1 else 0) *
              P (splitFun hm u).2 (splitFun hm x).2 * Y x (joinFun hm (splitFun hm v).1 b)) *
            Q b (splitFun hm v).2 =
          (∑ a : Fin (N - m) → Fin d,
            P (splitFun hm u).2 a * Y (joinFun hm (splitFun hm u).1 a) (joinFun hm
              (splitFun hm v).1 b)) *
            Q b (splitFun hm v).2 := by
        intro b
        congr 1
        rw [← Fintype.sum_equiv (splitEquiv hm).symm _ _ fun p => by
          simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (splitFun hm u).1]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_mul]
      exact Finset.sum_comm
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [partialTrans, h1, h1]
  simp only [partialTrans, splitFun_joinFun, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem partialTrans_haarGram_kronVec_posSemidef {N m d : ℕ} (hm : m ≤ N)
    (u : (Fin m → Fin d) → ℂ) (w : (Fin (N - m) → Fin d) → ℂ) :
    (partialTrans hm (haarGram (kronVec hm u w))).PosSemidef := by
  set v := kronVec hm u w
  have horb : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (f : Fin N → Fin d),
      tensorOrbit v U f =
        tensorOrbit u U (splitFun hm f).1 * tensorOrbit w U (splitFun hm f).2 := by
    intro U f
    change (tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) *ᵥ kronVec hm u w) f = _
    rw [← kronMat_tensorMat hm, kronMat_mulVec_kronVec]
    rfl
  have hherm : (partialTrans hm (haarGram v)).IsHermitian := by
    ext f g
    simp only [Matrix.conjTranspose_apply, partialTrans, haarGram, Matrix.of_apply]
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [horb, splitFun_joinFun, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ∑ f, ∑ g, star (x f) *
        (tensorOrbit v U (joinFun hm (splitFun hm f).1 (splitFun hm g).2) *
          star (tensorOrbit v U (joinFun hm (splitFun hm g).1 (splitFun hm f).2))) * x g =
      star (∑ f, x f * (star (tensorOrbit u U (splitFun hm f).1) *
          tensorOrbit w U (splitFun hm f).2)) *
        (∑ f, x f * (star (tensorOrbit u U (splitFun hm f).1) *
          tensorOrbit w U (splitFun hm f).2)) := by
    intro U
    simp only [horb, splitFun_joinFun, star_sum, star_mul', star_star, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
  have hcalc : star x ⬝ᵥ (partialTrans hm (haarGram v) *ᵥ x) =
      ∫ U, star (∑ f, x f * (star (tensorOrbit u U (splitFun hm f).1) *
          tensorOrbit w U (splitFun hm f).2)) *
        (∑ f, x f * (star (tensorOrbit u U (splitFun hm f).1) *
          tensorOrbit w U (splitFun hm f).2)) ∂unitaryHaar d := by
    simp_rw [← hpt]
    rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ =>
      ((integrable_tensorOrbit_mul v _ _).const_mul _).mul_const _]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [integral_finsetSum _ fun g _ =>
      ((integrable_tensorOrbit_mul v _ _).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [partialTrans, haarGram, Matrix.of_apply]
    ring
  rw [hcalc]
  have hreal : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      star (∑ f, x f * (star (tensorOrbit u U (splitFun hm f).1) *
          tensorOrbit w U (splitFun hm f).2)) *
        (∑ f, x f * (star (tensorOrbit u U (splitFun hm f).1) *
          tensorOrbit w U (splitFun hm f).2)) =
      ((‖∑ f, x f * (star (tensorOrbit u U (splitFun hm f).1) *
          tensorOrbit w U (splitFun hm f).2)‖ ^ 2 : ℝ) : ℂ) := by
    intro U
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hreal]
  rw [integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun _ => sq_nonneg _)

/-! #### Levi-Civita tensor, Hodge star, and determinant embedding -/

/-- The Levi-Civita symbol on `Fin r → Fin r`: `sgn(f)` if `f` is bijective, else `0`. -/
private noncomputable def eps (r : ℕ) (f : Fin r → Fin r) : ℂ :=
  if h : Function.Bijective f then ((Perm.sign (Equiv.ofBijective f h) : ℤ) : ℂ) else 0

private theorem star_eps (r : ℕ) (f : Fin r → Fin r) : star (eps r f) = eps r f := by
  unfold eps
  split_ifs <;> simp

private theorem eps_comp_perm (r : ℕ) (f : Fin r → Fin r) (σ : Perm (Fin r)) :
    eps r (f ∘ ⇑σ) = ((Perm.sign σ : ℤ) : ℂ) * eps r f := by
  unfold eps
  by_cases h : Function.Bijective f
  · have h' : Function.Bijective (f ∘ ⇑σ) := h.comp σ.bijective
    rw [dite_eq_left h', dite_eq_left h]
    have heq : Equiv.ofBijective (f ∘ ⇑σ) h' = Equiv.ofBijective f h * σ := by
      ext i; rfl
    rw [heq, Perm.sign_mul, Units.val_mul, Int.cast_mul]
    ring
  · have h' : ¬ Function.Bijective (f ∘ ⇑σ) := fun hc => h (by
      have := hc.comp σ.symm.bijective
      rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this)
    rw [dite_eq_right h', dite_eq_right h, mul_zero]

private theorem sum_mul_eps_eq_det (r : ℕ) (M : Matrix (Fin r) (Fin r) ℂ) (f : Fin r → Fin r) :
    ∑ g : Fin r → Fin r, (∏ i : Fin r, M (f i) (g i)) * eps r g = M.det * eps r f := by
  have h1 : ∑ g : Fin r → Fin r, (∏ i : Fin r, M (f i) (g i)) * eps r g =
      ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin r, M (f i) (σ i) := by
    symm
    refine Fintype.sum_of_injective (fun σ : Perm (Fin r) => (σ : Fin r → Fin r))
      (fun σ τ h => Equiv.ext (congrFun h)) _ _ ?_ ?_
    · intro g hg
      have hnb : ¬ Function.Bijective g := fun hb => hg ⟨Equiv.ofBijective g hb, rfl⟩
      rw [eps, dite_eq_right hnb, mul_zero]
    · intro σ
      have hb : Function.Bijective (σ : Fin r → Fin r) := σ.bijective
      rw [eps, dite_eq_left hb]
      have heq : Equiv.ofBijective (σ : Fin r → Fin r) hb = σ := Equiv.ext fun _ => rfl
      rw [heq, mul_comm]
  rw [h1]
  have hdet : ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin r, M (f i) (σ i) =
      (M.submatrix f id).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hdet]
  by_cases hf : Function.Bijective f
  · let τ : Perm (Fin r) := Equiv.ofBijective f hf
    have hsub : M.submatrix f id = M.submatrix τ id := rfl
    rw [hsub, Matrix.det_permute, eps, dite_eq_left hf]
    simp [mul_comm, τ]
  · rw [eps, dite_eq_right hf, mul_zero]
    have hni : ¬ Function.Injective f := fun hi => hf ((Finite.injective_iff_bijective).1 hi)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [Matrix.submatrix_apply, hij])

/-- Unnormalized Hodge star matrix `H_{w, z} = eps(z ⊕ w)` from `(ℂ^r)^{⊗ p}` to `(ℂ^r)^{⊗ (r
- p)}`. -/
private noncomputable def hodgeMat (p r : ℕ) (hpr : p ≤ r) :
    Matrix (Fin (r - p) → Fin r) (Fin p → Fin r) ℂ :=
  fun w z => eps r (joinFun hpr z w)

private theorem sum_eps_mul_of_comp {p r : ℕ} (hpr : p ≤ r)
    (z z' : Fin p → Fin r) (hz : Function.Injective z) (σ : Perm (Fin p))
    (hz'σ : z' = z ∘ ⇑σ) :
    ∑ w : Fin (r - p) → Fin r, eps r (joinFun hpr z w) * eps r (joinFun hpr z' w) =
      ((r - p).factorial : ℂ) * ((Perm.sign σ : ℤ) : ℂ) := by
  have hrange_card : (Finset.univ.image z).card = p := by
    rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ.image z)ᶜ.card = r - p := by
    rw [Finset.card_compl, Fintype.card_fin, hrange_card]
  have hterm : ∀ w : Fin (r - p) → Fin r,
      eps r (joinFun hpr z w) * eps r (joinFun hpr z' w) =
        if Function.Bijective (joinFun hpr z w) then ((Perm.sign σ : ℤ) : ℂ) else 0 := by
    intro w
    have hcomp : joinFun hpr z' w = joinFun hpr z w ∘ ⇑(blockPerm hpr σ 1) := by
      funext x
      simp only [joinFun, Function.comp_apply, blockPerm, Equiv.permCongr_apply]
      cases h : (blockEquiv hpr).symm x with
      | inl i => simp [hz'σ]
      | inr j => simp
    rw [hcomp, eps_comp_perm]
    have hsign_bp : Perm.sign (blockPerm hpr σ 1) = Perm.sign σ := by
      simp [blockPerm, Perm.sign_permCongr]
    rw [hsign_bp]
    unfold eps
    split_ifs with hb
    · have hsq : ((Perm.sign (Equiv.ofBijective (joinFun hpr z w) hb) : ℤ) : ℂ) *
          ((Perm.sign (Equiv.ofBijective (joinFun hpr z w) hb) : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign (Equiv.ofBijective
          (joinFun hpr z w) hb)) with h | h <;> simp [h]
      linear_combination ((Perm.sign σ : ℤ) : ℂ) * hsq
    · ring
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Count `w` such that `joinFun hpr z w` is bijective: equals `(r - p)!`
  let eC : Fin (r - p) ≃ ↥((Finset.univ.image z)ᶜ) :=
    ((Finset.univ.image z)ᶜ.orderIsoOfFin hcompl_card).toEquiv
  have hcard : (Finset.univ.filter fun w : Fin (r - p) → Fin r =>
      Function.Bijective (joinFun hpr z w)).card = (r - p).factorial := by
    have hfac : (r - p).factorial = (Finset.univ : Finset (Perm (Fin (r - p)))).card := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hfac]
    symm
    refine Finset.card_bij (fun τ : Perm (Fin (r - p)) => fun _ => fun j => (eC (τ j)).val)
      ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (Finite.injective_iff_bijective).1 fun x y hxy => ?_⟩
      apply (blockEquiv hpr).symm.injective
      cases hx : (blockEquiv hpr).symm x with
      | inl i =>
        cases hy : (blockEquiv hpr).symm y with
        | inl i' =>
          simp only [joinFun, hx, hy, Sum.elim_inl] at hxy
          exact congrArg Sum.inl (hz hxy)
        | inr j' =>
          simp only [joinFun, hx, hy, Sum.elim_inl, Sum.elim_inr] at hxy
          exfalso
          have hmem : (eC (τ j')).val ∈ (Finset.univ.image z)ᶜ := (eC (τ j')).property
          rw [Finset.mem_compl, ← hxy] at hmem
          exact hmem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      | inr j =>
        cases hy : (blockEquiv hpr).symm y with
        | inl i' =>
          simp only [joinFun, hx, hy, Sum.elim_inl, Sum.elim_inr] at hxy
          exfalso
          have hmem : (eC (τ j)).val ∈ (Finset.univ.image z)ᶜ := (eC (τ j)).property
          rw [Finset.mem_compl, hxy] at hmem
          exact hmem (Finset.mem_image_of_mem _ (Finset.mem_univ i'))
        | inr j' =>
          simp only [joinFun, hx, hy, Sum.elim_inr] at hxy
          exact congrArg Sum.inr (τ.injective (eC.injective (Subtype.ext hxy)))
    · intro τ₁ _ τ₂ _ h
      exact Equiv.ext fun j => eC.injective (Subtype.ext (congrFun h j))
    · intro w hw
      have hb : Function.Bijective (joinFun hpr z w) := (Finset.mem_filter.1 hw).2
      have hw_compl : ∀ j : Fin (r - p), w j ∈ (Finset.univ.image z)ᶜ := fun j => by
        rw [Finset.mem_compl]
        intro hmem
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
        have h1 := hb.1 (show joinFun hpr z w (blockEquiv hpr (Sum.inl i)) =
            joinFun hpr z w (blockEquiv hpr (Sum.inr j)) by simp [joinFun, hi])
        exact Sum.inl_ne_inr ((blockEquiv hpr).injective h1)
      have hw_inj : Function.Injective fun j : Fin (r - p) => eC.symm ⟨w j, hw_compl j⟩ := by
        intro j₁ j₂ hj
        have hval : w j₁ = w j₂ := congrArg Subtype.val (eC.symm.injective hj)
        have h1 := hb.1 (show joinFun hpr z w (blockEquiv hpr (Sum.inr j₁)) =
            joinFun hpr z w (blockEquiv hpr (Sum.inr j₂)) by simp [joinFun, hval])
        exact Sum.inr.inj ((blockEquiv hpr).injective h1)
      refine ⟨Equiv.ofBijective _ ((Finite.injective_iff_bijective).1 hw_inj), Finset.mem_univ _,
        ?_⟩
      funext j
      simp [Equiv.ofBijective_apply]
  exact_mod_cast hcard

private theorem hodgeMat_conjTranspose_mul (p r : ℕ) (hpr : p ≤ r) :
    (hodgeMat p r hpr)ᴴ * hodgeMat p r hpr =
      ((p.factorial * (r - p).factorial : ℕ) : ℂ) • centralProj (d := r) (colPart p) := by
  ext z z'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hodgeMat, star_eps, Matrix.smul_apply,
    centralProj_eq_sum, Matrix.sum_apply, permTensorMat_apply, spechtChar_colPart, map_one,
    Units.val_one, Int.cast_one, one_div, smul_eq_mul]
  by_cases hz : Function.Injective z
  · -- `z` is injective; sum over `w` bijecting onto `(range z)ᶜ`
    have hrange_card : (Finset.univ.image z).card = p := by
      rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
    by_cases heq_img : Finset.univ.image z' = Finset.univ.image z
    · -- Unique permutation `σ : Perm (Fin p)` with `z' = z ∘ σ`
      have hsurj : ∀ i : Fin p, ∃ j : Fin p, z j = z' i := fun i => by
        have hi : z' i ∈ Finset.univ.image z := by
          rw [← heq_img]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        exact Finset.mem_image.1 hi |>.imp fun j hj => hj.2
      choose fσ hfσ using hsurj
      have hfσ_inj : Function.Injective fσ := by
        intro a b hab
        have h1 : z' a = z' b := by rw [← hfσ a, ← hfσ b, hab]
        have hz' : Function.Injective z' := fun x y hxy =>
          (Finset.card_image_iff.1 (by rw [heq_img, hrange_card, Finset.card_univ,
            Fintype.card_fin]))
            (Finset.mem_univ x) (Finset.mem_univ y) hxy
        exact hz' h1
      let σ : Perm (Fin p) := Equiv.ofBijective fσ ((Finite.injective_iff_bijective).1 hfσ_inj)
      have hz'σ : z' = z ∘ ⇑σ := funext fun i => (hfσ i).symm
      -- LHS: every bijective `joinFun hpr z w` gives `eps(z' ⊕ w) = sgn(σ) * eps(z ⊕ w)`, so
      -- product is `sgn(σ)`
      have hlhs := sum_eps_mul_of_comp hpr z z' hz σ hz'σ
      -- RHS: unique `σ` matches `z' = z ∘ σ`
      have hrhs : ((p.factorial * (r - p).factorial : ℕ) : ℂ) *
          ∑ τ : Perm (Fin p), ((p.factorial : ℂ)⁻¹ * ((Perm.sign τ : ℤ) : ℂ)) *
            (if z' = z ∘ ⇑τ then (1 : ℂ) else 0) =
          ((r - p).factorial : ℂ) * ((Perm.sign σ : ℤ) : ℂ) := by
        rw [Finset.sum_eq_single σ]
        · simp only [hz'σ, ite_true, mul_one, Nat.cast_mul]
          have hp : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)
          field_simp
        · intro τ _ hτ
          have hne : z' ≠ z ∘ ⇑τ := fun h => hτ (Equiv.ext fun i => hz (by
            have := congrFun (hz'σ.symm.trans h) i; exact this.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ σ) h
      rw [hlhs, hrhs]
    · -- `image z' ≠ image z`: both sides are `0`
      have hlhs : ∑ w : Fin (r - p) → Fin r, eps r (joinFun hpr z w) * eps r (joinFun hpr z' w) =
        0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases h1 : Function.Bijective (joinFun hpr z w)
        · have h2 : ¬ Function.Bijective (joinFun hpr z' w) := by
            intro hb2
            apply heq_img
            ext a
            have hmem : ∀ (u : Fin p → Fin r), Function.Bijective (joinFun hpr u w) →
                (a ∈ Finset.univ.image u ↔ a ∉ Finset.univ.image w) := by
              intro u hu
              constructor
              · rintro ha hw
                obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
                obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hw
                have := hu.1 (show joinFun hpr u w (blockEquiv hpr (Sum.inl i)) =
                    joinFun hpr u w (blockEquiv hpr (Sum.inr j)) by simp [joinFun, hj])
                have := (blockEquiv hpr).injective this
                exact Sum.inl_ne_inr this
              · intro hw
                obtain ⟨x, hx⟩ := hu.2 a
                cases h : (blockEquiv hpr).symm x with
                | inl i =>
                  rw [← hx]; simp only [joinFun, h, Sum.elim_inl]
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
                | inr j =>
                  exfalso; apply hw; rw [← hx]; simp only [joinFun, h, Sum.elim_inr]
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
            rw [hmem z' hb2, hmem z h1]
          conv_lhs => arg 2; rw [eps, dite_eq_right h2]
          rw [mul_zero]
        · conv_lhs => arg 1; rw [eps, dite_eq_right h1]
          rw [zero_mul]
      have hrhs : ∑ τ : Perm (Fin p), ((p.factorial : ℂ)⁻¹ * ((Perm.sign τ : ℤ) : ℂ)) *
          (if z' = z ∘ ⇑τ then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : z' ≠ z ∘ ⇑τ := fun h => heq_img (by
          ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, h, Function.comp_apply]
          exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨i, hi⟩ => ⟨τ⁻¹ i, by simpa using hi⟩⟩)
        simp [hne]
      rw [hlhs, hrhs, mul_zero]
  · -- `z` is not injective: both sides are `0`
    have hlhs : ∑ w : Fin (r - p) → Fin r, eps r (joinFun hpr z w) * eps r (joinFun hpr z' w) =
      0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      have hnb : ¬ Function.Bijective (joinFun hpr z w) := by
        intro hb
        apply hz
        intro i j hij
        have h1 := hb.1 (show joinFun hpr z w (blockEquiv hpr (Sum.inl i)) =
            joinFun hpr z w (blockEquiv hpr (Sum.inl j)) by simp [joinFun, hij])
        exact Sum.inl.inj ((blockEquiv hpr).injective h1)
      rw [eps, dite_eq_right hnb, zero_mul]
    have hrhs : ∑ τ : Perm (Fin p), ((p.factorial : ℂ)⁻¹ * ((Perm.sign τ : ℤ) : ℂ)) *
        (if z' = z ∘ ⇑τ then (1 : ℂ) else 0) = 0 := by
      simp only [Function.Injective, not_forall] at hz
      obtain ⟨i, j, hij, hne⟩ := hz
      set sw := Equiv.swap i j
      have hsw : z ∘ ⇑sw = z := funext fun k => by
        simp only [Function.comp_apply, sw, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, hij]
        · rw [h2, hij]
        · rfl
      have hneg : ∑ τ : Perm (Fin p), ((p.factorial : ℂ)⁻¹ * ((Perm.sign τ : ℤ) : ℂ)) *
          (if z' = z ∘ ⇑τ then (1 : ℂ) else 0) =
          -(∑ τ : Perm (Fin p), ((p.factorial : ℂ)⁻¹ * ((Perm.sign τ : ℤ) : ℂ)) *
            (if z' = z ∘ ⇑τ then (1 : ℂ) else 0)) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.mulLeft sw) _ _ fun τ => ?_
        have hcomp : z ∘ ⇑(sw * τ) = z ∘ ⇑τ := by
          funext k; simp only [Function.comp_apply, Perm.mul_apply]; exact congrFun hsw (τ k)
        have hsw_sign : ((Perm.sign sw : ℤ) : ℂ) = -1 := by
          rw [show sw = Equiv.swap i j from rfl, Perm.sign_swap hne]; simp
        simp only [Equiv.coe_mulLeft, hcomp, Perm.sign_mul, Units.val_mul, Int.cast_mul, hsw_sign]
        ring
      exact self_eq_neg.1 hneg
    rw [hlhs, hrhs, mul_zero]

private theorem hodgeMat_mul_conjTranspose (p r : ℕ) (hpr : p ≤ r) :
    hodgeMat p r hpr * (hodgeMat p r hpr)ᴴ =
      ((p.factorial * (r - p).factorial : ℕ) : ℂ) • centralProj (d := r) (colPart (r - p)) := by
  have hsub : r - p ≤ r := Nat.sub_le r p
  let eFin : Fin (r - (r - p)) ≃ Fin p := finCongr (Nat.sub_sub_self hpr)
  let σsw : Perm (Fin r) :=
    (blockEquiv hpr).symm.trans
      ((Equiv.sumComm (Fin p) (Fin (r - p))).trans
        ((Equiv.sumCongr (Equiv.refl _) eFin.symm).trans (blockEquiv hsub)))
  have hjoin : ∀ (w : Fin (r - p) → Fin r) (z : Fin (r - (r - p)) → Fin r),
      joinFun hpr (z ∘ eFin.symm) w = joinFun hsub w z ∘ ⇑σsw := by
    intro w z
    funext x
    simp only [joinFun, Function.comp_apply, σsw, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases (blockEquiv hpr).symm x with
    | inl i => simp
    | inr j => simp
  have hsq : ((Perm.sign σsw : ℤ) : ℂ) * ((Perm.sign σsw : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σsw) with h | h <;> simp [h]
  have hmul : hodgeMat p r hpr * (hodgeMat p r hpr)ᴴ =
      (hodgeMat (r - p) r hsub)ᴴ * hodgeMat (r - p) r hsub := by
    ext w w'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hodgeMat, star_eps]
    rw [← Fintype.sum_equiv (eFin.arrowCongr (Equiv.refl _)) _ _ fun z => ?_]
    have hz : (eFin.arrowCongr (Equiv.refl _)) z = z ∘ eFin.symm := rfl
    rw [hz, hjoin w z, hjoin w' z, eps_comp_perm, eps_comp_perm]
    rw [show ((Perm.sign σsw : ℤ) : ℂ) * eps r (joinFun hsub w z) *
        (((Perm.sign σsw : ℤ) : ℂ) * eps r (joinFun hsub w' z)) =
        (((Perm.sign σsw : ℤ) : ℂ) * ((Perm.sign σsw : ℤ) : ℂ)) *
        (eps r (joinFun hsub w z) * eps r (joinFun hsub w' z)) by ring, hsq, one_mul]
  rw [hmul, hodgeMat_conjTranspose_mul (r - p) r hsub, Nat.sub_sub_self hpr, mul_comm]

private theorem tensorMat_mul_hodgeMat (p r : ℕ) (hpr : p ≤ r)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    tensorMat (fun _ : Fin (r - p) => (U : Matrix (Fin r) (Fin r) ℂ)) * hodgeMat p r hpr =
      (U : Matrix (Fin r) (Fin r) ℂ).det •
        (hodgeMat p r hpr * tensorMat (fun _ : Fin p => (U : Matrix (Fin r)
          (Fin r) ℂ).map star)) := by
  set M : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ)
  have hU_mul : M.map star * Mᵀ = 1 := by
    ext i j
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 U.property) i) j
    have h2 := congrArg star h1
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, star_sum, star_mul', star_star, apply_ite star, star_one, star_zero] at h2
    simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply,
      mul_comm] using h2
  have hkey : tensorMat (fun _ : Fin (r - p) => M) * hodgeMat p r hpr *
      tensorMat (fun _ : Fin p => Mᵀ) = M.det • hodgeMat p r hpr := by
    ext w z
    simp only [Matrix.mul_apply, hodgeMat, tensorMat, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply]
    have hsum : ∑ x : Fin p → Fin r,
        (∑ y : Fin (r - p) → Fin r, (∏ i, M (w i) (y i)) * eps r (joinFun hpr x y)) *
          ∏ j, M (z j) (x j) =
        ∑ g : Fin r → Fin r, (∏ k : Fin r, M (joinFun hpr z w k) (g k)) * eps r g := by
      rw [← Fintype.sum_equiv (splitEquiv hpr).symm _ _ fun pair => by
        simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hprod : ∏ k : Fin r, M (joinFun hpr z w k) (joinFun hpr x y k) =
          (∏ j : Fin p, M (z j) (x j)) * ∏ i : Fin (r - p), M (w i) (y i) := by
        rw [← Equiv.prod_comp (blockEquiv hpr), Fintype.prod_sum_type]
        simp [joinFun]
      rw [hprod]
      ring
    rw [hsum, sum_mul_eps_eq_det]
  calc tensorMat (fun _ : Fin (r - p) => M) * hodgeMat p r hpr
      = tensorMat (fun _ : Fin (r - p) => M) * hodgeMat p r hpr *
          (tensorMat (fun _ : Fin p => Mᵀ) * tensorMat (fun _ : Fin p => M.map star)) := by
        rw [tensorMat_mul]
        have h2 : Mᵀ * M.map star = 1 := by
          have := mul_eq_one_comm.1 hU_mul; exact this
        simp_rw [h2]
        rw [tensorMat_one, Matrix.mul_one]
    _ = (tensorMat (fun _ : Fin (r - p) => M) * hodgeMat p r hpr *
          tensorMat (fun _ : Fin p => Mᵀ)) * tensorMat (fun _ : Fin p => M.map star) := by
        simp only [Matrix.mul_assoc]
    _ = M.det • (hodgeMat p r hpr * tensorMat (fun _ : Fin p => M.map star)) := by
        rw [hkey, Matrix.smul_mul]

private theorem permTensorMat_mul_hodgeMat (p r : ℕ) (hpr : p ≤ r) (τ : Perm (Fin (r - p))) :
    permTensorMat τ * hodgeMat p r hpr = ((Perm.sign τ : ℤ) : ℂ) • hodgeMat p r hpr := by
  ext w z
  change ∑ x : Fin (r - p) → Fin r, permTensorMat τ w x * hodgeMat p r hpr x z =
    ((Perm.sign τ : ℤ) : ℂ) * hodgeMat p r hpr w z
  simp only [permTensorMat_apply, hodgeMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hcomp : joinFun hpr z (w ∘ ⇑τ) = joinFun hpr z w ∘ ⇑(blockPerm hpr 1 τ) := by
    funext x
    simp only [joinFun, Function.comp_apply, blockPerm, Equiv.permCongr_apply]
    cases (blockEquiv hpr).symm x with
    | inl i => simp
    | inr j => simp
  rw [hcomp, eps_comp_perm]
  simp [blockPerm, Perm.sign_permCongr]

private theorem hodgeMat_mul_permTensorMat (p r : ℕ) (hpr : p ≤ r) (σ : Perm (Fin p)) :
    hodgeMat p r hpr * permTensorMat σ = ((Perm.sign σ : ℤ) : ℂ) • hodgeMat p r hpr := by
  ext w z
  change ∑ x : Fin p → Fin r, hodgeMat p r hpr w x * permTensorMat σ x z =
    ((Perm.sign σ : ℤ) : ℂ) * hodgeMat p r hpr w z
  simp only [permTensorMat_apply, hodgeMat, mul_ite, mul_one, mul_zero]
  have hiff : ∀ x : Fin p → Fin r, (z = x ∘ ⇑σ) ↔ (x = z ∘ ⇑σ⁻¹) := fun x =>
    ⟨fun h => by funext i; simp [h], fun h => by funext i; simp [h]⟩
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (z ∘ ⇑σ⁻¹), ite_eq_left (Finset.mem_univ _)]
  have hcomp : joinFun hpr (z ∘ ⇑σ⁻¹) w = joinFun hpr z w ∘ ⇑(blockPerm hpr σ⁻¹ 1) := by
    funext x
    simp only [joinFun, Function.comp_apply, blockPerm, Equiv.permCongr_apply]
    cases (blockEquiv hpr).symm x with
    | inl i => simp
    | inr j => simp
  rw [hcomp, eps_comp_perm]
  simp [blockPerm, Perm.sign_permCongr, Perm.sign_inv]

/-- Determinant-twist embedding `(ℂ^r)^{⊗ a} → (ℂ^r)^{⊗ (a + r)}`: `x ↦ x ⊗ eps_r`. -/
private noncomputable def detMat (a r : ℕ) :
    Matrix (Fin (a + r) → Fin r) (Fin a → Fin r) ℂ :=
  fun f x =>
    if (splitFun (Nat.le_add_right a r) f).1 = x then
      eps r ((splitFun (Nat.le_add_right a r) f).2 ∘ finCongr (Nat.add_sub_cancel_left a r).symm)
    else 0

private theorem detMat_conjTranspose_mul (a r : ℕ) :
    (detMat a r)ᴴ * detMat a r = (r.factorial : ℂ) • (1 : Matrix (Fin a → Fin r) (Fin a →
      Fin r) ℂ) := by
  have har : a ≤ a + r := Nat.le_add_right a r
  let eR : Fin (a + r - a) ≃ Fin r := finCongr (Nat.add_sub_cancel_left a r)
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, detMat, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [← Fintype.sum_equiv (splitEquiv har).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
  rw [Fintype.sum_prod_type]
  simp only [apply_ite star, star_eps, star_zero]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp only [ite_true]
      rw [Fintype.sum_equiv (eR.arrowCongr (Equiv.refl _)) _ (fun u : Fin r → Fin r => eps r u *
        eps r u)
        fun u => by rfl]
      have hterm : ∀ u : Fin r → Fin r, eps r u * eps r u =
        if Function.Bijective u then 1 else 0 := by
        intro u; unfold eps; split_ifs with hb
        · rcases Int.units_eq_one_or (Perm.sign (Equiv.ofBijective u hb)) with h | h <;> simp [h]
        · ring
      simp_rw [hterm]
      rw [Finset.sum_boole, mul_one]
      have hcard : (Finset.univ.filter fun u : Fin r → Fin r => Function.Bijective u).card =
        r.factorial := by
        have hfac : r.factorial = (Finset.univ : Finset (Perm (Fin r))).card := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rw [hfac]
        symm
        refine Finset.card_bij (fun σ : Perm (Fin r) => fun _ => (σ : Fin r → Fin r))
          (fun σ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩)
          (fun _ _ _ _ h => Equiv.ext (congrFun h))
          (fun u hu => ⟨Equiv.ofBijective u (Finset.mem_filter.1 hu).2, Finset.mem_univ _, rfl⟩)
      exact_mod_cast hcard
    · intro x' _ hx'; simp [hx']
    · intro h; exact absurd (Finset.mem_univ x) h
  · simp only [hxy, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : x' = x
    · subst h1; simp [hxy]
    · simp [h1]

private theorem tensorMat_mul_detMat (a r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * detMat a r =
      (U : Matrix (Fin r) (Fin r) ℂ).det •
        (detMat a r * tensorMat (fun _ : Fin a => (U : Matrix (Fin r) (Fin r) ℂ))) := by
  have har : a ≤ a + r := Nat.le_add_right a r
  let eR : Fin (a + r - a) ≃ Fin r := finCongr (Nat.add_sub_cancel_left a r)
  set M : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ)
  ext f x
  rw [← kronMat_tensorMat har M]
  simp only [Matrix.mul_apply, kronMat, detMat, Matrix.smul_apply, smul_eq_mul]
  rw [← Fintype.sum_equiv (splitEquiv har).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    rw [Finset.sum_eq_single (splitFun har f).1]
    · simp only [ite_true]
      have hsum : ∑ u : Fin (a + r - a) → Fin r,
          tensorMat (fun _ : Fin a => M) (splitFun har f).1 x *
            tensorMat (fun _ : Fin (a + r - a) => M) (splitFun har f).2 u *
            eps r (u ∘ finCongr (Nat.add_sub_cancel_left a r).symm) =
          tensorMat (fun _ : Fin a => M) (splitFun har f).1 x *
            ∑ v : Fin r → Fin r, (∏ i : Fin r, M (((splitFun har f).2 ∘ eR.symm) i) (v i)) *
              eps r v := by
        rw [Finset.mul_sum]
        rw [← Fintype.sum_equiv (eR.arrowCongr (Equiv.refl _)) _ _ fun v => ?_]
        have hv : (eR.arrowCongr (Equiv.refl _)) v = v ∘ eR.symm := rfl
        have hprod : ∏ i : Fin (a + r - a), M ((splitFun har f).2 i) (v i) =
            ∏ j : Fin r, M (((splitFun har f).2 ∘ eR.symm) j) ((v ∘ eR.symm) j) :=
          (Equiv.prod_comp eR.symm _).symm
        simp only [tensorMat, mul_assoc]
        congr 1
        rw [hprod, ← hv]
        rfl
      rw [hsum, sum_mul_eps_eq_det]
      have heR_symm : (finCongr (Nat.add_sub_cancel_left a r).symm : Fin r → Fin (a + r - a)) =
        eR.symm := rfl
      rw [heR_symm]
      ring
    · intro x' _ hx'; simp [hx'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hx'; simp [hx']
  · intro h; exact absurd (Finset.mem_univ x) h

private theorem kronMat_colPart_mul_detMat (a r : ℕ) :
    kronMat (Nat.le_add_right a r) (1 : Matrix (Fin a → Fin r) (Fin a → Fin r) ℂ)
        (centralProj (d := r) (colPart (a + r - a))) * detMat a r = detMat a r := by
  have har : a ≤ a + r := Nat.le_add_right a r
  let eR : Fin (a + r - a) ≃ Fin r := finCongr (Nat.add_sub_cancel_left a r)
  ext f x
  simp only [Matrix.mul_apply, kronMat, Matrix.one_apply, detMat, centralProj_eq_sum,
    Matrix.sum_apply, Matrix.smul_apply, permTensorMat_apply, spechtChar_colPart, map_one,
    Units.val_one, Int.cast_one, one_div, smul_eq_mul]
  rw [← Fintype.sum_equiv (splitEquiv har).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, splitFun_joinFun]; rfl]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (splitFun har f).1]
  · simp only [ite_true, one_mul]
    by_cases hfx : (splitFun har f).1 = x
    · simp only [hfx, ite_true]
      simp_rw [Finset.sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ σ : Perm (Fin (a + r - a)),
          ∑ u : Fin (a + r - a) → Fin r,
            (if u = (splitFun har f).2 ∘ ⇑σ then
              ((a + r - a).factorial : ℂ)⁻¹ * ((Perm.sign σ : ℤ) : ℂ) *
                eps r (u ∘ finCongr (Nat.add_sub_cancel_left a r).symm)
            else 0) =
          ((a + r - a).factorial : ℂ)⁻¹ *
            eps r ((splitFun har f).2 ∘ finCongr (Nat.add_sub_cancel_left a r).symm) := by
        intro σ
        rw [Finset.sum_ite_eq' Finset.univ ((splitFun har f).2 ∘ ⇑σ),
          ite_eq_left (Finset.mem_univ _)]
        have hcomp : ((splitFun har f).2 ∘ ⇑σ) ∘ finCongr (Nat.add_sub_cancel_left a r).symm =
            ((splitFun har f).2 ∘ finCongr (Nat.add_sub_cancel_left a r).symm) ∘ ⇑(eR.permCongr
              σ) := by
          funext i; simp [eR, Equiv.permCongr_apply]
        rw [hcomp, eps_comp_perm, Perm.sign_permCongr]
        have hsq : ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
        linear_combination ((a + r - a).factorial : ℂ)⁻¹ *
          eps r ((splitFun har f).2 ∘ finCongr (Nat.add_sub_cancel_left a r).symm) * hsq
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]
    · rw [ite_eq_right hfx, Finset.sum_eq_zero]
      intro u _
      rw [ite_eq_right hfx, mul_zero]
  · intro x' _ hx'; simp [hx'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! #### Schur's lemma on tensor space -/

/-- A PSD matrix with trace `0` is `0`. -/
private theorem eq_zero_of_posSemidef_trace_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : Matrix.trace A = 0) : A = 0 := by
  classical
  have hdiag : ∀ i, A i i = 0 := by
    have hnn : ∀ i, 0 ≤ (A i i).re := fun i => by
      have h := hA.dotProduct_mulVec_nonneg (Pi.single i 1)
      have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
        simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
      rw [heq] at h
      exact (Complex.nonneg_iff.1 h).1
    have him : ∀ i, (A i i).im = 0 := fun i => by
      have h := hA.dotProduct_mulVec_nonneg (Pi.single i 1)
      have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
        simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
      rw [heq] at h
      exact ((Complex.nonneg_iff.1 h).2).symm
    have hsum : ∑ i, (A i i).re = 0 := by
      have := congrArg Complex.re htr
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
    intro i
    have hre : (A i i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 hsum i (Finset.mem_univ i)
    exact Complex.ext hre (him i)
  ext i j
  -- For any `t : ℂ`, `0 ≤ ⟨e_i + t e_j, A (e_i + t e_j)⟩ = 2 Re(t A_{i,j})`
  have hquad : ∀ t : ℂ, 0 ≤ t * A i j + star t * star (A i j) := by
    intro t
    set v : ι → ℂ := Pi.single i 1 + t • Pi.single j 1
    have hpos := hA.dotProduct_mulVec_nonneg v
    have hexp : star v ⬝ᵥ (A *ᵥ v) = t * A i j + star t * star (A i j) := by
      have hji : A j i = star (A i j) := by
        have := congrFun (congrFun hA.isHermitian.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      simp only [v, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, Matrix.mulVec_single,
        MulOpposite.op_one, one_smul, smul_eq_mul]
      have h1 : ∀ a b : ι, star (Pi.single a (1 : ℂ)) ⬝ᵥ A.col b = A a b := fun a b => by
        simp [dotProduct, Pi.single_apply, Matrix.col_apply]
      rw [h1 i i, h1 i j, h1 j i, h1 j j, hdiag i, hdiag j, hji]
      ring
    rwa [hexp] at hpos
  have h1 := (Complex.nonneg_iff.1 (hquad (-star (A i j)))).1
  have h2 : (-star (A i j) * A i j + star (-star (A i j)) * star (A i j)).re =
      -2 * ‖A i j‖ ^ 2 := by
    simp only [star_neg, star_star, neg_mul, Complex.add_re, Complex.neg_re]
    rw [Complex.star_def, mul_comm (starRingEnd ℂ (A i j)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    ring
  rw [h2] at h1
  have hnorm : ‖A i j‖ = 0 := by nlinarith [sq_nonneg ‖A i j‖]
  exact norm_eq_zero.1 hnorm

/-- If no bounded semistandard tableau of shape `p` has weight `w`, then `Z_p * weightProj w =
0`. -/
private theorem centralProj_mul_weightProj_eq_zero_of_no_ssyt {N d : ℕ} (p : Nat.Partition N)
    (w : Fin d → ℕ)
    (hno : ∀ T : ssytBounded (YoungDiagram.ofPartition p) d, T.labelCount ≠ w) :
    centralProj (d := d) p * weightProj w = 0 := by
  have hcomm : centralProj (d := d) p * weightProj w = weightProj w * centralProj (d := d) p := by
    rw [centralProj]
    exact tensorAction_mul_weightProj_comm (centralIdempotent p) w
  have hpsd : (centralProj (d := d) p * weightProj w).PosSemidef := by
    have hmul : centralProj (d := d) p * weightProj w =
        (centralProj (d := d) p * weightProj w)ᴴ * (centralProj (d := d) p * weightProj w) := by
      have hwH : (weightProj (n := N) w)ᴴ = weightProj w := by
        ext f g; simp only [weightProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hfg : f = g
        · subst hfg; by_cases hfw : fillContent f = w <;> simp [hfw]
        · simp [hfg, Ne.symm hfg]
      rw [Matrix.conjTranspose_mul, hwH, (centralProj_isHermitian p).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (centralProj p), centralProj_mul_self, ← Matrix.mul_assoc, ← hcomm,
        Matrix.mul_assoc, weightProj_mul_self]
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine eq_zero_of_posSemidef_trace_eq_zero hpsd ?_
  have htr : Matrix.trace (centralProj (d := d) p * weightProj w) =
      spechtChar p 1 * Matrix.trace (youngWeightMat (d := d) p w) := by
    have hconj : ∀ g : Perm (Fin N),
        Matrix.trace (tensorAction (d := d) (MonoidAlgebra.single g (1 : ℂ) * youngSymmetrizer p *
          MonoidAlgebra.single g⁻¹ 1) * weightProj w) =
        Matrix.trace (tensorAction (d := d) (youngSymmetrizer p) * weightProj w) := by
      intro g
      rw [map_mul, map_mul, tensorAction_single, tensorAction_single, one_smul, one_smul]
      have hgw : permTensorMat (d := d) g⁻¹ * weightProj w = weightProj w * permTensorMat g⁻¹ := by
        simpa [tensorAction_single] using tensorAction_mul_weightProj_comm
          (d := d) (MonoidAlgebra.single g⁻¹ (1 : ℂ)) w
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hgw, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permTensorMat_mul,
        inv_mul_cancel, permTensorMat_one, Matrix.one_mul]
    rw [centralProj, centralIdempotent_eq_sum_conj, map_smul, map_sum, Matrix.smul_mul,
      Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
    simp_rw [hconj]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, youngWeightMat,
      youngIdempotent, map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    have hn : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
    field_simp
  rw [htr]
  by_cases hw : w ∈ fillWeights N d
  · rw [trace_youngWeightMat, rank_youngWeightMat_eq d p hw]
    have hempty : (Finset.univ.filter fun T : ssytBounded (YoungDiagram.ofPartition p) d =>
        T.labelCount = w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun T _ => hno T
    simp [hempty]
  · have hzero : weightProj (n := N) w = 0 := by
      ext f g
      simp only [weightProj, Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with h1 h2
      · exfalso; exact hw (h2 ▸ fillContent_mem_fillWeights f)
      · rfl
      · rfl
    rw [youngWeightMat, hzero, Matrix.mul_zero, Matrix.trace_zero, mul_zero]

/-- Polarization lemma: if `R` commutes with every `M^{⊗ N}` and kills `T(g) hwVec γ r` for all
`g ∈ S_N`, then `R * centralProj γ = 0`. -/
private theorem mul_centralProj_eq_zero_of_kill_hwVec {N r : ℕ} (γ : Nat.Partition N)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ r)
    (R : Matrix (Fin N → Fin r) (Fin N → Fin r) ℂ)
    (hRcomm : ∀ M : Matrix (Fin r) (Fin r) ℂ,
      tensorMat (fun _ : Fin N => M) * R = R * tensorMat (fun _ : Fin N => M))
    (hRkill : ∀ g : Perm (Fin N), R *ᵥ (permTensorMat g *ᵥ hwVec γ r hcol) = 0) :
    R * centralProj (d := r) γ = 0 := by
  set E := tensorAction (d := r) (youngIdempotent γ)
  set f0 := hwFill γ r hcol
  set e : (Fin N → Fin r) → ℂ := Pi.single f0 1
  have hcol_e : ∀ (A : Matrix (Fin N → Fin r) (Fin N → Fin r) ℂ) (f : Fin N → Fin r),
      (A *ᵥ e) f = A f f0 := fun A f => by simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hv0 : hwVec γ r hcol = E *ᵥ e := funext fun f => by rw [hcol_e]; rfl
  have hstep : ∀ g : Perm (Fin N), R * permTensorMat (d := r) g * E = 0 := by
    intro g
    have hN : ∀ f (M : Matrix (Fin r) (Fin r) ℂ),
        ∑ h, (R * permTensorMat (d := r) g * E) f h * tensorMat (fun _ : Fin N => M) h f0 = 0 := by
      intro f M
      set X := tensorMat (fun _ : Fin N => M)
      have h1 : ∑ h, (R * permTensorMat (d := r) g * E) f h * X h f0 =
          ((R * permTensorMat (d := r) g * E * X) *ᵥ e) f := by
        rw [hcol_e, Matrix.mul_apply]
      have h2 : (R * permTensorMat g * E * X) *ᵥ e = 0 := by
        have hEX : E * X = X * E := tensorAction_mul_tensorMat _ M
        have hgX : permTensorMat g * X = X * permTensorMat g := permTensorMat_mul_tensorMat g M
        calc (R * permTensorMat g * E * X) *ᵥ e
            = (R * permTensorMat g * (X * E)) *ᵥ e := by rw [Matrix.mul_assoc _ E X, hEX]
          _ = (R * (X * permTensorMat g) * E) *ᵥ e := by
              rw [← Matrix.mul_assoc, Matrix.mul_assoc R, hgX, ← Matrix.mul_assoc]
          _ = ((X * R) * permTensorMat g * E) *ᵥ e := by rw [← Matrix.mul_assoc R, ← hRcomm M]
          _ = X *ᵥ (R *ᵥ (permTensorMat g *ᵥ (E *ᵥ e))) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = 0 := by rw [← hv0, hRkill g, Matrix.mulVec_zero]
      rw [h1, h2, Pi.zero_apply]
    have hNA := mul_tensorAction_rowSym_eq_zero γ hcol (R * permTensorMat g * E) hN
    rw [Matrix.mul_assoc, tensorAction_youngIdempotent_mul_rowSym, Matrix.mul_smul] at hNA
    have hcard : ((YoungTab.rowStab (tabCell γ)).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (YoungTab.one_mem_rowStab _))
    exact (smul_eq_zero.1 hNA).resolve_left hcard
  rw [centralProj, centralIdempotent_eq_sum_conj, map_smul, map_sum, Matrix.mul_smul,
    Matrix.mul_sum]
  rw [Finset.sum_eq_zero, smul_zero]
  intro g _
  rw [map_mul, map_mul, tensorAction_single, tensorAction_single, one_smul, one_smul]
  have h1 : R * permTensorMat g * tensorAction (d := r) (youngSymmetrizer γ) = 0 := by
    have := hstep g
    rw [show E = (spechtChar γ 1 / (N.factorial : ℂ)) • tensorAction (d :=
      r) (youngSymmetrizer γ) by
      rw [show E = tensorAction (youngIdempotent γ) from rfl, youngIdempotent, map_smul],
      Matrix.mul_smul] at this
    exact (smul_eq_zero.1 this).resolve_left
      (div_ne_zero (spechtChar_one_ne_zero' γ) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul]

/-- **Schur orthogonality on tensor space (Lemma 4A)**: if `γ ≠ γ'` and `F` commutes with every
`U^{⊗ N}` while satisfying `Z_γ F = F` and `F Z_{γ'} = F`, then `F = 0`. -/
private theorem eq_zero_of_comm_unitary_centralProj_ne {N r : ℕ} {γ γ' : Nat.Partition N}
    (hne : γ ≠ γ') (F : Matrix (Fin N → Fin r) (Fin N → Fin r) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin r) (Fin r) ℂ)) * F =
        F * tensorMat (fun _ : Fin N => (U : Matrix (Fin r) (Fin r) ℂ)))
    (hL : centralProj (d := r) γ * F = F) (hR : F * centralProj (d := r) γ' = F) :
    F = 0 := by
  by_cases hcol1 : (YoungDiagram.ofPartition γ).colLen 0 ≤ r
  swap
  · rw [← hL, centralProj_eq_zero_of_lt_colLen γ (by omega), Matrix.zero_mul]
  by_cases hcol2 : (YoungDiagram.ofPartition γ').colLen 0 ≤ r
  swap
  · rw [← hR, centralProj_eq_zero_of_lt_colLen γ' (by omega), Matrix.mul_zero]
  -- Helper proving `G = 0` when `Z_α G = G = G Z_β` and `α` has strictly fewer boxes in rows
  -- `≤ k` than `β`
  have hlex : ∀ (α β : Nat.Partition N) (hα : (YoungDiagram.ofPartition α).colLen 0 ≤ r)
      (hβ : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
      (G : Matrix (Fin N → Fin r) (Fin N → Fin r) ℂ),
      (∀ U : Matrix.unitaryGroup (Fin r) ℂ,
        tensorMat (fun _ : Fin N => (U : Matrix (Fin r) (Fin r) ℂ)) * G =
          G * tensorMat (fun _ : Fin N => (U : Matrix (Fin r) (Fin r) ℂ))) →
      centralProj (d := r) α * G = G → G * centralProj (d := r) β = G →
      (∃ k < r, ∑ i ∈ Finset.range (k + 1), (YoungDiagram.ofPartition α).rowLen i <
        ∑ i ∈ Finset.range (k + 1), (YoungDiagram.ofPartition β).rowLen i) →
      G = 0 := by
    intro α β hα hβ G hGc hGL hGR ⟨k, hkr, hklt⟩
    set wβ := fillContent (hwFill β r hβ)
    -- No SSYT of shape `α` can have weight `wβ`
    have hno : ∀ T : ssytBounded (YoungDiagram.ofPartition α) r, T.labelCount ≠ wβ := by
      intro T hT
      have hsum_le : ∑ i : Fin (k + 1), T.labelCount ⟨i.val, by omega⟩ ≤
          ∑ i : Fin (k + 1), (YoungDiagram.ofPartition α).rowLen i.val := by
        have h1 : ∑ i : Fin (k + 1), T.labelCount ⟨i.val, by omega⟩ =
            ((YoungDiagram.ofPartition α).cells.filter fun c =>
              (T.val c.1 c.2) ≤ k).card := by
          trans ∑ i : Fin (k + 1),
              ((YoungDiagram.ofPartition α).cells.filter fun c => T.val c.1 c.2 = i.val).card
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [ssytBounded.labelCount, ssytBounded.label]
            refine Finset.card_bij (fun c _ => c.val)
              (fun c hc => Finset.mem_filter.2 ⟨c.property, by
                have := congrArg Fin.val (Finset.mem_filter.1 hc).2; simpa using this⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun c hc => ⟨⟨c, (Finset.mem_filter.1 hc).1⟩, Finset.mem_filter.2
                ⟨Finset.mem_univ _, Fin.ext (Finset.mem_filter.1 hc).2⟩, rfl⟩)
          · rw [← Finset.card_biUnion]
            · congr 1; ext c
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨i, hc, hci⟩ => ⟨hc, by omega⟩,
                fun ⟨hc, hle⟩ => ⟨⟨T.val c.1 c.2, by omega⟩, hc, rfl⟩⟩
            · intro i _ j _ hij
              exact Finset.disjoint_left.2 fun c hci hcj =>
                hij (Fin.ext ((Finset.mem_filter.1 hci).2.symm.trans (Finset.mem_filter.1 hcj).2))
        have h2 : ∑ i : Fin (k + 1), (YoungDiagram.ofPartition α).rowLen i.val =
            ((YoungDiagram.ofPartition α).cells.filter fun c => c.1 ≤ k).card := by
          trans ∑ i : Fin (k + 1),
              ((YoungDiagram.ofPartition α).cells.filter fun c => c.1 = i.val).card
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [YoungDiagram.rowLen_eq_card]; rfl
          · rw [← Finset.card_biUnion]
            · congr 1; ext c
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨i, hc, hci⟩ => ⟨hc, by omega⟩,
                fun ⟨hc, hle⟩ => ⟨⟨c.1, by omega⟩, hc, rfl⟩⟩
            · intro i _ j _ hij
              exact Finset.disjoint_left.2 fun c hci hcj =>
                hij (Fin.ext ((Finset.mem_filter.1 hci).2.symm.trans (Finset.mem_filter.1 hcj).2))
        rw [h1, h2]
        refine Finset.card_le_card fun c hc => ?_
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, le_trans (ssyt_row_le_entry T.val ((YoungDiagram.mem_cells _).1 hc.1)) hc.2⟩
      have hwβ_eq : ∀ i : Fin r, wβ i = (YoungDiagram.ofPartition β).rowLen i.val := by
        intro i
        rw [show wβ = (ssytBounded.highestWeight hβ).labelCount from fillContent_hwFill β r hβ]
        simp only [ssytBounded.labelCount, ssytBounded.label, ssytBounded.highestWeight,
          YoungDiagram.rowLen_eq_card, YoungDiagram.row]
        refine Finset.card_bij (fun c _ => c.val)
          (fun c hc => Finset.mem_filter.2 ⟨c.property, by
            have := congrArg Fin.val (Finset.mem_filter.1 hc).2
            simp only [SemistandardYoungTableau.highestWeight_apply,
              (YoungDiagram.mem_cells _).1 c.property, ite_true] at this
            exact this⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun c hc => ⟨⟨c, (Finset.mem_filter.1 hc).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Fin.ext (by
              simp only [SemistandardYoungTableau.highestWeight_apply,
                (YoungDiagram.mem_cells _).1 (Finset.mem_filter.1 hc).1, ite_true]
              exact (Finset.mem_filter.1 hc).2)⟩, rfl⟩)
      have hsum_eq : ∑ i : Fin (k + 1), T.labelCount ⟨i.val, by omega⟩ =
          ∑ i : Fin (k + 1), (YoungDiagram.ofPartition β).rowLen i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hT, hwβ_eq]
      rw [Fin.sum_univ_eq_sum_range
        (f := fun i => (YoungDiagram.ofPartition α).rowLen i)] at hsum_le
      rw [Fin.sum_univ_eq_sum_range
        (f := fun i => (YoungDiagram.ofPartition β).rowLen i)] at hsum_eq
      omega
    have hZαw : centralProj (d := r) α * weightProj wβ = 0 :=
      centralProj_mul_weightProj_eq_zero_of_no_ssyt α wβ hno
    have hGM : ∀ M : Matrix (Fin r) (Fin r) ℂ,
        tensorMat (fun _ : Fin N => M) * G = G * tensorMat (fun _ : Fin N => M) :=
      tensorMat_mul_comm_of_unitary G hGc
    have hGw : G * weightProj wβ = weightProj wβ * G :=
      mul_weightProj_comm_of_tensorMat G hGM wβ
    have hkill : ∀ g : Perm (Fin N), G *ᵥ (permTensorMat g *ᵥ hwVec β r hβ) = 0 := by
      intro g
      have hPiv : weightProj wβ *ᵥ hwVec β r hβ = hwVec β r hβ := by
        rw [← youngWeightMat_mulVec_single_hwFill β r hβ, youngWeightMat, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, ← tensorAction_mul_weightProj_comm, Matrix.mul_assoc,
          weightProj_mul_self]
      have hgw : permTensorMat (d := r) g * weightProj wβ = weightProj wβ * permTensorMat g := by
        simpa [tensorAction_single] using tensorAction_mul_weightProj_comm
          (d := r) (MonoidAlgebra.single g (1 : ℂ)) wβ
      calc G *ᵥ (permTensorMat g *ᵥ hwVec β r hβ)
          = (G * permTensorMat g * weightProj wβ) *ᵥ hwVec β r hβ := by
            rw [← Matrix.mulVec_mulVec, hPiv, Matrix.mulVec_mulVec]
        _ = (centralProj (d := r) α * weightProj wβ * G * permTensorMat g) *ᵥ hwVec β r hβ := by
            congr 1
            calc G * permTensorMat g * weightProj wβ
                = centralProj (d := r) α * G * (permTensorMat g * weightProj wβ) := by
                  rw [hGL, Matrix.mul_assoc]
              _ = centralProj (d := r) α * (G * weightProj wβ) * permTensorMat g := by
                  rw [hgw]; simp only [Matrix.mul_assoc]
              _ = centralProj (d := r) α * weightProj wβ * G * permTensorMat g := by
                  rw [hGw]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZαw, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mulVec]
    rw [← hGR]
    exact mul_centralProj_eq_zero_of_kill_hwVec β hβ G hGM hkill
  -- Find the first row `k < r` where `γ` and `γ'` differ
  have hex : ∃ k < r, (YoungDiagram.ofPartition γ).rowLen k ≠
    (YoungDiagram.ofPartition γ').rowLen k := by
    by_contra hall
    push Not at hall
    apply hne
    apply ofPartition_injective
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen]
    by_cases hir : i < r
    · rw [hall i hir]
    · have h1 : (YoungDiagram.ofPartition γ).rowLen i = 0 := by
        by_contra h0
        have := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.ofPartition γ).up_left_mem
          le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)))
        omega
      have h2 : (YoungDiagram.ofPartition γ').rowLen i = 0 := by
        by_contra h0
        have := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.ofPartition γ').up_left_mem
          le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)))
        omega
      rw [h1, h2]
  classical
  set k := Nat.find hex with hk_def
  have hk_spec : k < r ∧ (YoungDiagram.ofPartition γ).rowLen k ≠
      (YoungDiagram.ofPartition γ').rowLen k := Nat.find_spec hex
  have hk_min : ∀ i < k, (YoungDiagram.ofPartition γ).rowLen i =
    (YoungDiagram.ofPartition γ').rowLen i := by
    intro i hi
    by_contra hne_i
    exact Nat.find_min hex hi ⟨lt_trans hi hk_spec.1, hne_i⟩
  have hpref : ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition γ).rowLen i =
      ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition γ').rowLen i :=
    Finset.sum_congr rfl fun i hi => hk_min i (Finset.mem_range.1 hi)
  rcases lt_or_gt_of_ne hk_spec.2 with hlt | hgt
  · exact hlex γ γ' hcol1 hcol2 F hcomm hL hR
      ⟨k, hk_spec.1, by rw [Finset.sum_range_succ, Finset.sum_range_succ, hpref]; omega⟩
  · have hFH : Fᴴ = 0 := by
      refine hlex γ' γ hcol2 hcol1 Fᴴ (fun U => ?_) ?_ ?_
        ⟨k, hk_spec.1, by rw [Finset.sum_range_succ, Finset.sum_range_succ, hpref]; omega⟩
      · have h1 := congrArg Matrix.conjTranspose (hcomm U⁻¹)
        simp only [Matrix.conjTranspose_mul, ← tensorMat_conjTranspose] at h1
        have hUinv : ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᴴ =
            (U : Matrix (Fin r) (Fin r) ℂ) := by
          change (star (U : Matrix (Fin r) (Fin r) ℂ))ᴴ = (U : Matrix (Fin r) (Fin r) ℂ)
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        rw [show (fun _ : Fin N => ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r)
          (Fin r) ℂ)ᴴ) =
            (fun _ : Fin N => (U : Matrix (Fin r) (Fin r) ℂ)) from funext fun _ => hUinv] at h1
        exact h1.symm
      · calc centralProj (d := r) γ' * Fᴴ = (F * centralProj (d := r) γ')ᴴ := by
              rw [Matrix.conjTranspose_mul, (centralProj_isHermitian γ').eq]
          _ = Fᴴ := by rw [hR]
      · calc Fᴴ * centralProj (d := r) γ = (centralProj (d := r) γ * F)ᴴ := by
              rw [Matrix.conjTranspose_mul, (centralProj_isHermitian γ).eq]
          _ = Fᴴ := by rw [hL]
    rw [← Matrix.conjTranspose_conjTranspose F, hFH, Matrix.conjTranspose_zero]

/-- Trace of a commuting operator restricted to the range of an idempotent matrix `Q` equals
`Matrix.trace (A * Q)`. -/
private theorem trace_restrict_range_of_idem {ι : Type*} [Fintype ι]
    {Q A : Matrix ι ι ℂ} (hQ : Q * Q = Q) (hAQ : A * Q = Q * A) :
    LinearMap.trace ℂ (LinearMap.range Q.mulVecLin)
      (A.mulVecLin.restrict fun x hx => by
        rcases hx with ⟨y, rfl⟩
        exact ⟨A *ᵥ y, by
          change Q *ᵥ (A *ᵥ y) = A *ᵥ (Q *ᵥ y)
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAQ]⟩) =
      Matrix.trace (A * Q) := by
  classical
  set W := LinearMap.range Q.mulVecLin
  set W' := LinearMap.ker Q.mulVecLin
  have hcompl : IsCompl W W' := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxW hxW'
      rcases hxW with ⟨y, rfl⟩
      have h0 : Q *ᵥ (Q *ᵥ y) = 0 := hxW'
      rwa [Matrix.mulVec_mulVec, hQ] at h0
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨Q *ᵥ x, ⟨x, rfl⟩, x - Q *ᵥ x, ?_, by abel⟩
      change Q *ᵥ (x - Q *ᵥ x) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ, sub_self]
  let e : (ι → ℂ) ≃ₗ[ℂ] W × W' := (Submodule.prodEquivOfIsCompl W W' hcompl).symm
  let fW : W →ₗ[ℂ] W := A.mulVecLin.restrict fun x hx => by
    rcases hx with ⟨y, rfl⟩
    exact ⟨A *ᵥ y, by
      change Q *ᵥ (A *ᵥ y) = A *ᵥ (Q *ᵥ y)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAQ]⟩
  have hconj : e.conj (A * Q).mulVecLin = LinearMap.prodMap fW (0 : W' →ₗ[ℂ] W') := by
    apply LinearMap.ext
    intro p
    rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hQx : Q *ᵥ x = x := by
      rcases hx with ⟨z, rfl⟩
      change Q *ᵥ (Q *ᵥ z) = Q *ᵥ z
      rw [Matrix.mulVec_mulVec, hQ]
    have hQy : Q *ᵥ y = 0 := hy
    have he1 : e.symm (⟨x, hx⟩, ⟨y, hy⟩) = x + y := rfl
    apply e.symm.injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, he1, LinearMap.prodMap_apply, LinearMap.zero_apply]
    change (A * Q) *ᵥ (x + y) = (A *ᵥ x) + 0
    rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQx, hQy,
      Matrix.mulVec_zero, add_zero]
  have htr1 : LinearMap.trace ℂ (ι → ℂ) (A * Q).mulVecLin =
      LinearMap.trace ℂ (W × W') (LinearMap.prodMap fW (0 : W' →ₗ[ℂ] W')) := by
    rw [← hconj, LinearMap.trace_conj']
  have htr2 : LinearMap.trace ℂ (W × W') (LinearMap.prodMap fW (0 : W' →ₗ[ℂ] W')) =
      LinearMap.trace ℂ W fW + LinearMap.trace ℂ W' (0 : W' →ₗ[ℂ] W') :=
    LinearMap.trace_prodMap' fW (0 : W' →ₗ[ℂ] W')
  rw [← Matrix.trace_mulVecLin_eq (A * Q), htr1, htr2, map_zero, add_zero]

/-- Trace of `T(g) Z_γ weightProj (hwFill γ r)` equals `χ^γ(g)`. -/
private theorem trace_permTensorMat_mul_centralProj_weightProj {N r : ℕ} (γ : Nat.Partition N)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ r) (g : Perm (Fin N)) :
    Matrix.trace (permTensorMat (d := r) g * centralProj (d := r) γ *
      weightProj (fillContent (hwFill γ r hcol))) = spechtChar γ g := by
  set w0 := fillContent (hwFill γ r hcol)
  set ψ : Perm (Fin N) → ℂ := fun h =>
    Matrix.trace (permTensorMat (d := r) h * centralProj (d := r) γ * weightProj w0)
  have hgw : ∀ h : Perm (Fin N),
      permTensorMat (d := r) h * weightProj w0 = weightProj w0 * permTensorMat h := fun h => by
    simpa [tensorAction_single] using tensorAction_mul_weightProj_comm
      (d := r) (MonoidAlgebra.single h (1 : ℂ)) w0
  have hZw : centralProj (d := r) γ * weightProj w0 = weightProj w0 * centralProj (d := r) γ := by
    rw [centralProj]; exact tensorAction_mul_weightProj_comm _ w0
  have hclass : ∀ σ τ : Perm (Fin N), ψ (τ * σ * τ⁻¹) = ψ σ := by
    intro σ τ
    simp only [ψ, permTensorMat_mul]
    have hZτ : permTensorMat (d := r) τ⁻¹ * centralProj (d := r) γ =
        centralProj (d := r) γ * permTensorMat τ⁻¹ := by
      rw [centralProj, ← one_smul ℂ (permTensorMat τ⁻¹), ← tensorAction_single, ← map_mul,
        ← map_mul, centralIdempotent_mul_comm]
    calc Matrix.trace (permTensorMat τ * permTensorMat σ * permTensorMat τ⁻¹ *
            centralProj γ * weightProj w0)
        = Matrix.trace (permTensorMat τ * (permTensorMat σ * centralProj γ *
            weightProj w0) * permTensorMat τ⁻¹) := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (permTensorMat τ⁻¹), hZτ, Matrix.mul_assoc (centralProj γ),
            hgw τ⁻¹]
      _ = Matrix.trace (permTensorMat σ * centralProj γ * weightProj w0) := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel,
            permTensorMat_one, Matrix.one_mul]
  rw [show Matrix.trace (permTensorMat (d := r) g * centralProj (d := r) γ * weightProj w0) =
    ψ g from rfl,
    classFun_eq_sum_spechtChar ψ hclass g]
  have hcoef : ∀ π : Nat.Partition N,
      (N.factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin N), ψ τ * spechtChar π τ⁻¹ =
        if π = γ then 1 else 0 := by
    intro π
    have hZπ : Matrix.trace (centralProj (d := r) π * centralProj (d := r) γ * weightProj w0) =
        spechtChar π 1 / (N.factorial : ℂ) * ∑ τ : Perm (Fin N), ψ τ * spechtChar π τ⁻¹ := by
      rw [centralProj_eq_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, spechtChar_inv]
      simp only [ψ]; ring
    have hfπ := spechtChar_one_ne_zero' π
    apply mul_left_cancel₀ hfπ
    have hlhs : spechtChar π 1 * ((N.factorial : ℂ)⁻¹ *
        ∑ τ : Perm (Fin N), ψ τ * spechtChar π τ⁻¹) =
        Matrix.trace (centralProj (d := r) π * centralProj (d := r) γ * weightProj w0) := by
      rw [hZπ]; ring
    rw [hlhs]
    by_cases hπ : π = γ
    · subst hπ
      rw [ite_eq_left rfl, mul_one, centralProj_mul_self]
      have hconj : ∀ h : Perm (Fin N),
          Matrix.trace (tensorAction (d := r) (MonoidAlgebra.single h (1 : ℂ) * youngSymmetrizer π *
            MonoidAlgebra.single h⁻¹ 1) * weightProj w0) =
          Matrix.trace (tensorAction (d := r) (youngSymmetrizer π) * weightProj w0) := by
        intro h
        rw [map_mul, map_mul, tensorAction_single, tensorAction_single, one_smul, one_smul,
          Matrix.mul_assoc, Matrix.mul_assoc, hgw h⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permTensorMat_mul,
          inv_mul_cancel, permTensorMat_one, Matrix.one_mul]
      rw [centralProj, centralIdempotent_eq_sum_conj, map_smul, map_sum, Matrix.smul_mul,
        Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
      simp_rw [hconj]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      have htr_yw : Matrix.trace (youngWeightMat (d := r) π w0) = 1 := by
        rw [trace_youngWeightMat, rank_youngWeightMat_hwFill π r hcol]; simp
      have htr_ys : Matrix.trace (tensorAction (d := r) (youngSymmetrizer π) * weightProj w0) =
          (N.factorial : ℂ) / spechtChar π 1 := by
        have h1 : (spechtChar π 1 / (N.factorial : ℂ)) *
            Matrix.trace (tensorAction (d := r) (youngSymmetrizer π) * weightProj w0) = 1 := by
          rw [← htr_yw, youngWeightMat, youngIdempotent, map_smul, Matrix.smul_mul,
            Matrix.trace_smul, smul_eq_mul]
        have hn : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
        field_simp at h1 ⊢
        linear_combination h1
      rw [htr_ys, smul_eq_mul, nsmul_eq_mul]
      have hn : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
      field_simp
    · rw [ite_eq_right hπ, mul_zero, centralProj_mul_of_ne hπ, Matrix.zero_mul, Matrix.trace_zero]
  simp_rw [hcoef]
  simp

private theorem kronMat_centralProj_colPart_eq_sum {N m r : ℕ}
    (hm : m ≤ N) (β : Nat.Partition m) :
    let k := N - m
    kronMat hm (centralProj (d := r) β) (centralProj (d := r) (colPart k)) =
      ∑ σ' : Perm (Fin m), ∑ τ' : Perm (Fin k),
        (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β σ' *
          ((k.factorial : ℂ)⁻¹ * ((Perm.sign τ' : ℤ) : ℂ))) •
          permTensorMat (d := r) (blockPerm hm σ' τ') := by
  intro k
  ext f g
  change (centralProj (d := r) β (splitFun hm f).1 (splitFun hm g).1) *
      (centralProj (d := r) (colPart k) (splitFun hm f).2 (splitFun hm g).2) = _
  rw [centralProj_eq_sum (d := r) β, centralProj_eq_sum (d := r) (colPart k)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, spechtChar_colPart,
    map_one, Units.val_one, Int.cast_one, one_div]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [← kronMat_permTensorMat hm σ' τ']
  simp only [kronMat]; ring

private theorem trace_blockPerm_mul_pieri_weightProj {N m r : ℕ} (hm : m ≤ N)
    (γ : Nat.Partition N) (hcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ r)
    (β : Nat.Partition m) (hlr : lrCoeff hm γ β (colPart (N - m)) = 1)
    (σ : Perm (Fin m)) (τ : Perm (Fin (N - m))) :
    let k := N - m
    let B := kronMat hm (centralProj (d := r) β) (centralProj (d := r) (colPart k))
    let Pγ := B * centralProj (d := r) γ
    let w0 := fillContent (hwFill γ r hcol)
    let Q := Pγ * weightProj w0
    Matrix.trace (permTensorMat (d := r) (blockPerm hm σ τ) * Q) =
      spechtChar β σ * ((Perm.sign τ : ℤ) : ℂ) := by
  intro k B Pγ w0 Q
  have hB_sum : B = ∑ σ' : Perm (Fin m), ∑ τ' : Perm (Fin k),
      (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β σ' *
        ((k.factorial : ℂ)⁻¹ * ((Perm.sign τ' : ℤ) : ℂ))) •
        permTensorMat (d := r) (blockPerm hm σ' τ') :=
    kronMat_centralProj_colPart_eq_sum hm β
  simp only [Q, Pγ, ← Matrix.mul_assoc]
  rw [hB_sum, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  have hstep : ∀ σ' : Perm (Fin m),
      Matrix.trace (permTensorMat (d := r) (blockPerm hm σ τ) *
        (∑ τ' : Perm (Fin k),
          (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β σ' *
            ((k.factorial : ℂ)⁻¹ * ((Perm.sign τ' : ℤ) : ℂ))) •
            permTensorMat (d := r) (blockPerm hm σ' τ')) *
        centralProj (d := r) γ * weightProj w0) =
      ∑ τ' : Perm (Fin k),
        (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β σ' *
          ((k.factorial : ℂ)⁻¹ * ((Perm.sign τ' : ℤ) : ℂ))) *
          spechtChar γ (blockPerm hm (σ * σ') (τ * τ')) := by
    intro σ'
    rw [Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hmul : blockPerm hm σ τ * blockPerm hm σ' τ' = blockPerm hm (σ * σ') (τ * τ') := by
      change blockHom hm (σ, τ) * blockHom hm (σ', τ') = blockHom hm (σ * σ', τ * τ')
      exact (map_mul _ _ _).symm
    rw [← permTensorMat_mul, hmul, trace_permTensorMat_mul_centralProj_weightProj γ hcol]
  simp_rw [hstep]
  -- Expand `χ^γ(blockPerm hm (σ * σ') (τ * τ'))` via `spechtChar_blockPerm_eq_sum` and
  -- orthogonality
  simp_rw [spechtChar_blockPerm_eq_sum hm γ]
  -- Reindex `(σ', τ') ↦ (σ⁻¹ * a, τ⁻¹ * b)`
  rw [Fintype.sum_equiv (Equiv.mulLeft σ) _
    (fun a : Perm (Fin m) => ∑ τ' : Perm (Fin k),
      (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
        ((k.factorial : ℂ)⁻¹ * ((Perm.sign τ' : ℤ) : ℂ))) *
        ∑ α : Nat.Partition m, ∑ η : Nat.Partition k,
          lrCoeff hm γ α η * spechtChar α a * spechtChar η (τ * τ')) fun σ' => by
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]; rfl]
  have hre : ∀ a : Perm (Fin m),
      ∑ τ' : Perm (Fin k),
        (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
          ((k.factorial : ℂ)⁻¹ * ((Perm.sign τ' : ℤ) : ℂ))) *
          ∑ α : Nat.Partition m, ∑ η : Nat.Partition k,
            lrCoeff hm γ α η * spechtChar α a * spechtChar η (τ * τ') =
      ∑ b : Perm (Fin k),
        (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
          ((k.factorial : ℂ)⁻¹ * ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ))) *
          ∑ α : Nat.Partition m, ∑ η : Nat.Partition k,
            lrCoeff hm γ α η * spechtChar α a * spechtChar η b := fun a =>
    Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun τ' => by simp
  have hre1 : ∑ a : Perm (Fin m), ∑ τ' : Perm (Fin k),
        (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
          ((k.factorial : ℂ)⁻¹ * ((Perm.sign τ' : ℤ) : ℂ))) *
          ∑ α : Nat.Partition m, ∑ η : Nat.Partition k,
            lrCoeff hm γ α η * spechtChar α a * spechtChar η (τ * τ') =
      ∑ a : Perm (Fin m), ∑ b : Perm (Fin k),
        (spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
          ((k.factorial : ℂ)⁻¹ * ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ))) *
          ∑ α : Nat.Partition m, ∑ η : Nat.Partition k,
            lrCoeff hm γ α η * spechtChar α a * spechtChar η b :=
    Finset.sum_congr rfl fun a _ => hre a
  rw [hre1]
  simp_rw [Finset.mul_sum]
  rw [sum_comm₄]
  refine (Finset.sum_eq_single β (fun α _ hα => ?_) (fun h => absurd
    (Finset.mem_univ β) h)).trans ?_
  · refine Finset.sum_eq_zero fun η _ => ?_
    -- `∑ a, χ^β(σ⁻¹ * a) χ^α(a) = 0` when `α ≠ β`
    have hzero : ∑ a : Perm (Fin m), spechtChar β (σ⁻¹ * a) * spechtChar α a = 0 := by
      have := congrArg (fun z : MonoidAlgebra ℂ (Perm (Fin m)) => z.coeff σ⁻¹)
        (centralIdempotent_mul_of_ne (p := β) (q := α) hα.symm)
      simp only [MonoidAlgebra.coeff_zero, _root_.zero_apply] at this
      rw [centralIdempotent, centralIdempotent, smul_mul_smul_comm,
        MonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, coeff_mul_fintype] at this
      have hne_c : (spechtChar β 1 / (m.factorial : ℂ)) *
        (spechtChar α 1 / (m.factorial : ℂ)) ≠ 0 :=
        mul_ne_zero (div_ne_zero (spechtChar_one_ne_zero' β) (Nat.cast_ne_zero.2
          (Nat.factorial_ne_zero m)))
          (div_ne_zero (spechtChar_one_ne_zero' α) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)))
      have hsum0 := (mul_eq_zero.1 this).resolve_left hne_c
      have hcoeff : ∀ (p : Nat.Partition m) (g : Perm (Fin m)),
          (∑ x : Perm (Fin m), spechtChar p x • MonoidAlgebra.single x (1 : ℂ)).coeff g =
            spechtChar p g := fun p g => by
        classical
        simp [MonoidAlgebra.coeff_sum, _root_.sum_apply,
          MonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp_rw [hcoeff] at hsum0
      rw [← hsum0]
      refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun a => ?_
      simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel,
        mul_one,
        spechtChar_inv]
    -- Factor the sum over `a` out
    have hfac : ∑ a : Perm (Fin m), ∑ b : Perm (Fin k),
        spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
          ((k.factorial : ℂ)⁻¹ * ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ)) *
          (lrCoeff hm γ α η * spechtChar α a * spechtChar η b) =
        (∑ a : Perm (Fin m), spechtChar β (σ⁻¹ * a) * spechtChar α a) *
        (∑ b : Perm (Fin k), spechtChar β 1 / (m.factorial : ℂ) *
          ((k.factorial : ℂ)⁻¹ * ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ)) *
          lrCoeff hm γ α η * spechtChar η b) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hfac, hzero, zero_mul]
  · -- `α = β`, now only `η = colPart k` survives
    refine (Finset.sum_eq_single (colPart k) (fun η _ hη => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · have hzero : ∑ b : Perm (Fin k), ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ) * spechtChar η b = 0 := by
        have h1 : ∑ b : Perm (Fin k), spechtChar (colPart k) b⁻¹ * spechtChar η b = 0 := by
          have := sum_spechtChar_mul_spechtChar_inv η (colPart k)
          rw [ite_eq_right hη] at this
          rw [← this]
          refine Finset.sum_congr rfl fun b _ => by rw [mul_comm]
        rw [← mul_zero ((Perm.sign τ⁻¹ : ℤ) : ℂ), ← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [spechtChar_colPart, Perm.sign_inv b, Perm.sign_mul, Units.val_mul, Int.cast_mul,
          mul_assoc]
      have hfac : ∑ a : Perm (Fin m), ∑ b : Perm (Fin k),
          spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
            ((k.factorial : ℂ)⁻¹ * ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ)) *
            (lrCoeff hm γ β η * spechtChar β a * spechtChar η b) =
          (∑ a : Perm (Fin m), spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
            lrCoeff hm γ β η * spechtChar β a) *
          (∑ b : Perm (Fin k), (k.factorial : ℂ)⁻¹ *
            (((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ) * spechtChar η b)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hfac, ← Finset.mul_sum, hzero, mul_zero, mul_zero]
    · -- `α = β`, `η = colPart k`: evaluate both sums!
      have hsum_m : spechtChar β 1 / (m.factorial : ℂ) *
          ∑ a : Perm (Fin m), spechtChar β (σ⁻¹ * a) * spechtChar β a = spechtChar β σ := by
        have := congrArg (fun z : MonoidAlgebra ℂ (Perm (Fin m)) => z.coeff σ⁻¹)
          (centralIdempotent_mul_self β)
        rw [centralIdempotent, smul_mul_smul_comm, MonoidAlgebra.coeff_smul_apply,
          MonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul, coeff_mul_fintype] at this
        have hcoeff : ∀ g : Perm (Fin m),
            (∑ x : Perm (Fin m), spechtChar β x • MonoidAlgebra.single x (1 : ℂ)).coeff g =
              spechtChar β g := fun g => by
          classical
          simp [MonoidAlgebra.coeff_sum, _root_.sum_apply,
            MonoidAlgebra.coeff_single, Finsupp.single_apply]
        simp_rw [hcoeff] at this
        have hne_c : spechtChar β 1 / (m.factorial : ℂ) ≠ 0 :=
          div_ne_zero (spechtChar_one_ne_zero' β) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))
        have h1 : spechtChar β 1 / (m.factorial : ℂ) *
            ∑ x : Perm (Fin m), spechtChar β x * spechtChar β (x⁻¹ * σ⁻¹) = spechtChar β σ⁻¹ :=
          mul_left_cancel₀ hne_c (by rw [← mul_assoc]; exact this)
        rw [spechtChar_inv] at h1
        rw [← h1]
        congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun a => ?_
        simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel,
          mul_one, spechtChar_inv]
      have hsum_k : (k.factorial : ℂ)⁻¹ *
          ∑ b : Perm (Fin k), ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ) * spechtChar (colPart k) b =
          ((Perm.sign τ : ℤ) : ℂ) := by
        have hterm : ∀ b : Perm (Fin k),
            ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ) * spechtChar (colPart k) b =
              ((Perm.sign τ : ℤ) : ℂ) := fun b => by
          rw [spechtChar_colPart, Perm.sign_mul, Perm.sign_inv, Units.val_mul, Int.cast_mul,
            mul_assoc]
          have hsq : ((Perm.sign b : ℤ) : ℂ) * ((Perm.sign b : ℤ) : ℂ) = 1 := by
            rcases Int.units_eq_one_or (Perm.sign b) with h | h <;> simp [h]
          rw [hsq, mul_one]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_mul]
      have hfac : ∑ a : Perm (Fin m), ∑ b : Perm (Fin k),
          spechtChar β 1 / (m.factorial : ℂ) * spechtChar β (σ⁻¹ * a) *
            ((k.factorial : ℂ)⁻¹ * ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ)) *
            (lrCoeff hm γ β (colPart k) * spechtChar β a * spechtChar (colPart k) b) =
          lrCoeff hm γ β (colPart k) *
          (spechtChar β 1 / (m.factorial : ℂ) *
            ∑ a : Perm (Fin m), spechtChar β (σ⁻¹ * a) * spechtChar β a) *
          ((k.factorial : ℂ)⁻¹ *
            ∑ b : Perm (Fin k), ((Perm.sign (τ⁻¹ * b) : ℤ) : ℂ) * spechtChar (colPart k) b) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hfac, hlr, one_mul, hsum_m, hsum_k]

private theorem finrank_intertwiningMap_of_specht_sign {m k : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (β : Nat.Partition m) (ρ : Representation ℂ (Perm (Fin m) × Perm (Fin k)) V)
    (hchar : ∀ (σ : Perm (Fin m)) (τ : Perm (Fin k)),
      ρ.character (σ, τ) = spechtChar β σ * ((Perm.sign τ : ℤ) : ℂ)) :
    Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
  have hcard : (Nat.card (Perm (Fin m) × Perm (Fin k)) : ℂ) =
      (m.factorial * k.factorial : ℂ) := by
    rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
    push_cast; rfl
  have : Invertible (Nat.card (Perm (Fin m) × Perm (Fin k)) : ℂ) :=
    invertibleOfNonzero (by
      rw [hcard]
      exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [hcard, Fintype.sum_prod_type] at h
  have hsum : ∑ σ : Perm (Fin m), ∑ τ : Perm (Fin k),
      ρ.character (σ, τ) * ρ.character (σ, τ)⁻¹ = (m.factorial * k.factorial : ℂ) := by
    have hinv_prod : ∀ (σ : Perm (Fin m)) (τ : Perm (Fin k)), (σ, τ)⁻¹ = (σ⁻¹, τ⁻¹) :=
      fun _ _ => rfl
    simp_rw [hinv_prod, hchar]
    have hfac : ∑ σ : Perm (Fin m), ∑ τ : Perm (Fin k),
        spechtChar β σ * ((Perm.sign τ : ℤ) : ℂ) *
          (spechtChar β σ⁻¹ * ((Perm.sign τ⁻¹ : ℤ) : ℂ)) =
        (∑ σ : Perm (Fin m), spechtChar β σ * spechtChar β σ⁻¹) *
        (∑ τ : Perm (Fin k), ((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign τ⁻¹ : ℤ) : ℂ)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
    rw [hfac, sum_spechtChar_mul_spechtChar_inv, ite_eq_left rfl]
    have hk_sum : ∑ τ : Perm (Fin k), ((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign τ⁻¹ : ℤ) : ℂ) =
        (k.factorial : ℂ) := by
      have ht : ∀ τ : Perm (Fin k), ((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign τ⁻¹ : ℤ) : ℂ) = 1 := by
        intro τ; rw [Perm.sign_inv]
        rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
      simp_rw [ht]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [hk_sum]
  rw [hsum, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))] at h
  exact_mod_cast h.symm

/-- **Schur's lemma on a multiplicity-one Pieri block (Lemma 4B)**: if `c^γ_{β, (1^{N-m})} = 1`,
then any operator supported on `P_γ = (Z_β ⊗ Z_{(1^{N-m})}) Z_γ` that commutes with `U^{⊗ N}` and
with `S_m × S_{N-m}` is a scalar multiple of `P_γ`. -/
private theorem eq_smul_of_comm_unitary_and_blockPerm {N m r : ℕ} (hm : m ≤ N)
    (γ : Nat.Partition N) (hcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ r)
    (β : Nat.Partition m) (hlr : lrCoeff hm γ β (colPart (N - m)) = 1)
    (X : Matrix (Fin N → Fin r) (Fin N → Fin r) ℂ)
    (hXL : (kronMat hm (centralProj (d := r) β) (centralProj (d := r) (colPart (N - m))) *
      centralProj (d := r) γ) * X = X)
    (hXR : X * (kronMat hm (centralProj (d := r) β) (centralProj (d := r) (colPart (N - m))) *
      centralProj (d := r) γ) = X)
    (hXU : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin r) (Fin r) ℂ)) * X =
        X * tensorMat (fun _ : Fin N => (U : Matrix (Fin r) (Fin r) ℂ)))
    (hXS : ∀ (σ : Perm (Fin m)) (τ : Perm (Fin (N - m))),
      permTensorMat (d := r) (blockPerm hm σ τ) * X =
        X * permTensorMat (d := r) (blockPerm hm σ τ)) :
    ∃ c : ℂ, X = c • (kronMat hm (centralProj (d := r) β) (centralProj (d := r) (colPart (N - m))) *
      centralProj (d := r) γ) := by
  set k := N - m
  set B : Matrix (Fin N → Fin r) (Fin N → Fin r) ℂ :=
    kronMat hm (centralProj (d := r) β) (centralProj (d := r) (colPart k))
  set Pγ : Matrix (Fin N → Fin r) (Fin N → Fin r) ℂ := B * centralProj (d := r) γ
  set w0 := fillContent (hwFill γ r hcol)
  set Q : Matrix (Fin N → Fin r) (Fin N → Fin r) ℂ := Pγ * weightProj w0
  have hB_alg : B = tensorAction (d := r) (blockLeftAlg hm (centralIdempotent β) *
      blockRightAlg hm (centralIdempotent (colPart k))) :=
    (tensorAction_blockLeft_mul_blockRight hm _ _).symm
  have hBZ : B * centralProj (d := r) γ = centralProj (d := r) γ * B := by
    rw [hB_alg, centralProj, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
  have hBB : B * B = B := by
    rw [kronMat_mul, centralProj_mul_self, centralProj_mul_self]
  have hPγ_idem : Pγ * Pγ = Pγ := by
    calc B * centralProj γ * (B * centralProj γ)
        = (B * B) * (centralProj γ * centralProj γ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (centralProj γ), ← hBZ,
            Matrix.mul_assoc]
      _ = B * centralProj γ := by rw [hBB, centralProj_mul_self]
  have hPγ_w0 : Pγ * weightProj w0 = weightProj w0 * Pγ := by
    rw [show Pγ = tensorAction (d := r) (blockLeftAlg hm (centralIdempotent β) *
        blockRightAlg hm (centralIdempotent (colPart k)) * centralIdempotent γ) by
      rw [map_mul, ← hB_alg]; rfl]
    exact tensorAction_mul_weightProj_comm _ w0
  have hQ_idem : Q * Q = Q := by
    calc Q * Q
        = Pγ * (weightProj w0 * Pγ) * weightProj w0 := by simp only [Q, Matrix.mul_assoc]
      _ = Pγ * (Pγ * weightProj w0) * weightProj w0 := by rw [← hPγ_w0]
      _ = (Pγ * Pγ) * (weightProj w0 * weightProj w0) := by simp only [Matrix.mul_assoc]
      _ = Pγ * weightProj w0 := by rw [hPγ_idem, weightProj_mul_self]
  have hbp_Q : ∀ (σ : Perm (Fin m)) (τ : Perm (Fin k)),
      permTensorMat (d := r) (blockPerm hm σ τ) * Q =
        Q * permTensorMat (d := r) (blockPerm hm σ τ) := by
    intro σ τ
    have h1 : permTensorMat (d := r) (blockPerm hm σ τ) * B = B *
      permTensorMat (blockPerm hm σ τ) := by
      rw [← kronMat_permTensorMat, kronMat_mul, kronMat_mul]
      congr 1
      · rw [centralProj, ← one_smul ℂ (permTensorMat σ), ← tensorAction_single, ← map_mul,
          ← map_mul, centralIdempotent_mul_comm]
      · rw [centralProj, ← one_smul ℂ (permTensorMat τ), ← tensorAction_single, ← map_mul,
          ← map_mul, centralIdempotent_mul_comm]
    have h2 : permTensorMat (d := r) (blockPerm hm σ τ) * centralProj (d := r) γ =
        centralProj (d := r) γ * permTensorMat (blockPerm hm σ τ) := by
      rw [centralProj, ← one_smul ℂ (permTensorMat _), ← tensorAction_single, ← map_mul,
        ← map_mul, centralIdempotent_mul_comm]
    have h3 : permTensorMat (d := r) (blockPerm hm σ τ) * weightProj w0 =
        weightProj w0 * permTensorMat (blockPerm hm σ τ) := by
      simpa [tensorAction_single] using tensorAction_mul_weightProj_comm
        (d := r) (MonoidAlgebra.single (blockPerm hm σ τ) (1 : ℂ)) w0
    simp only [Q, Pγ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permTensorMat _), h1, Matrix.mul_assoc,
      ← Matrix.mul_assoc (permTensorMat _),
      h2, Matrix.mul_assoc, h3]
  -- Build the `S_m × S_k`-representation `ρ` on `V = range Q`
  set V := LinearMap.range Q.mulVecLin
  have hV_inv : ∀ (g : Perm (Fin m) × Perm (Fin k)) (x : (Fin N → Fin r) → ℂ), x ∈ V →
      (permTensorMat (d := r) (blockPerm hm g.1 g.2)).mulVecLin x ∈ V := by
    intro g x ⟨y, hy⟩
    refine ⟨permTensorMat (blockPerm hm g.1 g.2) *ᵥ y, ?_⟩
    rw [← hy]
    change Q *ᵥ (permTensorMat (blockPerm hm g.1 g.2) *ᵥ y) =
      permTensorMat (blockPerm hm g.1 g.2) *ᵥ (Q *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hbp_Q]
  let ρ : Representation ℂ (Perm (Fin m) × Perm (Fin k)) V :=
    { toFun := fun g =>
        (permTensorMat (d := r) (blockPerm hm g.1 g.2)).mulVecLin.restrict (hV_inv g)
      map_one' := by
        apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
        change permTensorMat (blockPerm hm 1 1) *ᵥ x = x
        have : blockPerm hm 1 1 = 1 := by
          change blockHom hm (1, 1) = 1; exact map_one _
        rw [this, permTensorMat_one, Matrix.one_mulVec]
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
        change permTensorMat (blockPerm hm (g₁.1 * g₂.1) (g₁.2 * g₂.2)) *ᵥ x =
          permTensorMat (blockPerm hm g₁.1 g₁.2) *ᵥ (permTensorMat (blockPerm hm g₂.1 g₂.2) *ᵥ x)
        have : blockPerm hm (g₁.1 * g₂.1) (g₁.2 * g₂.2) =
            blockPerm hm g₁.1 g₁.2 * blockPerm hm g₂.1 g₂.2 := by
          change blockHom hm (g₁ * g₂) = blockHom hm g₁ * blockHom hm g₂; exact map_mul _ _ _
        rw [this, permTensorMat_mul, Matrix.mulVec_mulVec] }
  -- Character of `ρ`: `χ_ρ(σ, τ) = χ^β(σ) * sgn(τ)`
  have hchar : ∀ (σ : Perm (Fin m)) (τ : Perm (Fin k)),
      ρ.character (σ, τ) = spechtChar β σ * ((Perm.sign τ : ℤ) : ℂ) := by
    intro σ τ
    change LinearMap.trace ℂ V
      ((permTensorMat (d := r) (blockPerm hm σ τ)).mulVecLin.restrict (hV_inv (σ, τ))) = _
    rw [trace_restrict_range_of_idem hQ_idem (hbp_Q σ τ)]
    exact trace_blockPerm_mul_pieri_weightProj hm γ hcol β hlr σ τ
  have hfinrank := finrank_intertwiningMap_of_specht_sign β ρ hchar
  -- Restrict `X` to `V`: it is an intertwiner of `ρ`
  have hX_Q : X * Q = Q * X := by
    have hXM : ∀ M : Matrix (Fin r) (Fin r) ℂ,
        tensorMat (fun _ : Fin N => M) * X = X * tensorMat (fun _ : Fin N => M) :=
      tensorMat_mul_comm_of_unitary X hXU
    have hXw : X * weightProj w0 = weightProj w0 * X := mul_weightProj_comm_of_tensorMat X hXM w0
    calc X * Q = (X * Pγ) * weightProj w0 := by simp only [Q, Matrix.mul_assoc]
      _ = X * weightProj w0 := by rw [hXR]
      _ = weightProj w0 * (Pγ * X) := by rw [hXw, hXL]
      _ = Q * X := by simp only [Q, ← Matrix.mul_assoc, ← hPγ_w0]
  have hXV : ∀ x : (Fin N → Fin r) → ℂ, x ∈ V → X.mulVecLin x ∈ V := by
    intro x ⟨y, hy⟩
    refine ⟨X *ᵥ y, ?_⟩
    rw [← hy]
    change Q *ᵥ (X *ᵥ y) = X *ᵥ (Q *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX_Q]
  let fX : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := X.mulVecLin.restrict hXV
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
        change X *ᵥ (permTensorMat (blockPerm hm g.1 g.2) *ᵥ x) =
          permTensorMat (blockPerm hm g.1 g.2) *ᵥ (X *ᵥ x)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXS] }
  let fId : Representation.IntertwiningMap ρ ρ := Representation.IntertwiningMap.id ρ
  have hfId_ne : fId ≠ 0 := by
    intro h0
    have htr_id : LinearMap.trace ℂ V (LinearMap.id : V →ₗ[ℂ] V) = 0 := by
      have : (LinearMap.id : V →ₗ[ℂ] V) = 0 :=
        congrArg Representation.IntertwiningMap.toLinearMap h0
      rw [this, map_zero]
    have htr1 : ρ.character (1, 1) = LinearMap.trace ℂ V (LinearMap.id : V →ₗ[ℂ] V) := by
      change LinearMap.trace ℂ V (ρ (1, 1)) = _
      rw [show (1, 1) = (1 : Perm (Fin m) × Perm (Fin k)) from rfl, map_one]
      rfl
    rw [← htr1, hchar 1 1, map_one, Units.val_one, Int.cast_one, mul_one] at htr_id
    exact spechtChar_one_ne_zero' β htr_id
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' fId hfId_ne).1 hfinrank fX
  refine ⟨c, ?_⟩
  set R := X - c • Pγ
  have hR_comm : ∀ M : Matrix (Fin r) (Fin r) ℂ,
      tensorMat (fun _ : Fin N => M) * R = R * tensorMat (fun _ : Fin N => M) := by
    intro M
    have hXM := tensorMat_mul_comm_of_unitary X hXU M
    have hPγM : tensorMat (fun _ : Fin N => M) * Pγ = Pγ * tensorMat (fun _ : Fin N => M) := by
      rw [show Pγ = tensorAction (d := r) (blockLeftAlg hm (centralIdempotent β) *
          blockRightAlg hm (centralIdempotent (colPart k)) * centralIdempotent γ) by
        rw [map_mul, ← hB_alg]; rfl]
      exact (tensorAction_mul_tensorMat _ M).symm
    simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hXM, hPγM]
  have hR_Q : R * Q = 0 := by
    ext f g
    have hqg : Q *ᵥ Pi.single g 1 ∈ V := ⟨Pi.single g 1, rfl⟩
    have hfx : fX ⟨Q *ᵥ Pi.single g 1, hqg⟩ = (c • fId) ⟨Q *ᵥ Pi.single g 1, hqg⟩ := by rw [hc]
    have hval := congrFun (congrArg Subtype.val hfx) f
    change (X *ᵥ (Q *ᵥ Pi.single g 1)) f = c * (Q *ᵥ Pi.single g 1) f at hval
    have h1 : (R * Q) f g = ((R * Q) *ᵥ Pi.single g 1) f := by simp [Matrix.mulVec_single]
    rw [h1, ← Matrix.mulVec_mulVec, show R *ᵥ (Q *ᵥ Pi.single g 1) =
        X *ᵥ (Q *ᵥ Pi.single g 1) - c • (Pγ *ᵥ (Q *ᵥ Pi.single g 1)) by
      simp [R, Matrix.sub_mulVec, Matrix.smul_mulVec], Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hval, Matrix.mulVec_mulVec, show Pγ * Q = Q by rw [← Matrix.mul_assoc, hPγ_idem],
      Matrix.zero_apply]
    ring
  have hR_Pγ : R * Pγ = R := by
    simp only [R, Matrix.sub_mul, Matrix.smul_mul, hXR, hPγ_idem]
  have hR_w0 : R * weightProj w0 = 0 := by
    rw [← hR_Pγ, Matrix.mul_assoc, hR_Q]
  have hR_kill : ∀ g : Perm (Fin N), R *ᵥ (permTensorMat g *ᵥ hwVec γ r hcol) = 0 := by
    intro g
    have hPiv : weightProj w0 *ᵥ hwVec γ r hcol = hwVec γ r hcol := by
      rw [← youngWeightMat_mulVec_single_hwFill γ r hcol, youngWeightMat, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← tensorAction_mul_weightProj_comm, Matrix.mul_assoc,
        weightProj_mul_self]
    have hgw : permTensorMat (d := r) g * weightProj w0 = weightProj w0 * permTensorMat g := by
      simpa [tensorAction_single] using tensorAction_mul_weightProj_comm
        (d := r) (MonoidAlgebra.single g (1 : ℂ)) w0
    calc R *ᵥ (permTensorMat g *ᵥ hwVec γ r hcol)
        = (R * permTensorMat g * weightProj w0) *ᵥ hwVec γ r hcol := by
          rw [← Matrix.mulVec_mulVec, hPiv, Matrix.mulVec_mulVec]
      _ = (R * weightProj w0 * permTensorMat g) *ᵥ hwVec γ r hcol := by
          rw [Matrix.mul_assoc, hgw, ← Matrix.mul_assoc]
      _ = 0 := by rw [hR_w0, Matrix.zero_mul, Matrix.zero_mulVec]
  have hRZ := mul_centralProj_eq_zero_of_kill_hwVec γ hcol R hR_comm hR_kill
  have hR0 : R = 0 := by
    rw [← hR_Pγ, show Pγ = B * centralProj (d := r) γ from rfl, ← Matrix.mul_assoc,
      show R * B * centralProj γ = R * centralProj γ * B by
        rw [Matrix.mul_assoc, hBZ, ← Matrix.mul_assoc], hRZ, Matrix.zero_mul]
  exact sub_eq_zero.1 hR0

end TensorTools

/-! ### Section 5: Pure peeling -/

section PurePeelingProof

open Equiv MonoidAlgebra Matrix MeasureTheory Lieb.Seminormal Lieb.GZ Lieb.Cone
open scoped ComplexOrder

/-- `colX_value` generalized from `refT γ` to an arbitrary standard tableau `R` of shape `γ`. -/
private theorem col_trace_anyR {n a t : ℕ} (hn : a + t + t = n) (ν : Nat.Partition n)
    (γ : Nat.Partition a) (β : Nat.Partition (a + t)) (R : SYT a (YoungDiagram.ofPartition γ))
    (hγβ : (YoungDiagram.ofPartition γ).cells ⊆ (YoungDiagram.ofPartition β).cells)
    (hβν : (YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition ν).cells)
    (LO LN : List (ℕ × ℕ)) (hLOn : LO.Nodup)
    (hLOm : ∀ x, x ∈ LO ↔ x ∈ (YoungDiagram.ofPartition β).cells \
      (YoungDiagram.ofPartition γ).cells)
    (hLOl : LO.Pairwise fun x y => ¬ y ≤ x) (hLNn : LN.Nodup)
    (hLNm : ∀ x, x ∈ LN ↔ x ∈ (YoungDiagram.ofPartition ν).cells \
      (YoungDiagram.ofPartition β).cells)
    (hLNl : LN.Pairwise fun x y => ¬ y ≤ x)
    (hZ : NoHoriz ((YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition γ).cells))
    (hU : NoHoriz ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells)) :
    Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν) (dRQ R) β * SQ (a + t) t hn.le *
      rep n _ (blockSwap a t)) =
      Kh ((YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition γ).cells) LN := by
  set Γ := (YoungDiagram.ofPartition γ).cells with hΓ
  set B := (YoungDiagram.ofPartition β).cells with hB
  set Nν := (YoungDiagram.ofPartition ν).cells with hNν
  set RList := List.ofFn fun i : Fin a => cellOf R.val i with hRList
  have hRlen : RList.length = a := List.length_ofFn
  have hRmem : ∀ x, x ∈ RList ↔ x ∈ Γ := by
    intro x
    simp only [RList, List.mem_ofFn, hΓ]
    constructor
    · rintro ⟨i, rfl⟩; exact (YoungDiagram.mem_cells _).2 (cellOf_mem _ i)
    · intro hx; exact exists_cellOf _ ((YoungDiagram.mem_cells _).1 hx)
  have hRnd : RList.Nodup := List.nodup_ofFn.2 (cellOf_injective _)
  have hRleg : RList.Pairwise fun x y => ¬ y ≤ x :=
    List.pairwise_ofFn.2 fun _ _ hij hle => absurd (R.property _ _ hle) (not_le.2 hij)
  have hOcard : (B \ Γ).card = t := by
    rw [Finset.card_sdiff_of_subset hγβ, hB, hΓ, cells_card, cells_card]; omega
  have hNcard : (Nν \ B).card = t := by
    rw [Finset.card_sdiff_of_subset hβν, hB, hNν, cells_card, cells_card]; omega
  have hLOlen : LO.length = t := by
    rw [← List.toFinset_card_of_nodup hLOn, ← hOcard]
    congr 1; ext x; rw [List.mem_toFinset, hLOm]
  have hLNlen : LN.length = t := by
    rw [← List.toFinset_card_of_nodup hLNn, ← hNcard]
    congr 1; ext x; rw [List.mem_toFinset, hLNm]
  have hmem1 : ∀ x, x ∈ RList ++ LO ↔ x ∈ B := by
    intro x
    rw [List.mem_append, hRmem, hLOm, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hγβ h
      · exact h
    · intro h; by_cases hx : x ∈ Γ
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  set L := RList ++ LO ++ LN with hL
  have hlen : L.length = n := by simp only [hL, List.length_append, hRlen, hLOlen, hLNlen]; omega
  have hnd : L.Nodup := by
    rw [hL, List.nodup_append, List.nodup_append]
    refine ⟨⟨hRnd, hLOn, fun x hx y hy hxy => ?_⟩, hLNn, fun x hx y hy hxy => ?_⟩
    · subst hxy; exact (Finset.mem_sdiff.1 ((hLOm x).1 hy)).2 ((hRmem x).1 hx)
    · subst hxy; exact (Finset.mem_sdiff.1 ((hLNm x).1 hy)).2 ((hmem1 x).1 hx)
  have hmem : ∀ x, x ∈ L ↔ x ∈ YoungDiagram.ofPartition ν := by
    intro x
    rw [← YoungDiagram.mem_cells, hL, List.mem_append, hmem1, hLNm, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hβν h
      · exact h
    · intro h; by_cases hx : x ∈ B
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  have hleg : L.Pairwise fun x y => ¬ y ≤ x := by
    rw [hL, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hRleg, hLOl, fun x hx y hy hyx => ?_⟩, hLNl, fun x hx y hy hyx => ?_⟩
    · have : y ∈ Γ := (YoungDiagram.ofPartition γ).isLowerSet hyx ((hRmem x).1 hx)
      exact (Finset.mem_sdiff.1 ((hLOm y).1 hy)).2 this
    · have : y ∈ B := (YoungDiagram.ofPartition β).isLowerSet hyx ((hmem1 x).1 hx)
      exact (Finset.mem_sdiff.1 ((hLNm y).1 hy)).2 this
  set c0 : SYT n (YoungDiagram.ofPartition ν) := ⟨filOfList L hlen hnd hmem, isStd_filOfList hleg⟩
  have hlen1 : (RList ++ LO).length = a + t := by simp only [List.length_append, hRlen, hLOlen]
  have hPA : PA R c0 a := by
    intro i j hij hj
    change cellOf (filOfList L hlen hnd hmem) i = _
    rw [cellOf_filOfList]
    simp only [hL]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by rw [hRlen]; omega)]
    simp only [RList, List.getElem_ofFn]
    congr 1; exact Fin.ext hij
  have hO : cellsIn c0.val a t = B \ Γ := by
    ext x
    change x ∈ cellsIn (filOfList L hlen hnd hmem) a t ↔ _
    rw [mem_cellsIn_filOfList, hL, List.append_assoc, List.drop_left' hRlen,
      List.take_left' hLOlen, hLOm]
  have hN : cellsIn c0.val (a + t) t = Nν \ B := by
    ext x
    change x ∈ cellsIn (filOfList L hlen hnd hmem) (a + t) t ↔ _
    rw [mem_cellsIn_filOfList, hL, List.drop_left' hlen1, List.take_of_length_le (by omega), hLNm]
  have hSh : Sh c0 (a + t) β := by
    intro i
    change i.val < a + t ↔ cellOf (filOfList L hlen hnd hmem) i ∈ B
    rw [cellOf_filOfList]
    simp only [hL]
    by_cases hi : i.val < a + t
    · rw [List.getElem_append_left (by omega)]
      exact iff_of_true hi ((hmem1 _).1 (List.getElem_mem _))
    · rw [List.getElem_append_right (by omega)]
      refine iff_of_false hi fun h => (Finset.mem_sdiff.1 ((hLNm _).1 (List.getElem_mem _))).2 h
  have hVr : Vr hn.le c0 t le_rfl = LN := by
    rw [Vr_eq_ofFn hn.le c0 t le_rfl]
    refine List.ext_getElem (by rw [List.length_ofFn, hLNlen]) fun k h1 h2 => ?_
    rw [List.getElem_ofFn]
    have e1 : cellOf c0.val ⟨a + t + t - t + k, by simp at h1; omega⟩ =
        L[a + t + k]'(by rw [hlen]; simp at h1; omega) := by
      change cellOf (filOfList L hlen hnd hmem) _ = _
      rw [cellOf_filOfList]
      congr 1; change a + t + t - t + k = a + t + k; omega
    rw [e1]
    simp only [hL]
    rw [List.getElem_append_right (as := RList ++ LO) (bs := LN) (by rw [hlen1]; omega)]
    congr 1; rw [hlen1]; omega
  have hUZ : ∀ x ∈ cellsIn c0.val (a + t) t, ∀ z ∈ cellsIn c0.val a t, ¬ x ≤ z := by
    rw [hN, hO]
    intro x hx z hz hxz
    exact (Finset.mem_sdiff.1 hx).2
      ((YoungDiagram.ofPartition β).isLowerSet hxz (Finset.mem_sdiff.1 hz).1)
  rw [dRQ_eq_d0 _ c0 hPA,
    col_trace hn.le c0 hn (by rw [hO]; exact hZ) (by rw [hN]; exact hU) hUZ hSh,
    hO, hVr, hOcard]
  have he : Even ((t - 1) * t) := by rw [mul_comm]; exact Nat.even_mul_pred_self t
  rw [he.neg_one_pow, one_mul]

/-- Entries of `centralProj p` are real. -/
private theorem centralProj_star_entry {n d : ℕ} (p : Nat.Partition n) (f g : Fin n → Fin d) :
    star (centralProj (d := d) p f g) = centralProj (d := d) p f g := by
  rw [centralProj_eq_sum, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, star_mul', star_mul', star_div₀, star_natCast,
    star_spechtChar, star_spechtChar, permTensorMat_apply]
  split_ifs <;> simp

/-- `centralProj p` is symmetric (`(centralProj p)ᵀ = centralProj p`). -/
private theorem centralProj_transpose {n d : ℕ} (p : Nat.Partition n) :
    (centralProj (d := d) p)ᵀ = centralProj (d := d) p := by
  ext f g
  have h := congrFun (congrFun (centralProj_isHermitian (d := d) p).eq f) g
  simp only [Matrix.conjTranspose_apply, centralProj_star_entry] at h
  exact h

/-- Rectangular Kronecker product `I_m ⊗ B : (ℂ^r)^{⊗ n₂} → (ℂ^r)^{⊗ n₁}` for `m ≤ n₁, m ≤ n₂`. -/
private def kronRect {n₁ n₂ m d : ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂)
    (B : Matrix (Fin (n₁ - m) → Fin d) (Fin (n₂ - m) → Fin d) ℂ) :
    Matrix (Fin n₁ → Fin d) (Fin n₂ → Fin d) ℂ :=
  fun f g => if (splitFun h₁ f).1 = (splitFun h₂ g).1 then
    B (splitFun h₁ f).2 (splitFun h₂ g).2 else 0

private theorem kronRect_conjTranspose {n₁ n₂ m d : ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂)
    (B : Matrix (Fin (n₁ - m) → Fin d) (Fin (n₂ - m) → Fin d) ℂ) :
    (kronRect h₁ h₂ B)ᴴ = kronRect h₂ h₁ Bᴴ := by
  ext f g
  simp only [Matrix.conjTranspose_apply, kronRect]
  by_cases h : (splitFun h₂ f).1 = (splitFun h₁ g).1
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

private theorem kronRect_mul_kronRect {n₁ n₂ n₃ m d : ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂) (h₃ : m ≤ n₃)
    (B₁ : Matrix (Fin (n₁ - m) → Fin d) (Fin (n₂ - m) → Fin d) ℂ)
    (B₂ : Matrix (Fin (n₂ - m) → Fin d) (Fin (n₃ - m) → Fin d) ℂ) :
    kronRect h₁ h₂ B₁ * kronRect h₂ h₃ B₂ = kronRect h₁ h₃ (B₁ * B₂) := by
  ext f g
  change ∑ x : Fin n₂ → Fin d, kronRect h₁ h₂ B₁ f x * kronRect h₂ h₃ B₂ x g = _
  rw [← Fintype.sum_equiv (splitEquiv h₂).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
  rw [Fintype.sum_prod_type]
  simp only [kronRect, splitFun_joinFun]
  rw [Finset.sum_eq_single (splitFun h₁ f).1]
  · simp only [ite_true]
    by_cases hfg : (splitFun h₁ f).1 = (splitFun h₃ g).1
    · simp only [hfg, ite_true]
      rfl
    · simp only [hfg, ite_false, mul_zero, Finset.sum_const_zero]
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem kronRect_self {N m d : ℕ} (hm : m ≤ N)
    (B : Matrix (Fin (N - m) → Fin d) (Fin (N - m) → Fin d) ℂ) :
    kronRect hm hm B = kronMat hm 1 B := by
  ext f g
  simp only [kronRect, kronMat, Matrix.one_apply]
  split_ifs <;> simp

private theorem kronMat_mul_kronRect {n₁ n₂ m d : ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂)
    (A : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (S : Matrix (Fin (n₁ - m) → Fin d) (Fin (n₁ - m) → Fin d) ℂ)
    (B : Matrix (Fin (n₁ - m) → Fin d) (Fin (n₂ - m) → Fin d) ℂ) :
    kronMat h₁ A S * kronRect h₁ h₂ B =
      kronRect h₁ h₂ (S * B) * kronMat h₂ A 1 := by
  ext f g
  change ∑ x : Fin n₁ → Fin d, kronMat h₁ A S f x * kronRect h₁ h₂ B x g =
    ∑ y : Fin n₂ → Fin d, kronRect h₁ h₂ (S * B) f y * kronMat h₂ A 1 y g
  rw [← Fintype.sum_equiv (splitEquiv h₁).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
  rw [← Fintype.sum_equiv (splitEquiv h₂).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kronMat, kronRect, splitFun_joinFun, Matrix.one_apply]
  rw [Finset.sum_eq_single (splitFun h₂ g).1]
  · rw [Finset.sum_eq_single (splitFun h₁ f).1]
    · simp only [ite_true]
      rw [Finset.sum_eq_single (splitFun h₂ g).2]
      · simp only [ite_true, mul_one]
        change ∑ b, A (splitFun h₁ f).1 (splitFun h₂ g).1 * S (splitFun h₁ f).2 b *
            B b (splitFun h₂ g).2 =
          (∑ b, S (splitFun h₁ f).2 b * B b (splitFun h₂ g).2) *
            A (splitFun h₁ f).1 (splitFun h₂ g).1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem kronRect_mul_kronMat {n₁ n₂ m d : ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂)
    (A : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (T : Matrix (Fin (n₂ - m) → Fin d) (Fin (n₂ - m) → Fin d) ℂ)
    (B : Matrix (Fin (n₁ - m) → Fin d) (Fin (n₂ - m) → Fin d) ℂ) :
    kronRect h₁ h₂ B * kronMat h₂ A T =
      kronMat h₁ A 1 * kronRect h₁ h₂ (B * T) := by
  have h := kronMat_mul_kronRect h₁ h₂ A 1 (B * T)
  rw [Matrix.one_mul] at h
  rw [h]
  ext f g
  change ∑ y : Fin n₂ → Fin d, kronRect h₁ h₂ B f y * kronMat h₂ A T y g =
    ∑ y : Fin n₂ → Fin d, kronRect h₁ h₂ (B * T) f y * kronMat h₂ A 1 y g
  rw [← Fintype.sum_equiv (splitEquiv h₂).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
  rw [← Fintype.sum_equiv (splitEquiv h₂).symm _ _ fun p => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kronMat, kronRect, splitFun_joinFun, Matrix.one_apply]
  rw [Finset.sum_eq_single (splitFun h₁ f).1, Finset.sum_eq_single (splitFun h₁ f).1]
  · simp only [ite_true]
    symm
    rw [Finset.sum_eq_single (splitFun h₂ g).2]
    · simp only [ite_true, mul_one]
      change (∑ b, B (splitFun h₁ f).2 b * T b (splitFun h₂ g).2) *
          A (splitFun h₁ f).1 (splitFun h₂ g).1 =
        ∑ b, B (splitFun h₁ f).2 b * (A (splitFun h₁ f).1 (splitFun h₂ g).1 *
          T b (splitFun h₂ g).2)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `centralIdempotent p * youngIdempotent p = youngIdempotent p`. -/
private theorem centralIdempotent_mul_youngIdempotent {n : ℕ} (p : Nat.Partition n) :
    centralIdempotent p * youngIdempotent p = youngIdempotent p := by
  have hmem : youngSymmetrizer p ∈ spechtSpace p := ⟨1, one_mul _⟩
  have h1 := centralIdempotent_mul_apply p p ⟨youngSymmetrizer p, hmem⟩
  simp only [ite_true, one_smul] at h1
  rw [youngIdempotent, mul_smul_comm, h1]

/-- Decomposition of the prefix shape projector `PrQ m β` into single-tableau prefix
projectors `dRQ R`. -/
private theorem PrQ_eq_sum_dRQ {N m : ℕ} (hm : m ≤ N) (γ : Nat.Partition N) (β : Nat.Partition m) :
    PrQ (n := N) (μ := YoungDiagram.ofPartition γ) m β =
      ∑ R : SYT m (YoungDiagram.ofPartition β),
        Matrix.diagonal (dRQ (n := N) (μ := YoungDiagram.ofPartition γ) R) := by
  ext c c'
  simp only [PrQ, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hcc : c = c'
  · subst hcc
    simp only [ite_true]
    by_cases hsh : Sh c m β
    · simp only [hsh, ite_true]
      let fR : Fin m → (YoungDiagram.ofPartition β).cells := fun j =>
        ⟨cellOf c.val ⟨j.val, by omega⟩, (hsh ⟨j.val, by omega⟩).1 j.isLt⟩
      have hfR_bij : Function.Bijective fR := by
        refine (Fintype.bijective_iff_injective_and_card fR).2 ⟨fun a b hab => ?_, ?_⟩
        · have hce : cellOf c.val ⟨a.val, by omega⟩ = cellOf c.val ⟨b.val, by omega⟩ :=
            congrArg (fun x : (YoungDiagram.ofPartition β).cells => x.val) hab
          have := cellOf_injective c.val hce
          exact Fin.ext (by simpa [Fin.ext_iff] using this)
        · rw [Fintype.card_fin, Fintype.card_coe, ← YoungDiagram.card,
            YoungDiagram.card_ofPartition]
      let R0 : SYT m (YoungDiagram.ofPartition β) :=
        ⟨Equiv.ofBijective fR hfR_bij, fun a b hab => by
          have hle := c.property ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
          exact Fin.le_def.2 (Fin.le_def.1 hle)⟩
      rw [Finset.sum_eq_single R0]
      · simp only [dRQ]
        symm
        refine ite_eq_left fun i j hij _ => ?_
        simp only [R0, cellOf, Equiv.ofBijective_apply, fR]
        exact congrArg (cellOf c.val) (Fin.ext hij)
      · intro R _ hR
        simp only [dRQ]
        refine ite_eq_right fun hPA => hR ?_
        apply Subtype.ext; apply Equiv.ext; intro j; apply Subtype.ext
        change cellOf R.val j = cellOf R0.val j
        have := hPA ⟨j.val, by omega⟩ j rfl j.isLt
        exact this.symm
      · intro h; exact absurd (Finset.mem_univ R0) h
    · simp only [hsh, ite_false]
      symm
      refine Finset.sum_eq_zero fun R _ => ?_
      simp only [dRQ]
      refine ite_eq_right fun hPA => hsh fun i => ⟨fun hi => ?_, fun hi => ?_⟩
      · rw [hPA i ⟨i.val, hi⟩ rfl hi]; exact (YoungDiagram.mem_cells _).2 (cellOf_mem _ _)
      · obtain ⟨j, hj⟩ := exists_cellOf R.val ((YoungDiagram.mem_cells _).1 hi)
        have := hPA ⟨j.val, by omega⟩ j rfl j.isLt
        rw [hj] at this
        have := cellOf_injective c.val this
        rw [← this]; exact j.isLt
  · simp only [hcc, ite_false, Finset.sum_const_zero]

/-! #### Adjusted Hodge star for `m = a + p`, `n = a + p + p`, `N = a + r` -/

private noncomputable def hodgeAdj (a p r : ℕ) (hpr : p ≤ r) :
    Matrix (Fin (a + r - (a + p)) → Fin r) (Fin (a + p + p - (a + p)) → Fin r) ℂ :=
  fun w z =>
    hodgeMat p r hpr (w ∘ finCongr (by omega : r - p = a + r - (a + p)))
      (z ∘ finCongr (by omega : p = a + p + p - (a + p)))

private theorem hodgeAdj_conjTranspose_mul (a p r : ℕ) (hpr : p ≤ r) :
    (hodgeAdj a p r hpr)ᴴ * hodgeAdj a p r hpr =
      ((p.factorial * (r - p).factorial : ℕ) : ℂ) •
        centralProj (d := r) (colPart (a + p + p - (a + p))) := by
  let e1 : Fin (r - p) ≃ Fin (a + r - (a + p)) := finCongr (by omega)
  let e2 : Fin p ≃ Fin (a + p + p - (a + p)) := finCongr (by omega)
  ext z z'
  change ∑ w : Fin (a + r - (a + p)) → Fin r,
      star (hodgeAdj a p r hpr w z) * hodgeAdj a p r hpr w z' = _
  rw [Fintype.sum_equiv (e1.arrowCongr (Equiv.refl _)).symm _
    (fun w : Fin (r - p) → Fin r =>
      star (hodgeMat p r hpr w (z ∘ e2)) * hodgeMat p r hpr w (z' ∘ e2)) fun w => by rfl]
  have h1 := congrFun (congrFun (hodgeMat_conjTranspose_mul p r hpr) (z ∘ e2)) (z' ∘ e2)
  change ∑ w : Fin (r - p) → Fin r,
      star (hodgeMat p r hpr w (z ∘ e2)) * hodgeMat p r hpr w (z' ∘ e2) = _ at h1
  rw [h1]
  simp only [Matrix.smul_apply, smul_eq_mul, centralProj_eq_sum, Matrix.sum_apply,
    permTensorMat_apply, spechtChar_colPart, map_one, Units.val_one, Int.cast_one, one_div]
  congr 1
  have hcard : (a + p + p - (a + p)) = p := by omega
  refine Fintype.sum_equiv (e2.permCongr) _ _ fun σ => ?_
  simp only [hcard, Perm.sign_permCongr]
  congr 1
  have hiff : (z' ∘ ⇑e2 = (z ∘ ⇑e2) ∘ ⇑σ) ↔ (z' = z ∘ ⇑(e2.permCongr σ)) := by
    constructor
    · intro h; funext i
      have := congrFun h (e2.symm i)
      simpa [Equiv.permCongr_apply] using this
    · intro h; funext i
      have := congrFun h (e2 i)
      simpa [Equiv.permCongr_apply] using this
  by_cases hc : z' ∘ ⇑e2 = (z ∘ ⇑e2) ∘ ⇑σ
  · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc (hiff.2 h)]

private theorem hodgeAdj_mul_conjTranspose (a p r : ℕ) (hpr : p ≤ r) :
    hodgeAdj a p r hpr * (hodgeAdj a p r hpr)ᴴ =
      ((p.factorial * (r - p).factorial : ℕ) : ℂ) •
        centralProj (d := r) (colPart (a + r - (a + p))) := by
  let e1 : Fin (r - p) ≃ Fin (a + r - (a + p)) := finCongr (by omega)
  let e2 : Fin p ≃ Fin (a + p + p - (a + p)) := finCongr (by omega)
  ext w w'
  change ∑ z : Fin (a + p + p - (a + p)) → Fin r,
      hodgeAdj a p r hpr w z * star (hodgeAdj a p r hpr w' z) = _
  rw [Fintype.sum_equiv (e2.arrowCongr (Equiv.refl _)).symm _
    (fun z : Fin p → Fin r =>
      hodgeMat p r hpr (w ∘ e1) z * star (hodgeMat p r hpr (w' ∘ e1) z)) fun z => by rfl]
  have h1 := congrFun (congrFun (hodgeMat_mul_conjTranspose p r hpr) (w ∘ e1)) (w' ∘ e1)
  change ∑ z : Fin p → Fin r,
      hodgeMat p r hpr (w ∘ e1) z * star (hodgeMat p r hpr (w' ∘ e1) z) = _ at h1
  rw [h1]
  simp only [Matrix.smul_apply, smul_eq_mul, centralProj_eq_sum, Matrix.sum_apply,
    permTensorMat_apply, spechtChar_colPart, map_one, Units.val_one, Int.cast_one, one_div]
  congr 1
  have hcard : (a + r - (a + p)) = r - p := by omega
  refine Fintype.sum_equiv (e1.permCongr) _ _ fun σ => ?_
  simp only [hcard, Perm.sign_permCongr]
  congr 1
  have hiff : (w' ∘ ⇑e1 = (w ∘ ⇑e1) ∘ ⇑σ) ↔ (w' = w ∘ ⇑(e1.permCongr σ)) := by
    constructor
    · intro h; funext i
      have := congrFun h (e1.symm i)
      simpa [Equiv.permCongr_apply] using this
    · intro h; funext i
      have := congrFun h (e1 i)
      simpa [Equiv.permCongr_apply] using this
  by_cases hc : w' ∘ ⇑e1 = (w ∘ ⇑e1) ∘ ⇑σ
  · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc (hiff.2 h)]

private theorem tensorMat_mul_hodgeAdj (a p r : ℕ) (hpr : p ≤ r)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    tensorMat (fun _ : Fin (a + r - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ)) *
      hodgeAdj a p r hpr =
      (U : Matrix (Fin r) (Fin r) ℂ).det •
        (hodgeAdj a p r hpr *
          tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r)
            (Fin r) ℂ).map star)) := by
  let e1 : Fin (r - p) ≃ Fin (a + r - (a + p)) := finCongr (by omega)
  let e2 : Fin p ≃ Fin (a + p + p - (a + p)) := finCongr (by omega)
  ext w z
  change ∑ y : Fin (a + r - (a + p)) → Fin r,
      tensorMat (fun _ => (U : Matrix (Fin r) (Fin r) ℂ)) w y * hodgeAdj a p r hpr y z =
    (U : Matrix (Fin r) (Fin r) ℂ).det * ∑ x : Fin (a + p + p - (a + p)) → Fin r,
      hodgeAdj a p r hpr w x *
        tensorMat (fun _ => (U : Matrix (Fin r) (Fin r) ℂ).map star) x z
  have hL : ∑ y : Fin (a + r - (a + p)) → Fin r,
      tensorMat (fun _ => (U : Matrix (Fin r) (Fin r) ℂ)) w y * hodgeAdj a p r hpr y z =
      (tensorMat (fun _ : Fin (r - p) => (U : Matrix (Fin r) (Fin r) ℂ)) * hodgeMat p r hpr)
        (w ∘ e1) (z ∘ e2) := by
    rw [Fintype.sum_equiv (e1.arrowCongr (Equiv.refl _)).symm _
      (fun y : Fin (r - p) → Fin r =>
        tensorMat (fun _ : Fin (r - p) => (U : Matrix (Fin r) (Fin r) ℂ)) (w ∘ e1) y *
          hodgeMat p r hpr y (z ∘ e2)) fun y => by
        simp only [tensorMat, hodgeAdj, Function.comp_apply]
        congr 1
        exact (Equiv.prod_comp e1 fun i => (U : Matrix (Fin r) (Fin r) ℂ) (w i) (y i)).symm]
    rfl
  have hR : ∑ x : Fin (a + p + p - (a + p)) → Fin r,
      hodgeAdj a p r hpr w x *
        tensorMat (fun _ => (U : Matrix (Fin r) (Fin r) ℂ).map star) x z =
      (hodgeMat p r hpr *
        tensorMat (fun _ : Fin p => (U : Matrix (Fin r) (Fin r) ℂ).map star)) (w ∘ e1)
          (z ∘ e2) := by
    rw [Fintype.sum_equiv (e2.arrowCongr (Equiv.refl _)).symm _
      (fun x : Fin p → Fin r =>
        hodgeMat p r hpr (w ∘ e1) x *
          tensorMat (fun _ : Fin p => (U : Matrix (Fin r) (Fin r) ℂ).map star) x
            (z ∘ e2)) fun x => by
        simp only [tensorMat, hodgeAdj, Function.comp_apply]
        congr 1
        exact (Equiv.prod_comp e2 fun i => ((U : Matrix (Fin r) (Fin r) ℂ).map star) (x i)
          (z i)).symm]
    rfl
  rw [hL, hR, tensorMat_mul_hodgeMat p r hpr U]
  rfl

private theorem hodgeAdj_conjTranspose_mul_tensorMat (a p r : ℕ) (hpr : p ≤ r)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (hodgeAdj a p r hpr)ᴴ *
        tensorMat (fun _ : Fin (a + r - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ)) =
      (U : Matrix (Fin r) (Fin r) ℂ).det •
        (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ).map star) *
          (hodgeAdj a p r hpr)ᴴ) := by
  have h1 := congrArg Matrix.conjTranspose (tensorMat_mul_hodgeAdj a p r hpr U⁻¹)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, ← tensorMat_conjTranspose] at h1
  have hU1 : ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᴴ =
      (U : Matrix (Fin r) (Fin r) ℂ) := by
    change (star (U : Matrix (Fin r) (Fin r) ℂ))ᴴ = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hU2 : (((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ).map star)ᴴ =
      (U : Matrix (Fin r) (Fin r) ℂ).map star := by
    ext i j
    change star (star ((star (U : Matrix (Fin r) (Fin r) ℂ)) j i)) =
      star ((U : Matrix (Fin r) (Fin r) ℂ) i j)
    rw [star_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  have hdet : star ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ).det =
      (U : Matrix (Fin r) (Fin r) ℂ).det := by
    change star (star (U : Matrix (Fin r) (Fin r) ℂ)).det = _
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, star_star]
  rw [hdet] at h1
  rw [show (fun _ : Fin (a + r - (a + p)) => ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix
    (Fin r) (Fin r) ℂ)ᴴ) =
      (fun _ => (U : Matrix (Fin r) (Fin r) ℂ)) from funext fun _ => hU1] at h1
  rw [show (fun _ : Fin (a + p + p - (a + p)) => (((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix
    (Fin r) (Fin r) ℂ).map star)ᴴ) =
      (fun _ => (U : Matrix (Fin r) (Fin r) ℂ).map star) from funext fun _ => hU2] at h1
  exact h1

private theorem permTensorMat_mul_hodgeAdj (a p r : ℕ) (hpr : p ≤ r)
    (τ : Perm (Fin (a + r - (a + p)))) :
    permTensorMat τ * hodgeAdj a p r hpr = ((Perm.sign τ : ℤ) : ℂ) • hodgeAdj a p r hpr := by
  let e1 : Fin (r - p) ≃ Fin (a + r - (a + p)) := finCongr (by omega)
  let e2 : Fin p ≃ Fin (a + p + p - (a + p)) := finCongr (by omega)
  ext w z
  change ∑ y, permTensorMat τ w y * hodgeAdj a p r hpr y z =
    ((Perm.sign τ : ℤ) : ℂ) * hodgeAdj a p r hpr w z
  simp only [permTensorMat_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hodgeAdj]
  have h1 := congrFun (congrFun (permTensorMat_mul_hodgeMat p r hpr (e1.symm.permCongr τ))
    (w ∘ e1)) (z ∘ e2)
  change ∑ y, permTensorMat (e1.symm.permCongr τ) (w ∘ e1) y * hodgeMat p r hpr y (z ∘ e2) =
    ((Perm.sign (e1.symm.permCongr τ) : ℤ) : ℂ) * hodgeMat p r hpr (w ∘ e1) (z ∘ e2) at h1
  simp only [permTensorMat_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Perm.sign_permCongr] at h1
  have hcomp : (w ∘ ⇑τ) ∘ ⇑e1 = (w ∘ ⇑e1) ∘ ⇑(e1.symm.permCongr τ) := by
    funext i; simp [Equiv.permCongr_apply]
  rw [hcomp, h1]

private theorem hodgeAdj_mul_permTensorMat (a p r : ℕ) (hpr : p ≤ r)
    (σ : Perm (Fin (a + p + p - (a + p)))) :
    hodgeAdj a p r hpr * permTensorMat σ = ((Perm.sign σ : ℤ) : ℂ) • hodgeAdj a p r hpr := by
  let e1 : Fin (r - p) ≃ Fin (a + r - (a + p)) := finCongr (by omega)
  let e2 : Fin p ≃ Fin (a + p + p - (a + p)) := finCongr (by omega)
  ext w z
  change ∑ x, hodgeAdj a p r hpr w x * permTensorMat σ x z =
    ((Perm.sign σ : ℤ) : ℂ) * hodgeAdj a p r hpr w z
  simp only [permTensorMat_apply, mul_ite, mul_one, mul_zero]
  have hiff : ∀ x : Fin (a + p + p - (a + p)) → Fin r, (z = x ∘ ⇑σ) ↔ (x = z ∘ ⇑σ⁻¹) := fun x =>
    ⟨fun h => by funext i; simp [h], fun h => by funext i; simp [h]⟩
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (z ∘ ⇑σ⁻¹), ite_eq_left (Finset.mem_univ _)]
  have h1 := congrFun (congrFun (hodgeMat_mul_permTensorMat p r hpr (e2.symm.permCongr σ))
    (w ∘ e1)) (z ∘ e2)
  change ∑ x, hodgeMat p r hpr (w ∘ e1) x * permTensorMat (e2.symm.permCongr σ) x (z ∘ e2) =
    ((Perm.sign (e2.symm.permCongr σ) : ℤ) : ℂ) * hodgeMat p r hpr (w ∘ e1) (z ∘ e2) at h1
  simp only [permTensorMat_apply, mul_ite, mul_one, mul_zero, Perm.sign_permCongr] at h1
  have hiff2 : ∀ x : Fin p → Fin r,
      (z ∘ ⇑e2 = x ∘ ⇑(e2.symm.permCongr σ)) ↔ (x = (z ∘ ⇑e2) ∘ ⇑(e2.symm.permCongr σ)⁻¹) :=
        fun x =>
    ⟨fun h => by
      funext i
      have hi := congrFun h ((e2.symm.permCongr σ)⁻¹ i)
      simp only [Function.comp_apply] at hi
      have hcancel : (e2.symm.permCongr σ) ((e2.symm.permCongr σ)⁻¹ i) = i :=
        Equiv.apply_symm_apply _ i
      rw [hcancel] at hi
      exact hi.symm,
     fun h => by
      funext i
      have hcancel : (e2.symm.permCongr σ)⁻¹ ((e2.symm.permCongr σ) i) = i :=
        Equiv.symm_apply_apply _ i
      simp only [h, Function.comp_apply, hcancel]⟩
  simp_rw [hiff2] at h1
  rw [Finset.sum_ite_eq' Finset.univ ((z ∘ ⇑e2) ∘ ⇑(e2.symm.permCongr σ)⁻¹),
    ite_eq_left (Finset.mem_univ _)] at h1
  have hcomp : (z ∘ ⇑σ⁻¹) ∘ ⇑e2 = (z ∘ ⇑e2) ∘ ⇑(e2.symm.permCongr σ)⁻¹ := by
    have hinv : (e2.symm.permCongr σ)⁻¹ = e2.symm.permCongr σ⁻¹ :=
      Equiv.ext fun i => (e2.symm.permCongr σ).injective (by
        have h1 : (e2.symm.permCongr σ) ((e2.symm.permCongr σ)⁻¹ i) = i :=
          Equiv.apply_symm_apply _ i
        rw [h1, Equiv.permCongr_apply, Equiv.permCongr_apply]
        simp)
    funext i
    change z (σ⁻¹ (e2 i)) = z (e2 ((e2.symm.permCongr σ)⁻¹ i))
    rw [hinv]
    simp [Equiv.permCongr_apply]
  rw [hodgeAdj, hodgeAdj, hcomp, h1]

/-! #### Legal vertical removals and `+ (1^r)` bijection -/

private def IsLegalRem {a p : ℕ} (β : Nat.Partition (a + p)) (δ : Nat.Partition a) : Prop :=
  (YoungDiagram.ofPartition δ).cells ⊆ (YoungDiagram.ofPartition β).cells ∧
    NoHoriz ((YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition δ).cells)

private instance {a p : ℕ} (β : Nat.Partition (a + p)) (δ : Nat.Partition a) :
    Decidable (IsLegalRem β δ) := by
  unfold IsLegalRem; infer_instance

private theorem isLegalRem_rowLen {a p : ℕ} {β : Nat.Partition (a + p)} {δ : Nat.Partition a}
    (h : IsLegalRem β δ) (i : ℕ) :
    (YoungDiagram.ofPartition δ).rowLen i ≤ (YoungDiagram.ofPartition β).rowLen i ∧
      (YoungDiagram.ofPartition β).rowLen i ≤ (YoungDiagram.ofPartition δ).rowLen i + 1 := by
  constructor
  · by_contra hlt
    have hmem : (i, (YoungDiagram.ofPartition β).rowLen i) ∈ (YoungDiagram.ofPartition δ).cells :=
      (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
    have hβ := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 (h.1 hmem))
    omega
  · by_contra hlt
    have h1 : (i, (YoungDiagram.ofPartition δ).rowLen i) ∈
        (YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition δ).cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
      omega
    have h2 : (i, (YoungDiagram.ofPartition δ).rowLen i + 1) ∈
        (YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition δ).cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
      omega
    exact h.2 _ h1 h2

private def addColR (D : YoungDiagram) (r : ℕ) : YoungDiagram where
  cells := (Finset.range r).biUnion fun i => (Finset.range (D.rowLen i + 1)).image fun j => (i, j)
  isLowerSet := by
    intro x y hyx hx
    simp only [Finset.coe_biUnion, Finset.coe_range, Finset.coe_image, Set.mem_iUnion,
      Set.mem_Iio, Set.mem_image] at hx ⊢
    obtain ⟨i, hir, j, hj, rfl⟩ := hx
    have hy1 : y.1 ≤ i := hyx.1
    have hy2 : y.2 ≤ j := hyx.2
    refine ⟨y.1, by omega, y.2, ?_, rfl⟩
    have hanti := D.rowLen_anti y.1 i hy1
    omega

private theorem mem_addColR {D : YoungDiagram} {r : ℕ} {x : ℕ × ℕ} :
    x ∈ addColR D r ↔ x.1 < r ∧ x.2 < D.rowLen x.1 + 1 := by
  rcases x with ⟨a, b⟩
  rw [← YoungDiagram.mem_cells]
  simp only [addColR, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hir, j, hj, rfl, rfl⟩; exact ⟨hir, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨a, h1, b, h2, rfl, rfl⟩

private theorem rowLen_addColR (D : YoungDiagram) (r i : ℕ) :
    (addColR D r).rowLen i = if i < r then D.rowLen i + 1 else 0 := by
  split_ifs with hi
  · refine le_antisymm ?_ ?_
    · by_contra h
      have hmem : (i, D.rowLen i + 1) ∈ addColR D r :=
        (addColR D r).mem_iff_lt_rowLen.2 (by omega)
      have := mem_addColR.1 hmem
      dsimp only at this
      omega
    · by_contra h
      have hmem : (i, (addColR D r).rowLen i) ∈ addColR D r :=
        mem_addColR.2 ⟨hi, by dsimp only; omega⟩
      have := (addColR D r).mem_iff_lt_rowLen.1 hmem
      omega
  · by_contra h
    have hmem : (i, 0) ∈ addColR D r :=
      (addColR D r).mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
    exact hi (mem_addColR.1 hmem).1

private theorem colLen_addColR (D : YoungDiagram) (r : ℕ) :
    (addColR D r).colLen 0 = r := by
  refine le_antisymm ?_ ?_
  · by_contra h
    have hmem : (r, 0) ∈ addColR D r :=
      (addColR D r).mem_iff_lt_colLen.2 (by omega)
    have := mem_addColR.1 hmem
    omega
  · by_contra h
    have hmem : ((addColR D r).colLen 0, 0) ∈ addColR D r :=
      mem_addColR.2 ⟨by omega, Nat.succ_pos _⟩
    have := (addColR D r).mem_iff_lt_colLen.1 hmem
    omega

private theorem card_addColR {D : YoungDiagram} {r : ℕ} (hcol : D.colLen 0 ≤ r) :
    (addColR D r).card = D.card + r := by
  have h1 : (addColR D r).card = ∑ i ∈ Finset.range r, (D.rowLen i + 1) := by
    rw [YoungDiagram.card, addColR, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2), Finset.card_range]
    · intro i _ j _ hij
      exact Finset.disjoint_left.2 fun x hxi hxj => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hxi
        obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hxj
        exact hij (Prod.ext_iff.1 h2).1.symm
  have h2 : D.card = ∑ i ∈ Finset.range r, D.rowLen i := by
    have hcells : D.cells = (Finset.range r).biUnion fun i => (Finset.range
      (D.rowLen i)).image fun j => (i, j) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq, YoungDiagram.mem_iff_lt_rowLen]
      constructor
      · intro hj
        have hi : i < r := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1
          (D.up_left_mem le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.2 hj))) hcol
        exact ⟨i, hi, j, hj, rfl, rfl⟩
      · rintro ⟨i', _, j', hj', rfl, rfl⟩; exact hj'
    rw [YoungDiagram.card, hcells, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2), Finset.card_range]
    · intro i _ j _ hij
      exact Finset.disjoint_left.2 fun x hxi hxj => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hxi
        obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hxj
        exact hij (Prod.ext_iff.1 h2).1.symm
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, h2]

private def deltaPlus {a r : ℕ} (δ : Nat.Partition a)
    (hcol : (YoungDiagram.ofPartition δ).colLen 0 ≤ r) : Nat.Partition (a + r) :=
  (addColR (YoungDiagram.ofPartition δ) r).toPartition (by
    rw [card_addColR hcol, YoungDiagram.card_ofPartition])

private theorem deltaPlus_ofPartition {a r : ℕ} (δ : Nat.Partition a)
    (hcol : (YoungDiagram.ofPartition δ).colLen 0 ≤ r) :
    YoungDiagram.ofPartition (deltaPlus δ hcol) = addColR (YoungDiagram.ofPartition δ) r :=
  YoungDiagram.ofPartition_toPartition _

private def subColR (D : YoungDiagram) (r : ℕ) : YoungDiagram where
  cells := (Finset.range r).biUnion fun i => (Finset.range (D.rowLen i - 1)).image fun j => (i, j)
  isLowerSet := by
    intro x y hyx hx
    simp only [Finset.coe_biUnion, Finset.coe_range, Finset.coe_image, Set.mem_iUnion,
      Set.mem_Iio, Set.mem_image] at hx ⊢
    obtain ⟨i, hir, j, hj, rfl⟩ := hx
    have hy1 : y.1 ≤ i := hyx.1
    have hy2 : y.2 ≤ j := hyx.2
    refine ⟨y.1, by omega, y.2, ?_, rfl⟩
    have hanti := D.rowLen_anti y.1 i hy1
    omega

private theorem mem_subColR {D : YoungDiagram} {r : ℕ} {x : ℕ × ℕ} :
    x ∈ subColR D r ↔ x.1 < r ∧ x.2 < D.rowLen x.1 - 1 := by
  rcases x with ⟨a, b⟩
  rw [← YoungDiagram.mem_cells]
  simp only [subColR, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hir, j, hj, rfl, rfl⟩; exact ⟨hir, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨a, h1, b, h2, rfl, rfl⟩

private theorem rowLen_subColR (D : YoungDiagram) (r i : ℕ) :
    (subColR D r).rowLen i = if i < r then D.rowLen i - 1 else 0 := by
  split_ifs with hi
  · refine le_antisymm ?_ ?_
    · by_contra h
      have hmem : (i, D.rowLen i - 1) ∈ subColR D r :=
        (subColR D r).mem_iff_lt_rowLen.2 (by omega)
      have := mem_subColR.1 hmem
      dsimp only at this
      omega
    · by_contra h
      have hmem : (i, (subColR D r).rowLen i) ∈ subColR D r :=
        mem_subColR.2 ⟨hi, by dsimp only; omega⟩
      have := (subColR D r).mem_iff_lt_rowLen.1 hmem
      omega
  · by_contra h
    have hmem : (i, 0) ∈ subColR D r :=
      (subColR D r).mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
    exact hi (mem_subColR.1 hmem).1

private theorem addColR_subColR {D : YoungDiagram} {r : ℕ} (hcol : D.colLen 0 ≤ r)
    (hge : ∀ i < r, 1 ≤ D.rowLen i) : addColR (subColR D r) r = D := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_addColR, rowLen_subColR,
    YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < r
  · have h1 := hge i hi
    simp only [hi, ite_true, true_and]
    omega
  · simp only [hi, false_and, false_iff]
    intro hj
    exact hi (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1
      (D.up_left_mem le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.2 hj))) hcol)

/-! #### Partial-transpose factorization of the full-swap operator `cSwap` -/

/-- `signN a p le_rfl = blockRightAlg (a + p ≤ a + p + p) (centralIdempotent (colPart (a + p +
p - (a + p))))`. -/
private theorem signN_eq_blockRightAlg (a p : ℕ) :
    signN (n := a + p + p) a p le_rfl =
      blockRightAlg (Nat.le_add_right (a + p) p)
        (centralIdempotent (colPart (a + p + p - (a + p)))) := by
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  let eP : Fin p ≃ Fin (a + p + p - (a + p)) := finCongr (by omega)
  rw [signN, centralIdempotent_colPart, map_smul, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv eP.permCongr _ _ fun σ => ?_
  rw [map_smul, blockRightAlg_single, smul_smul, Perm.sign_permCongr]
  have hfac : (a + p + p - (a + p)).factorial = p.factorial := by
    congr 1; omega
  rw [hfac]
  congr 1
  · ring
  · congr 1
    rw [shiftHom_eq_segHom]
    ext i
    by_cases hi : i.val < a + p
    · have hnot : ¬ InSeg (a + p) p i := by simp [InSeg]; omega
      rw [segHom_apply_not _ _ _ _ hnot]
      have he : i = blockEquiv hm_n (Sum.inl ⟨i.val, hi⟩) :=
        Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_left])
      have hbp : blockPerm hm_n 1 (eP.permCongr σ) i = i := by
        conv_lhs => rw [he]
        simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl, Perm.coe_one, id_eq]
        exact he.symm
      exact congrArg Fin.val hbp.symm
    · set j : Fin p := ⟨i.val - (a + p), by omega⟩
      have he1 : i = ⟨a + p + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
      have he2 : i = blockEquiv hm_n (Sum.inr (eP j)) :=
        Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_right, eP, j]; omega)
      have hbp : blockPerm hm_n 1 (eP.permCongr σ) i = blockEquiv hm_n (Sum.inr (eP (σ j))) := by
        conv_lhs => rw [he2]
        simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inr, Equiv.symm_apply_apply]
      rw [hbp]
      conv_lhs => rw [he1]
      rw [segHom_apply_seg]
      simp [blockEquiv, finSumFinEquiv_apply_right, eP]

private theorem signN_mul_blockSwap {a p : ℕ} :
    let ha_m : a ≤ a + p := Nat.le_add_right a p
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    signN (n := a + p + p) a p le_rfl * MonoidAlgebra.single (blockSwap a p) (1 : ℂ) =
      MonoidAlgebra.single (blockSwap a p) (1 : ℂ) *
        blockLeftAlg hm_n (blockRightAlg ha_m (centralIdempotent (colPart (a + p - a)))) := by
  intro ha_m hm_n
  let ePn : Fin (a + p + p - (a + p)) ≃ Fin (a + p - a) := finCongr (by omega)
  have h1 : signN (n := a + p + p) a p le_rfl =
      blockRightAlg hm_n (centralIdempotent (colPart (a + p + p - (a + p)))) :=
    signN_eq_blockRightAlg a p
  rw [h1, centralIdempotent_colPart, centralIdempotent_colPart, map_smul, map_sum, map_smul,
    map_sum, map_smul, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Fintype.sum_equiv ePn.permCongr _ _ fun σ => ?_
  rw [map_smul, blockRightAlg_single, map_smul, blockRightAlg_single, map_smul,
    blockLeftAlg_single, smul_smul, smul_smul, smul_mul_assoc, mul_smul_comm,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    Perm.sign_permCongr]
  have hfac : (a + p - a).factorial = (a + p + p - (a + p)).factorial := by congr 1; omega
  rw [hfac]
  congr 2
  -- `blockPerm hm_n 1 σ * blockSwap a p = blockSwap a p * blockPerm hm_n (blockPerm ha_m 1
  -- (ePn.permCongr σ)) 1`
  ext i
  simp only [Perm.mul_apply]
  by_cases h1 : i.val < a
  · have hw1 : blockSwap a p i = i := blockSwap_out i (Or.inl h1)
    have hhe : i = blockEquiv hm_n (Sum.inl (blockEquiv ha_m (Sum.inl ⟨i.val, h1⟩))) :=
      Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_left])
    have hl : blockPerm hm_n 1 σ i = i := by
      conv_lhs => rw [hhe]
      simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inl, Perm.one_apply]
      exact hhe.symm
    have hr : blockPerm hm_n (blockPerm ha_m 1 (ePn.permCongr σ)) 1 i = i := by
      conv_lhs => rw [hhe]
      simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inl, Perm.one_apply]
      exact hhe.symm
    rw [hw1, hl, hr, hw1]
  · by_cases h2 : i.val < a + p
    · set j : Fin p := ⟨i.val - a, by omega⟩
      have hwi : blockSwap a p i = ⟨a + p + j.val, by omega⟩ := by
        have hi_eq' : i = ⟨a + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
        exact (congrArg (blockSwap a p) hi_eq').trans (blockSwap_old le_rfl j.val j.isLt)
      have hwi_eq : (⟨a + p + j.val, by omega⟩ : Fin (a + p + p)) =
          blockEquiv hm_n (Sum.inr ⟨j.val, by omega⟩) :=
        Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_right])
      have hi_eq : i = blockEquiv hm_n (Sum.inl (blockEquiv ha_m (Sum.inr ⟨j.val, by omega⟩))) :=
        Fin.ext (by
          simp [blockEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, j]
          omega)
      have hl : blockPerm hm_n 1 σ (blockSwap a p i) =
          blockEquiv hm_n (Sum.inr (σ ⟨j.val, by omega⟩)) := by
        rw [hwi, hwi_eq]; simp [blockPerm, Equiv.permCongr_apply]
      have hr1 : blockPerm hm_n (blockPerm ha_m 1 (ePn.permCongr σ)) 1 i =
          ⟨a + (σ ⟨j.val, by omega⟩).val, by omega⟩ := by
        conv_lhs => rw [hi_eq]
        simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl, Sum.map_inr]
        apply Fin.ext
        simp [blockEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, ePn]
      rw [hl, hr1, blockSwap_old le_rfl _ (by have := (σ ⟨j.val, by omega⟩).isLt; omega)]
      simp [blockEquiv, finSumFinEquiv_apply_right]
    · set j : Fin p := ⟨i.val - (a + p), by omega⟩
      have hwi : blockSwap a p i = ⟨a + j.val, by omega⟩ := by
        have hi_eq' : i = ⟨a + p + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
        exact (congrArg (blockSwap a p) hi_eq').trans (blockSwap_new le_rfl j.val j.isLt)
      have hwi_eq : (⟨a + j.val, by omega⟩ : Fin (a + p + p)) =
          blockEquiv hm_n (Sum.inl ⟨a + j.val, by omega⟩) :=
        Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_left])
      have hi_eq : i = blockEquiv hm_n (Sum.inr ⟨j.val, by omega⟩) :=
        Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_right, j]; omega)
      have hl : blockPerm hm_n 1 σ (blockSwap a p i) = blockSwap a p i := by
        rw [hwi]
        conv_lhs => rw [hwi_eq]
        simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl, Perm.one_apply]
        exact hwi_eq.symm
      have hr : blockPerm hm_n (blockPerm ha_m 1 (ePn.permCongr σ)) 1 i = i := by
        conv_lhs => rw [hi_eq]
        simp only [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inr, Perm.one_apply]
        exact hi_eq.symm
      rw [hl, hr]

private theorem tensorAction_swap_projector {a p r : ℕ}
    (β : Nat.Partition (a + p)) (δ : Nat.Partition a) :
    let ha_m : a ≤ a + p := Nat.le_add_right a p
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let Qδ : Matrix (Fin (a + p) → Fin r) (Fin (a + p) → Fin r) ℂ :=
      centralProj (d := r) β *
        kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a + p - a)))
    let q := blockLeftAlg hm_n (E ha_m δ * centralIdempotent β) * signN a p le_rfl
    tensorAction (d := r) (q * MonoidAlgebra.single (blockSwap a p) (1 : ℂ) * q) =
      kronMat hm_n Qδ 1 * permTensorMat (blockSwap a p) * kronMat hm_n Qδ 1 := by
  intro ha_m hm_n Qδ q
  have hS_swap := signN_mul_blockSwap (a := a) (p := p)
  have hswap_S : MonoidAlgebra.single (blockSwap a p) (1 : ℂ) * signN (n := a + p + p) a p le_rfl =
      blockLeftAlg hm_n (blockRightAlg ha_m (centralIdempotent (colPart (a + p - a)))) *
        MonoidAlgebra.single (blockSwap a p) (1 : ℂ) := by
    have h1 := congrArg (fun x => MonoidAlgebra.single (blockSwap a p) (1 : ℂ) * x *
        MonoidAlgebra.single (blockSwap a p) (1 : ℂ)) hS_swap
    simp only [mul_assoc, MonoidAlgebra.single_mul_single, mul_one, blockSwap_mul_self,
      ← MonoidAlgebra.one_def] at h1
    simp only [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one, blockSwap_mul_self,
      ← MonoidAlgebra.one_def, one_mul] at h1
    simpa [mul_one] using h1
  set L := blockLeftAlg hm_n (E ha_m δ * centralIdempotent β)
  set Snew := signN (n := a + p + p) a p le_rfl
  set Sold := blockLeftAlg hm_n (blockRightAlg ha_m (centralIdempotent (colPart (a + p - a))))
  set W := MonoidAlgebra.single (blockSwap a p) (1 : ℂ)
  have hLS : L * Snew = Snew * L := by
    rw [show Snew = blockRightAlg hm_n (centralIdempotent (colPart (a + p + p - (a + p)))) from
      signN_eq_blockRightAlg a p]
    have hcomm : ∀ (x : MonoidAlgebra ℂ (Perm (Fin (a + p))))
        (y : MonoidAlgebra ℂ (Perm (Fin (a + p + p - (a + p))))),
        blockLeftAlg hm_n x * blockRightAlg hm_n y = blockRightAlg hm_n y *
          blockLeftAlg hm_n x := by
      intro x y
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
      | single σ s =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add y₁ y₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
        | single τ t =>
          rw [blockLeftAlg_single, blockRightAlg_single, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single]
          congr 1
          · change blockHom hm_n (σ, 1) * blockHom hm_n (1, τ) =
              blockHom hm_n (1, τ) * blockHom hm_n (σ, 1)
            rw [← map_mul, ← map_mul]; simp
          · ring
    exact hcomm _ _
  have hSnew2 : Snew * Snew = Snew := by
    rw [show Snew = blockRightAlg hm_n (centralIdempotent (colPart (a + p + p - (a + p)))) from
      signN_eq_blockRightAlg a p, ← map_mul, centralIdempotent_mul_self]
  have hSold2 : Sold * Sold = Sold := by
    rw [← map_mul, ← map_mul, centralIdempotent_mul_self]
  have hqWq_alg : q * W * q = (L * Sold) * W * (L * Sold) := by
    calc (L * Snew) * W * (L * Snew)
        = L * (Snew * W) * (Snew * L) := by
            conv_rhs => rw [← hLS]
            simp only [mul_assoc]
      _ = L * (W * Sold) * (Snew * L) := by rw [hS_swap]
      _ = L * W * (Sold * Snew) * L := by simp only [mul_assoc]
      _ = L * (W * Snew) * Sold * L := by
          have hSS : Sold * Snew = Snew * Sold := by
            rw [show Snew = blockRightAlg hm_n (centralIdempotent (colPart (a + p + p - (a +
              p)))) from
              signN_eq_blockRightAlg a p]
            have hcomm : ∀ (x : MonoidAlgebra ℂ (Perm (Fin (a + p))))
                (y : MonoidAlgebra ℂ (Perm (Fin (a + p + p - (a + p))))),
                blockLeftAlg hm_n x * blockRightAlg hm_n y =
                  blockRightAlg hm_n y * blockLeftAlg hm_n x := by
              intro x y
              induction x using MonoidAlgebra.induction_linear with
              | zero => simp
              | add x₁ x₂ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
              | single σ s =>
                induction y using MonoidAlgebra.induction_linear with
                | zero => simp
                | add y₁ y₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
                | single τ t =>
                  rw [blockLeftAlg_single, blockRightAlg_single, MonoidAlgebra.single_mul_single,
                    MonoidAlgebra.single_mul_single]
                  congr 1
                  · change blockHom hm_n (σ, 1) * blockHom hm_n (1, τ) =
                      blockHom hm_n (1, τ) * blockHom hm_n (σ, 1)
                    rw [← map_mul, ← map_mul]; simp
                  · ring
            exact hcomm _ _
          rw [hSS]; simp only [mul_assoc]
      _ = L * (Sold * W) * Sold * L := by rw [hswap_S]
      _ = (L * Sold) * W * (L * Sold) := by
          have hLSold : Sold * L = L * Sold := by
            rw [← map_mul, ← map_mul]
            congr 1
            have hcomm : ∀ (x : MonoidAlgebra ℂ (Perm (Fin a)))
                (y : MonoidAlgebra ℂ (Perm (Fin (a + p - a)))),
                blockLeftAlg ha_m x * blockRightAlg ha_m y =
                  blockRightAlg ha_m y * blockLeftAlg ha_m x := by
              intro x y
              induction x using MonoidAlgebra.induction_linear with
              | zero => simp
              | add x₁ x₂ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
              | single σ s =>
                induction y using MonoidAlgebra.induction_linear with
                | zero => simp
                | add y₁ y₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
                | single τ t =>
                  rw [blockLeftAlg_single, blockRightAlg_single, MonoidAlgebra.single_mul_single,
                    MonoidAlgebra.single_mul_single]
                  congr 1
                  · change blockHom ha_m (σ, 1) * blockHom ha_m (1, τ) =
                      blockHom ha_m (1, τ) * blockHom ha_m (σ, 1)
                    rw [← map_mul, ← map_mul]; simp
                  · ring
            calc blockRightAlg ha_m (centralIdempotent (colPart (a + p - a))) *
                  (E ha_m δ * centralIdempotent β)
                = (blockRightAlg ha_m (centralIdempotent (colPart (a + p - a))) *
                    blockLeftAlg ha_m (centralIdempotent δ)) * centralIdempotent β := by
                  rw [E, mul_assoc]
              _ = (E ha_m δ * blockRightAlg ha_m (centralIdempotent (colPart (a + p - a)))) *
                    centralIdempotent β := by rw [← hcomm, E]
              _ = (E ha_m δ * centralIdempotent β) *
                    blockRightAlg ha_m (centralIdempotent (colPart (a + p - a))) := by
                  rw [mul_assoc, centralIdempotent_mul_comm β, ← mul_assoc]
          simp only [mul_assoc]
          rw [hLSold]
  rw [hqWq_alg, map_mul, map_mul, tensorAction_single, one_smul]
  have hLSold_TA : tensorAction (d := r) (L * Sold) = kronMat hm_n Qδ 1 := by
    have h1 : L * Sold = blockLeftAlg hm_n (centralIdempotent β *
        (blockLeftAlg ha_m (centralIdempotent δ) *
          blockRightAlg ha_m (centralIdempotent (colPart (a + p - a))))) *
        blockRightAlg hm_n 1 := by
      rw [map_one, mul_one, ← map_mul]
      congr 1
      rw [E, centralIdempotent_mul_comm β, mul_assoc]
    rw [h1, tensorAction_blockLeft_mul_blockRight hm_n, map_one, map_mul,
      tensorAction_blockLeft_mul_blockRight ha_m]
    rfl
  rw [hLSold_TA]

/-- Partial transpose of `tensorAction (cSwap)` factors as `Mδᴴ * Mδ`, where `Mδ` is the contraction
of `Qδ = centralProj β * (centralProj δ ⊗ centralProj (1^p))`. -/
private theorem partialTrans_tensorAction_cSwap {a p r : ℕ} (β : Nat.Partition (a + p))
    (δ : Nat.Partition a) :
    let ha_m : a ≤ a + p := Nat.le_add_right a p
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let ePn : Fin (a + p + p - (a + p)) ≃ Fin (a + p - a) := finCongr (by omega)
    let Qδ : Matrix (Fin (a + p) → Fin r) (Fin (a + p) → Fin r) ℂ :=
      centralProj (d := r) β *
        kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a + p - a)))
    let Mδ : Matrix (Fin a → Fin r) (Fin (a + p + p) → Fin r) ℂ :=
      fun x₁ f => Qδ (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ePn.symm)) (splitFun hm_n f).1
    let q := blockLeftAlg hm_n (E ha_m δ * centralIdempotent β) * signN a p le_rfl
    partialTrans hm_n (tensorAction (d := r) (q * MonoidAlgebra.single (blockSwap a p) (1 : ℂ) *
      q)) =
      Mδᴴ * Mδ := by
  intro ha_m hm_n ePn Qδ Mδ q
  have hcommQ : centralProj (d := r) β *
      kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a + p - a))) =
      kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a + p - a))) *
        centralProj (d := r) β := by
    rw [centralProj, centralProj, centralProj, ← tensorAction_blockLeft_mul_blockRight ha_m,
      ← map_mul, ← map_mul, centralIdempotent_mul_comm]
  have hQδ_symm : Qδᵀ = Qδ := by
    have hkT : (kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a +
      p - a))))ᵀ =
        kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a + p - a))) := by
      ext f g
      simp only [Matrix.transpose_apply, kronMat]
      rw [← Matrix.transpose_apply (centralProj δ), centralProj_transpose,
        ← Matrix.transpose_apply (centralProj (colPart _)), centralProj_transpose]
    dsimp only [Qδ]
    rw [Matrix.transpose_mul, centralProj_transpose, hkT, ← hcommQ]
  have hQδ_herm : Qδᴴ = Qδ := by
    dsimp only [Qδ]
    rw [Matrix.conjTranspose_mul, kronMat_conjTranspose, (centralProj_isHermitian _).eq,
      (centralProj_isHermitian _).eq, (centralProj_isHermitian _).eq, ← hcommQ]
  have hTA_qWq := tensorAction_swap_projector (r := r) β δ
  rw [hTA_qWq]
  -- Explicit entrywise computation of `partialTrans hm_n ((Qδ ⊗ 1) * W * (Qδ ⊗ 1)) = Mδᴴ * Mδ`
  have hW_entry : ∀ (f g : Fin (a + p + p) → Fin r),
      (kronMat hm_n Qδ 1 * permTensorMat (d := r) (blockSwap a p) * kronMat hm_n Qδ 1 :
          Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ) f g =
        ∑ x₁ : Fin a → Fin r,
          Qδ (splitFun hm_n f).1 (joinFun ha_m x₁ ((splitFun hm_n g).2 ∘ ePn.symm)) *
          Qδ (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ePn.symm)) (splitFun hm_n g).1 := by
    intro f g
    simp only [Matrix.mul_apply, kronMat, Matrix.one_apply, permTensorMat_apply]
    have hinner : ∀ y : Fin (a + p + p) → Fin r,
        (∑ x : Fin (a + p + p) → Fin r,
          Qδ (splitFun hm_n f).1 (splitFun hm_n x).1 *
            (if (splitFun hm_n f).2 = (splitFun hm_n x).2 then 1 else 0) *
            (if y = x ∘ ⇑(blockSwap a p) then 1 else 0)) =
        Qδ (splitFun hm_n f).1 (splitFun hm_n (y ∘ ⇑(blockSwap a p))).1 *
          (if (splitFun hm_n f).2 = (splitFun hm_n (y ∘ ⇑(blockSwap a p))).2 then 1 else 0) := by
      intro y
      have hsq : (blockSwap a p : Perm (Fin (a + p + p))) * blockSwap a p = 1 :=
        blockSwap_mul_self a p
      have hinv : ∀ i : Fin (a + p + p), blockSwap a p (blockSwap a p i) = i := fun i =>
        congrFun (congrArg DFunLike.coe hsq) i
      have hiff : ∀ x : Fin (a + p + p) → Fin r,
          (y = x ∘ ⇑(blockSwap a p)) ↔ (x = y ∘ ⇑(blockSwap a p)) := fun x =>
        ⟨fun h => by funext i; simp [h, hinv],
         fun h => by funext i; simp [h, hinv]⟩
      simp_rw [hiff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ (y ∘ ⇑(blockSwap a p)), ite_eq_left (Finset.mem_univ _)]
    simp_rw [hinner]
    rw [← Fintype.sum_equiv (splitEquiv hm_n).symm _ _ fun pair => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
    rw [Fintype.sum_prod_type]
    simp only [splitFun_joinFun]
    rw [← Fintype.sum_equiv (splitEquiv ha_m).symm _ _ fun pair => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    -- Collapse `z₂ = (splitFun hm_n g).2` and `y₂ = (splitFun hm_n f).2 ∘ ePn.symm`
    have hsw_split : ∀ (u : Fin (a + p - a) → Fin r) (v : Fin (a + p + p - (a + p)) → Fin r),
        splitFun hm_n (joinFun hm_n (joinFun ha_m x₁ u) v ∘ ⇑(blockSwap a p)) =
          (joinFun ha_m x₁ (v ∘ ePn.symm), u ∘ ePn) := by
      intro u v
      apply Prod.ext
      · funext k
        simp only [splitFun, Function.comp_apply]
        by_cases hk : k.val < a
        · have hk1 : (blockEquiv hm_n (Sum.inl k)).val < a := by
            simpa [blockEquiv, finSumFinEquiv_apply_left] using hk
          rw [blockSwap_out _ (Or.inl hk1)]
          simp only [joinFun, Equiv.symm_apply_apply, Sum.elim_inl]
          have hk2 : k = blockEquiv ha_m (Sum.inl ⟨k.val, hk⟩) :=
            Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_left])
          conv_lhs => rw [hk2]; simp
          conv_rhs => rw [hk2]; simp
        · set j : Fin p := ⟨k.val - a, by omega⟩
          have hk1 : blockEquiv hm_n (Sum.inl k) = ⟨a + j.val, by omega⟩ :=
            Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_left, j]; omega)
          rw [hk1, blockSwap_old le_rfl j.val j.isLt]
          have hr : (⟨a + p + j.val, by omega⟩ : Fin (a + p + p)) =
              blockEquiv hm_n (Sum.inr ⟨j.val, by omega⟩) :=
            Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_right])
          rw [hr]
          simp only [joinFun, Equiv.symm_apply_apply, Sum.elim_inr]
          have hk2 : k = blockEquiv ha_m (Sum.inr ⟨j.val, by omega⟩) :=
            Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_right, j]; omega)
          conv_rhs => rw [hk2]; simp [ePn]
      · funext j
        simp only [splitFun, Function.comp_apply]
        have hj1 : blockEquiv hm_n (Sum.inr j) = ⟨a + p + j.val, by omega⟩ :=
          Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_right])
        rw [hj1, blockSwap_new le_rfl j.val (by omega)]
        have hl : (⟨a + j.val, by omega⟩ : Fin (a + p + p)) =
            blockEquiv hm_n (Sum.inl (blockEquiv ha_m (Sum.inr (ePn j)))) :=
          Fin.ext (by simp [blockEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, ePn])
        rw [hl]
        simp [joinFun]
    simp_rw [hsw_split]
    rw [Finset.sum_eq_single ((splitFun hm_n f).2 ∘ ePn.symm)]
    · rw [Finset.sum_eq_single (splitFun hm_n g).2]
      · have hcomp : ((splitFun hm_n f).2 ∘ ⇑ePn.symm) ∘ ⇑ePn = (splitFun hm_n f).2 := by
          funext j; simp
        simp [hcomp]
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : (splitFun hm_n f).2 ≠ u ∘ ⇑ePn := fun h => hu (by
        funext j; have := congrFun h (ePn.symm j); simpa using this.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext f g
  rw [partialTrans, hW_entry]
  simp only [splitFun_joinFun]
  change ∑ x₁ : Fin a → Fin r,
      Qδ (splitFun hm_n f).1 (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ⇑ePn.symm)) *
      Qδ (joinFun ha_m x₁ ((splitFun hm_n g).2 ∘ ⇑ePn.symm)) (splitFun hm_n g).1 =
    ∑ x₁ : Fin a → Fin r,
      star (Qδ (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ⇑ePn.symm)) (splitFun hm_n f).1) *
      Qδ (joinFun ha_m x₁ ((splitFun hm_n g).2 ∘ ⇑ePn.symm)) (splitFun hm_n g).1
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  congr 1
  have h1 := congrFun (congrFun hQδ_herm (splitFun hm_n f).1)
    (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ePn.symm))
  simpa [Matrix.conjTranspose_apply] using h1.symm

/-! #### Modular building blocks for pure peeling weights -/

/-- `tau γ (blockLeftAlg hk (e_α) * blockRightAlg hk (e_{(1^k)})) = f^α * lrCoeff hk γ α (1^k)`. -/
private theorem tau_blockLeft_mul_blockRight_colPart {M k : ℕ} (hk : k ≤ M)
    (γ : Nat.Partition M) (α : Nat.Partition k) :
    tau γ (blockLeftAlg hk (centralIdempotent α) *
      blockRightAlg hk (centralIdempotent (colPart (M - k)))) =
      spechtChar α 1 * lrCoeff hk γ α (colPart (M - k)) := by
  have hL : blockLeftAlg hk (centralIdempotent α) = ∑ σ : Perm (Fin k),
      (spechtChar α 1 / (k.factorial : ℂ) * spechtChar α σ) •
        MonoidAlgebra.single (blockPerm hk σ 1) (1 : ℂ) := by
    rw [centralIdempotent, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, blockLeftAlg_single, smul_smul]
  have hR : blockRightAlg hk (centralIdempotent (colPart (M - k))) =
      ∑ τ : Perm (Fin (M - k)),
        ((((M - k).factorial : ℂ)⁻¹ * ((Perm.sign τ : ℤ) : ℂ)) •
          MonoidAlgebra.single (blockPerm hk 1 τ) (1 : ℂ)) := by
    rw [centralIdempotent_colPart, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, blockRightAlg_single, smul_smul]
  rw [hL, hR, Finset.sum_mul]
  have hlin : ∀ {ι : Type} (s : Finset ι) (F : ι → MonoidAlgebra ℂ (Perm (Fin M))),
      tau γ (∑ x ∈ s, F x) = ∑ x ∈ s, tau γ (F x) := fun s F => by
    simp only [tau, MonoidAlgebra.coeff_sum, _root_.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hlin Finset.univ]
  have hterm : ∀ σ : Perm (Fin k),
      tau γ ((spechtChar α 1 / (k.factorial : ℂ) * spechtChar α σ) •
        MonoidAlgebra.single (blockPerm hk σ 1) (1 : ℂ) *
        ∑ τ : Perm (Fin (M - k)),
          (((M - k).factorial : ℂ)⁻¹ * ((Perm.sign τ : ℤ) : ℂ)) •
            MonoidAlgebra.single (blockPerm hk 1 τ) (1 : ℂ)) =
      ∑ τ : Perm (Fin (M - k)),
        (spechtChar α 1 / (k.factorial : ℂ) * spechtChar α σ *
          (((M - k).factorial : ℂ)⁻¹ * ((Perm.sign τ : ℤ) : ℂ))) *
          spechtChar γ (blockPerm hk σ τ) := by
    intro σ
    rw [Finset.mul_sum, hlin Finset.univ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one]
    have hbp : blockPerm hk σ 1 * blockPerm hk 1 τ = blockPerm hk σ τ := by
      change blockHom hk (σ, 1) * blockHom hk (1, τ) = blockHom hk (σ, τ)
      rw [← map_mul]; simp
    rw [hbp]
    classical
    simp only [tau, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp_rw [hterm]
  rw [lrCoeff, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [spechtChar_inv α, spechtChar_colPart, Perm.sign_inv]
  have h1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((M - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

/-- The Hodge-star rectangular intertwiner `J : (ℂ^r)^{⊗ (a+p+p)} → (ℂ^r)^{⊗ (a+r)}`. -/
private noncomputable def hodgeJ (a p r : ℕ) (hpr : p ≤ r) :
    Matrix (Fin (a + r) → Fin r) (Fin (a + p + p) → Fin r) ℂ :=
  kronRect (Nat.add_le_add_left hpr a) (Nat.le_add_right (a + p) p) (hodgeAdj a p r hpr)

private theorem hodgeJ_mul_conjTranspose (a p r : ℕ) (hpr : p ≤ r) :
    hodgeJ a p r hpr * (hodgeJ a p r hpr)ᴴ =
      ((p.factorial * (r - p).factorial : ℕ) : ℂ) •
        kronMat (Nat.add_le_add_left hpr a) 1 (centralProj (d := r) (colPart (a + r - (a +
          p)))) := by
  rw [hodgeJ, kronRect_conjTranspose, kronRect_mul_kronRect, hodgeAdj_mul_conjTranspose,
    kronRect_self, kronMat_smul_right]

private theorem hodgeJ_conjTranspose_mul (a p r : ℕ) (hpr : p ≤ r) :
    (hodgeJ a p r hpr)ᴴ * hodgeJ a p r hpr =
      ((p.factorial * (r - p).factorial : ℕ) : ℂ) •
        kronMat (Nat.le_add_right (a + p) p) 1
          (centralProj (d := r) (colPart (a + p + p - (a + p)))) := by
  rw [hodgeJ, kronRect_conjTranspose, kronRect_mul_kronRect, hodgeAdj_conjTranspose_mul,
    kronRect_self, kronMat_smul_right]

private theorem tensorMat_mul_hodgeJ (a p r : ℕ) (hpr : p ≤ r)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * hodgeJ a p r hpr =
      (U : Matrix (Fin r) (Fin r) ℂ).det •
        (hodgeJ a p r hpr *
          kronMat (Nat.le_add_right (a + p) p)
            (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ)))
            (tensorMat (fun _ : Fin (a + p + p - (a + p)) =>
              (U : Matrix (Fin r) (Fin r) ℂ).map star))) := by
  have hm_N : a + p ≤ a + r := Nat.add_le_add_left hpr a
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  rw [hodgeJ, ← kronMat_tensorMat hm_N (U : Matrix (Fin r) (Fin r) ℂ), kronMat_mul_kronRect,
    tensorMat_mul_hodgeAdj a p r hpr U]
  have hsmul : kronRect hm_N hm_n
      ((U : Matrix (Fin r) (Fin r) ℂ).det •
        (hodgeAdj a p r hpr *
          tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r)
            (Fin r) ℂ).map star))) =
      (U : Matrix (Fin r) (Fin r) ℂ).det •
        kronRect hm_N hm_n
          (hodgeAdj a p r hpr *
            tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r)
              (Fin r) ℂ).map star)) := by
    ext f g; simp [kronRect]
  rw [hsmul, Matrix.smul_mul]
  congr 1
  have h2 := kronRect_mul_kronMat hm_N hm_n
    (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ)))
    (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ).map star))
    (hodgeAdj a p r hpr)
  have h3 := kronMat_mul_kronRect hm_N hm_n
    (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ))) 1
    (hodgeAdj a p r hpr *
      tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ).map star))
  rw [Matrix.one_mul] at h3
  rw [← h3, ← h2]

private theorem hodgeJ_conjTranspose_mul_tensorMat (a p r : ℕ) (hpr : p ≤ r)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (hodgeJ a p r hpr)ᴴ * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) =
      (U : Matrix (Fin r) (Fin r) ℂ).det •
        (kronMat (Nat.le_add_right (a + p) p)
          (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ)))
          (tensorMat (fun _ : Fin (a + p + p - (a + p)) =>
            (U : Matrix (Fin r) (Fin r) ℂ).map star)) * (hodgeJ a p r hpr)ᴴ) := by
  have hm_N : a + p ≤ a + r := Nat.add_le_add_left hpr a
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  rw [hodgeJ, ← kronMat_tensorMat hm_N (U : Matrix (Fin r) (Fin r) ℂ), kronRect_conjTranspose,
    kronRect_mul_kronMat, hodgeAdj_conjTranspose_mul_tensorMat a p r hpr U]
  have hsmul : kronRect hm_n hm_N
      ((U : Matrix (Fin r) (Fin r) ℂ).det •
        (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ).map star) *
          (hodgeAdj a p r hpr)ᴴ)) =
      (U : Matrix (Fin r) (Fin r) ℂ).det •
        kronRect hm_n hm_N
          (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r)
            (Fin r) ℂ).map star) *
            (hodgeAdj a p r hpr)ᴴ) := by
    ext f g; simp [kronRect]
  rw [hsmul, Matrix.mul_smul]
  congr 1
  have h2 := kronMat_mul_kronRect hm_n hm_N
    (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ)))
    (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ).map star))
    (hodgeAdj a p r hpr)ᴴ
  have h3 := kronRect_mul_kronMat hm_n hm_N
    (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ))) 1
    (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ).map star) *
      (hodgeAdj a p r hpr)ᴴ)
  rw [Matrix.mul_one] at h3
  rw [← h3, ← h2]

private theorem hodgeJ_conj_U (a p r : ℕ) (hpr : p ≤ r)
    (X : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hXU : kronMat (Nat.le_add_right (a + p) p)
        (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ)))
        (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r)
          (Fin r) ℂ).map star)) * X =
      X * kronMat (Nat.le_add_right (a + p) p)
        (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ)))
        (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r)
          (Fin r) ℂ).map star))) :
    tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) *
        (hodgeJ a p r hpr * X * (hodgeJ a p r hpr)ᴴ) =
      (hodgeJ a p r hpr * X * (hodgeJ a p r hpr)ᴴ) *
        tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) := by
  set J := hodgeJ a p r hpr
  set MU : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ)
  set KU := kronMat (Nat.le_add_right (a + p) p)
    (tensorMat (fun _ : Fin (a + p) => MU))
    (tensorMat (fun _ : Fin (a + p + p - (a + p)) => MU.map star))
  have hL : tensorMat (fun _ : Fin (a + r) => MU) * J = MU.det • (J * KU) :=
    tensorMat_mul_hodgeJ a p r hpr U
  have hR : Jᴴ * tensorMat (fun _ : Fin (a + r) => MU) = MU.det • (KU * Jᴴ) :=
    hodgeJ_conjTranspose_mul_tensorMat a p r hpr U
  calc tensorMat (fun _ : Fin (a + r) => MU) * (J * X * Jᴴ)
      = (tensorMat (fun _ : Fin (a + r) => MU) * J) * X * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = MU.det • (J * (KU * X) * Jᴴ) := by rw [hL]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = MU.det • (J * (X * KU) * Jᴴ) := by rw [hXU]
    _ = J * X * (MU.det • (KU * Jᴴ)) := by simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (J * X * Jᴴ) * tensorMat (fun _ : Fin (a + r) => MU) := by
        rw [← hR]; simp only [Matrix.mul_assoc]

private theorem hodgeJ_conj_S (a p r : ℕ) (hpr : p ≤ r)
    (X : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ)
    (σ : Perm (Fin (a + p))) (τ : Perm (Fin (a + r - (a + p))))
    (hXσ : permTensorMat (d := r) (blockPerm (Nat.le_add_right (a + p) p) σ 1) * X =
      X * permTensorMat (d := r) (blockPerm (Nat.le_add_right (a + p) p) σ 1)) :
    permTensorMat (d := r) (blockPerm (Nat.add_le_add_left hpr a) σ τ) *
        (hodgeJ a p r hpr * X * (hodgeJ a p r hpr)ᴴ) =
      (hodgeJ a p r hpr * X * (hodgeJ a p r hpr)ᴴ) *
        permTensorMat (d := r) (blockPerm (Nat.add_le_add_left hpr a) σ τ) := by
  have hm_N : a + p ≤ a + r := Nat.add_le_add_left hpr a
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  set J := hodgeJ a p r hpr
  have hL : ∀ (σ' : Perm (Fin (a + p))) (τ' : Perm (Fin (a + r - (a + p)))),
      permTensorMat (d := r) (blockPerm hm_N σ' τ') * J =
        ((Perm.sign τ' : ℤ) : ℂ) • (J * permTensorMat (d := r) (blockPerm hm_n σ' 1)) := by
    intro σ' τ'
    rw [show J = kronRect hm_N hm_n (hodgeAdj a p r hpr) from rfl,
      ← kronMat_permTensorMat hm_N σ' τ', kronMat_mul_kronRect,
      show permTensorMat (d := r) τ' * hodgeAdj a p r hpr =
        ((Perm.sign τ' : ℤ) : ℂ) • hodgeAdj a p r hpr from permTensorMat_mul_hodgeAdj a p r hpr τ',
      show kronRect hm_N hm_n (((Perm.sign τ' : ℤ) : ℂ) • hodgeAdj a p r hpr) =
        ((Perm.sign τ' : ℤ) : ℂ) • kronRect hm_N hm_n (hodgeAdj a p r hpr) by
        ext f g; simp [kronRect],
      Matrix.smul_mul, ← kronMat_permTensorMat hm_n σ' 1, permTensorMat_one]
  have hR : Jᴴ * permTensorMat (d := r) (blockPerm hm_N σ τ) =
      ((Perm.sign τ : ℤ) : ℂ) • (permTensorMat (d := r) (blockPerm hm_n σ 1) * Jᴴ) := by
    have h1 := congrArg Matrix.conjTranspose (hL σ⁻¹ τ⁻¹)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, permTensorMat_conjTranspose,
      star_intCast, Perm.sign_inv] at h1
    have hinv1 : (blockPerm hm_N σ⁻¹ τ⁻¹)⁻¹ = blockPerm hm_N σ τ := by
      change (blockHom hm_N (σ⁻¹, τ⁻¹))⁻¹ = blockHom hm_N (σ, τ); rw [← map_inv]; simp
    have hinv2 : (blockPerm hm_n σ⁻¹ 1)⁻¹ = blockPerm hm_n σ 1 := by
      change (blockHom hm_n (σ⁻¹, 1))⁻¹ = blockHom hm_n (σ, 1); rw [← map_inv]; simp
    rw [hinv1, hinv2] at h1
    exact h1
  calc permTensorMat (d := r) (blockPerm hm_N σ τ) * (J * X * Jᴴ)
      = (permTensorMat (d := r) (blockPerm hm_N σ τ) * J) * X * Jᴴ :=
        by simp only [Matrix.mul_assoc]
    _ = ((Perm.sign τ : ℤ) : ℂ) • (J * (permTensorMat (d := r) (blockPerm hm_n σ 1) * X) * Jᴴ) := by
        rw [hL σ τ]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((Perm.sign τ : ℤ) : ℂ) • (J * (X * permTensorMat (d := r) (blockPerm hm_n σ 1)) * Jᴴ) := by
        rw [hXσ]
    _ = J * X * (((Perm.sign τ : ℤ) : ℂ) • (permTensorMat (d := r) (blockPerm hm_n σ 1) * Jᴴ)) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (J * X * Jᴴ) * permTensorMat (d := r) (blockPerm hm_N σ τ) := by
        rw [← hR]; simp only [Matrix.mul_assoc]

/-- The block projectors `BN`, `Bn`, `Pγ` for pure peeling. -/
private noncomputable def purePeelingBN {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p)) :
    Matrix (Fin (a + r) → Fin r) (Fin (a + r) → Fin r) ℂ :=
  kronMat (Nat.add_le_add_left hpr a) (centralProj (d := r) β)
    (centralProj (d := r) (colPart (a + r - (a + p))))

private noncomputable def purePeelingBn {a p : ℕ} (r : ℕ) (β : Nat.Partition (a + p)) :
    Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ :=
  kronMat (Nat.le_add_right (a + p) p) (centralProj (d := r) β)
    (centralProj (d := r) (colPart (a + p + p - (a + p))))

private noncomputable def purePeelingPγ {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p))
    (γ : Nat.Partition (a + r)) :
    Matrix (Fin (a + r) → Fin r) (Fin (a + r) → Fin r) ℂ :=
  purePeelingBN hpr β * centralProj (d := r) γ

private theorem purePeelingBN_alg {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p)) :
    purePeelingBN hpr β = tensorAction (d := r)
      (blockLeftAlg (Nat.add_le_add_left hpr a) (centralIdempotent β) *
        blockRightAlg (Nat.add_le_add_left hpr a) (centralIdempotent (colPart (a + r - (a +
          p))))) :=
  (tensorAction_blockLeft_mul_blockRight (Nat.add_le_add_left hpr a) _ _).symm

private theorem purePeelingBn_alg {a p : ℕ} (r : ℕ) (β : Nat.Partition (a + p)) :
    purePeelingBn r β = tensorAction (d := r)
      (blockLeftAlg (Nat.le_add_right (a + p) p) (centralIdempotent β) *
        blockRightAlg (Nat.le_add_right (a + p) p)
          (centralIdempotent (colPart (a + p + p - (a + p))))) :=
  (tensorAction_blockLeft_mul_blockRight (Nat.le_add_right (a + p) p) _ _).symm

private theorem purePeelingBN_comm_centralProj {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (γ : Nat.Partition (a + r)) :
    purePeelingBN hpr β * centralProj (d := r) γ = centralProj (d := r) γ *
      purePeelingBN hpr β := by
  rw [purePeelingBN_alg, centralProj, ← map_mul, ← map_mul, centralIdempotent_mul_comm]

private theorem purePeelingBN_isHermitian {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p)) :
    (purePeelingBN hpr β).IsHermitian := by
  change (purePeelingBN hpr β)ᴴ = purePeelingBN hpr β
  rw [purePeelingBN, kronMat_conjTranspose, (centralProj_isHermitian β).eq,
    (centralProj_isHermitian _).eq]

private theorem purePeelingPγ_mul_self {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p))
    (γ : Nat.Partition (a + r)) :
    purePeelingPγ hpr β γ * purePeelingPγ hpr β γ = purePeelingPγ hpr β γ := by
  have hBN2 : purePeelingBN hpr β * purePeelingBN hpr β = purePeelingBN hpr β := by
    rw [purePeelingBN, kronMat_mul, centralProj_mul_self, centralProj_mul_self]
  calc purePeelingBN hpr β * centralProj (d := r) γ * (purePeelingBN hpr β * centralProj (d := r) γ)
      = (purePeelingBN hpr β * purePeelingBN hpr β) *
          (centralProj (d := r) γ * centralProj (d := r) γ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (centralProj (d := r) γ), ← purePeelingBN_comm_centralProj,
          Matrix.mul_assoc]
    _ = purePeelingBN hpr β * centralProj (d := r) γ := by rw [hBN2, centralProj_mul_self]

private theorem purePeelingPγ_isHermitian {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p))
    (γ : Nat.Partition (a + r)) : (purePeelingPγ hpr β γ).IsHermitian := by
  change (purePeelingBN hpr β * centralProj (d := r) γ)ᴴ = purePeelingBN hpr β *
    centralProj (d := r) γ
  rw [Matrix.conjTranspose_mul, (centralProj_isHermitian γ).eq,
    (purePeelingBN_isHermitian hpr β).eq,
    purePeelingBN_comm_centralProj]

private theorem purePeelingPγ_posSemidef {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p))
    (γ : Nat.Partition (a + r)) : (purePeelingPγ hpr β γ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (purePeelingPγ hpr β γ)
  rwa [(purePeelingPγ_isHermitian hpr β γ).eq, purePeelingPγ_mul_self] at h

private theorem purePeelingPγ_trace {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p))
    (γ : Nat.Partition (a + r)) :
    Matrix.trace (purePeelingPγ hpr β γ) =
      ((schurPoly (YoungDiagram.ofPartition γ) (fun _ : Fin r => (1 : ℝ)) : ℝ) : ℂ) *
        spechtChar β 1 * lrCoeff (Nat.add_le_add_left hpr a) γ β (colPart (a + r - (a + p))) := by
  rw [purePeelingPγ, purePeelingBN_alg, trace_tensorAction_mul_centralProj γ,
    tau_blockLeft_mul_blockRight_colPart]; ring

private theorem purePeelingBN_mul_hodgeJ {a p r : ℕ} (hpr : p ≤ r) (β : Nat.Partition (a + p)) :
    purePeelingBN hpr β * hodgeJ a p r hpr =
      hodgeJ a p r hpr * kronMat (Nat.le_add_right (a + p) p) (centralProj (d := r) β) 1 := by
  rw [purePeelingBN, hodgeJ, kronMat_mul_kronRect]
  congr 1
  have hS_hodge : centralProj (d := r) (colPart (a + r - (a + p))) * hodgeAdj a p r hpr =
      hodgeAdj a p r hpr := by
    rw [centralProj_eq_sum, Matrix.sum_mul]
    have ht : ∀ τ : Perm (Fin (a + r - (a + p))),
        (spechtChar (colPart (a + r - (a + p))) 1 / ((a + r - (a + p)).factorial : ℂ) *
          spechtChar (colPart (a + r - (a + p))) τ) • permTensorMat (d := r) τ *
            hodgeAdj a p r hpr =
        (((a + r - (a + p)).factorial : ℂ)⁻¹) • hodgeAdj a p r hpr := fun τ => by
      rw [Matrix.smul_mul,
        show permTensorMat (d := r) τ * hodgeAdj a p r hpr =
          ((Perm.sign τ : ℤ) : ℂ) • hodgeAdj a p r hpr from permTensorMat_mul_hodgeAdj a p r hpr τ,
        smul_smul, spechtChar_colPart,
        spechtChar_colPart, map_one, Units.val_one, Int.cast_one]
      have hsq : ((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
      congr 1
      rw [one_div, mul_assoc, hsq, mul_one]
    simp_rw [ht]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]
  rw [hS_hodge]

/-! #### Bijection between legal vertical removals `δ ⊢ a` and `γ = δ + (1^r) ⊢ a + r` -/

private theorem isLegalRem_colLen {a p r : ℕ} {β : Nat.Partition (a + p)}
    (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    {δ : Nat.Partition a} (hδ : IsLegalRem β δ) :
    (YoungDiagram.ofPartition δ).colLen 0 ≤ r := by
  by_contra h
  have hmem : (r, 0) ∈ (YoungDiagram.ofPartition δ).cells :=
    (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
  have hlt := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 (hδ.1 hmem))
  omega

private theorem lrCoeff_deltaPlus_beta {a p r : ℕ} (hpr : p ≤ r)
    {β : Nat.Partition (a + p)} (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    {δ : Nat.Partition a} (hδ : IsLegalRem β δ) :
    lrCoeff (Nat.add_le_add_left hpr a) (deltaPlus δ (isLegalRem_colLen hβ_colLen hδ)) β
      (colPart (a + r - (a + p))) = 1 := by
  rw [lrCoeff_colPart (Nat.add_le_add_left hpr a)]
  refine ite_eq_left ⟨?_, ?_⟩
  · intro x hx
    rw [YoungDiagram.mem_cells] at hx ⊢
    rw [deltaPlus_ofPartition, mem_addColR]
    have hx1 : x.1 < r := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1
      ((YoungDiagram.ofPartition β).up_left_mem le_rfl (Nat.zero_le _) hx)) hβ_colLen
    have hx2 := YoungDiagram.mem_iff_lt_rowLen.1 hx
    have hle := (isLegalRem_rowLen hδ x.1).2
    exact ⟨hx1, by omega⟩
  · intro x hx hx'
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      deltaPlus_ofPartition, mem_addColR, YoungDiagram.mem_iff_lt_rowLen] at hx hx'
    dsimp only at hx'
    have hle := (isLegalRem_rowLen hδ x.1).1
    omega

private theorem eq_deltaPlus_of_lrCoeff_ne_zero {a r : ℕ} {δ : Nat.Partition a}
    (hδ_col : (YoungDiagram.ofPartition δ).colLen 0 ≤ r) (γ : Nat.Partition (a + r))
    (hγcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ r)
    (hlr : lrCoeff (Nat.le_add_right a r) γ δ (colPart (a + r - a)) ≠ 0) :
    γ = deltaPlus δ hδ_col := by
  rw [lrCoeff_colPart (Nat.le_add_right a r)] at hlr
  have hgood : (YoungDiagram.ofPartition δ).cells ⊆ (YoungDiagram.ofPartition γ).cells ∧
      NoHoriz ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition δ).cells) := by
    by_contra hn; exact hlr (ite_eq_right hn)
  have hrow_bounds : ∀ i < r, (YoungDiagram.ofPartition δ).rowLen i ≤
    (YoungDiagram.ofPartition γ).rowLen i ∧
      (YoungDiagram.ofPartition γ).rowLen i ≤ (YoungDiagram.ofPartition δ).rowLen i + 1 := by
    intro i _
    constructor
    · by_contra hlt
      have hmem : (i, (YoungDiagram.ofPartition γ).rowLen i) ∈ (YoungDiagram.ofPartition δ).cells :=
        (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
      have hγ := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 (hgood.1 hmem))
      omega
    · by_contra hlt
      have h1 : (i, (YoungDiagram.ofPartition δ).rowLen i) ∈
          (YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition δ).cells := by
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
          YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; omega
      have h2 : (i, (YoungDiagram.ofPartition δ).rowLen i + 1) ∈
          (YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition δ).cells := by
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
          YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; omega
      exact hgood.2 _ h1 h2
  have hsum_eq : ∀ (D : YoungDiagram), D.colLen 0 ≤ r →
      D.card = ∑ i ∈ Finset.range r, D.rowLen i := by
    intro D hDc
    have hc := card_addColR hDc
    have h1 : (addColR D r).card = ∑ i ∈ Finset.range r, (D.rowLen i + 1) := by
      rw [YoungDiagram.card, addColR, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2), Finset.card_range]
      · intro i _ j _ hij
        exact Finset.disjoint_left.2 fun x hxi hxj => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hxi
          obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hxj
          exact hij (Prod.ext_iff.1 h2).1.symm
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hc
    omega
  have hsum_diff : ∑ i ∈ Finset.range r, (YoungDiagram.ofPartition γ).rowLen i =
      ∑ i ∈ Finset.range r, ((YoungDiagram.ofPartition δ).rowLen i + 1) := by
    rw [← hsum_eq _ hγcol, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, ← hsum_eq _ hδ_col,
      YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
  have hrow_eq : ∀ i < r, (YoungDiagram.ofPartition γ).rowLen i =
      (YoungDiagram.ofPartition δ).rowLen i + 1 := fun i hi =>
    (Finset.sum_eq_sum_iff_of_le fun j hj => (hrow_bounds j (Finset.mem_range.1 hj)).2).1
      hsum_diff i (Finset.mem_range.2 hi)
  apply ofPartition_injective
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, deltaPlus_ofPartition, mem_addColR,
    YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < r
  · simp only [hi, true_and, hrow_eq i hi]
  · simp only [hi, false_and, iff_false]
    intro hj
    exact hi (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1
      ((YoungDiagram.ofPartition γ).up_left_mem le_rfl (Nat.zero_le _)
        (YoungDiagram.mem_iff_lt_rowLen.2 hj))) hγcol)

private theorem exists_deltaPlus_of_lrCoeff_beta_ne_zero {a p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    {β : Nat.Partition (a + p)} (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβ_ge_p : ∀ i < r, p ≤ (YoungDiagram.ofPartition β).rowLen i)
    (γ : Nat.Partition (a + r)) (hγcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ r)
    (hlr : lrCoeff (Nat.add_le_add_left hpr a) γ β (colPart (a + r - (a + p))) ≠ 0) :
    ∃ d : {δ : Nat.Partition a // IsLegalRem β δ},
      deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property) = γ := by
  rw [lrCoeff_colPart (Nat.add_le_add_left hpr a)] at hlr
  have hgood : (YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition γ).cells ∧
      NoHoriz ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells) := by
    by_contra hn; exact hlr (ite_eq_right hn)
  have hγ_ge_β : ∀ i, (YoungDiagram.ofPartition β).rowLen i ≤
    (YoungDiagram.ofPartition γ).rowLen i := by
    intro i; by_contra hlt
    have hmem : (i, (YoungDiagram.ofPartition γ).rowLen i) ∈ (YoungDiagram.ofPartition β).cells :=
      (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
    have := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 (hgood.1 hmem))
    omega
  have hγ_le_β1 : ∀ i, (YoungDiagram.ofPartition γ).rowLen i ≤
    (YoungDiagram.ofPartition β).rowLen i + 1 := by
    intro i; by_contra hlt
    have h1 : (i, (YoungDiagram.ofPartition β).rowLen i) ∈
        (YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; omega
    have h2 : (i, (YoungDiagram.ofPartition β).rowLen i + 1) ∈
        (YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; omega
    exact hgood.2 _ h1 h2
  have hγ_ge1 : ∀ i < r, 1 ≤ (YoungDiagram.ofPartition γ).rowLen i := fun i hi =>
    le_trans hp (le_trans (hβ_ge_p i hi) (hγ_ge_β i))
  have hsub_col : (subColR (YoungDiagram.ofPartition γ) r).colLen 0 ≤ r := by
    by_contra h
    have hmem : (r, 0) ∈ subColR (YoungDiagram.ofPartition γ) r :=
      (subColR (YoungDiagram.ofPartition γ) r).mem_iff_lt_colLen.2 (by omega)
    have := mem_subColR.1 hmem
    omega
  have hsub_card : (subColR (YoungDiagram.ofPartition γ) r).card = a := by
    have h1 := card_addColR hsub_col
    rw [addColR_subColR hγcol hγ_ge1, YoungDiagram.card_ofPartition] at h1
    omega
  let δ : Nat.Partition a := (subColR (YoungDiagram.ofPartition γ) r).toPartition hsub_card
  have hδ_diag : YoungDiagram.ofPartition δ = subColR (YoungDiagram.ofPartition γ) r :=
    YoungDiagram.ofPartition_toPartition _
  have hδ_legal : IsLegalRem β δ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [YoungDiagram.mem_cells] at hx ⊢
      rw [hδ_diag, mem_subColR] at hx
      have := hγ_le_β1 x.1
      exact YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    · intro x hx hx'
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, hδ_diag, mem_subColR,
        YoungDiagram.mem_iff_lt_rowLen] at hx hx'
      dsimp only at hx'
      have hx1 : x.1 < r := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1
        ((YoungDiagram.ofPartition β).up_left_mem le_rfl (Nat.zero_le _)
          (YoungDiagram.mem_iff_lt_rowLen.2 hx.1))) hβ_colLen
      have hle := hγ_ge_β x.1
      have h1 := hγ_ge1 x.1 hx1
      omega
  refine ⟨⟨δ, hδ_legal⟩, ?_⟩
  apply ofPartition_injective
  rw [deltaPlus_ofPartition, hδ_diag, addColR_subColR hγcol hγ_ge1]

private theorem deltaPlus_legal_injective {a p r : ℕ} {β : Nat.Partition (a + p)}
    (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r) :
    Function.Injective (fun d : {δ : Nat.Partition a // IsLegalRem β δ} =>
      deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)) := by
  intro d₁ d₂ h
  apply Subtype.ext
  apply ofPartition_injective
  ext ⟨i, j⟩
  have hrow : (YoungDiagram.ofPartition (deltaPlus d₁.val (isLegalRem_colLen hβ_colLen
    d₁.property))).rowLen i =
      (YoungDiagram.ofPartition (deltaPlus d₂.val (isLegalRem_colLen hβ_colLen d₂.property))).rowLen
          i := by
    dsimp only at h; rw [h]
  rw [deltaPlus_ofPartition, deltaPlus_ofPartition, rowLen_addColR, rowLen_addColR] at hrow
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < r
  · simp only [hi, ite_true] at hrow; omega
  · have h1 : (YoungDiagram.ofPartition d₁.val).rowLen i = 0 := by
      by_contra h0
      have := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.ofPartition d₁.val).up_left_mem
        le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)))
      have := isLegalRem_colLen hβ_colLen d₁.property; omega
    have h2 : (YoungDiagram.ofPartition d₂.val).rowLen i = 0 := by
      by_contra h0
      have := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.ofPartition d₂.val).up_left_mem
        le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)))
      have := isLegalRem_colLen hβ_colLen d₂.property; omega
    rw [h1, h2]

private theorem purePeelingPγ_eq_zero_of_not_deltaPlus {a p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    {β : Nat.Partition (a + p)} (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβ_ge_p : ∀ i < r, p ≤ (YoungDiagram.ofPartition β).rowLen i)
    (γ : Nat.Partition (a + r))
    (hnot : ∀ d : {δ : Nat.Partition a // IsLegalRem β δ},
      deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property) ≠ γ) :
    purePeelingPγ hpr β γ = 0 := by
  refine eq_zero_of_posSemidef_trace_eq_zero (purePeelingPγ_posSemidef hpr β γ) ?_
  rw [purePeelingPγ_trace]
  by_cases hγcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ r
  · have hlr0 : lrCoeff (Nat.add_le_add_left hpr a) γ β (colPart (a + r - (a + p))) = 0 := by
      by_contra hne
      obtain ⟨d, hd⟩ := exists_deltaPlus_of_lrCoeff_beta_ne_zero hp hpr hβ_colLen hβ_ge_p γ hγcol
        hne
      exact hnot d hd
    rw [hlr0, mul_zero]
  · rw [schurPoly_zero_of_lt_colLen (by omega)]; simp

private theorem purePeelingPγ_trace_pos {a p r : ℕ} (hpr : p ≤ r)
    {β : Nat.Partition (a + p)} (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (d : {δ : Nat.Partition a // IsLegalRem β δ}) :
    0 < (Matrix.trace (purePeelingPγ hpr β (deltaPlus d.val
        (isLegalRem_colLen hβ_colLen d.property)))).re ∧
      (Matrix.trace (purePeelingPγ hpr β (deltaPlus d.val
          (isLegalRem_colLen hβ_colLen d.property)))).im =
        0 := by
  rw [purePeelingPγ_trace, lrCoeff_deltaPlus_beta hpr hβ_colLen d.property, mul_one,
      spechtChar_one_real]
  have hs_pos : 0 < schurPoly
      (YoungDiagram.ofPartition (deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)))
      (fun _ : Fin r => (1 : ℝ)) := by
    have h1 := schurPoly_one (R := ℝ) (d := r)
      (YoungDiagram.ofPartition (deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)))
    have heq : (fun _ : Fin r => (1 : ℝ)) = (1 : Fin r → ℝ) := rfl
    rw [heq, h1]
    exact Nat.cast_pos.2 (Fintype.card_pos_iff.2
      ⟨ssytBounded.highestWeight (by rw [deltaPlus_ofPartition, colLen_addColR])⟩)
  have hf_pos : (0 : ℝ) < Module.finrank ℂ (spechtSpace β) :=
    Nat.cast_pos.2 (finrank_spechtSpace_pos β)
  rw [← Complex.ofReal_mul]
  exact ⟨by simpa using mul_pos hs_pos hf_pos, Complex.ofReal_im _⟩

/-! #### Part A: Full-swap operators `cSwapOp`, `cSwapAvgOp`, and `Rhat` -/

private noncomputable def cSwapOp {a p : ℕ} (β : Nat.Partition (a + p)) (δ : Nat.Partition a) :
    MonoidAlgebra ℂ (Perm (Fin (a + p + p))) :=
  let q := blockLeftAlg (Nat.le_add_right (a + p) p)
      (E (Nat.le_add_right a p) δ * centralIdempotent β) * signN a p le_rfl
  q * MonoidAlgebra.single (blockSwap a p) (1 : ℂ) * q

private noncomputable def cSwapAvgOp {a p : ℕ} (β : Nat.Partition (a + p)) (δ : Nat.Partition a) :
    MonoidAlgebra ℂ (Perm (Fin (a + p + p))) :=
  (((a + p).factorial : ℂ)⁻¹) •
    ∑ σ : Perm (Fin (a + p)),
      MonoidAlgebra.single (blockPerm (Nat.le_add_right (a + p) p) σ 1) (1 : ℂ) *
        cSwapOp β δ *
        MonoidAlgebra.single (blockPerm (Nat.le_add_right (a + p) p) σ⁻¹ 1) (1 : ℂ)

private theorem tau_cSwapAvgOp {a p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (lam : Nat.Partition (a + p + p))
    (hcol : (YoungDiagram.ofPartition lam).colLen 0 = r + 1)
    (hlast : (YoungDiagram.ofPartition lam).rowLen r = p)
    (P : PeelData (a + p + p)) (hP : P = ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
      YoungDiagram.card_ofPartition lam⟩)
    (β : Nat.Partition (a + p)) (hβ_diag : YoungDiagram.ofPartition β = stageD P.D r 0)
    (d : {δ : Nat.Partition a // IsLegalRem β δ})
    (hZd : LegalInit P ((YoungDiagram.ofPartition β).cells \
        (YoungDiagram.ofPartition d.val).cells))
    (ν : Nat.Partition (a + p + p)) (hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ r) :
    tau ν (cSwapAvgOp β d.val) =
      spechtChar d.val 1 *
        ((KνZ P.D r p ((YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition d.val).cells)
          (YoungDiagram.ofPartition ν) : ℚ) : ℂ) := by
  subst hP
  have ha_m : a ≤ a + p := Nat.le_add_right a p
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  set Z := (YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition d.val).cells
  have havg : tau ν (cSwapAvgOp β d.val) = tau ν (cSwapOp β d.val) := by
    rw [tau_eq_trace_repA, tau_eq_trace_repA]
    simp only [cSwapAvgOp, map_smul, map_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have hconj : ∀ σ : Perm (Fin (a + p)),
        Matrix.trace (repA (a + p + p) (YoungDiagram.ofPartition ν)
          (MonoidAlgebra.single (blockPerm hm_n σ 1) (1 : ℂ) * cSwapOp β d.val *
            MonoidAlgebra.single (blockPerm hm_n σ⁻¹ 1) (1 : ℂ))) =
        Matrix.trace (repA (a + p + p) (YoungDiagram.ofPartition ν) (cSwapOp β d.val)) :=
            fun σ => by
      rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, MonoidAlgebra.single_mul_single,
        mul_one]
      have h1 : blockPerm hm_n σ⁻¹ 1 * blockPerm hm_n σ 1 = 1 := by
        change blockHom hm_n (σ⁻¹, 1) * blockHom hm_n (σ, 1) = 1
        rw [← map_mul]; simp only [Prod.mk_mul_mk, inv_mul_cancel, mul_one]
        change blockHom hm_n 1 = 1; exact map_one _
      rw [h1, ← MonoidAlgebra.one_def, map_one, Matrix.one_mul]
    simp_rw [hconj]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]
  rw [havg, tau_eq_trace_repA,
    KνZ_old ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
      YoungDiagram.card_ofPartition lam⟩ hZd ν hνcol]
  have hrep_q : repA (a + p + p) (YoungDiagram.ofPartition ν)
      (blockLeftAlg hm_n (E ha_m d.val * centralIdempotent β) * signN a p le_rfl) =
      (PrQ (n := a + p + p) (μ := YoungDiagram.ofPartition ν) a d.val *
        PrQ (n := a + p + p) (μ := YoungDiagram.ofPartition ν) (a + p) β *
        SQ (a + p) p le_rfl).map (algebraMap ℚ ℂ) := by
    rw [map_mul, map_mul, repA_signN, map_mul]
    have hE1 : blockLeftAlg hm_n (E ha_m d.val) = E (ha_m.trans hm_n) d.val := by
      rw [E, E, blockLeftAlg_trans]
    have hE2 : blockLeftAlg hm_n (centralIdempotent β) = E hm_n β := rfl
    rw [hE1, hE2, repA_E, repA_E]
    have hPr_map : ∀ {k : ℕ} (hk : k ≤ a + p + p) (γ : Nat.Partition k),
        Pr (n := a + p + p) (μ := YoungDiagram.ofPartition ν) k γ =
          (PrQ (n := a + p + p) (μ := YoungDiagram.ofPartition ν) k γ).map (algebraMap ℚ ℂ) := by
      intro k _ γ; ext i j
      simp only [Pr, PrQ, Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hPr_map (ha_m.trans hm_n) d.val, hPr_map hm_n β, ← Matrix.map_mul, ← Matrix.map_mul]
  set Qmat : Matrix (SYT (a + p + p) (YoungDiagram.ofPartition ν))
      (SYT (a + p + p) (YoungDiagram.ofPartition ν)) ℚ :=
    PrQ a d.val * PrQ (a + p) β * SQ (a + p) p le_rfl
  have hPr_sum : PrQ (n := a + p + p) (μ := YoungDiagram.ofPartition ν) a d.val * PrQ (a + p) β =
      ∑ R : SYT a (YoungDiagram.ofPartition d.val), Pj (dRQ R) β := by
    rw [PrQ_eq_sum_dRQ (ha_m.trans hm_n) ν d.val, Finset.sum_mul]; rfl
  have hPr_comm : (PrQ (n := a + p + p) (μ := YoungDiagram.ofPartition ν) a d.val * PrQ (a + p) β) *
      SQ (a + p) p le_rfl =
      SQ (a + p) p le_rfl * (PrQ a d.val * PrQ (a + p) β) := by
    rw [hPr_sum, Finset.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun R _ => Pj_comm_SN le_rfl β (prefInv_dRQ R)
  have hQmat_idem : Qmat * Qmat = Qmat := by
    have hP2 : (PrQ (n := a + p + p) (μ := YoungDiagram.ofPartition ν) a d.val * PrQ (a + p) β) *
        (PrQ a d.val * PrQ (a + p) β) = PrQ a d.val * PrQ (a + p) β := by
      ext i j; simp only [PrQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases h1 : Sh i a d.val <;> by_cases h2 : Sh i (a + p) β <;> simp [h1, h2]
      · simp [hij]
    calc Qmat * Qmat
        = (PrQ a d.val * PrQ (a + p) β) * (SQ (a + p) p le_rfl * (PrQ a d.val * PrQ (a + p) β)) *
            SQ (a + p) p le_rfl := by simp only [Qmat, Matrix.mul_assoc]
      _ = (PrQ a d.val * PrQ (a + p) β) * ((PrQ a d.val * PrQ (a + p) β) * SQ (a + p) p le_rfl) *
            SQ (a + p) p le_rfl := by rw [← hPr_comm]
      _ = ((PrQ a d.val * PrQ (a + p) β) * (PrQ a d.val * PrQ (a + p) β)) *
            (SQ (a + p) p le_rfl * SQ (a + p) p le_rfl) := by simp only [Matrix.mul_assoc]
      _ = Qmat := by rw [hP2, SQ_mul_SQ]
  have htr_cSwap : Matrix.trace (repA (a + p + p) (YoungDiagram.ofPartition ν) (cSwapOp β d.val)) =
      ((Matrix.trace (Qmat * rep (a + p + p) (YoungDiagram.ofPartition ν)
        (blockSwap a p)) : ℚ) : ℂ) := by
    dsimp only [cSwapOp]
    rw [map_mul, map_mul, hrep_q, repA_single, one_smul]
    rw [show (Qmat.map (algebraMap ℚ ℂ) * (rep (a + p + p) _ (blockSwap a p)).map (algebraMap ℚ ℂ) *
          Qmat.map (algebraMap ℚ ℂ)) =
        (Qmat * rep (a + p + p) _ (blockSwap a p) * Qmat).map (algebraMap ℚ ℂ) by
      simp only [Matrix.map_mul],
      ← AddMonoidHom.map_trace (algebraMap ℚ ℂ), Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hQmat_idem]
    exact eq_ratCast _ _
  rw [htr_cSwap]
  have hsum_R : Matrix.trace (Qmat * rep (a + p + p) (YoungDiagram.ofPartition ν) (blockSwap a p)) =
      (Fintype.card (SYT a (YoungDiagram.ofPartition d.val)) : ℚ) *
        TJSZ ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
          YoungDiagram.card_ofPartition lam⟩ hZd 0 Z ν := by
    simp only [Qmat, hPr_sum, Finset.sum_mul, Matrix.trace_sum]
    have heach : ∀ R : SYT a (YoungDiagram.ofPartition d.val),
        Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν) (dRQ R) β * SQ (a + p) p le_rfl *
          rep (a + p + p) _ (blockSwap a p)) =
        TJSZ ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
          YoungDiagram.card_ofPartition lam⟩ hZd 0 Z ν := by
      intro R
      have hc0 : CondZ ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
          YoungDiagram.card_ofPartition lam⟩ Z 0 Z :=
        ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hp, ⟨subset_rfl, hZd.1.2⟩, by rw [Nat.sub_zero, hZd.2]⟩
      by_cases hv : Valid (YoungDiagram.ofPartition lam) r 0 (YoungDiagram.ofPartition ν)
      · rw [TJSZ_eval ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
            YoungDiagram.card_ofPartition lam⟩ hZd hc0 ν hv]
        obtain ⟨hLNn, hLNm, hLNl⟩ := LNj_props hcol hlast (by omega : 0 < p)
          (YoungDiagram.ofPartition ν)
        exact col_trace_anyR (n := a + p + p) rfl ν d.val β R d.property.1
            (by rw [hβ_diag]; exact hv.1)
          (cmList Z) (LNj (YoungDiagram.ofPartition lam) r 0 (YoungDiagram.ofPartition ν))
          (nodup_cmList _) (fun x => mem_cmList) (legal_of_keyLt (pairwise_cmList _))
          hLNn (fun x => by rw [hβ_diag]; exact hLNm x) hLNl d.property.2
              (by rw [hβ_diag]; exact hv.2)
      · rw [TJSZ_zero ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
            YoungDiagram.card_ofPartition lam⟩ hZd ν hv]
        refine col_trace_zero le_rfl β rfl (prefInv_dRQ R) fun c _ hs => ?_
        have hsub : (stageD (YoungDiagram.ofPartition lam) r 0).cells ⊆
          (YoungDiagram.ofPartition ν).cells := by
          intro x hx
          rw [← hβ_diag, sh_cells hm_n hs, mem_prefixDiagram_iff] at hx
          obtain ⟨i, -, rfl⟩ := hx
          exact (YoungDiagram.mem_cells _).2 (cellOf_mem _ i)
        have hnh : ¬ NoHoriz ((YoungDiagram.ofPartition ν).cells \
            (stageD (YoungDiagram.ofPartition lam) r 0).cells) := fun h => hv ⟨hsub, h⟩
        simp only [NoHoriz, not_forall, not_not] at hnh
        obtain ⟨x, hx, hx'⟩ := hnh
        exact ⟨x, (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx).1,
          (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx').1,
          by rw [hβ_diag]; exact (Finset.mem_sdiff.1 hx).2,
          by rw [hβ_diag]; exact (Finset.mem_sdiff.1 hx').2⟩
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_R, Rat.cast_mul, Rat.cast_natCast, card_SYT_eq_finrank, spechtChar_one_eq_finrank']

private noncomputable def cSwapQδ {a p : ℕ} (r : ℕ) (β : Nat.Partition (a +
    p)) (δ : Nat.Partition a) :
    Matrix (Fin (a + p) → Fin r) (Fin (a + p) → Fin r) ℂ :=
  centralProj (d := r) β *
    kronMat (Nat.le_add_right a p) (centralProj (d := r) δ)
      (centralProj (d := r) (colPart (a + p - a)))

private noncomputable def cSwapMδ {a p : ℕ} (r : ℕ) (β : Nat.Partition (a +
    p)) (δ : Nat.Partition a) :
    Matrix (Fin a → Fin r) (Fin (a + p + p) → Fin r) ℂ :=
  fun x₁ f =>
    cSwapQδ r β δ
      (joinFun (Nat.le_add_right a p) x₁
        ((splitFun (Nat.le_add_right (a + p) p) f).2 ∘
          (finCongr (by omega : a + p + p - (a + p) = a + p - a)).symm))
      (splitFun (Nat.le_add_right (a + p) p) f).1

private theorem cSwapMδ_mul_unitary {a p r : ℕ} (β : Nat.Partition (a + p)) (δ : Nat.Partition a)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    cSwapMδ r β δ *
      kronMat (Nat.le_add_right (a + p) p)
        (tensorMat (fun _ : Fin (a + p) => (U : Matrix (Fin r) (Fin r) ℂ)))
        (tensorMat (fun _ : Fin (a + p + p - (a + p)) => (U : Matrix (Fin r) (Fin r) ℂ).map star)) =
      tensorMat (fun _ : Fin a => (U : Matrix (Fin r) (Fin r) ℂ)) * cSwapMδ r β δ := by
  have ha_m : a ≤ a + p := Nat.le_add_right a p
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  let ePn : Fin (a + p + p - (a + p)) ≃ Fin (a + p - a) := finCongr (by omega)
  set MU : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ)
  set Qδ := cSwapQδ r β δ
  have hQ_U : Qδ * tensorMat (fun _ : Fin (a + p) => MU) =
      tensorMat (fun _ : Fin (a + p) => MU) * Qδ := by
    have hQ_alg : Qδ = tensorAction (d := r) (centralIdempotent β *
        (blockLeftAlg ha_m (centralIdempotent δ) *
          blockRightAlg ha_m (centralIdempotent (colPart (a + p - a))))) := by
      rw [map_mul, tensorAction_blockLeft_mul_blockRight ha_m]; rfl
    rw [hQ_alg]; exact tensorAction_mul_tensorMat _ MU
  ext x₁ f
  change ∑ g : Fin (a + p + p) → Fin r,
      cSwapMδ r β δ x₁ g * kronMat hm_n (tensorMat (fun _ => MU)) (tensorMat
        (fun _ => MU.map star)) g f =
    ∑ y₁ : Fin a → Fin r, tensorMat (fun _ => MU) x₁ y₁ * cSwapMδ r β δ y₁ f
  rw [← Fintype.sum_equiv (splitEquiv hm_n).symm _ _ fun pair => by
    simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
  rw [Fintype.sum_prod_type]
  simp only [cSwapMδ, kronMat, splitFun_joinFun]
  have hsum_g1 : ∀ g₂ : Fin (a + p + p - (a + p)) → Fin r,
      ∑ g₁ : Fin (a + p) → Fin r,
        Qδ (joinFun ha_m x₁ (g₂ ∘ ePn.symm)) g₁ *
          (tensorMat (fun _ => MU) g₁ (splitFun hm_n f).1 *
            tensorMat (fun _ => MU.map star) g₂ (splitFun hm_n f).2) =
      (∑ y₁ : Fin a → Fin r, ∑ y₂ : Fin (a + p - a) → Fin r,
        tensorMat (fun _ => MU) x₁ y₁ * tensorMat (fun _ => MU) (g₂ ∘ ePn.symm) y₂ *
          Qδ (joinFun ha_m y₁ y₂) (splitFun hm_n f).1) *
        tensorMat (fun _ => MU.map star) g₂ (splitFun hm_n f).2 := by
    intro g₂
    have h1 : ∑ g₁ : Fin (a + p) → Fin r,
        Qδ (joinFun ha_m x₁ (g₂ ∘ ePn.symm)) g₁ * tensorMat (fun _ => MU) g₁ (splitFun hm_n f).1 =
        (tensorMat (fun _ : Fin (a + p) => MU) * Qδ)
          (joinFun ha_m x₁ (g₂ ∘ ePn.symm)) (splitFun hm_n f).1 := by
      rw [← hQ_U]; rfl
    have h2 : ∑ g₁ : Fin (a + p) → Fin r,
        Qδ (joinFun ha_m x₁ (g₂ ∘ ePn.symm)) g₁ *
          (tensorMat (fun _ => MU) g₁ (splitFun hm_n f).1 *
            tensorMat (fun _ => MU.map star) g₂ (splitFun hm_n f).2) =
        (∑ g₁ : Fin (a + p) → Fin r,
          Qδ (joinFun ha_m x₁ (g₂ ∘ ePn.symm)) g₁ * tensorMat (fun _ => MU) g₁
            (splitFun hm_n f).1) *
          tensorMat (fun _ => MU.map star) g₂ (splitFun hm_n f).2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g₁ _ => by ring
    rw [h2, h1, ← kronMat_tensorMat ha_m MU]
    congr 1
    change ∑ y : Fin (a + p) → Fin r,
        kronMat ha_m (tensorMat (fun _ => MU)) (tensorMat (fun _ => MU))
          (joinFun ha_m x₁ (g₂ ∘ ePn.symm)) y * Qδ y (splitFun hm_n f).1 = _
    rw [← Fintype.sum_equiv (splitEquiv ha_m).symm _ _ fun pair => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
    rw [Fintype.sum_prod_type]
    simp only [kronMat, splitFun_joinFun]
  rw [Finset.sum_comm]
  trans ∑ g₂ : Fin (a + p + p - (a + p)) → Fin r,
      (∑ y₁ : Fin a → Fin r, ∑ y₂ : Fin (a + p - a) → Fin r,
        tensorMat (fun _ => MU) x₁ y₁ * tensorMat (fun _ => MU) (g₂ ∘ ePn.symm) y₂ *
          Qδ (joinFun ha_m y₁ y₂) (splitFun hm_n f).1) *
        tensorMat (fun _ => MU.map star) g₂ (splitFun hm_n f).2
  · exact Finset.sum_congr rfl fun g₂ _ => hsum_g1 g₂
  have hswap : ∑ g₂ : Fin (a + p + p - (a + p)) → Fin r,
      (∑ y₁ : Fin a → Fin r, ∑ y₂ : Fin (a + p - a) → Fin r,
        tensorMat (fun _ => MU) x₁ y₁ * tensorMat (fun _ => MU) (g₂ ∘ ePn.symm) y₂ *
          Qδ (joinFun ha_m y₁ y₂) (splitFun hm_n f).1) *
        tensorMat (fun _ => MU.map star) g₂ (splitFun hm_n f).2 =
      ∑ y₁ : Fin a → Fin r, tensorMat (fun _ => MU) x₁ y₁ *
        ∑ y₂ : Fin (a + p - a) → Fin r, Qδ (joinFun ha_m y₁ y₂) (splitFun hm_n f).1 *
          ∑ g₂ : Fin (a + p + p - (a + p)) → Fin r,
            tensorMat (fun _ => MU) (g₂ ∘ ePn.symm) y₂ *
              tensorMat (fun _ => MU.map star) g₂ (splitFun hm_n f).2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₂ _ => by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  congr 1
  have horth : ∀ y₂ : Fin (a + p - a) → Fin r,
      ∑ g₂ : Fin (a + p + p - (a + p)) → Fin r,
        tensorMat (fun _ => MU) (g₂ ∘ ePn.symm) y₂ *
          tensorMat (fun _ => MU.map star) g₂ (splitFun hm_n f).2 =
      if y₂ = (splitFun hm_n f).2 ∘ ePn.symm then 1 else 0 := by
    intro y₂
    trans ∑ v : Fin (a + p - a) → Fin r,
        tensorMat (fun _ => MUᵀ) y₂ v *
          tensorMat (fun _ => MU.map star) v ((splitFun hm_n f).2 ∘ ePn.symm)
    · refine Fintype.sum_equiv (ePn.arrowCongr (Equiv.refl (Fin r))) _ _ fun g₂ => ?_
      change (∏ i, MU (g₂ (ePn.symm i)) (y₂ i)) *
          (∏ j, (MU.map star) (g₂ j) ((splitFun hm_n f).2 j)) =
        (∏ i, MUᵀ (y₂ i) (g₂ (ePn.symm i))) *
          (∏ i, (MU.map star) (g₂ (ePn.symm i)) ((splitFun hm_n f).2 (ePn.symm i)))
      exact congrArg ((∏ i, MU (g₂ (ePn.symm i)) (y₂ i)) * ·)
        (Equiv.prod_comp ePn.symm fun j => (MU.map star) (g₂ j) ((splitFun hm_n f).2 j)).symm
    have hmul : (tensorMat (fun _ : Fin (a + p - a) => MUᵀ) *
        tensorMat (fun _ : Fin (a + p - a) => MU.map star)) y₂ ((splitFun hm_n f).2 ∘ ePn.symm) =
        (1 : Matrix (Fin (a + p - a) → Fin r) (Fin (a + p - a) → Fin r) ℂ) y₂
          ((splitFun hm_n f).2 ∘ ePn.symm) := by
      rw [tensorMat_mul]
      have h1 : MUᵀ * MU.map star = 1 := by
        have h := congrArg Matrix.transpose (Matrix.UnitaryGroup.star_mul_self U)
        have hstar : ((U : Matrix (Fin r) (Fin r) ℂ)ᴴ)ᵀ = MU.map star := by
          ext i j; simp [MU, Matrix.transpose_apply, Matrix.conjTranspose_apply]
        rwa [Matrix.transpose_mul, Matrix.star_eq_conjTranspose, hstar, Matrix.transpose_one] at h
      simp_rw [h1]
      rw [tensorMat_one]
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  simp_rw [horth, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ ((splitFun hm_n f).2 ∘ ePn.symm),
    ite_eq_left (Finset.mem_univ _)]

private theorem cSwapMδ_mul_hodgeJ_conjTranspose_kill {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (d : {δ : Nat.Partition a // IsLegalRem β δ})
    (γ : Nat.Partition (a + r)) (hγne : γ ≠ deltaPlus d.val
        (isLegalRem_colLen hβ_colLen d.property)) :
    (cSwapMδ r β d.val * (hodgeJ a p r hpr)ᴴ) * centralProj (d := r) γ = 0 := by
  have ha_m : a ≤ a + p := Nat.le_add_right a p
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  have ha_N : a ≤ a + r := Nat.le_add_right a r
  let ePn : Fin (a + p + p - (a + p)) ≃ Fin (a + p - a) := finCongr (by omega)
  set J := hodgeJ a p r hpr
  set Mδ := cSwapMδ r β d.val
  set γd := deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)
  have hZδ_Mδ : centralProj (d := r) d.val * Mδ = Mδ := by
    have hZ_Q : kronMat ha_m (centralProj (d := r) d.val) 1 * cSwapQδ r β d.val =
        cSwapQδ r β d.val := by
      have hcomm : centralProj (d := r) β * kronMat ha_m (centralProj (d := r) d.val) 1 =
          kronMat ha_m (centralProj (d := r) d.val) 1 * centralProj (d := r) β := by
        rw [show kronMat ha_m (centralProj (d := r) d.val) 1 =
            tensorAction (d := r) (blockLeftAlg ha_m (centralIdempotent d.val) *
              blockRightAlg ha_m 1) by
          rw [tensorAction_blockLeft_mul_blockRight ha_m, map_one]; rfl,
          centralProj, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
      calc kronMat ha_m (centralProj (d := r) d.val) 1 * cSwapQδ r β d.val
          = centralProj (d := r) β * (kronMat ha_m (centralProj (d := r) d.val) 1 *
            kronMat ha_m (centralProj (d := r) d.val) (centralProj (d := r) (colPart (a +
              p - a)))) := by
            dsimp only [cSwapQδ]; rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]
        _ = cSwapQδ r β d.val := by
            dsimp only [cSwapQδ]; rw [kronMat_mul, centralProj_mul_self, Matrix.one_mul]
    ext x₁ f
    have h1 := congrFun (congrFun hZ_Q (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ePn.symm)))
      (splitFun hm_n f).1
    change ∑ y₁ : Fin a → Fin r, centralProj (d := r) d.val x₁ y₁ * Mδ y₁ f =
      cSwapQδ r β d.val (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ePn.symm)) (splitFun hm_n f).1
    rw [← h1]
    change ∑ y₁ : Fin a → Fin r, centralProj (d := r) d.val x₁ y₁ * Mδ y₁ f =
      ∑ y : Fin (a + p) → Fin r,
        kronMat ha_m (centralProj (d := r) d.val) 1 (joinFun ha_m x₁
          ((splitFun hm_n f).2 ∘ ePn.symm)) y *
          cSwapQδ r β d.val y (splitFun hm_n f).1
    rw [← Fintype.sum_equiv (splitEquiv ha_m).symm _ _ fun pair => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
    rw [Fintype.sum_prod_type]
    simp only [kronMat, splitFun_joinFun, Matrix.one_apply, Mδ, cSwapMδ]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_eq_single ((splitFun hm_n f).2 ∘ ePn.symm)]
    · simp only [ite_true, mul_one]; rfl
    · intro y₂ _ hy₂; simp [Ne.symm hy₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  set F : Matrix (Fin (a + r) → Fin r) (Fin (a + r) → Fin r) ℂ :=
    detMat a r * (Mδ * Jᴴ) * centralProj (d := r) γ
  have hF_comm : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * F =
        F * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) := by
    intro U
    set MU : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ)
    have hJ_R : Jᴴ * tensorMat (fun _ : Fin (a + r) => MU) =
        MU.det • (kronMat hm_n (tensorMat (fun _ => MU)) (tensorMat (fun _ => MU.map star)) * Jᴴ) :=
      hodgeJ_conjTranspose_mul_tensorMat a p r hpr U
    have hMhat_U : (Mδ * Jᴴ) * tensorMat (fun _ : Fin (a + r) => MU) =
        MU.det • (tensorMat (fun _ : Fin a => MU) * (Mδ * Jᴴ)) := by
      calc Mδ * Jᴴ * tensorMat (fun _ : Fin (a + r) => MU)
          = Mδ * (Jᴴ * tensorMat (fun _ : Fin (a + r) => MU)) := by rw [Matrix.mul_assoc]
        _ = MU.det • ((Mδ * kronMat hm_n (tensorMat (fun _ => MU))
              (tensorMat (fun _ => MU.map star))) * Jᴴ) := by
            rw [hJ_R]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
        _ = MU.det • (tensorMat (fun _ : Fin a => MU) * (Mδ * Jᴴ)) := by
            rw [cSwapMδ_mul_unitary β d.val U, Matrix.mul_assoc]
    have hZU : centralProj (d := r) γ * tensorMat (fun _ : Fin (a + r) => MU) =
        tensorMat (fun _ : Fin (a + r) => MU) * centralProj (d := r) γ :=
      tensorAction_mul_tensorMat _ MU
    have hdetU : tensorMat (fun _ : Fin (a + r) => MU) * detMat a r =
        MU.det • (detMat a r * tensorMat (fun _ : Fin a => MU)) :=
      tensorMat_mul_detMat a r U
    calc tensorMat (fun _ : Fin (a + r) => MU) * (detMat a r * (Mδ * Jᴴ) * centralProj (d := r) γ)
        = (tensorMat (fun _ : Fin (a + r) => MU) * detMat a r) * (Mδ * Jᴴ) * centralProj (d :=
          r) γ := by
          simp only [Matrix.mul_assoc]
      _ = detMat a r * (MU.det • (tensorMat (fun _ : Fin a => MU) * (Mδ * Jᴴ))) *
        centralProj (d := r) γ := by
          rw [hdetU]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = detMat a r * (Mδ * Jᴴ) * (tensorMat (fun _ : Fin (a + r) => MU) * centralProj (d :=
        r) γ) := by
          rw [← hMhat_U]; simp only [Matrix.mul_assoc]
      _ = detMat a r * (Mδ * Jᴴ) * centralProj (d := r) γ * tensorMat (fun _ : Fin (a +
        r) => MU) := by
          rw [← hZU]; simp only [Matrix.mul_assoc]
  have hF_L : centralProj (d := r) γd * F = F := by
    have hdet_Z : detMat a r * centralProj (d := r) d.val =
        kronMat ha_N (centralProj (d := r) d.val) (centralProj (d := r) (colPart (a + r - a))) *
          detMat a r := by
      have h1 : kronMat ha_N (centralProj (d := r) d.val) 1 * detMat a r =
          detMat a r * centralProj (d := r) d.val := by
        ext f x
        change ∑ y : Fin (a + r) → Fin r,
            kronMat ha_N (centralProj (d := r) d.val) 1 f y * detMat a r y x =
          ∑ y : Fin a → Fin r, detMat a r f y * centralProj (d := r) d.val y x
        rw [← Fintype.sum_equiv (splitEquiv ha_N).symm _ _ fun pair => by
          simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
        rw [Fintype.sum_prod_type]
        simp only [kronMat, Matrix.one_apply, detMat, splitFun_joinFun]
        rw [Finset.sum_eq_single x]
        · simp only [ite_true]
          rw [Finset.sum_eq_single (splitFun ha_N f).2]
          · simp only [ite_true, mul_one]
            rw [Finset.sum_eq_single (splitFun ha_N f).1]
            · simp [mul_comm]
            · intro y _ hy; simp [Ne.symm hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc detMat a r * centralProj (d := r) d.val
          = kronMat ha_N (centralProj (d := r) d.val) 1 *
              (kronMat ha_N 1 (centralProj (d := r) (colPart (a + r - a))) * detMat a r) := by
            rw [kronMat_colPart_mul_detMat a r, h1]
        _ = kronMat ha_N (centralProj (d := r) d.val) (centralProj (d := r) (colPart (a + r - a))) *
              detMat a r := by
            rw [← Matrix.mul_assoc, kronMat_mul, Matrix.mul_one, Matrix.one_mul]
    have hZ_kill_other : ∀ η : Nat.Partition (a + r), η ≠ γd →
        centralProj (d := r) η *
          kronMat ha_N (centralProj (d := r) d.val) (centralProj (d := r) (colPart (a + r - a))) =
            0 := by
      intro η hηne
      set K := kronMat ha_N (centralProj (d := r) d.val) (centralProj (d := r) (colPart (a +
          r - a)))
      have hK_alg : K = tensorAction (d := r) (blockLeftAlg ha_N (centralIdempotent d.val) *
          blockRightAlg ha_N (centralIdempotent (colPart (a + r - a)))) :=
        (tensorAction_blockLeft_mul_blockRight ha_N _ _).symm
      have hK_comm : centralProj (d := r) η * K = K * centralProj (d := r) η := by
        rw [hK_alg, centralProj, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
      have hK_psd : (centralProj (d := r) η * K).PosSemidef := by
        have hK_idem : K * K = K := by rw [kronMat_mul, centralProj_mul_self, centralProj_mul_self]
        have hK_herm : Kᴴ = K := by
          rw [kronMat_conjTranspose, (centralProj_isHermitian _).eq, (centralProj_isHermitian _).eq]
        have h := Matrix.posSemidef_conjTranspose_mul_self (centralProj (d := r) η * K)
        rw [Matrix.conjTranspose_mul, hK_herm, (centralProj_isHermitian η).eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (centralProj (d := r) η), centralProj_mul_self, ← Matrix.mul_assoc,
          ← hK_comm, Matrix.mul_assoc, hK_idem] at h
        exact h
      refine eq_zero_of_posSemidef_trace_eq_zero hK_psd ?_
      rw [hK_comm, hK_alg, trace_tensorAction_mul_centralProj η,
        tau_blockLeft_mul_blockRight_colPart ha_N]
      by_cases hηcol : (YoungDiagram.ofPartition η).colLen 0 ≤ r
      · have hlr0 : lrCoeff ha_N η d.val (colPart (a + r - a)) = 0 := by
          by_contra hne
          exact hηne (eq_deltaPlus_of_lrCoeff_ne_zero (isLegalRem_colLen hβ_colLen d.property) η
              hηcol hne)
        rw [hlr0, mul_zero, mul_zero]
      · rw [schurPoly_zero_of_lt_colLen (by omega)]; simp
    have hZ_det : centralProj (d := r) γd * (detMat a r * centralProj (d := r) d.val) =
        detMat a r * centralProj (d := r) d.val := by
      rw [hdet_Z]
      have h1 : (∑ η : Nat.Partition (a + r), centralProj (d := r) η) *
          kronMat ha_N (centralProj (d := r) d.val) (centralProj (d := r) (colPart (a + r - a))) =
          kronMat ha_N (centralProj (d := r) d.val) (centralProj (d := r) (colPart (a +
              r - a))) := by
        rw [sum_centralProj, Matrix.one_mul]
      rw [Finset.sum_mul, Finset.sum_eq_single γd (fun η _ hη => hZ_kill_other η hη)
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      rw [← Matrix.mul_assoc, h1]
    calc centralProj (d := r) γd * (detMat a r * (Mδ * Jᴴ) * centralProj (d := r) γ)
        = centralProj (d := r) γd * (detMat a r * centralProj (d := r) d.val) * (Mδ * Jᴴ) *
            centralProj (d := r) γ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (centralProj (d := r) d.val), hZδ_Mδ]
      _ = detMat a r * (centralProj (d := r) d.val * Mδ) * Jᴴ * centralProj (d := r) γ := by
          rw [hZ_det]; simp only [Matrix.mul_assoc]
      _ = F := by rw [hZδ_Mδ]; simp only [F, Matrix.mul_assoc]
  have hF_R : F * centralProj (d := r) γ = F := by
    simp only [F, Matrix.mul_assoc, centralProj_mul_self]
  have hF0 : F = 0 := eq_zero_of_comm_unitary_centralProj_ne hγne.symm F hF_comm hF_L hF_R
  have hmul : (detMat a r)ᴴ * F = 0 := by rw [hF0, Matrix.mul_zero]
  simp only [F, ← Matrix.mul_assoc, detMat_conjTranspose_mul, Matrix.smul_mul,
    Matrix.one_mul] at hmul
  exact (smul_eq_zero.1 hmul).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r))

private theorem partialTrans_cSwapAvgOp_eq {a p : ℕ} (r : ℕ)
    (β : Nat.Partition (a + p)) (δ : Nat.Partition a) :
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let Mδ := cSwapMδ r β δ
    partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β δ)) =
      (((a + p).factorial : ℂ)⁻¹) •
        ∑ σ : Perm (Fin (a + p)),
          permTensorMat (d := r) (blockPerm hm_n σ 1) * (Mδᴴ * Mδ) *
            permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := by
  intro hm_n Mδ
  have hPT_cSwap : partialTrans hm_n (tensorAction (d := r) (cSwapOp β δ)) = Mδᴴ * Mδ :=
    partialTrans_tensorAction_cSwap β δ
  simp only [cSwapAvgOp, map_smul, map_sum, partialTrans_smul, partialTrans_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_mul, tensorAction_single, tensorAction_single, one_smul, one_smul,
    ← kronMat_permTensorMat hm_n σ 1, ← kronMat_permTensorMat hm_n σ⁻¹ 1, permTensorMat_one,
    partialTrans_conj_left, hPT_cSwap]

private theorem purePeeling_Rhat_commutes_unitary {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (δ : Nat.Partition a) :
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let J := hodgeJ a p r hpr
    let Rhat := J * partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β δ)) * Jᴴ
    ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * Rhat =
        Rhat * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) := by
  intro hm_n J Rhat
  let Mδ := cSwapMδ r β δ
  have hPT_avg := partialTrans_cSwapAvgOp_eq r β δ
  intro U
  refine hodgeJ_conj_U a p r hpr _ U ?_
  set MU : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ)
  set KU := kronMat hm_n (tensorMat (fun _ : Fin (a + p) => MU))
    (tensorMat (fun _ : Fin (a + p + p - (a + p)) => MU.map star))
  have hKU_conj : KU * (Mδᴴ * Mδ) = (Mδᴴ * Mδ) * KU := by
    have hM_star : (tensorMat (fun _ : Fin a => MU))ᴴ * Mδ = Mδ * KUᴴ := by
      have h1 := cSwapMδ_mul_unitary β δ U⁻¹
      have hU1 : ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = MUᴴ := by
        change star MU = MUᴴ; exact Matrix.star_eq_conjTranspose MU
      have hU2 : (((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ).map star) =
          (MU.map star)ᴴ := by
        ext i j
        change star ((star MU) i j) = star (star (MU j i))
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      rw [show (fun _ : Fin a => ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r)
        (Fin r) ℂ)) =
          (fun _ => MUᴴ) from funext fun _ => hU1,
        show (fun _ : Fin (a + p) => ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r)
          (Fin r) ℂ)) =
          (fun _ => MUᴴ) from funext fun _ => hU1,
        show (fun _ : Fin (a + p + p - (a + p)) => (((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ).map star)) =
          (fun _ => (MU.map star)ᴴ) from funext fun _ => hU2] at h1
      rw [tensorMat_conjTranspose, tensorMat_conjTranspose, tensorMat_conjTranspose,
        ← kronMat_conjTranspose] at h1
      exact h1.symm
    have hM_H : KU * Mδᴴ = Mδᴴ * tensorMat (fun _ : Fin a => MU) := by
      have := congrArg Matrix.conjTranspose hM_star
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using this.symm
    calc KU * (Mδᴴ * Mδ) = (KU * Mδᴴ) * Mδ := by rw [Matrix.mul_assoc]
      _ = Mδᴴ * (tensorMat (fun _ : Fin a => MU) * Mδ) := by rw [hM_H, Matrix.mul_assoc]
      _ = Mδᴴ * (Mδ * KU) := by rw [← cSwapMδ_mul_unitary β δ U]
      _ = (Mδᴴ * Mδ) * KU := by rw [Matrix.mul_assoc]
  have hKU_perm : ∀ σ : Perm (Fin (a + p)),
      KU * permTensorMat (d := r) (blockPerm hm_n σ 1) =
        permTensorMat (d := r) (blockPerm hm_n σ 1) * KU := fun σ => by
    rw [← kronMat_permTensorMat hm_n, kronMat_mul, kronMat_mul, permTensorMat_one,
      Matrix.mul_one, Matrix.one_mul, permTensorMat_mul_tensorMat]
  rw [hPT_avg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  calc KU * (permTensorMat (d := r) (blockPerm hm_n σ 1) * (Mδᴴ * Mδ) *
          permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1))
      = permTensorMat (d := r) (blockPerm hm_n σ 1) * (KU * (Mδᴴ * Mδ)) *
          permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := by
        simp only [← Matrix.mul_assoc]; rw [hKU_perm σ]
    _ = permTensorMat (d := r) (blockPerm hm_n σ 1) * (Mδᴴ * Mδ) *
          (KU * permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1)) := by
        rw [hKU_conj]; simp only [Matrix.mul_assoc]
    _ = permTensorMat (d := r) (blockPerm hm_n σ 1) * (Mδᴴ * Mδ) *
          permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) * KU := by
        rw [hKU_perm σ⁻¹]; simp only [Matrix.mul_assoc]

private theorem purePeeling_Rhat_trace {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (δ : Nat.Partition a) :
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let J := hodgeJ a p r hpr
    let Rhat := J * partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β δ)) * Jᴴ
    Matrix.trace Rhat =
      ((p.factorial * (r - p).factorial : ℕ) : ℂ) * Matrix.trace (cSwapQδ r β δ) := by
  intro hm_n J Rhat
  have ha_m : a ≤ a + p := Nat.le_add_right a p
  let ePn : Fin (a + p + p - (a + p)) ≃ Fin (a + p - a) := finCongr (by omega)
  let Qδ := cSwapQδ r β δ
  let Mδ := cSwapMδ r β δ
  let cHodge : ℂ := ((p.factorial * (r - p).factorial : ℕ) : ℂ)
  have hPT_avg := partialTrans_cSwapAvgOp_eq r β δ
  have hS_Mδ : Mδ * kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) = Mδ := by
    have hS_Q : kronMat ha_m 1 (centralProj (d := r) (colPart (a + p - a))) * Qδ = Qδ := by
      have hcomm : centralProj (d := r) β * kronMat ha_m 1 (centralProj (d := r) (colPart (a +
        p - a))) =
          kronMat ha_m 1 (centralProj (d := r) (colPart (a + p - a))) * centralProj (d := r) β := by
        rw [show kronMat ha_m 1 (centralProj (d := r) (colPart (a + p - a))) =
            tensorAction (d := r) (blockLeftAlg ha_m 1 *
              blockRightAlg ha_m (centralIdempotent (colPart (a + p - a)))) by
          rw [tensorAction_blockLeft_mul_blockRight ha_m, map_one]; rfl,
          centralProj, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
      calc kronMat ha_m 1 (centralProj (d := r) (colPart (a + p - a))) * Qδ
          = centralProj (d := r) β * (kronMat ha_m 1 (centralProj (d := r) (colPart (a + p - a))) *
            kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a +
              p - a)))) := by
            dsimp only [Qδ, cSwapQδ]; rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]
        _ = Qδ := by dsimp only [Qδ, cSwapQδ]; rw [kronMat_mul, Matrix.one_mul,
          centralProj_mul_self]
    ext x₁ f
    have h1 := congrFun (congrFun hS_Q (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ePn.symm)))
      (splitFun hm_n f).1
    change ∑ g : Fin (a + p + p) → Fin r,
        Mδ x₁ g * kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) g f =
      Qδ (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ePn.symm)) (splitFun hm_n f).1
    rw [← h1]
    change ∑ g : Fin (a + p + p) → Fin r,
        Mδ x₁ g * kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) g f =
      ∑ y : Fin (a + p) → Fin r,
        kronMat ha_m 1 (centralProj (d := r) (colPart (a + p - a)))
          (joinFun ha_m x₁ ((splitFun hm_n f).2 ∘ ePn.symm)) y * Qδ y (splitFun hm_n f).1
    rw [← Fintype.sum_equiv (splitEquiv hm_n).symm _ _ fun pair => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
    rw [← Fintype.sum_equiv (splitEquiv ha_m).symm _ _ fun pair => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Mδ, cSwapMδ, kronMat, splitFun_joinFun, Matrix.one_apply]
    rw [Finset.sum_eq_single (splitFun hm_n f).1, Finset.sum_eq_single x₁]
    · simp only [ite_true, one_mul]
      refine Fintype.sum_equiv (ePn.arrowCongr (Equiv.refl _)) _ _ fun g₂ => ?_
      rw [mul_comm]
      congr 1
      rw [← Matrix.transpose_apply (centralProj (d := r) (colPart (a + p + p - (a + p)))),
        centralProj_transpose]
      simp only [centralProj_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        permTensorMat_apply, spechtChar_colPart, map_one, Units.val_one, Int.cast_one, one_div]
      have hfac : (a + p - a).factorial = (a + p + p - (a + p)).factorial := by congr 1; omega
      refine Fintype.sum_equiv ePn.permCongr _ _ fun σ => ?_
      simp only [hfac, Perm.sign_permCongr]
      congr 1
      have hiff : (g₂ = (splitFun hm_n f).2 ∘ ⇑σ) ↔
          (g₂ ∘ ⇑ePn.symm = ((splitFun hm_n f).2 ∘ ⇑ePn.symm) ∘ ⇑(ePn.permCongr σ)) := by
        constructor
        · intro h; funext j; simp [h, Equiv.permCongr_apply]
        · intro h; funext j
          have := congrFun h (ePn j)
          simpa [Equiv.permCongr_apply] using this
      change (if g₂ = (splitFun hm_n f).2 ∘ ⇑σ then (1 : ℂ) else 0) =
        if g₂ ∘ ⇑ePn.symm = ((splitFun hm_n f).2 ∘ ⇑ePn.symm) ∘ ⇑(ePn.permCongr σ) then 1 else 0
      by_cases hc : g₂ = (splitFun hm_n f).2 ∘ ⇑σ
      · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc)]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc (hiff.2 h)]
    · intro y₁ _ hy₁; simp [Ne.symm hy₁]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro g₁ _ hg₁; simp [hg₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htr_M : Matrix.trace (Mδᴴ * Mδ) = Matrix.trace Qδ := by
    have hcommQ : centralProj (d := r) β *
        kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a + p - a))) =
        kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a + p - a))) *
          centralProj (d := r) β := by
      rw [centralProj, centralProj, centralProj, ← tensorAction_blockLeft_mul_blockRight ha_m,
        ← map_mul, ← map_mul, centralIdempotent_mul_comm]
    have hQ2 : Qδ * Qδ = Qδ := by
      calc Qδ * Qδ = (centralProj (d := r) β * centralProj (d := r) β) *
            (kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a + p - a))) *
              kronMat ha_m (centralProj (d := r) δ) (centralProj (d := r) (colPart (a +
                p - a)))) := by
            dsimp only [Qδ, cSwapQδ]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (kronMat ha_m _ _), ← hcommQ, Matrix.mul_assoc]
        _ = Qδ := by
            dsimp only [Qδ, cSwapQδ]
            rw [centralProj_mul_self, kronMat_mul, centralProj_mul_self, centralProj_mul_self]
    have hQ_herm : Qδᴴ = Qδ := by
      dsimp only [Qδ, cSwapQδ]
      rw [Matrix.conjTranspose_mul, kronMat_conjTranspose, (centralProj_isHermitian _).eq,
        (centralProj_isHermitian _).eq, (centralProj_isHermitian _).eq, ← hcommQ]
    rw [← hQ2]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Mδ, cSwapMδ]
    rw [← Fintype.sum_equiv (splitEquiv hm_n).symm _ _ fun pair => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
    rw [Fintype.sum_prod_type]
    simp only [splitFun_joinFun]
    rw [Finset.sum_comm]
    have hstep : ∑ f₂ : Fin (a + p + p - (a + p)) → Fin r, ∑ f₁ : Fin (a + p) → Fin r,
        ∑ x₁ : Fin a → Fin r,
          star (Qδ (joinFun ha_m x₁ (f₂ ∘ ePn.symm)) f₁) *
            Qδ (joinFun ha_m x₁ (f₂ ∘ ePn.symm)) f₁ =
        ∑ x₁ : Fin a → Fin r, ∑ y₂ : Fin (a + p - a) → Fin r, ∑ f₁ : Fin (a + p) → Fin r,
          Qδ (joinFun ha_m x₁ y₂) f₁ * Qδ f₁ (joinFun ha_m x₁ y₂) := by
      have hstep1 : ∑ f₂ : Fin (a + p + p - (a + p)) → Fin r, ∑ f₁ : Fin (a + p) → Fin r,
          ∑ x₁ : Fin a → Fin r,
            star (Qδ (joinFun ha_m x₁ (f₂ ∘ ePn.symm)) f₁) *
              Qδ (joinFun ha_m x₁ (f₂ ∘ ePn.symm)) f₁ =
          ∑ y₂ : Fin (a + p - a) → Fin r, ∑ f₁ : Fin (a + p) → Fin r, ∑ x₁ : Fin a → Fin r,
            Qδ (joinFun ha_m x₁ y₂) f₁ * Qδ f₁ (joinFun ha_m x₁ y₂) := by
        refine Fintype.sum_equiv (ePn.arrowCongr (Equiv.refl (Fin r))) _ _ fun f₂ => ?_
        refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun x₁ _ => ?_
        have h1 := congrFun (congrFun hQ_herm f₁) (joinFun ha_m x₁ (f₂ ∘ ePn.symm))
        simp only [Matrix.conjTranspose_apply] at h1
        rw [h1, mul_comm]
        rfl
      rw [hstep1]
      trans ∑ y₂ : Fin (a + p - a) → Fin r, ∑ x₁ : Fin a → Fin r, ∑ f₁ : Fin (a + p) → Fin r,
          Qδ (joinFun ha_m x₁ y₂) f₁ * Qδ f₁ (joinFun ha_m x₁ y₂)
      · exact Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hstep]
    symm
    rw [← Fintype.sum_equiv (splitEquiv ha_m).symm _ _ fun pair => by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]; rfl]
    rw [Fintype.sum_prod_type]
  calc Matrix.trace Rhat
      = Matrix.trace ((Jᴴ * J) * partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β δ))) := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = cHodge * Matrix.trace (kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a +
      p)))) *
          partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β δ))) := by
        rw [hodgeJ_conjTranspose_mul a p r hpr, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = cHodge * Matrix.trace (partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β δ))) := by
        congr 1; congr 1
        rw [hPT_avg, Matrix.mul_smul, Matrix.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hcomm_S : kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) *
            permTensorMat (d := r) (blockPerm hm_n σ 1) =
            permTensorMat (d := r) (blockPerm hm_n σ 1) *
              kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) := by
          rw [← kronMat_permTensorMat hm_n, kronMat_mul, kronMat_mul, permTensorMat_one,
            Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
        have hS_MH : kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) *
          Mδᴴ = Mδᴴ := by
          have := congrArg Matrix.conjTranspose hS_Mδ
          rwa [Matrix.conjTranspose_mul, kronMat_conjTranspose, Matrix.conjTranspose_one,
            (centralProj_isHermitian _).eq] at this
        calc kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) *
              (permTensorMat (d := r) (blockPerm hm_n σ 1) * (Mδᴴ * Mδ) *
                permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1))
            = permTensorMat (d := r) (blockPerm hm_n σ 1) *
              ((kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) * Mδᴴ) * Mδ) *
                permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := by
              simp only [← Matrix.mul_assoc]; rw [hcomm_S]
          _ = permTensorMat (d := r) (blockPerm hm_n σ 1) * (Mδᴴ * Mδ) *
                permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := by rw [hS_MH]
    _ = cHodge * Matrix.trace Qδ := by
        congr 1
        rw [hPT_avg, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
        have hconj : ∀ σ : Perm (Fin (a + p)),
            Matrix.trace (permTensorMat (d := r) (blockPerm hm_n σ 1) * (Mδᴴ * Mδ) *
              permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1)) = Matrix.trace (Mδᴴ * Mδ) :=
                fun σ => by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← permTensorMat_mul]
          have h1 : blockPerm hm_n σ⁻¹ 1 * blockPerm hm_n σ 1 = 1 := by
            change blockHom hm_n (σ⁻¹, 1) * blockHom hm_n (σ, 1) = 1
            rw [← map_mul]; simp only [Prod.mk_mul_mk, inv_mul_cancel, mul_one]
            change blockHom hm_n 1 = 1; exact map_one _
          rw [h1, permTensorMat_one, Matrix.one_mul]
        dsimp only [Mδ] at hconj
        simp_rw [hconj]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul, htr_M]

private theorem purePeeling_Rhat_spec {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (d : {δ : Nat.Partition a // IsLegalRem β δ}) :
    ∃ c : ℝ, 0 < c ∧
      hodgeJ a p r hpr *
        partialTrans (Nat.le_add_right (a + p) p) (tensorAction (d := r) (cSwapAvgOp β d.val)) *
        (hodgeJ a p r hpr)ᴴ =
      (c : ℂ) • purePeelingPγ hpr β (deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)) := by
  have ha_m : a ≤ a + p := Nat.le_add_right a p
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  have hm_N : a + p ≤ a + r := Nat.add_le_add_left hpr a
  let ePn : Fin (a + p + p - (a + p)) ≃ Fin (a + p - a) := finCongr (by omega)
  set J := hodgeJ a p r hpr
  set Qδ := cSwapQδ r β d.val
  set Mδ := cSwapMδ r β d.val
  set γd := deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)
  set Rhat := J * partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) * Jᴴ
  have hPT_avg := partialTrans_cSwapAvgOp_eq r β d.val
  have hRhat_eq : Rhat = (((a + p).factorial : ℂ)⁻¹) •
      ∑ σ : Perm (Fin (a + p)),
        permTensorMat (d := r) (blockPerm hm_N σ 1) * ((Mδ * Jᴴ)ᴴ * (Mδ * Jᴴ)) *
          permTensorMat (d := r) (blockPerm hm_N σ⁻¹ 1) := by
    simp only [Rhat, hPT_avg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : J * permTensorMat (d := r) (blockPerm hm_n σ 1) =
        permTensorMat (d := r) (blockPerm hm_N σ 1) * J := by
      rw [show J = kronRect hm_N hm_n (hodgeAdj a p r hpr) from rfl,
        ← kronMat_permTensorMat hm_N, ← kronMat_permTensorMat hm_n, permTensorMat_one,
        permTensorMat_one, kronMat_mul_kronRect, Matrix.one_mul]
    have h2 : permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) * Jᴴ =
        Jᴴ * permTensorMat (d := r) (blockPerm hm_N σ⁻¹ 1) := by
      rw [show J = kronRect hm_N hm_n (hodgeAdj a p r hpr) from rfl,
        ← kronMat_permTensorMat hm_N, ← kronMat_permTensorMat hm_n, permTensorMat_one,
        permTensorMat_one, kronRect_conjTranspose, kronRect_mul_kronMat, Matrix.mul_one]
    calc J * (permTensorMat (d := r) (blockPerm hm_n σ 1) * (Mδᴴ * Mδ) *
            permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1)) * Jᴴ
        = (J * permTensorMat (d := r) (blockPerm hm_n σ 1)) * (Mδᴴ * Mδ) *
            (permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) * Jᴴ) := by simp only [Matrix.mul_assoc]
      _ = permTensorMat (d := r) (blockPerm hm_N σ 1) * ((Mδ * Jᴴ)ᴴ * (Mδ * Jᴴ)) *
            permTensorMat (d := r) (blockPerm hm_N σ⁻¹ 1) := by
          rw [h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  have hRhat_Z : Rhat * centralProj (d := r) γd = Rhat := by
    have h1 : Rhat * ∑ γ : Nat.Partition (a + r), centralProj (d := r) γ = Rhat := by
      rw [sum_centralProj, Matrix.mul_one]
    rw [Matrix.mul_sum, Finset.sum_eq_single γd] at h1
    · exact h1
    · intro γ _ hγ
      rw [hRhat_eq, Matrix.smul_mul, Finset.sum_mul, Finset.sum_eq_zero, smul_zero]
      intro σ _
      have hZσ : permTensorMat (d := r) (blockPerm hm_N σ⁻¹ 1) * centralProj (d := r) γ =
          centralProj (d := r) γ * permTensorMat (d := r) (blockPerm hm_N σ⁻¹ 1) := by
        rw [centralProj, ← one_smul ℂ (permTensorMat (d := r) _), ← tensorAction_single, ← map_mul,
          ← map_mul, centralIdempotent_mul_comm]
      calc permTensorMat (d := r) (blockPerm hm_N σ 1) * ((Mδ * Jᴴ)ᴴ * (Mδ * Jᴴ)) *
            permTensorMat (d := r) (blockPerm hm_N σ⁻¹ 1) * centralProj (d := r) γ
          = permTensorMat (d := r) (blockPerm hm_N σ 1) * (Mδ * Jᴴ)ᴴ *
            ((Mδ * Jᴴ) * centralProj (d := r) γ) *
            permTensorMat (d := r) (blockPerm hm_N σ⁻¹ 1) := by
              simp only [Matrix.mul_assoc]; rw [hZσ]
        _ = 0 := by
            rw [cSwapMδ_mul_hodgeJ_conjTranspose_kill hpr β hβ_colLen d γ hγ,
              Matrix.mul_zero, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRhat_herm : Rhatᴴ = Rhat := by
    rw [hRhat_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp only [star_inv₀, star_natCast]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      permTensorMat_conjTranspose]
    have hinv1 : (blockPerm hm_N σ⁻¹ 1)⁻¹ = blockPerm hm_N σ 1 := by
      change (blockHom hm_N (σ⁻¹, 1))⁻¹ = blockHom hm_N (σ, 1); rw [← map_inv]; simp
    have hinv2 : (blockPerm hm_N σ 1)⁻¹ = blockPerm hm_N σ⁻¹ 1 := by
      change (blockHom hm_N (σ, 1))⁻¹ = blockHom hm_N (σ⁻¹, 1); rw [← map_inv]; simp
    rw [hinv1, hinv2]
    simp only [Matrix.mul_assoc]
  have hRhat_BN : purePeelingBN hpr β * Rhat = Rhat := by
    have hBβ_avg : kronMat hm_n (centralProj (d := r) β) 1 *
        partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) =
        partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) := by
      have h1 : blockLeftAlg hm_n (centralIdempotent β) * cSwapAvgOp β d.val =
          cSwapAvgOp β d.val := by
        simp only [cSwapAvgOp, mul_smul_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hcomm_σ : blockLeftAlg hm_n (centralIdempotent β) *
            MonoidAlgebra.single (blockPerm hm_n σ 1) (1 : ℂ) =
            MonoidAlgebra.single (blockPerm hm_n σ 1) (1 : ℂ) *
              blockLeftAlg hm_n (centralIdempotent β) := by
          rw [← blockLeftAlg_single hm_n σ 1, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
        rw [← mul_assoc, ← mul_assoc, hcomm_σ, mul_assoc (MonoidAlgebra.single _ _)]
        congr 1; congr 1
        simp only [cSwapOp, ← mul_assoc, ← map_mul,
          centralIdempotent_mul_comm β (E ha_m d.val), ← mul_assoc (centralIdempotent β),
          centralIdempotent_mul_self]
      have h2 := congrArg (fun x => partialTrans hm_n (tensorAction (d := r) x)) h1
      rw [map_mul, show tensorAction (d := r) (blockLeftAlg hm_n (centralIdempotent β)) =
          kronMat hm_n (centralProj (d := r) β) 1 by
        rw [← mul_one (blockLeftAlg hm_n _), ← map_one (blockRightAlg hm_n),
          tensorAction_blockLeft_mul_blockRight hm_n, map_one]; rfl] at h2
      have h3 := partialTrans_conj_left hm_n (centralProj (d := r) β) 1
        (tensorAction (d := r) (cSwapAvgOp β d.val))
      rw [kronMat_one, Matrix.mul_one, Matrix.mul_one] at h3
      rwa [← h3]
    calc purePeelingBN hpr β * (J * partialTrans hm_n (tensorAction (d :=
      r) (cSwapAvgOp β d.val)) * Jᴴ)
        = (purePeelingBN hpr β * J) * partialTrans hm_n (tensorAction (d :=
          r) (cSwapAvgOp β d.val)) * Jᴴ := by
          simp only [Matrix.mul_assoc]
      _ = J * (kronMat hm_n (centralProj (d := r) β) 1 *
            partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val))) * Jᴴ := by
          rw [purePeelingBN_mul_hodgeJ hpr β]; simp only [Matrix.mul_assoc]; rfl
      _ = Rhat := by rw [hBβ_avg]
  have hRhat_PL : purePeelingPγ hpr β γd * Rhat = Rhat := by
    have hZL : centralProj (d := r) γd * Rhat = Rhat := by
      have := congrArg Matrix.conjTranspose hRhat_Z
      rwa [Matrix.conjTranspose_mul, (centralProj_isHermitian _).eq, hRhat_herm] at this
    calc purePeelingPγ hpr β γd * Rhat
        = purePeelingBN hpr β * (centralProj (d := r) γd * Rhat) := by
          simp only [purePeelingPγ, Matrix.mul_assoc]
      _ = Rhat := by rw [hZL, hRhat_BN]
  have hRhat_PR : Rhat * purePeelingPγ hpr β γd = Rhat := by
    have := congrArg Matrix.conjTranspose hRhat_PL
    rwa [Matrix.conjTranspose_mul, (purePeelingPγ_isHermitian hpr β γd).eq, hRhat_herm] at this
  have hRhat_U := purePeeling_Rhat_commutes_unitary hpr β d.val
  have hRhat_S : ∀ (σ : Perm (Fin (a + p))) (τ : Perm (Fin (a + r - (a + p)))),
      permTensorMat (d := r) (blockPerm hm_N σ τ) * Rhat =
        Rhat * permTensorMat (d := r) (blockPerm hm_N σ τ) := by
    intro σ τ
    refine hodgeJ_conj_S a p r hpr _ σ τ ?_
    rw [hPT_avg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
    simp only [Equiv.coe_mulLeft, ← Matrix.mul_assoc, ← permTensorMat_mul]
    have h1 : blockPerm hm_n σ 1 * blockPerm hm_n π 1 = blockPerm hm_n (σ * π) 1 := by
      change blockHom hm_n (σ, 1) * blockHom hm_n (π, 1) = blockHom hm_n (σ * π, 1)
      rw [← map_mul]; simp
    have h2 : blockPerm hm_n (σ * π)⁻¹ 1 * blockPerm hm_n σ 1 = blockPerm hm_n π⁻¹ 1 := by
      change blockHom hm_n ((σ * π)⁻¹, 1) * blockHom hm_n (σ, 1) = blockHom hm_n (π⁻¹, 1)
      rw [← map_mul]; simp
    rw [h1, Matrix.mul_assoc _ (permTensorMat (d := r) (blockPerm hm_n (σ * π)⁻¹ 1)),
      ← permTensorMat_mul, h2]
  obtain ⟨cC, hcC⟩ := eq_smul_of_comm_unitary_and_blockPerm hm_N γd
    (by rw [deltaPlus_ofPartition,
          colLen_addColR]) β (lrCoeff_deltaPlus_beta hpr hβ_colLen d.property)
    Rhat hRhat_PL hRhat_PR hRhat_U hRhat_S
  change Rhat = cC • purePeelingPγ hpr β γd at hcC
  -- Compute `Matrix.trace Rhat = cHodge * Tr(Qδ) > 0`, showing `cC` is positive real!
  have htr_Rhat := purePeeling_Rhat_trace hpr β d.val
  have htr_Qδ_pos : 0 < (Matrix.trace Qδ).re ∧ (Matrix.trace Qδ).im = 0 := by
    have hQ_tr : Matrix.trace Qδ =
        ((schurPoly (YoungDiagram.ofPartition β) (fun _ : Fin r => (1 : ℝ)) : ℝ) : ℂ) *
          spechtChar d.val 1 := by
      have hQ_eq : Qδ = tensorAction (d := r) (blockLeftAlg ha_m (centralIdempotent d.val) *
          blockRightAlg ha_m (centralIdempotent (colPart (a + p - a)))) * centralProj (d :=
            r) β := by
        dsimp only [Qδ, cSwapQδ]
        rw [centralProj, centralProj, centralProj, ← tensorAction_blockLeft_mul_blockRight ha_m,
          ← map_mul, ← map_mul, centralIdempotent_mul_comm]
      rw [hQ_eq, trace_tensorAction_mul_centralProj β, tau_blockLeft_mul_blockRight_colPart ha_m,
        lrCoeff_colPart ha_m, ite_eq_left (show _ ∧ _ from d.property), mul_one]
    rw [hQ_tr, spechtChar_one_real]
    have hs_pos : 0 < schurPoly (YoungDiagram.ofPartition β) (fun _ : Fin r => (1 : ℝ)) := by
      have h1 := schurPoly_one (R := ℝ) (d := r) (YoungDiagram.ofPartition β)
      have heq : (fun _ : Fin r => (1 : ℝ)) = (1 : Fin r → ℝ) := rfl
      rw [heq, h1]
      exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ssytBounded.highestWeight hβ_colLen⟩)
    have hf_pos : (0 : ℝ) < Module.finrank ℂ (spechtSpace d.val) :=
      Nat.cast_pos.2 (finrank_spechtSpace_pos d.val)
    rw [← Complex.ofReal_mul]
    exact ⟨by simpa using mul_pos hs_pos hf_pos, Complex.ofReal_im _⟩
  have hPγ_pos : 0 < (Matrix.trace (purePeelingPγ hpr β γd)).re ∧
      (Matrix.trace (purePeelingPγ hpr β γd)).im = 0 := purePeelingPγ_trace_pos hpr hβ_colLen d
  have htr_eq := congrArg Matrix.trace hcC
  rw [Matrix.trace_smul, smul_eq_mul, htr_Rhat] at htr_eq
  have hcH_pos : (0 : ℝ) < (p.factorial * (r - p).factorial : ℕ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hcC_re : cC = (((((p.factorial * (r - p).factorial : ℕ) : ℝ) * (Matrix.trace Qδ).re /
      (Matrix.trace (purePeelingPγ hpr β γd)).re) : ℝ) : ℂ) := by
    have hP_ne : Matrix.trace (purePeelingPγ hpr β γd) ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [hPγ_pos.1]
    apply mul_right_cancel₀ hP_ne
    rw [← htr_eq]
    have hQ_eq : Matrix.trace Qδ = ((Matrix.trace Qδ).re : ℂ) :=
      Complex.ext rfl (by simp [htr_Qδ_pos.2])
    have hP_eq : Matrix.trace (purePeelingPγ hpr β γd) =
      ((Matrix.trace (purePeelingPγ hpr β γd)).re : ℂ) :=
      Complex.ext rfl (by simp [hPγ_pos.2])
    rw [hQ_eq, hP_eq]
    simp only [Complex.ofReal_re]
    push_cast
    have hPre : ((Matrix.trace (purePeelingPγ hpr β γd)).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hPγ_pos.1.ne'
    field_simp
  refine ⟨((p.factorial * (r - p).factorial : ℕ) : ℝ) * (Matrix.trace Qδ).re /
      (Matrix.trace (purePeelingPγ hpr β γd)).re,
    div_pos (mul_pos hcH_pos htr_Qδ_pos.1) hPγ_pos.1, by rwa [← hcC_re]⟩

/-! #### Part B: Haar-averaged `purePeelingHbar` and its partial-transpose decomposition -/

private noncomputable def purePeelingHbar {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r) :
    Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ :=
  let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  let u0 : (Fin (a + p) → Fin r) → ℂ := hwVec β r hβ_colLen
  let w0 : (Fin (a + p + p - (a + p)) → Fin r) → ℂ :=
    hwVec (colPart (a + p + p - (a + p))) r (by rw [colPart_colLen]; omega)
  let H : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ :=
    haarGram (kronVec hm_n u0 w0)
  (((a + p).factorial : ℂ)⁻¹) •
    ∑ σ : Perm (Fin (a + p)),
      permTensorMat (d := r) (blockPerm hm_n σ 1) * H *
        permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1)

private theorem weightProj_kron_hwVec {a p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (mu : Nat.Partition (a + p + p)) (hmu_colLen : (YoungDiagram.ofPartition mu).colLen 0 ≤ r)
    (hmu_β : ∀ i : ℕ, (YoungDiagram.ofPartition mu).rowLen i =
      if i < p then (YoungDiagram.ofPartition β).rowLen i + 1
      else (YoungDiagram.ofPartition β).rowLen i) (hm_n : a + p ≤ a + p + p) :
    let u0 : (Fin (a + p) → Fin r) → ℂ := hwVec β r hβ_colLen
    let w0 : (Fin (a + p + p - (a + p)) → Fin r) → ℂ :=
      hwVec (colPart (a + p + p - (a + p))) r (by rw [colPart_colLen]; omega)
    let v0 : (Fin (a + p + p) → Fin r) → ℂ := kronVec hm_n u0 w0
    weightProj (fillContent (hwFill mu r hmu_colLen)) *ᵥ v0 = v0 := by
  intro u0 w0 v0
  have hmu_w : fillContent (hwFill mu r hmu_colLen) =
      fun i : Fin r => fillContent (hwFill β r hβ_colLen) i +
        fillContent (hwFill (colPart (a + p + p - (a + p))) r
          (by rw [colPart_colLen]; omega)) i := by
    have hcnt : ∀ {M : ℕ} (q : Nat.Partition M) (hq : (YoungDiagram.ofPartition q).colLen 0 ≤
      r) (i : Fin r),
        fillContent (hwFill q r hq) i = (YoungDiagram.ofPartition q).rowLen i.val := by
      intro M q hq i
      rw [fillContent_hwFill q r hq]
      simp only [ssytBounded.labelCount, ssytBounded.label, ssytBounded.highestWeight,
        YoungDiagram.rowLen_eq_card, YoungDiagram.row]
      refine Finset.card_bij (fun c _ => c.val)
        (fun c hc => Finset.mem_filter.2 ⟨c.property, by
          have := congrArg Fin.val (Finset.mem_filter.1 hc).2
          simp only [SemistandardYoungTableau.highestWeight_apply,
            (YoungDiagram.mem_cells _).1 c.property, ite_true] at this
          exact this⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun c hc => ⟨⟨c, (Finset.mem_filter.1 hc).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Fin.ext (by
            simp only [SemistandardYoungTableau.highestWeight_apply,
              (YoungDiagram.mem_cells _).1 (Finset.mem_filter.1 hc).1, ite_true]
            exact (Finset.mem_filter.1 hc).2)⟩, rfl⟩)
    funext i
    rw [hcnt mu hmu_colLen i, hcnt β hβ_colLen i, hcnt (colPart _) _ i, hmu_β i.val]
    have hcol_row : (YoungDiagram.ofPartition (colPart (a + p + p - (a + p)))).rowLen i.val =
        if i.val < p then 1 else 0 := by
      have hμ : YoungDiagram.ofPartition (colPart (a + p + p - (a + p))) =
          (YoungDiagram.ofPartition (Nat.Partition.indiscrete (a + p + p - (a +
            p)))).transpose := by
        simp [colPart, Nat.Partition.conjugate]
      have hlen : a + p + p - (a + p) = p := by omega
      by_cases hip : i.val < p
      · rw [ite_eq_left hip]
        refine le_antisymm ?_ ?_
        · by_contra hlt
          have hmem : (i.val, 1) ∈ YoungDiagram.ofPartition (colPart (a + p + p - (a + p))) :=
            YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
          rw [hμ, YoungDiagram.mem_transpose] at hmem
          have hcol0 := YoungDiagram.mem_iff_lt_colLen.1
            ((YoungDiagram.ofPartition (Nat.Partition.indiscrete (a + p + p - (a + p)))).up_left_mem
              le_rfl (Nat.zero_le _) hmem)
          have hparts : (Nat.Partition.indiscrete (a + p + p - (a + p))).parts = {p} := by
            simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, hlen, show p ≠ 0 by omega]
          have hcl : (YoungDiagram.ofPartition (Nat.Partition.indiscrete (a + p + p - (a +
            p)))).colLen 0 = 1 := by
            rw [colLen_ofPartition, hparts]; simp
          omega
        · by_contra hlt
          have hmem : (i.val, 0) ∈ YoungDiagram.ofPartition (colPart (a + p + p - (a + p))) :=
            YoungDiagram.mem_iff_lt_colLen.2 (by rw [colPart_colLen]; omega)
          have := YoungDiagram.mem_iff_lt_rowLen.1 hmem
          omega
      · rw [ite_eq_right hip]
        by_contra hne
        have hmem : (i.val, 0) ∈ YoungDiagram.ofPartition (colPart (a + p + p - (a + p))) :=
          YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
        have := YoungDiagram.mem_iff_lt_colLen.1 hmem
        rw [colPart_colLen] at this; omega
    rw [hcol_row]
    by_cases hip : i.val < p <;> simp [hip]
  have hu_w : weightProj (fillContent (hwFill β r hβ_colLen)) *ᵥ u0 = u0 := by
    rw [show u0 = youngWeightMat (d := r) β (fillContent (hwFill β r hβ_colLen)) *ᵥ
        Pi.single (hwFill β r hβ_colLen) 1 from (youngWeightMat_mulVec_single_hwFill β r
          hβ_colLen).symm,
      youngWeightMat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← tensorAction_mul_weightProj_comm,
      Matrix.mul_assoc, weightProj_mul_self]
  have hw_w : weightProj (fillContent (hwFill (colPart (a + p + p - (a + p))) r
      (by rw [colPart_colLen]; omega))) *ᵥ w0 = w0 := by
    rw [show w0 = youngWeightMat (d := r) (colPart (a + p + p - (a + p)))
        (fillContent (hwFill (colPart (a + p + p - (a + p))) r (by rw [colPart_colLen]; omega))) *ᵥ
        Pi.single _ 1 from (youngWeightMat_mulVec_single_hwFill _ r _).symm,
      youngWeightMat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← tensorAction_mul_weightProj_comm,
      Matrix.mul_assoc, weightProj_mul_self]
  funext f
  simp only [weightProj, Matrix.mulVec_diagonal]
  have hsplit_fc : ∀ i : Fin r, fillContent f i =
      fillContent (splitFun hm_n f).1 i + fillContent (splitFun hm_n f).2 i := by
    intro i
    unfold fillContent
    have h1 : (Finset.univ.filter fun k : Fin (a + p + p) => f k = i).card =
        (Finset.univ.filter fun x : Fin (a + p) ⊕ Fin (a + p + p - (a + p)) =>
          f (blockEquiv hm_n x) = i).card := by
      symm
      refine Finset.card_bij (fun x _ => blockEquiv hm_n x)
        (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
        (fun _ _ _ _ h => (blockEquiv hm_n).injective h)
        (fun k hk => ⟨(blockEquiv hm_n).symm k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.1 hk).2⟩, by simp⟩)
    rw [h1]
    have hdisj : Finset.univ.filter (fun x : Fin (a + p) ⊕ Fin (a + p + p - (a + p)) =>
          f (blockEquiv hm_n x) = i) =
        (Finset.univ.filter fun j : Fin (a + p) => (splitFun hm_n f).1 j = i).image Sum.inl ∪
        (Finset.univ.filter fun j : Fin (a + p + p - (a + p)) => (splitFun hm_n f).2 j =
          i).image Sum.inr := by
      ext x; cases x with
      | inl j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨a, ha, heq⟩ => by cases heq; exact ha⟩
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or]
        exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨a, ha, heq⟩ => by cases heq; exact ha⟩
    rw [hdisj, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hx2
      exact Sum.inr_ne_inl h2
  by_cases hv : v0 f = 0
  · simp [hv]
  · have hu_ne : u0 (splitFun hm_n f).1 ≠ 0 := left_ne_zero_of_mul hv
    have hw_ne : w0 (splitFun hm_n f).2 ≠ 0 := right_ne_zero_of_mul hv
    have hf1 : fillContent (splitFun hm_n f).1 = fillContent (hwFill β r hβ_colLen) := by
      have := congrFun hu_w (splitFun hm_n f).1
      simp only [weightProj, Matrix.mulVec_diagonal] at this
      by_contra hne; rw [ite_eq_right hne, zero_mul] at this; exact hu_ne this.symm
    have hf2 : fillContent (splitFun hm_n f).2 =
        fillContent (hwFill (colPart (a + p + p - (a + p))) r (by rw [colPart_colLen]; omega)) := by
      have := congrFun hw_w (splitFun hm_n f).2
      simp only [weightProj, Matrix.mulVec_diagonal] at this
      by_contra hne; rw [ite_eq_right hne, zero_mul] at this; exact hw_ne this.symm
    have hfc : fillContent f = fillContent (hwFill mu r hmu_colLen) := by
      funext i; rw [hsplit_fc i, hf1, hf2, hmu_w]
    simp [hfc]

private theorem centralProj_mul_Hbar_eq_zero {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (mu : Nat.Partition (a + p + p)) (hmu_colLen : (YoungDiagram.ofPartition mu).colLen 0 ≤ r)
    (hmu_β : ∀ i : ℕ, (YoungDiagram.ofPartition mu).rowLen i =
      if i < p then (YoungDiagram.ofPartition β).rowLen i + 1
      else (YoungDiagram.ofPartition β).rowLen i) :
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let u0 : (Fin (a + p) → Fin r) → ℂ := hwVec β r hβ_colLen
    let w0 : (Fin (a + p + p - (a + p)) → Fin r) → ℂ :=
      hwVec (colPart (a + p + p - (a + p))) r (by rw [colPart_colLen]; omega)
    let v0 : (Fin (a + p + p) → Fin r) → ℂ := kronVec hm_n u0 w0
    let Hbar := purePeelingHbar hpr β hβ_colLen
    let Bn := purePeelingBn r β
    Bn *ᵥ v0 = v0 →
      weightProj (fillContent (hwFill mu r hmu_colLen)) *ᵥ v0 = v0 →
      ∀ ν : Nat.Partition (a + p + p), ν ≠ mu → centralProj (d := r) ν * Hbar = 0 := by
  intro hm_n u0 w0 v0 Hbar Bn hBn_v0 hw0_v0
  let H : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ := haarGram v0
  have hZν_v0 : ∀ ν : Nat.Partition (a + p + p), ν ≠ mu → centralProj (d := r) ν *ᵥ v0 = 0 := by
    intro ν hνne
    by_cases hgood : (YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition ν).cells ∧
        NoHoriz ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells)
    · have hν_le : ∀ i < p, (YoungDiagram.ofPartition ν).rowLen i ≤
        (YoungDiagram.ofPartition mu).rowLen i := by
        intro i hip
        rw [hmu_β i, ite_eq_left hip]
        by_contra hlt
        have h1 : (i, (YoungDiagram.ofPartition β).rowLen i) ∈
            (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells := by
          rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
            YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; omega
        have h2 : (i, (YoungDiagram.ofPartition β).rowLen i + 1) ∈
            (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells := by
          rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
            YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; omega
        exact hgood.2 _ h1 h2
      have hν_lt_ex : ∃ i < p, (YoungDiagram.ofPartition ν).rowLen i <
        (YoungDiagram.ofPartition mu).rowLen i := by
        by_contra hall
        push Not at hall
        have hsub : (YoungDiagram.ofPartition mu).cells ⊆ (YoungDiagram.ofPartition ν).cells := by
          intro ⟨i, j⟩ hj
          rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hj ⊢
          by_cases hip : i < p
          · have := hall i hip; omega
          · rw [hmu_β i, ite_eq_right hip] at hj
            have hmem : (i, j) ∈ (YoungDiagram.ofPartition β).cells :=
              (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 hj)
            exact YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 (hgood.1 hmem))
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [← YoungDiagram.card, ← YoungDiagram.card, YoungDiagram.card_ofPartition,
            YoungDiagram.card_ofPartition])
        exact hνne (ofPartition_injective _ (by ext x; exact (Finset.ext_iff.1 heq x).symm))
      have hsum_lt : ∑ i : Fin p, (YoungDiagram.ofPartition ν).rowLen i.val <
          ∑ i : Fin p, (YoungDiagram.ofPartition mu).rowLen i.val :=
        Finset.sum_lt_sum (fun i _ => hν_le i.val i.isLt) (by
          obtain ⟨i, hip, hlt⟩ := hν_lt_ex
          exact ⟨⟨i, hip⟩, Finset.mem_univ _, hlt⟩)
      have hno : ∀ T : ssytBounded (YoungDiagram.ofPartition ν) r,
          T.labelCount ≠ fillContent (hwFill mu r hmu_colLen) := by
        intro T hT
        have h1 : ∑ i : Fin p, T.labelCount ⟨i.val, by omega⟩ ≤
            ∑ i : Fin p, (YoungDiagram.ofPartition ν).rowLen i.val := by
          have hA : ∑ i : Fin p, T.labelCount ⟨i.val, by omega⟩ =
              ((YoungDiagram.ofPartition ν).cells.filter fun c => T.val c.1 c.2 < p).card := by
            trans ∑ i : Fin p,
                ((YoungDiagram.ofPartition ν).cells.filter fun c => T.val c.1 c.2 = i.val).card
            · refine Finset.sum_congr rfl fun i _ => ?_
              simp only [ssytBounded.labelCount, ssytBounded.label]
              refine Finset.card_bij (fun c _ => c.val)
                (fun c hc => Finset.mem_filter.2 ⟨c.property, by
                  have := congrArg Fin.val (Finset.mem_filter.1 hc).2; simpa using this⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun c hc => ⟨⟨c, (Finset.mem_filter.1 hc).1⟩, Finset.mem_filter.2
                  ⟨Finset.mem_univ _, Fin.ext (Finset.mem_filter.1 hc).2⟩, rfl⟩)
            · rw [← Finset.card_biUnion]
              · congr 1; ext c
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
                exact ⟨fun ⟨i, hc, hci⟩ => ⟨hc, by omega⟩,
                  fun ⟨hc, hlt⟩ => ⟨⟨T.val c.1 c.2, hlt⟩, hc, rfl⟩⟩
              · intro i _ j _ hij
                exact Finset.disjoint_left.2 fun c hci hcj =>
                  hij (Fin.ext ((Finset.mem_filter.1 hci).2.symm.trans (Finset.mem_filter.1 hcj).2))
          have hB : ∑ i : Fin p, (YoungDiagram.ofPartition ν).rowLen i.val =
              ((YoungDiagram.ofPartition ν).cells.filter fun c => c.1 < p).card := by
            trans ∑ i : Fin p,
                ((YoungDiagram.ofPartition ν).cells.filter fun c => c.1 = i.val).card
            · refine Finset.sum_congr rfl fun i _ => ?_; rw [YoungDiagram.rowLen_eq_card]; rfl
            · rw [← Finset.card_biUnion]
              · congr 1; ext c
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
                exact ⟨fun ⟨i, hc, hci⟩ => ⟨hc, by omega⟩,
                  fun ⟨hc, hlt⟩ => ⟨⟨c.1, hlt⟩, hc, rfl⟩⟩
              · intro i _ j _ hij
                exact Finset.disjoint_left.2 fun c hci hcj =>
                  hij (Fin.ext ((Finset.mem_filter.1 hci).2.symm.trans (Finset.mem_filter.1 hcj).2))
          rw [hA, hB]
          refine Finset.card_le_card fun c hc => ?_
          rw [Finset.mem_filter] at hc ⊢
          exact ⟨hc.1, lt_of_le_of_lt (ssyt_row_le_entry T.val
            ((YoungDiagram.mem_cells _).1 hc.1)) hc.2⟩
        have h2 : ∑ i : Fin p, T.labelCount ⟨i.val, by omega⟩ =
            ∑ i : Fin p, (YoungDiagram.ofPartition mu).rowLen i.val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hT, fillContent_hwFill mu r hmu_colLen]
          simp only [ssytBounded.labelCount, ssytBounded.label, ssytBounded.highestWeight,
            YoungDiagram.rowLen_eq_card, YoungDiagram.row]
          refine Finset.card_bij (fun c _ => c.val)
            (fun c hc => Finset.mem_filter.2 ⟨c.property, by
              have := congrArg Fin.val (Finset.mem_filter.1 hc).2
              simp only [SemistandardYoungTableau.highestWeight_apply,
                (YoungDiagram.mem_cells _).1 c.property, ite_true] at this
              exact this⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun c hc => ⟨⟨c, (Finset.mem_filter.1 hc).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              Fin.ext (by
                simp only [SemistandardYoungTableau.highestWeight_apply,
                  (YoungDiagram.mem_cells _).1 (Finset.mem_filter.1 hc).1, ite_true]
                exact (Finset.mem_filter.1 hc).2)⟩, rfl⟩)
        omega
      have hZw0 : centralProj (d := r) ν * weightProj (fillContent (hwFill mu r hmu_colLen)) = 0 :=
        centralProj_mul_weightProj_eq_zero_of_no_ssyt ν _ hno
      calc centralProj (d := r) ν *ᵥ v0
          = (centralProj (d := r) ν * weightProj (fillContent (hwFill mu r hmu_colLen))) *ᵥ v0 := by
            rw [← Matrix.mulVec_mulVec, hw0_v0]
        _ = 0 := by rw [hZw0, Matrix.zero_mulVec]
    · have hBn_comm : centralProj (d := r) ν * Bn = Bn * centralProj (d := r) ν := by
        rw [show Bn = purePeelingBn r β from rfl, purePeelingBn_alg, centralProj, ← map_mul,
          ← map_mul, centralIdempotent_mul_comm]
      have hZBn_psd : (centralProj (d := r) ν * Bn).PosSemidef := by
        have hBn_idem : Bn * Bn = Bn := by
          rw [show Bn = kronMat hm_n (centralProj (d := r) β)
              (centralProj (d := r) (colPart (a + p + p - (a + p)))) from rfl,
            kronMat_mul, centralProj_mul_self, centralProj_mul_self]
        have hBn_herm : Bnᴴ = Bn := by
          rw [show Bn = kronMat hm_n (centralProj (d := r) β)
              (centralProj (d := r) (colPart (a + p + p - (a + p)))) from rfl,
            kronMat_conjTranspose, (centralProj_isHermitian _).eq, (centralProj_isHermitian _).eq]
        have h := Matrix.posSemidef_conjTranspose_mul_self (centralProj (d := r) ν * Bn)
        rw [Matrix.conjTranspose_mul, hBn_herm, (centralProj_isHermitian ν).eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (centralProj (d := r) ν), centralProj_mul_self, ← Matrix.mul_assoc,
          ← hBn_comm, Matrix.mul_assoc, hBn_idem] at h
        exact h
      have hZBn0 : centralProj (d := r) ν * Bn = 0 := by
        refine eq_zero_of_posSemidef_trace_eq_zero hZBn_psd ?_
        rw [hBn_comm, show Bn = purePeelingBn r β from rfl, purePeelingBn_alg,
          trace_tensorAction_mul_centralProj ν, tau_blockLeft_mul_blockRight_colPart hm_n,
          lrCoeff_colPart hm_n, ite_eq_right hgood, mul_zero, mul_zero]
      calc centralProj (d := r) ν *ᵥ v0 = (centralProj (d := r) ν * Bn) *ᵥ v0 := by
            rw [← Matrix.mulVec_mulVec, hBn_v0]
        _ = 0 := by rw [hZBn0, Matrix.zero_mulVec]
  intro ν hνne
  have hZν_H : centralProj (d := r) ν * H = 0 := by
    have h1 : (1 - centralProj (d := r) ν) * H = H := by
      refine mul_haarGram_of_mulVec v0 (1 - centralProj (d := r) ν) fun U => ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hZU : centralProj (d := r) ν * tensorMat (fun _ : Fin (a + p +
        p) => (U : Matrix (Fin r) (Fin r) ℂ)) =
          tensorMat (fun _ : Fin (a + p + p) => (U : Matrix (Fin r) (Fin r) ℂ)) *
            centralProj (d := r) ν :=
        tensorAction_mul_tensorMat _ _
      change tensorOrbit v0 U - centralProj (d := r) ν *ᵥ (tensorMat (fun _ =>
        (U : Matrix _ _ ℂ)) *ᵥ v0) =
        tensorOrbit v0 U
      rw [Matrix.mulVec_mulVec, hZU, ← Matrix.mulVec_mulVec, hZν_v0 ν hνne, Matrix.mulVec_zero,
        sub_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at h1
    exact h1
  simp only [Hbar, purePeelingHbar, Matrix.mul_smul, Matrix.mul_sum]
  rw [Finset.sum_eq_zero, smul_zero]
  intro σ _
  have hZσ : centralProj (d := r) ν * permTensorMat (d := r) (blockPerm hm_n σ 1) =
      permTensorMat (d := r) (blockPerm hm_n σ 1) * centralProj (d := r) ν := by
    rw [centralProj, ← one_smul ℂ (permTensorMat (d := r) _), ← tensorAction_single, ← map_mul,
      ← map_mul, centralIdempotent_mul_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZσ, Matrix.mul_assoc (permTensorMat (d := r) _),
    hZν_H, Matrix.mul_zero, Matrix.zero_mul]

private theorem purePeelingHbar_kill_and_trace {a p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (mu : Nat.Partition (a + p + p)) (hmu_colLen : (YoungDiagram.ofPartition mu).colLen 0 ≤ r)
    (hmu_β : ∀ i : ℕ, (YoungDiagram.ofPartition mu).rowLen i =
      if i < p then (YoungDiagram.ofPartition β).rowLen i + 1
      else (YoungDiagram.ofPartition β).rowLen i) :
    (∀ ν : Nat.Partition (a + p + p), ν ≠ mu →
      centralProj (d := r) ν * purePeelingHbar hpr β hβ_colLen = 0) ∧
    Matrix.trace (purePeelingHbar hpr β hβ_colLen) ≠ 0 ∧
    purePeelingBn r β * purePeelingHbar hpr β hβ_colLen = purePeelingHbar hpr β hβ_colLen := by
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  set u0 : (Fin (a + p) → Fin r) → ℂ := hwVec β r hβ_colLen
  set w0 : (Fin (a + p + p - (a + p)) → Fin r) → ℂ :=
    hwVec (colPart (a + p + p - (a + p))) r (by rw [colPart_colLen]; omega)
  set v0 : (Fin (a + p + p) → Fin r) → ℂ := kronVec hm_n u0 w0
  set H : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ := haarGram v0
  set Hbar := purePeelingHbar hpr β hβ_colLen
  set Bn := purePeelingBn r β
  have hBn_v0 : Bn *ᵥ v0 = v0 := by
    rw [show Bn = kronMat hm_n (centralProj (d := r) β)
        (centralProj (d := r) (colPart (a + p + p - (a + p)))) from rfl,
      kronMat_mulVec_kronVec]
    have hu : centralProj (d := r) β *ᵥ u0 = u0 := by
      have hv : u0 = tensorAction (d := r) (youngIdempotent β) *ᵥ Pi.single
        (hwFill β r hβ_colLen) 1 := by
        funext f; simp [u0, hwVec, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hv, Matrix.mulVec_mulVec, centralProj, ← map_mul, centralIdempotent_mul_youngIdempotent]
    have hw : centralProj (d := r) (colPart (a + p + p - (a + p))) *ᵥ w0 = w0 := by
      have hv : w0 = tensorAction (d := r) (youngIdempotent (colPart (a + p + p - (a + p)))) *ᵥ
          Pi.single (hwFill (colPart (a + p + p - (a + p))) r
            (by rw [colPart_colLen]; omega)) 1 := by
        funext f; simp [w0, hwVec, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hv, Matrix.mulVec_mulVec, centralProj, ← map_mul, centralIdempotent_mul_youngIdempotent]
    rw [hu, hw]
  have hw0_v0 := weightProj_kron_hwVec hp hpr β hβ_colLen mu hmu_colLen hmu_β hm_n
  have hZν_Hbar := centralProj_mul_Hbar_eq_zero hpr β hβ_colLen mu hmu_colLen hmu_β hBn_v0 hw0_v0
  have htr_Hbar_ne : Matrix.trace Hbar ≠ 0 := by
    have htr_H : Matrix.trace H = star v0 ⬝ᵥ v0 := by
      have h1 := integral_star_dotProduct_mulVec v0 (1 : Matrix (Fin (a + p + p) → Fin r) _ ℂ)
      rw [Matrix.one_mul] at h1
      rw [← h1]
      have hconst : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
          star (tensorOrbit v0 U) ⬝ᵥ ((1 : Matrix _ _ ℂ) *ᵥ tensorOrbit v0 U) = star v0 ⬝ᵥ v0 := by
        intro U
        rw [Matrix.one_mulVec, tensorOrbit, star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, ← tensorMat_conjTranspose, tensorMat_mul]
        have hUU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
          Matrix.UnitaryGroup.star_mul_self U
        simp_rw [hUU]
        rw [tensorMat_one, Matrix.one_mulVec]
      simp_rw [hconst, integral_const, probReal_univ, one_smul]
    have htr_eq : Matrix.trace Hbar = Matrix.trace H := by
      have hHbar_def : Hbar = (((a + p).factorial : ℂ)⁻¹) •
          ∑ σ : Perm (Fin (a + p)),
            permTensorMat (d := r) (blockPerm hm_n σ 1) * H *
              permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := rfl
      rw [hHbar_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      have hconj : ∀ σ : Perm (Fin (a + p)),
          Matrix.trace (permTensorMat (d := r) (blockPerm hm_n σ 1) * H *
            permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1)) = Matrix.trace H := fun σ => by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← permTensorMat_mul]
        have h1 : blockPerm hm_n σ⁻¹ 1 * blockPerm hm_n σ 1 = 1 := by
          change blockHom hm_n (σ⁻¹, 1) * blockHom hm_n (σ, 1) = 1
          rw [← map_mul]; simp only [Prod.mk_mul_mk, inv_mul_cancel, mul_one]
          change blockHom hm_n 1 = 1; exact map_one _
        rw [h1, permTensorMat_one, Matrix.one_mul]
      simp_rw [hconj]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]
    rw [htr_eq, htr_H]
    have hv0_ne : v0 ≠ 0 := by
      have hu_ne : u0 ≠ 0 := hwVec_ne_zero β r hβ_colLen
      have hw_ne : w0 ≠ 0 := hwVec_ne_zero (colPart _) r (by rw [colPart_colLen]; omega)
      obtain ⟨f₁, hf₁⟩ := Function.ne_iff.1 hu_ne
      obtain ⟨f₂, hf₂⟩ := Function.ne_iff.1 hw_ne
      intro h0
      have := congrFun h0 (joinFun hm_n f₁ f₂)
      simp only [v0, kronVec, splitFun_joinFun, Pi.zero_apply] at this
      exact mul_ne_zero hf₁ hf₂ this
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hv0_ne
    intro h0
    have hre := congrArg Complex.re h0
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm_re : ∀ g, (star (v0 g) * v0 g).re = ‖v0 g‖ ^ 2 := fun g => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    simp_rw [hterm_re] at hre
    have hf0 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => sq_nonneg ‖v0 g‖).1 hre f
      (Finset.mem_univ f)
    exact hf (norm_eq_zero.1 (sq_eq_zero_iff.1 hf0))
  have hHbar_Bn : Bn * Hbar = Hbar := by
    have hBn_H : Bn * H = H := by
      refine mul_haarGram_of_mulVec v0 Bn fun U => ?_
      have hBnU : Bn * tensorMat (fun _ : Fin (a + p + p) => (U : Matrix (Fin r) (Fin r) ℂ)) =
          tensorMat (fun _ : Fin (a + p + p) => (U : Matrix (Fin r) (Fin r) ℂ)) * Bn := by
        rw [show Bn = purePeelingBn r β from rfl, purePeelingBn_alg]
        exact tensorAction_mul_tensorMat _ _
      rw [tensorOrbit, Matrix.mulVec_mulVec, hBnU, ← Matrix.mulVec_mulVec, hBn_v0]
    have hHbar_def : Hbar = (((a + p).factorial : ℂ)⁻¹) •
        ∑ σ : Perm (Fin (a + p)),
          permTensorMat (d := r) (blockPerm hm_n σ 1) * H *
            permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := rfl
    rw [hHbar_def, Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hBn_σ : Bn * permTensorMat (d := r) (blockPerm hm_n σ 1) =
        permTensorMat (d := r) (blockPerm hm_n σ 1) * Bn := by
      rw [show Bn = kronMat hm_n (centralProj (d := r) β)
          (centralProj (d := r) (colPart (a + p + p - (a + p)))) from rfl,
        ← kronMat_permTensorMat hm_n, kronMat_mul, kronMat_mul, permTensorMat_one,
        Matrix.mul_one, Matrix.one_mul]
      congr 1
      rw [centralProj, ← one_smul ℂ (permTensorMat (d := r) σ), ← tensorAction_single, ← map_mul,
        ← map_mul, centralIdempotent_mul_comm]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBn_σ, Matrix.mul_assoc (permTensorMat (d := r) _),
      hBn_H]
  exact ⟨hZν_Hbar, htr_Hbar_ne, hHbar_Bn⟩

private theorem purePeelingHhat_comm_U {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let Hbar := purePeelingHbar hpr β hβ_colLen
    let Hhat := hodgeJ a p r hpr * partialTrans hm_n Hbar * (hodgeJ a p r hpr)ᴴ
    tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * Hhat =
      Hhat * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) := by
  intro hm_n Hbar Hhat
  set u0 : (Fin (a + p) → Fin r) → ℂ := hwVec β r hβ_colLen
  set w0 : (Fin (a + p + p - (a + p)) → Fin r) → ℂ :=
    hwVec (colPart (a + p + p - (a + p))) r (by rw [colPart_colLen]; omega)
  set v0 : (Fin (a + p + p) → Fin r) → ℂ := kronVec hm_n u0 w0
  set H : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ := haarGram v0
  have hHbar_def : Hbar = (((a + p).factorial : ℂ)⁻¹) •
      ∑ σ : Perm (Fin (a + p)),
        permTensorMat (d := r) (blockPerm hm_n σ 1) * H *
          permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := rfl
  refine hodgeJ_conj_U a p r hpr _ U ?_
  set MU : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ)
  have hHbar_U : tensorMat (fun _ : Fin (a + p + p) => MU) * Hbar *
      (tensorMat (fun _ : Fin (a + p + p) => MU))ᴴ = Hbar := by
    have hH_U : tensorMat (fun _ : Fin (a + p + p) => MU) * H *
        (tensorMat (fun _ : Fin (a + p + p) => MU))ᴴ = H :=
      tensorMat_mul_haarGram_mul_conjTranspose v0 U
    rw [hHbar_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
    refine congrArg ((((a + p).factorial : ℂ)⁻¹) • ·) ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : tensorMat (fun _ : Fin (a + p + p) => MU) * permTensorMat (d :=
      r) (blockPerm hm_n σ 1) =
        permTensorMat (d := r) (blockPerm hm_n σ 1) * tensorMat (fun _ : Fin (a + p + p) => MU) :=
      (permTensorMat_mul_tensorMat _ MU).symm
    have h2 : permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) *
          (tensorMat (fun _ : Fin (a + p + p) => MU))ᴴ =
        (tensorMat (fun _ : Fin (a + p + p) => MU))ᴴ * permTensorMat (d :=
          r) (blockPerm hm_n σ⁻¹ 1) := by
      rw [← tensorMat_conjTranspose]; exact permTensorMat_mul_tensorMat _ MUᴴ
    calc tensorMat (fun _ => MU) * (permTensorMat (d := r) (blockPerm hm_n σ 1) * H *
            permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1)) * (tensorMat (fun _ => MU))ᴴ
        = permTensorMat (d := r) (blockPerm hm_n σ 1) *
            (tensorMat (fun _ => MU) * H * (tensorMat (fun _ => MU))ᴴ) *
            permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := by
          simp only [← Matrix.mul_assoc]; rw [h1]; simp only [Matrix.mul_assoc]; rw [h2]
      _ = permTensorMat (d := r) (blockPerm hm_n σ 1) * H *
            permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := by rw [hH_U]
  have hPT_U := congrArg (partialTrans hm_n) hHbar_U
  have hPT_conj : partialTrans hm_n (tensorMat (fun _ : Fin (a + p + p) => MU) * Hbar *
        (tensorMat (fun _ : Fin (a + p + p) => MU))ᴴ) =
      kronMat hm_n (tensorMat (fun _ => MU)) (tensorMat (fun _ => MU.map star)) *
        partialTrans hm_n Hbar *
        (kronMat hm_n (tensorMat (fun _ => MU)) (tensorMat (fun _ => MU.map star)))ᴴ := by
    have hsplit : tensorMat (fun _ : Fin (a + p + p) => MU) * Hbar *
          (tensorMat (fun _ : Fin (a + p + p) => MU))ᴴ =
        kronMat hm_n (tensorMat (fun _ => MU)) 1 *
          (kronMat hm_n 1 (tensorMat (fun _ => MU)) * Hbar *
            kronMat hm_n 1 (tensorMat (fun _ => MUᴴ))) *
          kronMat hm_n (tensorMat (fun _ => MUᴴ)) 1 := by
      rw [← tensorMat_conjTranspose, ← kronMat_tensorMat hm_n MU, ← kronMat_tensorMat hm_n MUᴴ]
      simp only [← Matrix.mul_assoc, kronMat_mul, Matrix.mul_one, Matrix.one_mul]
      simp only [Matrix.mul_assoc, kronMat_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hsplit, partialTrans_conj_left, partialTrans_conj_right]
    have hT1 : (tensorMat (fun _ : Fin (a + p + p - (a + p)) => MUᴴ))ᵀ =
        tensorMat (fun _ : Fin (a + p + p - (a + p)) => MU.map star) := by
      ext f g; simp [tensorMat, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    have hT2 : (tensorMat (fun _ : Fin (a + p + p - (a + p)) => MU))ᵀ =
        (tensorMat (fun _ : Fin (a + p + p - (a + p)) => MU.map star))ᴴ := by
      ext f g; simp [tensorMat, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    rw [hT1, hT2, kronMat_conjTranspose, tensorMat_conjTranspose]
    simp only [← Matrix.mul_assoc, kronMat_mul, Matrix.mul_one, Matrix.one_mul]
    simp only [Matrix.mul_assoc, kronMat_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hPT_conj] at hPT_U
  have hKU_unit : (kronMat hm_n (tensorMat (fun _ : Fin (a + p) => MU))
      (tensorMat (fun _ : Fin (a + p + p - (a + p)) => MU.map star)))ᴴ *
      kronMat hm_n (tensorMat (fun _ : Fin (a + p) => MU))
        (tensorMat (fun _ : Fin (a + p + p - (a + p)) => MU.map star)) = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, ← tensorMat_conjTranspose, ← tensorMat_conjTranspose,
      tensorMat_mul, tensorMat_mul]
    have h1 : MUᴴ * MU = 1 := Matrix.UnitaryGroup.star_mul_self U
    have h2 : (MU.map star)ᴴ * MU.map star = 1 := by
      ext i j
      have h := congrArg star (congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) i) j)
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.map_apply, Matrix.one_apply, star_sum, star_mul', star_star, apply_ite star,
        star_one, star_zero] using h
    simp_rw [h1, h2]
    rw [tensorMat_one, tensorMat_one, kronMat_one]
  conv_rhs => rw [← hPT_U]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hKU_unit, Matrix.mul_one]

private theorem purePeelingHbar_PT_invariance {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hHbar_Bn : purePeelingBn r β * purePeelingHbar hpr β hβ_colLen =
      purePeelingHbar hpr β hβ_colLen) :
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let hm_N : a + p ≤ a + r := Nat.add_le_add_left hpr a
    let Hbar := purePeelingHbar hpr β hβ_colLen
    let Hhat := hodgeJ a p r hpr * partialTrans hm_n Hbar * (hodgeJ a p r hpr)ᴴ
    (partialTrans hm_n Hbar).PosSemidef ∧
    purePeelingBn r β * partialTrans hm_n Hbar = partialTrans hm_n Hbar ∧
    purePeelingBN hpr β * Hhat = Hhat ∧
    Hhat * purePeelingBN hpr β = Hhat ∧
    (∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * Hhat =
        Hhat * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ))) ∧
    (∀ (σ : Perm (Fin (a + p))) (τ : Perm (Fin (a + r - (a + p)))),
      permTensorMat (d := r) (blockPerm hm_N σ τ) * Hhat =
        Hhat * permTensorMat (d := r) (blockPerm hm_N σ τ)) := by
  intro hm_n hm_N Hbar Hhat
  set u0 : (Fin (a + p) → Fin r) → ℂ := hwVec β r hβ_colLen
  set w0 : (Fin (a + p + p - (a + p)) → Fin r) → ℂ :=
    hwVec (colPart (a + p + p - (a + p))) r (by rw [colPart_colLen]; omega)
  set v0 : (Fin (a + p + p) → Fin r) → ℂ := kronVec hm_n u0 w0
  set H : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ := haarGram v0
  set J := hodgeJ a p r hpr
  set BN := purePeelingBN hpr β
  set Bn := purePeelingBn r β
  have hHbar_def : Hbar = (((a + p).factorial : ℂ)⁻¹) •
      ∑ σ : Perm (Fin (a + p)),
        permTensorMat (d := r) (blockPerm hm_n σ 1) * H *
          permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := rfl
  have hHbar_PT_psd : (partialTrans hm_n Hbar).PosSemidef := by
    have hPT_H : (partialTrans hm_n H).PosSemidef := partialTrans_haarGram_kronVec_posSemidef
      hm_n u0 w0
    have hPT_eq : partialTrans hm_n Hbar =
        (((a + p).factorial : ℝ)⁻¹ : ℂ) •
          ∑ σ : Perm (Fin (a + p)),
            permTensorMat (d := r) (blockPerm hm_n σ 1) * partialTrans hm_n H *
              (permTensorMat (d := r) (blockPerm hm_n σ 1))ᴴ := by
      rw [hHbar_def, partialTrans_smul, partialTrans_sum]
      simp only [Complex.ofReal_natCast]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hinv : (permTensorMat (d := r) (blockPerm hm_n σ 1))ᴴ =
          permTensorMat (d := r) (blockPerm hm_n σ⁻¹ 1) := by
        rw [permTensorMat_conjTranspose]
        congr 1
      rw [hinv, ← kronMat_permTensorMat hm_n σ 1, ← kronMat_permTensorMat hm_n σ⁻¹ 1,
        permTensorMat_one, partialTrans_conj_left]
    rw [hPT_eq]
    have hsum_psd : (∑ σ : Perm (Fin (a + p)),
        permTensorMat (d := r) (blockPerm hm_n σ 1) * partialTrans hm_n H *
          (permTensorMat (d := r) (blockPerm hm_n σ 1))ᴴ).PosSemidef := by
      have hmem : ∀ s : Finset (Perm (Fin (a + p))),
          (∑ σ ∈ s, permTensorMat (d := r) (blockPerm hm_n σ 1) * partialTrans hm_n H *
            (permTensorMat (d := r) (blockPerm hm_n σ 1))ᴴ).PosSemidef := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simpa using Matrix.PosSemidef.zero
        | insert σ s hσ ih =>
          rw [Finset.sum_insert hσ]
          exact (hPT_H.mul_mul_conjTranspose_same _).add ih
      exact hmem Finset.univ
    exact hsum_psd.smul (inv_nonneg.2 (Nat.cast_nonneg _))
  have hHhat_psd : Hhat.PosSemidef := hHbar_PT_psd.mul_mul_conjTranspose_same J
  have hHbar_PT_Bn : Bn * partialTrans hm_n Hbar = partialTrans hm_n Hbar := by
    have h1 : kronMat hm_n (centralProj (d := r) β) 1 * Hbar *
        kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) = Hbar := by
      have hR : Hbar * Bn = Hbar := by
        have hHbar_herm : Hbarᴴ = Hbar := by
          have hH_herm : Hᴴ = H := by
            ext f g; simp only [H, haarGram, Matrix.conjTranspose_apply, Matrix.of_apply]
            rw [Complex.star_def, ← integral_conj]
            refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
            simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
          rw [hHbar_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
          simp only [star_inv₀, star_natCast]
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Matrix.conjTranspose_mul, permTensorMat_conjTranspose, hH_herm]
          have h1 : (blockPerm hm_n σ⁻¹ 1)⁻¹ = blockPerm hm_n σ 1 := by
            change (blockHom hm_n (σ⁻¹, 1))⁻¹ = blockHom hm_n (σ, 1); rw [← map_inv]; simp
          have h2 : (blockPerm hm_n σ 1)⁻¹ = blockPerm hm_n σ⁻¹ 1 := by
            change (blockHom hm_n (σ, 1))⁻¹ = blockHom hm_n (σ⁻¹, 1); rw [← map_inv]; simp
          rw [h1, h2, Matrix.mul_assoc]
        have := congrArg Matrix.conjTranspose hHbar_Bn
        rwa [Matrix.conjTranspose_mul,
          show Bnᴴ = Bn by
            rw [show Bn = kronMat hm_n (centralProj (d := r) β)
                (centralProj (d := r) (colPart (a + p + p - (a + p)))) from rfl,
              kronMat_conjTranspose, (centralProj_isHermitian _).eq,
                (centralProj_isHermitian _).eq],
          hHbar_herm] at this
      calc kronMat hm_n (centralProj (d := r) β) 1 * Hbar *
            kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p))))
          = kronMat hm_n (centralProj (d := r) β) 1 * (Bn * Hbar * Bn) *
              kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) := by
            rw [hHbar_Bn, hR]
        _ = (kronMat hm_n (centralProj (d := r) β) 1 * Bn) * Hbar *
              (Bn * kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p))))) := by
            simp only [Matrix.mul_assoc]
        _ = Bn * Hbar * Bn := by
            rw [show kronMat hm_n (centralProj (d := r) β) 1 * Bn = Bn by
                rw [show Bn = kronMat hm_n (centralProj (d := r) β)
                    (centralProj (d := r) (colPart (a + p + p - (a + p)))) from rfl,
                  kronMat_mul, centralProj_mul_self, Matrix.one_mul],
              show Bn * kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) =
                Bn by
                rw [show Bn = kronMat hm_n (centralProj (d := r) β)
                    (centralProj (d := r) (colPart (a + p + p - (a + p)))) from rfl,
                  kronMat_mul, Matrix.mul_one, centralProj_mul_self]]
        _ = Hbar := by rw [hHbar_Bn, hR]
    have h2 := congrArg (partialTrans hm_n) h1
    have hR2 := partialTrans_conj_right hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a +
      p))))
      (kronMat hm_n (centralProj (d := r) β) 1 * Hbar)
    rw [kronMat_one, Matrix.one_mul, Matrix.transpose_one, kronMat_one, Matrix.mul_one,
      centralProj_transpose] at hR2
    have hL2 := partialTrans_conj_left hm_n (centralProj (d := r) β) 1 Hbar
    rw [kronMat_one, Matrix.mul_one, Matrix.mul_one] at hL2
    rw [hR2, hL2, ← Matrix.mul_assoc, kronMat_mul, Matrix.one_mul, Matrix.mul_one] at h2
    exact h2
  have hHhat_BN : BN * Hhat = Hhat := by
    calc BN * (J * partialTrans hm_n Hbar * Jᴴ)
        = (BN * J) * partialTrans hm_n Hbar * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = J * (kronMat hm_n (centralProj (d := r) β) 1 * partialTrans hm_n Hbar) * Jᴴ := by
          rw [purePeelingBN_mul_hodgeJ hpr β]; simp only [Matrix.mul_assoc]; rfl
      _ = J * partialTrans hm_n Hbar * Jᴴ := by
          have h1 : kronMat hm_n (centralProj (d := r) β) 1 * partialTrans hm_n Hbar =
              partialTrans hm_n Hbar := by
            calc kronMat hm_n (centralProj (d := r) β) 1 * partialTrans hm_n Hbar
                = kronMat hm_n (centralProj (d := r) β) 1 * (Bn * partialTrans hm_n Hbar) := by
                  rw [hHbar_PT_Bn]
              _ = Bn * partialTrans hm_n Hbar := by
                  rw [← Matrix.mul_assoc,
                    show Bn = kronMat hm_n (centralProj (d := r) β)
                        (centralProj (d := r) (colPart (a + p + p - (a + p)))) from rfl,
                    kronMat_mul, centralProj_mul_self, Matrix.one_mul]
              _ = partialTrans hm_n Hbar := hHbar_PT_Bn
          rw [h1]
  have hHhat_BN_R : Hhat * BN = Hhat := by
    have := congrArg Matrix.conjTranspose hHhat_BN
    rwa [Matrix.conjTranspose_mul, (purePeelingBN_isHermitian hpr β).eq,
      hHhat_psd.isHermitian.eq] at this
  have hHhat_U : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * Hhat =
        Hhat * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) :=
    purePeelingHhat_comm_U hpr β hβ_colLen
  have hHhat_S : ∀ (σ : Perm (Fin (a + p))) (τ : Perm (Fin (a + r - (a + p)))),
      permTensorMat (d := r) (blockPerm hm_N σ τ) * Hhat =
        Hhat * permTensorMat (d := r) (blockPerm hm_N σ τ) := by
    intro σ τ
    refine hodgeJ_conj_S a p r hpr _ σ τ ?_
    have hHbar_σ : permTensorMat (d := r) (blockPerm hm_n σ 1) * Hbar =
        Hbar * permTensorMat (d := r) (blockPerm hm_n σ 1) := by
      rw [hHbar_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
      refine congrArg ((((a + p).factorial : ℂ)⁻¹) • ·) ?_
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
      simp only [Equiv.coe_mulLeft, ← Matrix.mul_assoc, ← permTensorMat_mul]
      have h1 : blockPerm hm_n σ 1 * blockPerm hm_n π 1 = blockPerm hm_n (σ * π) 1 := by
        change blockHom hm_n (σ, 1) * blockHom hm_n (π, 1) = blockHom hm_n (σ * π, 1)
        rw [← map_mul]; simp
      have h2 : blockPerm hm_n (σ * π)⁻¹ 1 * blockPerm hm_n σ 1 = blockPerm hm_n π⁻¹ 1 := by
        change blockHom hm_n ((σ * π)⁻¹, 1) * blockHom hm_n (σ, 1) = blockHom hm_n (π⁻¹, 1)
        rw [← map_mul]; simp
      rw [h1, Matrix.mul_assoc _ (permTensorMat (d := r) (blockPerm hm_n (σ * π)⁻¹ 1)),
        ← permTensorMat_mul, h2]
    have h1 := congrArg (partialTrans hm_n) hHbar_σ
    have hL := partialTrans_conj_left hm_n (permTensorMat (d := r) σ) 1 Hbar
    rw [kronMat_one, Matrix.mul_one, Matrix.mul_one, ← permTensorMat_one (n := a + p + p - (a + p)),
      kronMat_permTensorMat hm_n] at hL
    have hR := partialTrans_conj_left hm_n 1 (permTensorMat (d := r) σ) Hbar
    rw [kronMat_one, Matrix.one_mul, Matrix.one_mul, ← permTensorMat_one (n := a + p + p - (a + p)),
      kronMat_permTensorMat hm_n] at hR
    rwa [hL, hR] at h1
  exact ⟨hHbar_PT_psd, hHbar_PT_Bn, hHhat_BN, hHhat_BN_R, hHhat_U, hHhat_S⟩

private theorem purePeelingHhat_decomp {a p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (β : Nat.Partition (a + p)) (hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβ_ge_p : ∀ i < r, p ≤ (YoungDiagram.ofPartition β).rowLen i)
    (hHbar_Bn : purePeelingBn r β * purePeelingHbar hpr β hβ_colLen =
      purePeelingHbar hpr β hβ_colLen) :
    (partialTrans (Nat.le_add_right (a + p) p) (purePeelingHbar hpr β hβ_colLen)).PosSemidef ∧
    purePeelingBn r β *
      partialTrans (Nat.le_add_right (a + p) p) (purePeelingHbar hpr β hβ_colLen) =
      partialTrans (Nat.le_add_right (a + p) p) (purePeelingHbar hpr β hβ_colLen) ∧
    ∃ αR : {δ : Nat.Partition a // IsLegalRem β δ} → ℝ,
      (∀ d, 0 ≤ αR d) ∧
      hodgeJ a p r hpr *
        partialTrans (Nat.le_add_right (a + p) p) (purePeelingHbar hpr β hβ_colLen) *
        (hodgeJ a p r hpr)ᴴ =
      ∑ d, ((αR d : ℝ) : ℂ) •
        purePeelingPγ hpr β (deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)) := by
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  have hm_N : a + p ≤ a + r := Nat.add_le_add_left hpr a
  set Hbar := purePeelingHbar hpr β hβ_colLen
  set J := hodgeJ a p r hpr
  set BN := purePeelingBN hpr β
  set Hhat : Matrix (Fin (a + r) → Fin r) (Fin (a + r) → Fin r) ℂ := J * partialTrans hm_n Hbar * Jᴴ
  obtain ⟨hHbar_PT_psd, hHbar_PT_Bn, hHhat_BN, hHhat_BN_R, hHhat_U, hHhat_S⟩ :=
    purePeelingHbar_PT_invariance hpr β hβ_colLen hHbar_Bn
  change BN * Hhat = Hhat at hHhat_BN
  change Hhat * BN = Hhat at hHhat_BN_R
  change ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
    tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * Hhat =
      Hhat * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) at hHhat_U
  change ∀ (σ : Perm (Fin (a + p))) (τ : Perm (Fin (a + r - (a + p)))),
    permTensorMat (d := r) (blockPerm hm_N σ τ) * Hhat =
      Hhat * permTensorMat (d := r) (blockPerm hm_N σ τ) at hHhat_S
  have hHhat_psd : Hhat.PosSemidef := hHbar_PT_psd.mul_mul_conjTranspose_same J
  have hPγ_U : ∀ (η : Nat.Partition (a + r)) (U : Matrix.unitaryGroup (Fin r) ℂ),
      tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * purePeelingPγ hpr β η =
        purePeelingPγ hpr β η * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) :=
    fun η U => by
      rw [show purePeelingPγ hpr β η = tensorAction (d :=
        r) (blockLeftAlg hm_N (centralIdempotent β) *
          blockRightAlg hm_N (centralIdempotent (colPart (a + r - (a + p)))) *
          centralIdempotent η) by rw [map_mul, ← purePeelingBN_alg]; rfl]
      exact (tensorAction_mul_tensorMat _ _).symm
  have hHhat_block : ∀ d : {δ : Nat.Partition a // IsLegalRem β δ},
      ∃ α : ℝ, 0 ≤ α ∧
        purePeelingPγ hpr β (deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)) * Hhat *
          purePeelingPγ hpr β (deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)) =
        (α : ℂ) • purePeelingPγ hpr β (deltaPlus d.val
            (isLegalRem_colLen hβ_colLen d.property)) := by
    intro d
    set γd := deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property)
    set X := purePeelingPγ hpr β γd * Hhat * purePeelingPγ hpr β γd
    have hXL : purePeelingPγ hpr β γd * X = X := by
      simp only [X, ← Matrix.mul_assoc, purePeelingPγ_mul_self]
    have hXR : X * purePeelingPγ hpr β γd = X := by
      simp only [X, Matrix.mul_assoc, purePeelingPγ_mul_self]
    have hPγ_S : ∀ (σ : Perm (Fin (a + p))) (τ : Perm (Fin (a + r - (a + p)))),
        permTensorMat (d := r) (blockPerm hm_N σ τ) * purePeelingPγ hpr β γd =
          purePeelingPγ hpr β γd * permTensorMat (d := r) (blockPerm hm_N σ τ) := fun σ τ => by
      have h1 : permTensorMat (d := r) (blockPerm hm_N σ τ) * BN =
          BN * permTensorMat (d := r) (blockPerm hm_N σ τ) := by
        rw [show BN = kronMat hm_N (centralProj (d := r) β)
            (centralProj (d := r) (colPart (a + r - (a + p)))) from rfl,
          ← kronMat_permTensorMat hm_N, kronMat_mul, kronMat_mul]
        congr 1
        · rw [centralProj, ← one_smul ℂ (permTensorMat (d := r) σ), ← tensorAction_single,
            ← map_mul, ← map_mul, centralIdempotent_mul_comm]
        · rw [centralProj, ← one_smul ℂ (permTensorMat (d := r) τ), ← tensorAction_single,
            ← map_mul, ← map_mul, centralIdempotent_mul_comm]
      have h2 : permTensorMat (d := r) (blockPerm hm_N σ τ) * centralProj (d := r) γd =
          centralProj (d := r) γd * permTensorMat (d := r) (blockPerm hm_N σ τ) := by
        rw [centralProj, ← one_smul ℂ (permTensorMat (d := r) _), ← tensorAction_single,
          ← map_mul, ← map_mul, centralIdempotent_mul_comm]
      simp only [purePeelingPγ, ← Matrix.mul_assoc]; rw [h1, Matrix.mul_assoc, h2,
        ← Matrix.mul_assoc]
    have hXU : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
        tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) * X =
          X * tensorMat (fun _ : Fin (a + r) => (U : Matrix (Fin r) (Fin r) ℂ)) := fun U => by
      simp only [X, ← Matrix.mul_assoc, hPγ_U γd U]
      rw [Matrix.mul_assoc (purePeelingPγ hpr β γd), hHhat_U U,
        ← Matrix.mul_assoc (purePeelingPγ hpr β γd),
        Matrix.mul_assoc (purePeelingPγ hpr β γd * Hhat), hPγ_U γd U, ← Matrix.mul_assoc]
    have hXS : ∀ (σ : Perm (Fin (a + p))) (τ : Perm (Fin (a + r - (a + p)))),
        permTensorMat (d := r) (blockPerm hm_N σ τ) * X =
          X * permTensorMat (d := r) (blockPerm hm_N σ τ) := fun σ τ => by
      simp only [X, ← Matrix.mul_assoc, hPγ_S σ τ]
      rw [Matrix.mul_assoc (purePeelingPγ hpr β γd), hHhat_S σ τ,
        ← Matrix.mul_assoc (purePeelingPγ hpr β γd),
        Matrix.mul_assoc (purePeelingPγ hpr β γd * Hhat), hPγ_S σ τ, ← Matrix.mul_assoc]
    obtain ⟨αC, hαC⟩ := eq_smul_of_comm_unitary_and_blockPerm hm_N γd
      (by rw [deltaPlus_ofPartition,
            colLen_addColR]) β (lrCoeff_deltaPlus_beta hpr hβ_colLen d.property)
      X hXL hXR hXU hXS
    change X = αC • purePeelingPγ hpr β γd at hαC
    have hX_psd : X.PosSemidef := by
      have h := hHhat_psd.mul_mul_conjTranspose_same (purePeelingPγ hpr β γd)
      rwa [(purePeelingPγ_isHermitian hpr β γd).eq] at h
    have htr_X_nn : 0 ≤ (Matrix.trace X).re ∧ (Matrix.trace X).im = 0 := by
      have hdiag : ∀ f, 0 ≤ (X f f).re ∧ (X f f).im = 0 := fun f => by
        have h := hX_psd.dotProduct_mulVec_nonneg (Pi.single f 1)
        have heq : star (Pi.single f (1 : ℂ)) ⬝ᵥ (X *ᵥ Pi.single f 1) = X f f := by
          simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
        rw [heq] at h
        exact ⟨(Complex.nonneg_iff.1 h).1, (Complex.nonneg_iff.1 h).2.symm⟩
      refine ⟨by simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using
          Finset.sum_nonneg fun f _ => (hdiag f).1,
        by simpa [Matrix.trace, Matrix.diag, Complex.im_sum] using
          Finset.sum_eq_zero fun f _ => (hdiag f).2⟩
    have hPγ_pos : 0 < (Matrix.trace (purePeelingPγ hpr β γd)).re ∧
        (Matrix.trace (purePeelingPγ hpr β γd)).im = 0 := purePeelingPγ_trace_pos hpr hβ_colLen d
    have htr_eq := congrArg Matrix.trace hαC
    rw [Matrix.trace_smul, smul_eq_mul] at htr_eq
    have hα_real : αC = (((Matrix.trace X).re / (Matrix.trace
      (purePeelingPγ hpr β γd)).re : ℝ) : ℂ) := by
      have hP_ne : Matrix.trace (purePeelingPγ hpr β γd) ≠ 0 := fun h => by
        have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [hPγ_pos.1]
      apply mul_right_cancel₀ hP_ne
      rw [← htr_eq]
      have hX_eq : Matrix.trace X = ((Matrix.trace X).re : ℂ) :=
        Complex.ext rfl (by simp [htr_X_nn.2])
      have hP_eq : Matrix.trace (purePeelingPγ hpr β γd) =
        ((Matrix.trace (purePeelingPγ hpr β γd)).re : ℂ) :=
        Complex.ext rfl (by simp [hPγ_pos.2])
      rw [hX_eq, hP_eq]
      simp only [Complex.ofReal_re]
      push_cast
      have hPre : ((Matrix.trace (purePeelingPγ hpr β γd)).re : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 hPγ_pos.1.ne'
      field_simp
    refine ⟨(Matrix.trace X).re / (Matrix.trace (purePeelingPγ hpr β γd)).re,
      div_nonneg htr_X_nn.1 hPγ_pos.1.le, by rwa [← hα_real]⟩
  choose αR hαR_nn hαR_eq using hHhat_block
  refine ⟨hHbar_PT_psd, hHbar_PT_Bn, αR, hαR_nn, ?_⟩
  have h1 : Hhat = ∑ γ : Nat.Partition (a + r), ∑ γ' : Nat.Partition (a + r),
      purePeelingPγ hpr β γ * Hhat * purePeelingPγ hpr β γ' := by
    have hsumP : ∑ γ : Nat.Partition (a + r), purePeelingPγ hpr β γ = BN := by
      simp only [purePeelingPγ, ← Matrix.mul_sum, sum_centralProj, Matrix.mul_one]; rfl
    calc Hhat = BN * Hhat * BN := by rw [hHhat_BN, hHhat_BN_R]
      _ = (∑ γ, purePeelingPγ hpr β γ) * Hhat * (∑ γ', purePeelingPγ hpr β γ') := by rw [hsumP]
      _ = ∑ γ, ∑ γ', purePeelingPγ hpr β γ * Hhat * purePeelingPγ hpr β γ' := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Matrix.mul_sum]
  have hoff : ∀ γ γ' : Nat.Partition (a + r), γ ≠ γ' →
      purePeelingPγ hpr β γ * Hhat * purePeelingPγ hpr β γ' = 0 := by
    intro γ γ' hne
    set G := purePeelingPγ hpr β γ * Hhat * purePeelingPγ hpr β γ'
    refine eq_zero_of_comm_unitary_centralProj_ne hne G (fun U => ?_) ?_ ?_
    · simp only [G, ← Matrix.mul_assoc, hPγ_U γ U]
      rw [Matrix.mul_assoc (purePeelingPγ hpr β γ), hHhat_U U,
        ← Matrix.mul_assoc (purePeelingPγ hpr β γ),
        Matrix.mul_assoc (purePeelingPγ hpr β γ * Hhat), hPγ_U γ' U, ← Matrix.mul_assoc]
    · simp only [G, purePeelingPγ, ← Matrix.mul_assoc, purePeelingBN_comm_centralProj hpr β γ]
      rw [centralProj_mul_self]
    · simp only [G, purePeelingPγ, Matrix.mul_assoc, centralProj_mul_self]
  rw [h1]
  have hdiag : ∑ γ : Nat.Partition (a + r), ∑ γ' : Nat.Partition (a + r),
      purePeelingPγ hpr β γ * Hhat * purePeelingPγ hpr β γ' =
      ∑ γ : Nat.Partition (a + r), purePeelingPγ hpr β γ * Hhat * purePeelingPγ hpr β γ :=
    Finset.sum_congr rfl fun γ _ => Finset.sum_eq_single γ (fun γ' _ hne => hoff γ γ' hne.symm)
      (fun h => absurd (Finset.mem_univ γ) h)
  rw [hdiag]
  symm
  refine Fintype.sum_of_injective (fun d : {δ : Nat.Partition a // IsLegalRem β δ} =>
      deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property))
          (deltaPlus_legal_injective hβ_colLen) _ _
        ?_ ?_
  · intro γ hγ
    have hnot : ∀ d : {δ : Nat.Partition a // IsLegalRem β δ},
        deltaPlus d.val (isLegalRem_colLen hβ_colLen d.property) ≠ γ := fun d hd => hγ ⟨d, hd⟩
    rw [purePeelingPγ_eq_zero_of_not_deltaPlus hp hpr hβ_colLen hβ_ge_p γ hnot,
      Matrix.zero_mul, Matrix.zero_mul]
  · intro d
    exact (hαR_eq d).symm

/-! #### Part C: Assembly of the pure peeling weights -/

private theorem purePeeling_Hbar_eq_sum {a p r : ℕ} (hpr : p ≤ r)
    (β : Nat.Partition (a + p))
    (Hbar : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ)
    (weights : {δ : Nat.Partition a // IsLegalRem β δ} → ℂ) :
    let hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
    let J := hodgeJ a p r hpr
    (partialTrans hm_n Hbar).PosSemidef →
      purePeelingBn r β * partialTrans hm_n Hbar = partialTrans hm_n Hbar →
      J * partialTrans hm_n Hbar * Jᴴ =
        (∑ d, weights d •
          (J * partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) * Jᴴ)) →
      Hbar = ∑ d, weights d • tensorAction (d := r) (cSwapAvgOp β d.val) := by
  intro hm_n J hHbar_PT_psd hHbar_PT_Bn hHhat_sum
  set cHodge : ℂ := ((p.factorial * (r - p).factorial : ℕ) : ℂ)
  have hcHodge_ne : cHodge ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero (r - p)))
  have hconj := congrArg (fun X => Jᴴ * X * J) hHhat_sum
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at hconj
  have hS_PT : ∀ (X : Matrix (Fin (a + p + p) → Fin r) (Fin (a + p + p) → Fin r) ℂ),
      kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) * X = X →
      X * kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) = X →
      Jᴴ * (J * X * Jᴴ) * J = (cHodge * cHodge) • X := fun X hXL hXR => by
    calc Jᴴ * (J * X * Jᴴ) * J = (Jᴴ * J) * X * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
      _ = (cHodge * cHodge) • (kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a +
        p)))) *
            X * kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p))))) := by
          rw [hodgeJ_conjTranspose_mul a p r hpr]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl
      _ = (cHodge * cHodge) • X := by rw [hXL, hXR]
  have hHbar_SL : kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) *
      partialTrans hm_n Hbar = partialTrans hm_n Hbar := by
    calc kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) *
      partialTrans hm_n Hbar
        = kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) *
            (purePeelingBn r β * partialTrans hm_n Hbar) := by rw [hHbar_PT_Bn]
      _ = purePeelingBn r β * partialTrans hm_n Hbar := by
          rw [← Matrix.mul_assoc, purePeelingBn, kronMat_mul, Matrix.one_mul,
            centralProj_mul_self]
      _ = partialTrans hm_n Hbar := hHbar_PT_Bn
  have hHbar_SR : partialTrans hm_n Hbar *
      kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) =
        partialTrans hm_n Hbar := by
    have := congrArg Matrix.conjTranspose hHbar_SL
    rwa [Matrix.conjTranspose_mul, kronMat_conjTranspose, Matrix.conjTranspose_one,
      (centralProj_isHermitian _).eq, hHbar_PT_psd.isHermitian.eq] at this
  have hcSwap_S : ∀ d : {δ : Nat.Partition a // IsLegalRem β δ},
      kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) *
        partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) =
        partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) ∧
      partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) *
        kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) =
        partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) := by
    intro d
    have hS2 : signN (n := a + p + p) a p le_rfl * signN (n := a + p + p) a p le_rfl =
        signN (n := a + p + p) a p le_rfl := by
      rw [signN_eq_blockRightAlg, ← map_mul, centralIdempotent_mul_self]
    have hS_comm_L : ∀ x : MonoidAlgebra ℂ (Perm (Fin (a + p))),
        signN (n := a + p + p) a p le_rfl * blockLeftAlg hm_n x =
          blockLeftAlg hm_n x * signN (n := a + p + p) a p le_rfl := fun x => by
      rw [signN_eq_blockRightAlg]
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
      | single σ s =>
        rw [centralIdempotent_colPart, map_smul, map_sum, Finset.smul_sum, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [map_smul, blockRightAlg_single, blockLeftAlg_single, smul_smul, smul_mul_assoc,
          mul_smul_comm, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
        congr 2
        · change blockHom hm_n (1, τ) * blockHom hm_n (σ, 1) =
            blockHom hm_n (σ, 1) * blockHom hm_n (1, τ)
          rw [← map_mul, ← map_mul]; simp
        · ring
    have hS_alg_L : signN (n := a + p + p) a p le_rfl * cSwapAvgOp β d.val =
        cSwapAvgOp β d.val := by
      simp only [cSwapAvgOp, mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hσ := hS_comm_L (MonoidAlgebra.single σ 1)
      rw [blockLeftAlg_single] at hσ
      rw [← mul_assoc, ← mul_assoc, hσ, mul_assoc (MonoidAlgebra.single (blockPerm hm_n σ 1) 1)]
      congr 1; congr 1
      dsimp only [cSwapOp]
      calc signN a p le_rfl *
            (blockLeftAlg hm_n (E (Nat.le_add_right a p) d.val * centralIdempotent β) *
              signN a p le_rfl * MonoidAlgebra.single (blockSwap a p) (1 : ℂ) *
              (blockLeftAlg hm_n (E (Nat.le_add_right a p) d.val * centralIdempotent β) *
                signN a p le_rfl))
          = (signN a p le_rfl *
              blockLeftAlg hm_n (E (Nat.le_add_right a p) d.val * centralIdempotent β)) *
              signN a p le_rfl * MonoidAlgebra.single (blockSwap a p) (1 : ℂ) *
              (blockLeftAlg hm_n (E (Nat.le_add_right a p) d.val * centralIdempotent β) *
                signN a p le_rfl) := by simp only [mul_assoc]
        _ = blockLeftAlg hm_n (E (Nat.le_add_right a p) d.val * centralIdempotent β) *
              (signN a p le_rfl * signN a p le_rfl) * MonoidAlgebra.single (blockSwap a p)
                (1 : ℂ) *
              (blockLeftAlg hm_n (E (Nat.le_add_right a p) d.val * centralIdempotent β) *
                signN a p le_rfl) := by rw [hS_comm_L]; simp only [mul_assoc]
        _ = _ := by rw [hS2]
    have hS_alg_R : cSwapAvgOp β d.val * signN (n := a + p + p) a p le_rfl =
        cSwapAvgOp β d.val := by
      simp only [cSwapAvgOp, smul_mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hσ := (hS_comm_L (MonoidAlgebra.single σ⁻¹ 1)).symm
      rw [blockLeftAlg_single] at hσ
      rw [mul_assoc, hσ, ← mul_assoc]
      congr 1
      simp only [cSwapOp, mul_assoc, hS2]
    have hTA_S : tensorAction (d := r) (signN (n := a + p + p) a p le_rfl) =
        kronMat hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a + p)))) := by
      rw [signN_eq_blockRightAlg, ← one_mul (blockRightAlg hm_n _), ← map_one (blockLeftAlg hm_n),
        tensorAction_blockLeft_mul_blockRight hm_n, map_one]; rfl
    have hL1 := congrArg (fun x => partialTrans hm_n (tensorAction (d := r) x)) hS_alg_R
    rw [map_mul, hTA_S] at hL1
    have hL2 := partialTrans_conj_right hm_n 1 (centralProj (d := r) (colPart (a + p + p - (a +
      p))))
      (tensorAction (d := r) (cSwapAvgOp β d.val))
    rw [kronMat_one, Matrix.one_mul, Matrix.transpose_one, kronMat_one, Matrix.mul_one,
      centralProj_transpose] at hL2
    have hR1 := congrArg (fun x => partialTrans hm_n (tensorAction (d := r) x)) hS_alg_L
    rw [map_mul, hTA_S] at hR1
    have hR2 := partialTrans_conj_right hm_n (centralProj (d := r) (colPart (a + p + p - (a +
      p)))) 1
      (tensorAction (d := r) (cSwapAvgOp β d.val))
    rw [kronMat_one, Matrix.mul_one, Matrix.transpose_one, kronMat_one, Matrix.one_mul,
      centralProj_transpose] at hR2
    exact ⟨by rwa [← hL2], by rwa [← hR2]⟩
  rw [hS_PT _ hHbar_SL hHbar_SR] at hconj
  have hrhs : ∑ d, weights d •
      (Jᴴ * (J * partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) * Jᴴ) * J) =
      (cHodge * cHodge) • ∑ d, weights d •
        partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hS_PT _ (hcSwap_S d).1 (hcSwap_S d).2, smul_comm]
  rw [hrhs] at hconj
  have hPT_eq : partialTrans hm_n Hbar =
      ∑ d, weights d • partialTrans hm_n (tensorAction (d :=
        r) (cSwapAvgOp β d.val)) := by
    have h := congrArg ((cHodge * cHodge)⁻¹ • ·) hconj
    simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hcHodge_ne hcHodge_ne), one_smul] at h
    exact h
  have hback := congrArg (partialTrans hm_n) hPT_eq
  rwa [partialTrans_invol, partialTrans_sum, Finset.sum_congr rfl fun d _ => by
    rw [partialTrans_smul, partialTrans_invol]] at hback

/-- Given `lam = (β, p)` and `mu = β + (1^p)` with `n = a + p + p`, `1 ≤ p ≤ r`, constructs
nonnegative real weights `w_δ` on the legal vertical removals `δ ⊢ a` from `β` with positive sum
such that `∑ δ, w_δ K_{β \ δ}(ν) = 0` for every old-row output `ν ≠ mu` of height `≤ r`. -/
private theorem exists_pure_peeling_weights {a p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (lam mu : Nat.Partition (a + p + p))
    (hcol : (YoungDiagram.ofPartition lam).colLen 0 = r + 1)
    (hlast : (YoungDiagram.ofPartition lam).rowLen r = p)
    (hmu : ∀ i : ℕ, (YoungDiagram.ofPartition mu).rowLen i =
      if i < p then (YoungDiagram.ofPartition lam).rowLen i + 1
      else if i < r then (YoungDiagram.ofPartition lam).rowLen i
      else 0) :
    let P : PeelData (a + p + p) := ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
      YoungDiagram.card_ofPartition lam⟩
    let β : Nat.Partition (a + p) := (stageD P.D r 0).toPartition (by
      have hcard := card_stageD P.hr P.hq 0 (Nat.zero_le _)
      change (stageD P.D r 0).card + (p - 0) = P.D.card at hcard
      rw [P.hn] at hcard; omega)
    ∃ (Z : {δ : Nat.Partition a // IsLegalRem β δ} → Finset (ℕ × ℕ))
      (_ : ∀ d, LegalInit P (Z d)) (w : {δ : Nat.Partition a // IsLegalRem β δ} → ℝ),
      (∀ d, 0 ≤ w d) ∧ (0 < ∑ d, w d) ∧
      ∀ ν : Nat.Partition (a + p + p), (YoungDiagram.ofPartition ν).colLen 0 ≤ r → ν ≠ mu →
        ∑ d, w d * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition ν) : ℚ) : ℝ) = 0 := by
  intro P β
  have hβ_diag : YoungDiagram.ofPartition β = stageD P.D r 0 :=
    YoungDiagram.ofPartition_toPartition _
  have hβ_rowLen : ∀ i : ℕ, (YoungDiagram.ofPartition β).rowLen i =
      if i < r then P.D.rowLen i else 0 := by
    intro i
    rw [hβ_diag]
    split_ifs with hi
    · refine le_antisymm ?_ ?_
      · by_contra h
        have hmem : (i, P.D.rowLen i) ∈ stageD P.D r 0 :=
          (stageD P.D r 0).mem_iff_lt_rowLen.2 (by omega)
        have hmem' := (mem_stageD (D := P.D) (r := r) (j :=
          0)).1 ((YoungDiagram.mem_cells _).2 hmem)
        exact absurd (YoungDiagram.mem_iff_lt_rowLen.1 hmem'.1) (lt_irrefl _)
      · by_contra h
        have hmem : (i, (stageD P.D r 0).rowLen i) ∈ stageD P.D r 0 := by
          rw [← YoungDiagram.mem_cells, mem_stageD]
          exact ⟨YoungDiagram.mem_iff_lt_rowLen.2 (by omega), Or.inl hi⟩
        exact absurd ((stageD P.D r 0).mem_iff_lt_rowLen.1 hmem) (lt_irrefl _)
    · by_contra h
      have hmem : (i, 0) ∈ stageD P.D r 0 :=
        (stageD P.D r 0).mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
      have hmem' := (mem_stageD (D := P.D) (r := r) (j := 0)).1 ((YoungDiagram.mem_cells _).2 hmem)
      omega
  have hβ_colLen : (YoungDiagram.ofPartition β).colLen 0 ≤ r := by
    by_contra h
    have hmem : (r, 0) ∈ YoungDiagram.ofPartition β := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    have := YoungDiagram.mem_iff_lt_rowLen.1 hmem
    rw [hβ_rowLen r, ite_eq_right (lt_irrefl r)] at this
    omega
  have hβ_ge_p : ∀ i < r, p ≤ (YoungDiagram.ofPartition β).rowLen i := by
    intro i hi
    rw [hβ_rowLen i, ite_eq_left hi]
    exact rowLen_ge P.hq (show i ≤ P.r from Nat.le_of_lt hi)
  have hmu_colLen : (YoungDiagram.ofPartition mu).colLen 0 ≤ r := by
    by_contra h
    have hmem : (r, 0) ∈ YoungDiagram.ofPartition mu := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    have := YoungDiagram.mem_iff_lt_rowLen.1 hmem
    rw [hmu r, ite_eq_right (by omega), ite_eq_right (lt_irrefl r)] at this
    omega
  have hmu_β : ∀ i : ℕ, (YoungDiagram.ofPartition mu).rowLen i =
      if i < p then (YoungDiagram.ofPartition β).rowLen i + 1
      else (YoungDiagram.ofPartition β).rowLen i := fun i => by
    rw [hmu i, hβ_rowLen i]
    by_cases hip : i < p
    · simp [hip, show i < r by omega, P]
    · by_cases hir : i < r <;> simp [hip, hir, P]
  let Z : {δ : Nat.Partition a // IsLegalRem β δ} → Finset (ℕ × ℕ) :=
    fun d => (YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition d.val).cells
  have hZ : ∀ d, LegalInit P (Z d) := by
    intro ⟨δ, hδ⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hx
      have hx1 : x.1 < r := by
        by_contra hge
        have := YoungDiagram.mem_iff_lt_rowLen.1 hx.1
        rw [hβ_rowLen x.1, ite_eq_right hge] at this
        omega
      have hx2_lt : x.2 < P.D.rowLen x.1 := by
        have := YoungDiagram.mem_iff_lt_rowLen.1 hx.1
        rwa [hβ_rowLen x.1, ite_eq_left hx1] at this
      have hge1 : 1 ≤ P.D.rowLen x.1 := le_trans hp (rowLen_ge P.hq (show x.1 ≤
        P.r from Nat.le_of_lt hx1))
      have hx2_eq : x.2 = P.D.rowLen x.1 - 1 := by
        by_contra hne
        have hnext : (x.1, x.2 + 1) ∈ (YoungDiagram.ofPartition β).cells \
          (YoungDiagram.ofPartition δ).cells := by
          rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
          refine ⟨YoungDiagram.mem_iff_lt_rowLen.2 (by rw [hβ_rowLen x.1, ite_eq_left hx1]; omega),
            fun hmem => hx.2 ((YoungDiagram.ofPartition δ).up_left_mem le_rfl (Nat.le_succ _) hmem)⟩
        exact hδ.2 x (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hx.1,
          fun h => hx.2 ((YoungDiagram.mem_cells _).1 h)⟩) hnext
      exact Finset.mem_image.2 ⟨x.1, Finset.mem_range.2 hx1, Prod.ext rfl (by simp [zc, hx2_eq])⟩
    · intro k k' hkk hk'r hreq hkZ
      rw [Finset.mem_sdiff] at hkZ ⊢
      have hbk : 1 ≤ P.D.rowLen k := le_trans hp (rowLen_ge P.hq (show k ≤
        P.r by dsimp only [P] at hk'r ⊢; omega))
      refine ⟨(YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2
        (by rw [hβ_rowLen k', ite_eq_left hk'r]; simp; omega)), fun hmem => hkZ.2 ?_⟩
      exact (YoungDiagram.mem_cells _).2 ((YoungDiagram.ofPartition δ).up_left_mem hkk
        (by simp [hreq]) ((YoungDiagram.mem_cells _).1 hmem))
    · rw [Finset.card_sdiff_of_subset hδ.1, ← YoungDiagram.card, ← YoungDiagram.card,
        YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
      change a + p - a = p
      omega
  have hm_n : a + p ≤ a + p + p := Nat.le_add_right (a + p) p
  set J := hodgeJ a p r hpr
  set Hbar := purePeelingHbar hpr β hβ_colLen
  obtain ⟨hZν_Hbar, htr_Hbar_ne, hHbar_Bn⟩ :=
    purePeelingHbar_kill_and_trace hp hpr β hβ_colLen mu hmu_colLen hmu_β
  obtain ⟨hHbar_PT_psd, hHbar_PT_Bn, αR, hαR_nn, hHhat_alpha⟩ :=
    purePeelingHhat_decomp hp hpr β hβ_colLen hβ_ge_p hHbar_Bn
  choose cR hcR_pos hcR_eq using fun d => purePeeling_Rhat_spec hpr β hβ_colLen d
  have hHhat_sum : J * partialTrans hm_n Hbar * Jᴴ =
      ∑ d, ((αR d / cR d : ℝ) : ℂ) •
        (J * partialTrans hm_n (tensorAction (d := r) (cSwapAvgOp β d.val)) * Jᴴ) := by
    rw [hHhat_alpha]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hcR_eq d, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hcR_pos d).ne']
  have hHbar_eq := purePeeling_Hbar_eq_sum hpr β Hbar
    (fun d => ((αR d / cR d : ℝ) : ℂ)) hHbar_PT_psd hHbar_PT_Bn hHhat_sum
  let w : {δ : Nat.Partition a // IsLegalRem β δ} → ℝ :=
    fun d => (αR d / cR d) * (Module.finrank ℂ (spechtSpace d.val) : ℝ)
  refine ⟨Z, hZ, w, fun d => ?_, ?_, fun ν hνcol hνne => ?_⟩
  · exact mul_nonneg (div_nonneg (hαR_nn d) (hcR_pos d).le) (Nat.cast_nonneg _)
  · have hnn : ∀ d, 0 ≤ w d := fun d =>
      mul_nonneg (div_nonneg (hαR_nn d) (hcR_pos d).le) (Nat.cast_nonneg _)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun d _ => hnn d) (Ne.symm fun h0 => ?_)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hnn d).1 h0
    have hHbar0 : Hbar = 0 := by
      rw [hHbar_eq]
      refine Finset.sum_eq_zero fun d _ => ?_
      have hwd : w d = 0 := hall0 d (Finset.mem_univ d)
      have hfpos : (0 : ℝ) < Module.finrank ℂ (spechtSpace d.val) :=
        Nat.cast_pos.2 (finrank_spechtSpace_pos d.val)
      have hq0 : αR d / cR d = 0 := (mul_eq_zero.1 hwd).resolve_right hfpos.ne'
      simp [hq0]
    exact htr_Hbar_ne (by change Matrix.trace Hbar = 0; rw [hHbar0, Matrix.trace_zero])
  · have hmul0 : Hbar * centralProj (d := r) ν = 0 := by
      have hZ_comm : Hbar * centralProj (d := r) ν = centralProj (d := r) ν * Hbar := by
        rw [hHbar_eq, Finset.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, centralProj, ← map_mul, ← map_mul,
          centralIdempotent_mul_comm]
      rw [hZ_comm, hZν_Hbar ν hνne]
    have htr0 := congrArg Matrix.trace hmul0
    rw [Matrix.trace_zero, hHbar_eq, Finset.sum_mul, Matrix.trace_sum] at htr0
    have htau_d : ∀ d, tau ν (cSwapAvgOp β d.val) =
        spechtChar d.val 1 * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition ν) : ℚ) : ℂ) :=
      fun d => tau_cSwapAvgOp hp hpr lam hcol hlast P rfl β hβ_diag d (hZ d) ν hνcol
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_tensorAction_mul_centralProj ν, htau_d, spechtChar_one_real] at htr0
    have hs_pos : 0 < schurPoly (YoungDiagram.ofPartition ν) (fun _ : Fin r => (1 : ℝ)) := by
      have h1 := schurPoly_one (R := ℝ) (d := r) (YoungDiagram.ofPartition ν)
      have heq : (fun _ : Fin r => (1 : ℝ)) = (1 : Fin r → ℝ) := rfl
      rw [heq, h1]
      exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ssytBounded.highestWeight hνcol⟩)
    have hfac : ∑ d, ((αR d / cR d : ℝ) : ℂ) *
        (((schurPoly (YoungDiagram.ofPartition ν) (fun _ : Fin r => (1 : ℝ)) : ℝ) : ℂ) *
          (((Module.finrank ℂ (spechtSpace d.val) : ℝ) : ℂ) *
            ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition ν) : ℚ) : ℂ))) =
        ((schurPoly (YoungDiagram.ofPartition ν) (fun _ : Fin r => (1 : ℝ)) : ℝ) : ℂ) *
          (((∑ d, w d * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition ν) : ℚ) : ℝ) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [w, Complex.ofReal_mul, Complex.ofReal_ratCast]
      ring
    rw [hfac] at htr0
    have hzeroC := (mul_eq_zero.1 htr0).resolve_left (Complex.ofReal_ne_zero.2 hs_pos.ne')
    exact_mod_cast hzeroC

end PurePeelingProof

/-! ### Section 6: Public exports (`pure_peeling_immanant_le` and `exists_durfee_core_ge`) -/

public section

open Lieb.Seminormal Lieb.GZ Lieb.Cone
open scoped ComplexOrder

/-- **Pure peeling**: moving the bottom row of length `p` of `lam = (β, p)`
(with height `r + 1`, `1 ≤ p ≤ r`, and `p ≤ lam_{r - 1}`) into the first `p` rows to form
`mu = β + (1^p)` increases `Re I_·(A)` for every positive semidefinite matrix `A`. -/
theorem pure_peeling_immanant_le {n p : ℕ} (hp : 1 ≤ p)
    (lam mu : Nat.Partition n) (r : ℕ)
    (hpr : p ≤ r)
    (hcol : (YoungDiagram.ofPartition lam).colLen 0 = r + 1)
    (hlast : (YoungDiagram.ofPartition lam).rowLen r = p)
    (hprev : p ≤ (YoungDiagram.ofPartition lam).rowLen (r - 1))
    (hmu : ∀ i : ℕ, (YoungDiagram.ofPartition mu).rowLen i =
      if i < p then (YoungDiagram.ofPartition lam).rowLen i + 1
      else if i < r then (YoungDiagram.ofPartition lam).rowLen i
      else 0)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    (normImmanant lam A).re ≤ (normImmanant mu A).re := by
  have _hprev := hprev
  -- Show `2 * p ≤ n` so we can substitute `n = a + p + p`
  have h2p : 2 * p ≤ n := by
    let P0 : PeelData n := ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
      YoungDiagram.card_ofPartition lam⟩
    have := P0.two_t_le (Nat.zero_le p)
    simpa [P0] using this
  obtain ⟨a, rfl⟩ : ∃ a, a + p + p = n := ⟨n - 2 * p, by omega⟩
  let P : PeelData (a + p + p) := ⟨YoungDiagram.ofPartition lam, r, p, hcol, hlast, hpr, hp,
    YoungDiagram.card_ofPartition lam⟩
  obtain ⟨Z, hZ, w, hw_nn, hw_pos, hw_orth⟩ :=
    exists_pure_peeling_weights hp hpr lam mu hcol hlast hmu
  -- Build the combined certificate `Y = ∑ d, (w d : ℂ) • YZ P (hZ d)`
  let Y : MonoidAlgebra ℂ (Equiv.Perm (Fin (a + p + p))) :=
    ∑ d, ((w d : ℝ) : ℂ) • YZ P (hZ d)
  have hPhi_Y : ∀ (d0 : ℕ) (v : Fin (a + p + p) → Fin d0 → ℂ)
      (B : Matrix (Fin (a + p + p)) (Fin (a + p + p)) ℂ),
      (∀ i j, B i j = ∑ k : Fin d0, v i k * star (v j k)) → 0 ≤ Phi B Y := by
    intro d0 v B hB
    unfold Phi Y
    rw [lin_sum_smul]
    exact Finset.sum_nonneg fun d _ => mul_nonneg (Complex.zero_le_real.2 (hw_nn d))
      (Phi_YZ_nonneg P (hZ d) d0 v B hB)
  have hcoeff1 : Y.coeff 1 = 0 := by
    simp only [Y, MonoidAlgebra.coeff_sum, _root_.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [MonoidAlgebra.coeff_smul_apply, coeff_one_YZ, smul_zero]
  let cF : Nat.Partition (a + p + p) → ℝ := fun ν =>
    (Module.finrank ℂ (spechtSpace ν) : ℝ) ^ 2 /
      (Fintype.card (SYT (a + p + p) (YoungDiagram.ofPartition ν)) : ℝ) *
      ∑ d, w d * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition ν) : ℚ) : ℝ)
  have hcF_eq : ∀ ν : Nat.Partition (a + p + p),
      spechtChar ν 1 * tau ν Y = ((cF ν : ℝ) : ℂ) := by
    intro ν
    have htau : tau ν Y = ∑ d, ((w d : ℝ) : ℂ) * tau ν (YZ P (hZ d)) := by
      unfold tau Y; exact lin_sum_smul _ _ _ _
    rw [htau]
    simp_rw [tau_YZ P (hZ _) ν]
    simp only [cF, spechtChar_one_real, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_ratCast]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hsum_cF : ∑ ν : Nat.Partition (a + p + p), cF ν = 0 := by
    have h : ∑ ν : Nat.Partition (a + p + p), spechtChar ν 1 * tau ν Y = 0 := by
      simp only [tau, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun g _ => ?_
      have e : ∑ ν : Nat.Partition (a + p + p), spechtChar ν 1 * (Y.coeff g * spechtChar ν g) =
          Y.coeff g * ∑ ν : Nat.Partition (a + p + p), spechtChar ν g * spechtChar ν 1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
      rw [e, sum_spechtChar_mul_spechtChar]
      by_cases hg : g = 1
      · rw [hg, hcoeff1, zero_mul]
      · have : conjCount g 1 = 0 := by
          rw [conjCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro π _ hπ
          apply hg
          have := congrArg (fun x => π⁻¹ * x * π) hπ
          simpa [mul_assoc] using this
        rw [this, Nat.cast_zero, mul_zero]
    simp only [hcF_eq] at h
    exact_mod_cast h
  have hlam_ne_mu : lam ≠ mu := by
    intro heq
    have h1 := congrArg (fun x : Nat.Partition (a + p + p) =>
      (YoungDiagram.ofPartition x).rowLen r) heq
    rw [hlast, hmu r, ite_eq_right (by omega), ite_eq_right (lt_irrefl r)] at h1
    omega
  have hcF_lam_neg : cF lam < 0 := by
    have hscale := coefF_scale_pos lam
    have hsum_neg : ∑ d, w d * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition lam) : ℚ) : ℝ) <
      0 := by
      obtain ⟨d0, -, hd0⟩ : ∃ d0 ∈ Finset.univ, 0 < w d0 := by
        by_contra hall
        push Not at hall
        have hle : ∑ d, w d ≤ 0 := Finset.sum_nonpos fun d _ => hall d (Finset.mem_univ d)
        linarith
      have hterm_le : ∀ d ∈ Finset.univ,
          w d * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition lam) : ℚ) : ℝ) ≤ 0 := fun d _ =>
        mul_nonpos_of_nonneg_of_nonpos (hw_nn d) (by exact_mod_cast (KνZ_source P (hZ d)).le)
      have hd0_neg : w d0 * ((KνZ P.D r p (Z d0) (YoungDiagram.ofPartition lam) : ℚ) : ℝ) < 0 :=
        mul_neg_of_pos_of_neg hd0 (by exact_mod_cast KνZ_source P (hZ d0))
      have hpos : 0 < ∑ d, -(w d * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition lam) : ℚ) : ℝ)) :=
        Finset.sum_pos' (fun d hd => neg_nonneg.2 (hterm_le d hd)) ⟨d0, Finset.mem_univ _,
          neg_pos.2 hd0_neg⟩
      rw [Finset.sum_neg_distrib] at hpos
      linarith
    exact mul_neg_of_pos_of_neg hscale hsum_neg
  have hcF_other : ∀ ν : Nat.Partition (a + p + p), ν ≠ lam → ν ≠ mu → cF ν = 0 := by
    intro ν hνlam hνmu
    by_cases hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ r
    · dsimp only [cF]
      have h0 : ∑ d, w d * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition ν) : ℚ) : ℝ) = 0 :=
        hw_orth ν hνcol hνmu
      rw [h0, mul_zero]
    · have hm1 : 1 ≤ (YoungDiagram.ofPartition ν).rowLen r := by
        have hmem : (r, 0) ∈ YoungDiagram.ofPartition ν :=
          YoungDiagram.mem_iff_lt_colLen.2 (by omega)
        exact YoungDiagram.mem_iff_lt_rowLen.1 hmem
      have hneD : YoungDiagram.ofPartition ν ≠ P.D := fun h => hνlam (ofPartition_injective _ h)
      have hcard : (YoungDiagram.ofPartition ν).card = P.D.card := by
        rw [YoungDiagram.card_ofPartition, P.hn]
      simp only [cF]
      have hsum0 : ∑ d, w d * ((KνZ P.D r p (Z d) (YoungDiagram.ofPartition ν) : ℚ) : ℝ) = 0 :=
        Finset.sum_eq_zero fun d _ => by
          rw [KνZ_high P hcard hneD hm1]; simp
      rw [hsum0, mul_zero]
  have hcF_mu_eq : cF mu = -cF lam := by
    have h1 := hsum_cF
    rw [Finset.sum_eq_add lam mu hlam_ne_mu (fun ν _ hν => hcF_other ν hν.1 hν.2)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)] at h1
    linarith
  have hcone := sum_tau_normImmanant_nonneg Y hPhi_Y hA
  simp only [hcF_eq] at hcone
  have hre : 0 ≤ ∑ ν : Nat.Partition (a + p + p), cF ν * (normImmanant ν A).re := by
    have := (Complex.le_def.1 hcone).1
    simpa [Complex.re_sum, Complex.re_ofReal_mul] using this
  rw [Finset.sum_eq_add lam mu hlam_ne_mu (fun ν _ hν => by rw [hcF_other ν hν.1 hν.2, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
      hcF_mu_eq] at hre
  nlinarith

/-- **Iterated pure peeling to a Durfee core**: for every `n ≥ 1` and partition `p ⊢ n`, there is a
fixed partition `mu ⊢ n` (independent of `A`) of height `d = durfeeRank p` with every row of length
at least `d` such that `Re I_p(A) ≤ Re I_mu(A)` for every positive semidefinite matrix `A`. -/
theorem exists_durfee_core_ge {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) :
    ∃ mu : Nat.Partition n,
      (YoungDiagram.ofPartition mu).colLen 0 = durfeeRank p ∧
      (∀ i < durfeeRank p, durfeeRank p ≤ (YoungDiagram.ofPartition mu).rowLen i) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ (normImmanant mu A).re := by
  have hd_pos : 1 ≤ durfeeRank p := by
    by_contra h0
    have hd0 : durfeeRank p = 0 := by omega
    have := (durfeeRank_eq_zero_iff p).1 hd0
    omega
  -- Strong induction on `k = (YoungDiagram.ofPartition p).colLen 0 - durfeeRank p`
  suffices key : ∀ (k : ℕ) (q : Nat.Partition n),
      (YoungDiagram.ofPartition q).colLen 0 - durfeeRank q = k →
      ∃ mu : Nat.Partition n,
        (YoungDiagram.ofPartition mu).colLen 0 = durfeeRank q ∧
        (∀ i < durfeeRank q, durfeeRank q ≤ (YoungDiagram.ofPartition mu).rowLen i) ∧
        ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
          (normImmanant q A).re ≤ (normImmanant mu A).re from
    key ((YoungDiagram.ofPartition p).colLen 0 - durfeeRank p) p rfl
  intro k
  induction k with
  | zero =>
    intro q hk
    have hle := durfeeRank_le_colLen q
    have hcol_eq : (YoungDiagram.ofPartition q).colLen 0 = durfeeRank q := by omega
    refine ⟨q, hcol_eq, fun i hi => ?_, fun _ _ => le_rfl⟩
    have hd1 : durfeeRank q - 1 < durfeeRank q := by omega
    have hrow := (lt_durfeeRank_iff q (durfeeRank q - 1)).1 hd1
    have hanti := (YoungDiagram.ofPartition q).rowLen_anti i (durfeeRank q - 1) (by omega)
    omega
  | succ k ih =>
    intro q hk
    have hle := durfeeRank_le_colLen q
    set d := durfeeRank q with hd_def
    have hq_d_pos : 1 ≤ d := by
      by_contra h0
      have := (durfeeRank_eq_zero_iff q).1 (by omega)
      omega
    set r := (YoungDiagram.ofPartition q).colLen 0 - 1 with hr_def
    have hcol : (YoungDiagram.ofPartition q).colLen 0 = r + 1 := by omega
    have hdr : d ≤ r := by omega
    set b := (YoungDiagram.ofPartition q).rowLen r with hb_def
    have hb1 : 1 ≤ b := by
      have hmem : (r, 0) ∈ YoungDiagram.ofPartition q :=
        YoungDiagram.mem_iff_lt_colLen.2 (by omega)
      exact YoungDiagram.mem_iff_lt_rowLen.1 hmem
    have hbd : b ≤ d := by
      have hnot : ¬ (d < (YoungDiagram.ofPartition q).rowLen d) := by
        rw [← lt_durfeeRank_iff q d]; exact lt_irrefl d
      have hanti := (YoungDiagram.ofPartition q).rowLen_anti d r hdr
      omega
    have hbr : b ≤ r := le_trans hbd hdr
    have hprev : b ≤ (YoungDiagram.ofPartition q).rowLen (r - 1) :=
      (YoungDiagram.ofPartition q).rowLen_anti (r - 1) r (Nat.sub_le r 1)
    -- Construct the peeled diagram `D'` with row lengths `q_i + 1` for `i < b`, `q_i` for `b
    -- ≤ i < r`, `0` for `i ≥ r`
    let fRow : ℕ → ℕ := fun i =>
      if i < b then (YoungDiagram.ofPartition q).rowLen i + 1
      else if i < r then (YoungDiagram.ofPartition q).rowLen i
      else 0
    have hfRow_anti : Antitone fRow := by
      intro i j hij
      simp only [fRow]
      have hanti := (YoungDiagram.ofPartition q).rowLen_anti i j hij
      split_ifs <;> omega
    let D' : YoungDiagram :=
      { cells := (Finset.range r).biUnion fun i => (Finset.range (fRow i)).image fun j => (i, j)
        isLowerSet := by
          intro x y hyx hx
          simp only [Finset.coe_biUnion, Finset.coe_range, Finset.coe_image, Set.mem_iUnion,
            Set.mem_Iio, Set.mem_image] at hx ⊢
          obtain ⟨i, hir, j, hj, rfl⟩ := hx
          have hy1 : y.1 ≤ i := hyx.1
          have hy2 : y.2 ≤ j := hyx.2
          refine ⟨y.1, by omega, y.2, ?_, rfl⟩
          have := hfRow_anti hy1
          omega }
    have hmemD' : ∀ x : ℕ × ℕ, x ∈ D' ↔ x.1 < r ∧ x.2 < fRow x.1 := by
      rintro ⟨a, b⟩
      rw [← YoungDiagram.mem_cells]
      simp only [D', Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨i, hir, j, hj, h1, h2⟩ => ⟨h1 ▸ hir, h1 ▸ h2 ▸ hj⟩,
        fun ⟨h1, h2⟩ => ⟨a, h1, b, h2, rfl, rfl⟩⟩
    have hrowD' : ∀ i : ℕ, D'.rowLen i = fRow i := by
      intro i
      by_cases hi : i < r
      · refine le_antisymm ?_ ?_
        · by_contra h
          have hmem : (i, fRow i) ∈ D' := D'.mem_iff_lt_rowLen.2 (by omega)
          rw [hmemD'] at hmem
          dsimp only at hmem
          omega
        · by_contra h
          have hmem : (i, D'.rowLen i) ∈ D' := (hmemD' (i, D'.rowLen i)).2 ⟨hi,
            by dsimp only; omega⟩
          have := D'.mem_iff_lt_rowLen.1 hmem
          omega
      · have h0 : fRow i = 0 := by simp [fRow, show ¬ (i < b) by omega, hi]
        rw [h0]
        by_contra h
        have := (hmemD' (i, 0)).1 (D'.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
        exact hi this.1
    have hcardD' : D'.card = n := by
      have hD'_sum : D'.card = ∑ i ∈ Finset.range r, fRow i := by
        rw [YoungDiagram.card]
        dsimp only [D']
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_image_of_injective _ (fun x y h => (Prod.ext_iff.1 h).2),
            Finset.card_range]
        · intro i _ j _ hij
          exact Finset.disjoint_left.2 fun x hxi hxj => by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hxi
            obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hxj
            exact hij (Prod.ext_iff.1 h2).1.symm
      have hq_sum : (YoungDiagram.ofPartition q).card =
          ∑ i ∈ Finset.range (r + 1), (YoungDiagram.ofPartition q).rowLen i := by
        have hcells : (YoungDiagram.ofPartition q).cells =
            (Finset.range (r + 1)).biUnion fun i =>
              (Finset.range ((YoungDiagram.ofPartition q).rowLen i)).image fun j => (i, j) := by
          ext ⟨i, j⟩
          simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
            Prod.mk.injEq, YoungDiagram.mem_iff_lt_rowLen]
          constructor
          · intro hj
            have hi : i < r + 1 := by
              rw [← hcol]
              exact YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.ofPartition q).up_left_mem
                le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.2 hj))
            exact ⟨i, hi, j, hj, rfl, rfl⟩
          · rintro ⟨i', _, j', hj', rfl, rfl⟩; exact hj'
        rw [YoungDiagram.card, hcells, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_image_of_injective _ (fun x y h => (Prod.ext_iff.1 h).2),
            Finset.card_range]
        · intro i _ j _ hij
          exact Finset.disjoint_left.2 fun x hxi hxj => by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hxi
            obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hxj
            exact hij (Prod.ext_iff.1 h2).1.symm
      have hsplit : ∑ i ∈ Finset.range r, fRow i =
          (∑ i ∈ Finset.range r, (YoungDiagram.ofPartition q).rowLen i) + b := by
        have hterm : ∀ i ∈ Finset.range r,
            fRow i = (YoungDiagram.ofPartition q).rowLen i + if i < b then 1 else 0 :=
              fun i hi => by
          have hir := Finset.mem_range.1 hi
          simp only [fRow, hir, ite_true]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_boole]
        have hfilt : (Finset.range r).filter (· < b) = Finset.range b := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]
        simp
      rw [hD'_sum, hsplit, hb_def, ← Finset.sum_range_succ, ← hq_sum, YoungDiagram.card_ofPartition]
    let q' : Nat.Partition n := D'.toPartition hcardD'
    have hq'_diag : YoungDiagram.ofPartition q' = D' := YoungDiagram.ofPartition_toPartition _
    have hq'_row : ∀ i : ℕ, (YoungDiagram.ofPartition q').rowLen i = fRow i := fun i => by
      rw [hq'_diag, hrowD']
    have hq'_col : (YoungDiagram.ofPartition q').colLen 0 = r := by
      refine le_antisymm ?_ ?_
      · by_contra h
        have := (hmemD' (r, 0)).1 (hq'_diag ▸ YoungDiagram.mem_iff_lt_colLen.2 (by omega))
        omega
      · by_contra h
        have hmem : (r - 1, 0) ∈ YoungDiagram.ofPartition q' := by
          rw [hq'_diag, hmemD']
          refine ⟨by omega, ?_⟩
          simp only [fRow, show r - 1 < r by omega, ite_true]
          split_ifs <;> omega
        have := YoungDiagram.mem_iff_lt_colLen.1 hmem
        omega
    have hq'_durfee : durfeeRank q' = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : durfeeRank q' < d := hlt
        have h2 := (lt_durfeeRank_iff q (durfeeRank q')).1 h1
        have h3 : ¬ (durfeeRank q' < (YoungDiagram.ofPartition q').rowLen (durfeeRank q')) := by
          rw [← lt_durfeeRank_iff]; exact lt_irrefl _
        rw [hq'_row] at h3
        simp only [fRow] at h3
        split_ifs at h3 <;> omega
      · have h1 := (lt_durfeeRank_iff q' d).1 hgt
        rw [hq'_row] at h1
        have hnot : ¬ (d < (YoungDiagram.ofPartition q).rowLen d) := by
          rw [← lt_durfeeRank_iff q d]; exact lt_irrefl d
        simp only [fRow] at h1
        split_ifs at h1 <;> omega
    have hstep : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant q A).re ≤ (normImmanant q' A).re := fun A hA =>
      pure_peeling_immanant_le hb1 q q' r hbr hcol rfl hprev hq'_row A hA
    obtain ⟨mu, hmu_col, hmu_row, hmu_le⟩ := ih q' (by rw [hq'_col, hq'_durfee]; omega)
    rw [hq'_durfee] at hmu_col hmu_row
    exact ⟨mu, hmu_col, hmu_row, fun A hA => le_trans (hstep A hA) (hmu_le A hA)⟩

end

end Durfee
end Lieb
