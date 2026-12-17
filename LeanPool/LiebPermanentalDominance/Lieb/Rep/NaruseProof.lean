/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Rep.Naruse

import all LeanPool.LiebPermanentalDominance.Lieb.Rep.Naruse

/-!
# Naruse's skew hook length formula

We prove Naruse's skew hook length formula ([MPP 2018, Theorem 1.2]): for `μ ≤ ν`,
`N = |ν|` and `k = |μ|`,
`f^{ν/μ} / f^ν = (N^{\underline k})⁻¹ ∑_{E ∈ 𝓔(ν, μ)} ∏_{u ∈ E} h_ν(u)`,
and with it the stairs-slicing skew-dimension bound
unconditionally.

The proof is elementary and uses no Schubert calculus.

1. Excited diagrams are the images `{u + (d u, d u)}` of `μ` under the excitations `d` that are
   weakly increasing along rows and columns and keep `μ` inside `ν`
   (`mem_excitedDiagrams_iff`).
   One direction is `exists_isExcitation` of `Lieb.Rep.Naruse`.
   The other undoes one excited move at a time (`reflTransGen_of_diagMono`).
2. Label the boundary steps of `ν` by integers: row `i` gets `ν_i - i` and column `j` gets
   `j + 1 - ν'_j`.
   For `y : ℤ → ℝ`, weight the cell `(i, j)` by `y(ν_i - i) - y(j + 1 - ν'_j)`, which is the hook
   length `h_ν(i, j)` when `y` is the inclusion.
   Let `exSum ν μ y` be the weighted sum over the excited diagrams.
   Removing a corner `c` of `ν` of content `p` swaps the labels `p` and `p + 1`, which gives
   the corner recursion (`exSum_eq_rec`):
   `exSum ν μ y = exSum (ν - c) μ y' + (y(p+1) - y(p)) exSum (ν - c) (μ - c') y'` with
   `y' = y ∘ (p p+1)`,
   where the second term is present only when `μ` has a corner `c'` of content `p`.
3. By induction on `|ν|`, the corner recursion gives the Chevalley recurrence
   (`bdryDiff_mul_exSum`):
   `(∑_i (y(ν_i - i) - y(μ_i - i))) exSum ν μ y = ∑_{μ ⋖ μ⁺} exSum ν μ⁺ y`.
   At the hook weights this reads `(N - k) S(μ) = ∑_{μ ⋖ μ⁺} S(μ⁺)`.
4. Saturated chains from `μ` to `ν` satisfy the same recurrence by their first step
   (`skewSYTCount_eq_first`).
   Since `S(ν) = ∏ h_ν = N! / f^ν`, downward induction on `|μ|` gives
   `S(μ) f^ν = f^{ν/μ} N^{\underline k}` (`sum_excitedDiagrams_mul_sytCount`).

## Main definitions

* `Lieb.addCorner μ t`, `Lieb.addRows μ`: adding a cell to an addable row of `μ`.
* `Lieb.DiagMono μ d`: `d` is weakly increasing along the rows and columns of `μ`.
* `Lieb.rowPos`, `Lieb.colPos`, `Lieb.cellWeight`, `Lieb.exSum`: boundary labels and weighted
  sums of excited diagrams.
* `Lieb.corRows μ p`: the rows of `μ` ending in a corner of content `p`.
* `Lieb.bdryDiff ν μ y = ∑_i (y(ν_i - i) - y(μ_i - i))`.

## Main results

* `Lieb.skewSYTCount_eq_first`: the first-step recurrence for skew standard Young tableaux.
* `Lieb.mem_excitedDiagrams_iff`: excited diagrams are the images of monotone excitations.
* `Lieb.exSum_eq_rec`: the corner recursion.
* `Lieb.bdryDiff_mul_exSum`: the Chevalley recurrence for weighted excited diagrams.
* `Lieb.card_sub_mul_sum_excitedDiagrams`: its hook-length specialization.
* `Lieb.sum_excitedDiagrams_mul_sytCount`: Naruse's formula in multiplicative form.
* `Lieb.naruseFormula_of_le`: Naruse's formula `NaruseFormula ν μ` for every `μ ≤ ν`.
* `Lieb.skewSYTCount_div_le`: the stairs-slicing skew-dimension bound, unconditionally.
-/

public section

namespace Lieb

open Finset

/-! ### Adding a cell to a row -/

section AddCorner

/-- Row `t` of `μ` can be extended by one cell: `t = 0` or `μ_t < μ_{t-1}`. -/
@[expose] def IsAddableRow (μ : YoungDiagram) (t : ℕ) : Prop :=
  t = 0 ∨ μ.rowLen t < μ.rowLen (t - 1)

instance (μ : YoungDiagram) (t : ℕ) : Decidable (IsAddableRow μ t) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem isLowerSet_insert_addable {μ : YoungDiagram} {t : ℕ} (ht : IsAddableRow μ t) :
    IsLowerSet ((insert (t, μ.rowLen t) μ.cells : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, YoungDiagram.mem_cells,
    Prod.mk.injEq] at ha ⊢
  simp only at h1 h2
  rcases ha with ⟨rfl, rfl⟩ | ha
  · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rcases Nat.eq_or_lt_of_le h2 with rfl | h2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (μ.mem_iff_lt_rowLen.2 h2)
    · right
      rw [μ.mem_iff_lt_rowLen]
      have := μ.rowLen_anti b1 (a1 - 1) (by omega)
      unfold IsAddableRow at ht
      omega
  · exact Or.inr (μ.up_left_mem h1 h2 ha)

/-- `μ` with the cell `(t, μ_t)` added when row `t` is addable, and `μ` otherwise. -/
@[expose] noncomputable def addCorner (μ : YoungDiagram) (t : ℕ) : YoungDiagram :=
  if ht : IsAddableRow μ t then
    { cells := insert (t, μ.rowLen t) μ.cells
      isLowerSet := isLowerSet_insert_addable ht }
  else μ

theorem mem_addCorner {μ : YoungDiagram} {t : ℕ} (ht : IsAddableRow μ t) {c : ℕ × ℕ} :
    c ∈ addCorner μ t ↔ c = (t, μ.rowLen t) ∨ c ∈ μ := by
  rw [← YoungDiagram.mem_cells, addCorner, dite_eq_left ht, YoungDiagram.mem_mk, mem_insert,
    YoungDiagram.mem_cells]

theorem cells_addCorner {μ : YoungDiagram} {t : ℕ} (ht : IsAddableRow μ t) :
    (addCorner μ t).cells = insert (t, μ.rowLen t) μ.cells := by
  rw [addCorner, dite_eq_left ht]

theorem rowLen_addCorner {μ : YoungDiagram} {t : ℕ} (ht : IsAddableRow μ t) (i : ℕ) :
    (addCorner μ t).rowLen i = if i = t then μ.rowLen t + 1 else μ.rowLen i :=
  eq_of_forall_lt_iff fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_addCorner ht, μ.mem_iff_lt_rowLen, Prod.mk.injEq]
    split_ifs with h
    · subst h; omega
    · tauto

theorem card_addCorner {μ : YoungDiagram} {t : ℕ} (ht : IsAddableRow μ t) :
    (addCorner μ t).card = μ.card + 1 := by
  rw [YoungDiagram.card, cells_addCorner ht, card_insert_of_notMem, YoungDiagram.card]
  rw [YoungDiagram.mem_cells, μ.mem_iff_lt_rowLen]
  exact lt_irrefl _

theorem le_addCorner (μ : YoungDiagram) (t : ℕ) : μ ≤ addCorner μ t := by
  by_cases ht : IsAddableRow μ t
  · exact fun c hc => (mem_addCorner ht).2 (Or.inr hc)
  · rw [addCorner, dite_eq_right ht]

theorem isAddableRow_of_lt_colLen_succ {μ : YoungDiagram} {t : ℕ} (ht : IsAddableRow μ t) :
    t < μ.colLen 0 + 1 := by
  by_contra h
  have h1 := (YoungAux.rowLen_eq_zero_iff μ t).2 (by omega)
  have h2 := (YoungAux.rowLen_eq_zero_iff μ (t - 1)).2 (by omega)
  unfold IsAddableRow at ht
  omega

/-- The rows of `μ` that can be extended by one cell. -/
noncomputable def addRows (μ : YoungDiagram) : Finset ℕ :=
  (range (μ.colLen 0 + 1)).filter (IsAddableRow μ)

theorem mem_addRows {μ : YoungDiagram} {t : ℕ} : t ∈ addRows μ ↔ IsAddableRow μ t := by
  rw [addRows, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨isAddableRow_of_lt_colLen_succ h, h⟩⟩

theorem isRemovableRow_addCorner {μ : YoungDiagram} {t : ℕ} (ht : IsAddableRow μ t) :
    IsRemovableRow (addCorner μ t) t := by
  unfold IsRemovableRow
  rw [rowLen_addCorner ht, rowLen_addCorner ht, ite_eq_right (by omega), ite_eq_left rfl]
  have := μ.rowLen_anti t (t + 1) (Nat.le_succ t)
  omega

theorem removeCorner_addCorner {μ : YoungDiagram} {t : ℕ} (ht : IsAddableRow μ t) :
    removeCorner (addCorner μ t) t = μ :=
  YoungAux.ext_rowLen fun i => by
    rw [rowLen_removeCorner _ (isRemovableRow_addCorner ht), rowLen_addCorner ht,
      rowLen_addCorner ht]
    split_ifs with h <;> simp_all

theorem isAddableRow_removeCorner {ν : YoungDiagram} {r : ℕ} (hr : IsRemovableRow ν r) :
    IsAddableRow (removeCorner ν r) r := by
  unfold IsAddableRow
  rcases Nat.eq_zero_or_pos r with h | h
  · exact Or.inl h
  · right
    rw [rowLen_removeCorner ν hr, rowLen_removeCorner ν hr, ite_eq_left rfl,
      ite_eq_right (by omega)]
    have := ν.rowLen_anti (r - 1) r (by omega)
    unfold IsRemovableRow at hr
    omega

theorem addCorner_removeCorner {ν : YoungDiagram} {r : ℕ} (hr : IsRemovableRow ν r) :
    addCorner (removeCorner ν r) r = ν :=
  YoungAux.ext_rowLen fun i => by
    rw [rowLen_addCorner (isAddableRow_removeCorner hr), rowLen_removeCorner ν hr,
      rowLen_removeCorner ν hr]
    unfold IsRemovableRow at hr
    split_ifs with h <;> first | omega | (subst h; omega)

end AddCorner

/-! ### The first-step recurrence for skew standard Young tableaux -/

section FirstStep

theorem not_le_of_mem_removableSubdiagrams {ν ν' : YoungDiagram}
    (h : ν' ∈ removableSubdiagrams ν) : ¬ν ≤ ν' := fun hle =>
  absurd (card_lt_of_mem_removableSubdiagrams h)
    (not_lt.2 (card_le_card (YoungDiagram.cells_subset_iff.2 hle)))

open Classical in
/-- The last-step recurrence for `skewSYTCount`, valid for all `μ` and `ν`. -/
theorem skewSYTCount_eq_last (ν μ : YoungDiagram) :
    skewSYTCount ν μ =
      (if μ = ν then 1 else 0) + ∑ ν' ∈ removableSubdiagrams ν, skewSYTCount ν' μ := by
  classical
  by_cases hμν : μ ≤ ν
  · by_cases he : μ = ν
    · subst he
      rw [skewSYTCount_self, ite_eq_left rfl, sum_eq_zero fun ν' hν' =>
        skewSYTCount_of_not_le (not_le_of_mem_removableSubdiagrams hν'), add_zero]
    · rw [skewSYTCount_of_lt hμν he, ite_eq_right he, zero_add, sum_filter]
      exact sum_congr rfl fun ν' _ => by
        split_ifs with h
        · rfl
        · exact (skewSYTCount_of_not_le h).symm
  · have he : μ ≠ ν := fun h => hμν (h ▸ le_rfl)
    rw [skewSYTCount_of_not_le hμν, ite_eq_right he, zero_add, sum_eq_zero fun ν' hν' =>
      skewSYTCount_of_not_le fun h => hμν (h.trans ((mem_removableSubdiagrams.1 hν').1))]

open Classical in
theorem filter_removeCorner_eq (ν μ : YoungDiagram) :
    ((range (ν.colLen 0)).filter (IsRemovableRow ν)).filter (fun r => μ = removeCorner ν r) =
      (addRows μ).filter (fun t => addCorner μ t = ν) := by
  ext t
  simp only [mem_filter, mem_range, mem_addRows]
  constructor
  · rintro ⟨⟨-, hr⟩, rfl⟩
    exact ⟨isAddableRow_removeCorner hr, addCorner_removeCorner hr⟩
  · rintro ⟨ht, rfl⟩
    have hr := isRemovableRow_addCorner ht
    exact ⟨⟨hr.lt_colLen, hr⟩, (removeCorner_addCorner ht).symm⟩

open Classical in
/-- **The first-step recurrence**: a saturated chain from `μ` to `ν` starts by adding a cell to
`μ`. -/
theorem skewSYTCount_eq_first (ν μ : YoungDiagram) :
    skewSYTCount ν μ =
      (if μ = ν then 1 else 0) + ∑ t ∈ addRows μ, skewSYTCount ν (addCorner μ t) := by
  classical
  induction h : ν.card using Nat.strong_induction_on generalizing ν μ with
  | _ n ih =>
    have hih : ∀ ν' ∈ removableSubdiagrams ν, ∀ μ',
        skewSYTCount ν' μ' = (if μ' = ν' then 1 else 0) +
          ∑ t ∈ addRows μ', skewSYTCount ν' (addCorner μ' t) := fun ν' hν' μ' =>
      ih _ (h ▸ card_lt_of_mem_removableSubdiagrams hν') ν' μ' rfl
    have hcount : ∑ ν' ∈ removableSubdiagrams ν, (if μ = ν' then 1 else 0) =
        ∑ t ∈ addRows μ, (if addCorner μ t = ν then 1 else 0) := by
      rw [sum_removableSubdiagrams ν (fun ν' => if μ = ν' then 1 else 0), ← sum_filter,
        ← sum_filter, filter_removeCorner_eq]
    rw [skewSYTCount_eq_last, sum_congr rfl fun ν' hν' => hih ν' hν' μ, sum_add_distrib, hcount,
      sum_comm, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [skewSYTCount_eq_last ν (addCorner μ t)]

end FirstStep

/-! ### Excited diagrams as images of monotone excitations -/

section ExcitedChar

/-- `d` is weakly increasing along the rows and the columns of `μ`. -/
@[expose] def DiagMono (μ : YoungDiagram) (d : ℕ × ℕ → ℕ) : Prop :=
  (∀ i j, (i, j + 1) ∈ μ → d (i, j) ≤ d (i, j + 1)) ∧
    ∀ i j, (i + 1, j) ∈ μ → d (i, j) ≤ d (i + 1, j)

theorem DiagMono.row' {μ : YoungDiagram} {d : ℕ × ℕ → ℕ} (h : DiagMono μ d) (i j : ℕ) :
    ∀ n, (i, j + n) ∈ μ → d (i, j) ≤ d (i, j + n)
  | 0, _ => le_rfl
  | n + 1, hn => (h.row' i j n (μ.up_left_mem le_rfl (by omega) hn)).trans (h.1 i (j + n) hn)

theorem DiagMono.col' {μ : YoungDiagram} {d : ℕ × ℕ → ℕ} (h : DiagMono μ d) (i j : ℕ) :
    ∀ n, (i + n, j) ∈ μ → d (i, j) ≤ d (i + n, j)
  | 0, _ => le_rfl
  | n + 1, hn => (h.col' i j n (μ.up_left_mem (by omega) le_rfl hn)).trans (h.2 (i + n) j hn)

theorem DiagMono.le {μ : YoungDiagram} {d : ℕ × ℕ → ℕ} (h : DiagMono μ d) {v w : ℕ × ℕ}
    (h1 : v.1 ≤ w.1) (h2 : v.2 ≤ w.2) (hw : w ∈ μ) : d v ≤ d w := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, e⟩ := w
  simp only at h1 h2
  have hm : (a, e) ∈ μ := μ.up_left_mem h1 le_rfl hw
  have hr := h.row' a b (e - b) (by rwa [Nat.add_sub_cancel' h2])
  have hc := h.col' a e (c - a) (by rwa [Nat.add_sub_cancel' h1])
  rw [Nat.add_sub_cancel' h2] at hr
  rw [Nat.add_sub_cancel' h1] at hc
  exact hr.trans hc

theorem DiagMono.injOn {μ : YoungDiagram} {d : ℕ × ℕ → ℕ} (h : DiagMono μ d) :
    Set.InjOn (shiftDiag d) μ.cells := by
  intro v hv w hw hvw
  simp only [shiftDiag, Prod.mk.injEq] at hvw
  rw [Finset.mem_coe, YoungDiagram.mem_cells] at hv hw
  rcases le_total v.1 w.1 with h1 | h1
  · have := h.le h1 (by omega) hw
    exact Prod.ext (by omega) (by omega)
  · have := h.le h1 (by omega) hv
    exact Prod.ext (by omega) (by omega)

theorem DiagMono.isExcitation {μ : YoungDiagram} {d : ℕ × ℕ → ℕ} (h : DiagMono μ d) :
    IsExcitation μ (μ.cells.image (shiftDiag d)) d :=
  ⟨rfl, h.injOn, h.1, h.2⟩

theorem DiagMono.anti {μ μ' : YoungDiagram} {d : ℕ × ℕ → ℕ} (h : DiagMono μ d) (hle : μ' ≤ μ) :
    DiagMono μ' d :=
  ⟨fun i j hij => h.1 i j (hle hij), fun i j hij => h.2 i j (hle hij)⟩

theorem le_shiftDiag (d : ℕ × ℕ → ℕ) (u : ℕ × ℕ) :
    u.1 ≤ (shiftDiag d u).1 ∧ u.2 ≤ (shiftDiag d u).2 := by
  simp only [shiftDiag]
  omega

/-- Every monotone excitation of `μ` whose image lies in `ν` is reached by excited moves inside
`ν`. We undo one move on a cell `u` with `d u > 0` and `u.1 + u.2` least. -/
theorem reflTransGen_of_diagMono {ν μ : YoungDiagram} :
    ∀ (n : ℕ) (d : ℕ × ℕ → ℕ), ∑ u ∈ μ.cells, d u = n → DiagMono μ d →
      μ.cells.image (shiftDiag d) ⊆ ν.cells →
        Relation.ReflTransGen (ExcitedMove ν) μ.cells (μ.cells.image (shiftDiag d)) := by
  intro n
  induction n with
  | zero =>
    intro d hd _ _
    have h0 : ∀ u ∈ μ.cells, d u = 0 := (sum_eq_zero_iff.1 hd)
    have : μ.cells.image (shiftDiag d) = μ.cells := by
      ext w
      simp only [mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [shiftDiag, h0 u hu] using hu
      · intro hw
        exact ⟨w, hw, by simp [shiftDiag, h0 w hw]⟩
    rw [this]
  | succ n ih =>
    intro d hd hmono hsub
    classical
    set S := μ.cells.filter (fun u => 0 < d u) with hS
    have hSne : S.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
      rw [sum_eq_zero fun u hu => by have := hne hu; omega] at hd
      omega
    obtain ⟨u, huS, humin⟩ := exists_min_image S (fun u => u.1 + u.2) hSne
    rw [hS, mem_filter] at huS
    obtain ⟨hu, hdu⟩ := huS
    have hu' : u ∈ μ := (YoungDiagram.mem_cells _).1 hu
    -- cells weakly before `u` have strictly smaller `d`
    have hlt : ∀ w ∈ μ, w ≠ u → w.1 ≤ u.1 → w.2 ≤ u.2 → d w < d u := by
      intro w hw hwu h1 h2
      have hle := hmono.le h1 h2 hu'
      by_contra hc
      have hwS : w ∈ S := by rw [hS, mem_filter]; exact ⟨(YoungDiagram.mem_cells _).2 hw, by omega⟩
      have := humin w hwS
      have : w.1 = u.1 ∧ w.2 = u.2 := by omega
      exact hwu (Prod.ext this.1 this.2)
    have hge : ∀ w ∈ μ, u.1 ≤ w.1 → u.2 ≤ w.2 → d u ≤ d w := fun w hw h1 h2 =>
      hmono.le h1 h2 hw
    set d' := Function.update d u (d u - 1) with hd'
    have hd'u : d' u = d u - 1 := by rw [hd', Function.update_self]
    have hd'w : ∀ w, w ≠ u → d' w = d w := fun w hw => by rw [hd', Function.update_of_ne hw]
    have hsum : ∑ w ∈ μ.cells, d' w = n := by
      change μ.cells.sum d = n + 1 at hd
      change μ.cells.sum d' = n
      have h1 := add_sum_erase μ.cells d hu
      have h2 := add_sum_erase μ.cells d' hu
      have h3 : (μ.cells.erase u).sum d' = (μ.cells.erase u).sum d :=
        sum_congr rfl fun w hw => hd'w w (ne_of_mem_erase hw)
      rw [hd'u] at h2
      change d u - 1 + (μ.cells.erase u).sum d' = μ.cells.sum d' at h2
      change d u + (μ.cells.erase u).sum d = μ.cells.sum d at h1
      omega
    have hmono' : DiagMono μ d' := by
      constructor
      · intro i j hij
        by_cases h1 : (i, j + 1) = u
        · have h2 : (i, j) ≠ u := fun h => by rw [← h1] at h; simp at h
          rw [hd'w _ h2, h1, hd'u]
          have := hlt (i, j) (μ.up_left_mem le_rfl (Nat.le_succ j) hij) h2
            (by rw [← h1]) (by rw [← h1]; simp)
          omega
        · rw [hd'w _ h1]
          by_cases h2 : (i, j) = u
          · rw [h2, hd'u]; have := hmono.1 i j hij; rw [h2] at this; omega
          · rw [hd'w _ h2]; exact hmono.1 i j hij
      · intro i j hij
        by_cases h1 : (i + 1, j) = u
        · have h2 : (i, j) ≠ u := fun h => by rw [← h1] at h; simp at h
          rw [hd'w _ h2, h1, hd'u]
          have := hlt (i, j) (μ.up_left_mem (Nat.le_succ i) le_rfl hij) h2
            (by rw [← h1]; simp) (by rw [← h1])
          omega
        · rw [hd'w _ h1]
          by_cases h2 : (i, j) = u
          · rw [h2, hd'u]; have := hmono.2 i j hij; rw [h2] at this; omega
          · rw [hd'w _ h2]; exact hmono.2 i j hij
    have hshift : ∀ w, w ≠ u → shiftDiag d' w = shiftDiag d w := fun w hw => by
      simp only [shiftDiag, hd'w w hw]
    have hshiftu : shiftDiag d u = ((shiftDiag d' u).1 + 1, (shiftDiag d' u).2 + 1) := by
      simp only [shiftDiag, hd'u]
      ext <;> simp only <;> omega
    have hdu_mem : shiftDiag d u ∈ ν.cells := hsub (mem_image_of_mem _ hu)
    have hsub' : μ.cells.image (shiftDiag d') ⊆ ν.cells := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
      by_cases hwu : w = u
      · subst hwu
        rw [YoungDiagram.mem_cells] at hdu_mem ⊢
        rw [hshiftu] at hdu_mem
        exact ν.up_left_mem (Nat.le_succ _) (Nat.le_succ _) hdu_mem
      · rw [hshift w hwu]; exact hsub (mem_image_of_mem _ hw)
    have hrt := ih d' hsum hmono' hsub'
    refine hrt.tail ⟨shiftDiag d' u, mem_image_of_mem _ hu, ?_, ?_, ?_, ?_⟩
    · -- the cell below
      refine mem_sdiff.2 ⟨?_, ?_⟩
      · rw [YoungDiagram.mem_cells] at hdu_mem ⊢
        rw [hshiftu] at hdu_mem
        exact ν.up_left_mem le_rfl (Nat.le_succ _) hdu_mem
      · intro hx
        obtain ⟨w, hw, hwx⟩ := mem_image.1 hx
        have hw' : w ∈ μ := (YoungDiagram.mem_cells _).1 hw
        by_cases hwu : w = u
        · subst hwu; simp [Prod.ext_iff] at hwx
        · rw [hshift w hwu] at hwx
          simp only [shiftDiag, hd'u, Prod.mk.injEq] at hwx
          by_cases hw1 : w.1 ≤ u.1
          · have := hlt w hw' hwu hw1 (by omega); omega
          · have := hge w hw' (by omega) (by omega); omega
    · -- the cell to the right
      refine mem_sdiff.2 ⟨?_, ?_⟩
      · rw [YoungDiagram.mem_cells] at hdu_mem ⊢
        rw [hshiftu] at hdu_mem
        exact ν.up_left_mem (Nat.le_succ _) le_rfl hdu_mem
      · intro hx
        obtain ⟨w, hw, hwx⟩ := mem_image.1 hx
        have hw' : w ∈ μ := (YoungDiagram.mem_cells _).1 hw
        by_cases hwu : w = u
        · subst hwu; simp [Prod.ext_iff] at hwx
        · rw [hshift w hwu] at hwx
          simp only [shiftDiag, hd'u, Prod.mk.injEq] at hwx
          by_cases hw2 : w.2 ≤ u.2
          · have := hlt w hw' hwu (by omega) hw2; omega
          · have := hge w hw' (by omega) (by omega); omega
    · -- the diagonal cell
      refine mem_sdiff.2 ⟨by rw [← hshiftu]; exact hdu_mem, ?_⟩
      intro hx
      obtain ⟨w, hw, hwx⟩ := mem_image.1 hx
      by_cases hwu : w = u
      · subst hwu; simp [Prod.ext_iff] at hwx
      · rw [hshift w hwu, ← hshiftu] at hwx
        exact hwu (hmono.injOn hw hu hwx)
    · -- the new diagram
      rw [← hshiftu]
      ext x
      simp only [mem_insert, mem_erase, mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases hwu : w = u
        · exact Or.inl (by rw [hwu])
        · refine Or.inr ⟨fun h => hwu (hmono'.injOn hw hu ?_), w, hw, hshift w hwu⟩
          rw [hshift w hwu]; exact h
      · rintro (rfl | ⟨hx, w, hw, rfl⟩)
        · exact ⟨u, hu, rfl⟩
        · have hwu : w ≠ u := fun h => hx (by rw [h])
          exact ⟨w, hw, (hshift w hwu).symm⟩

theorem mem_excitedDiagrams_iff {ν μ : YoungDiagram} {E : Finset (ℕ × ℕ)} :
    E ∈ excitedDiagrams ν μ ↔
      ∃ d, DiagMono μ d ∧ μ.cells.image (shiftDiag d) = E ∧ E ⊆ ν.cells := by
  classical
  unfold excitedDiagrams
  rw [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hsub, hrt⟩
    obtain ⟨d, hd⟩ := exists_isExcitation hrt
    exact ⟨d, ⟨hd.row_mono, hd.col_mono⟩, hd.image_eq, hsub⟩
  · rintro ⟨d, hd, rfl, hsub⟩
    exact ⟨hsub, reflTransGen_of_diagMono _ d rfl hd hsub⟩

theorem le_of_mem_excitedDiagrams {ν μ : YoungDiagram} {E : Finset (ℕ × ℕ)}
    (h : E ∈ excitedDiagrams ν μ) : μ ≤ ν := by
  obtain ⟨d, -, rfl, hsub⟩ := mem_excitedDiagrams_iff.1 h
  intro u hu
  have hx := hsub (mem_image_of_mem (shiftDiag d) ((YoungDiagram.mem_cells _).2 hu))
  rw [YoungDiagram.mem_cells] at hx
  exact ν.up_left_mem (le_shiftDiag d u).1 (le_shiftDiag d u).2 hx

theorem excitedDiagrams_eq_empty {ν μ : YoungDiagram} (h : ¬μ ≤ ν) :
    excitedDiagrams ν μ = ∅ :=
  eq_empty_of_forall_notMem fun _ hE => h (le_of_mem_excitedDiagrams hE)

end ExcitedChar

/-! ### Boundary labels and the corner recursion for weighted excited diagrams -/

section CornerRec

theorem rowLen_anti' (μ : YoungDiagram) (a b : ℕ) : a ≤ b → μ.rowLen b ≤ μ.rowLen a :=
  μ.rowLen_anti a b

theorem colLen_anti' (μ : YoungDiagram) (a b : ℕ) : a ≤ b → μ.colLen b ≤ μ.colLen a :=
  μ.colLen_anti a b

/-- The label `μ_i - i` of the vertical boundary step of `μ` in row `i`. -/
@[expose] def rowPos (μ : YoungDiagram) (i : ℕ) : ℤ :=
  (μ.rowLen i : ℤ) - i

/-- The label `j + 1 - μ'_j` of the horizontal boundary step of `μ` in column `j`. -/
@[expose] def colPos (μ : YoungDiagram) (j : ℕ) : ℤ :=
  (j : ℤ) + 1 - μ.colLen j

theorem rowPos_injective (μ : YoungDiagram) : Function.Injective (rowPos μ) := by
  intro a b h
  unfold rowPos at h
  have := rowLen_anti' μ a b
  have := rowLen_anti' μ b a
  omega

/-- The rows of `μ` whose last cell is a corner of content `p`. -/
noncomputable def corRows (μ : YoungDiagram) (p : ℤ) : Finset ℕ :=
  (range (μ.colLen 0)).filter (fun q => IsRemovableRow μ q ∧ rowPos μ q - 1 = p)

theorem mem_corRows {μ : YoungDiagram} {p : ℤ} {q : ℕ} :
    q ∈ corRows μ p ↔ IsRemovableRow μ q ∧ rowPos μ q - 1 = p := by
  rw [corRows, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1.lt_colLen, h⟩⟩

theorem eq_of_mem_corRows {μ : YoungDiagram} {p : ℤ} {q q' : ℕ} (hq : q ∈ corRows μ p)
    (hq' : q' ∈ corRows μ p) : q = q' :=
  rowPos_injective μ (by have := (mem_corRows.1 hq).2; have := (mem_corRows.1 hq').2; omega)

/-- The relabelling `y ∘ (p p+1)` of the boundary labels. -/
@[expose] def swapAt (y : ℤ → ℝ) (p : ℤ) : ℤ → ℝ :=
  fun z => y (Equiv.swap p (p + 1) z)

/-- The weight `y(ν_i - i) - y(j + 1 - ν'_j)` of the cell `(i, j)`; it is the hook length when
`y` is the inclusion `ℤ → ℝ`. -/
@[expose] def cellWeight (ν : YoungDiagram) (y : ℤ → ℝ) (x : ℕ × ℕ) : ℝ :=
  y (rowPos ν x.1) - y (colPos ν x.2)

/-- The weighted sum `∑_{E ∈ 𝓔(ν, μ)} ∏_{x ∈ E} (y(ν_i - i) - y(j + 1 - ν'_j))`. -/
noncomputable def exSum (ν μ : YoungDiagram) (y : ℤ → ℝ) : ℝ :=
  ∑ E ∈ excitedDiagrams ν μ, ∏ x ∈ E, cellWeight ν y x

theorem exSum_of_not_le {ν μ : YoungDiagram} (h : ¬μ ≤ ν) (y : ℤ → ℝ) : exSum ν μ y = 0 := by
  rw [exSum, excitedDiagrams_eq_empty h, sum_empty]

variable {ν : YoungDiagram} {r : ℕ}

theorem corner_eq (hr : IsRemovableRow ν r) {x : ℕ × ℕ} (hx : x ∈ ν) (h1 : r ≤ x.1)
    (h2 : ν.rowLen r - 1 ≤ x.2) : x = (r, ν.rowLen r - 1) := by
  obtain ⟨a, b⟩ := x
  simp only at h1 h2
  have hb := ν.mem_iff_lt_rowLen.1 hx
  have := rowLen_anti' ν r a h1
  have := rowLen_anti' ν (r + 1) a
  unfold IsRemovableRow at hr
  ext <;> simp only <;> omega

theorem corner_mem (hr : IsRemovableRow ν r) : (r, ν.rowLen r - 1) ∈ ν := by
  rw [ν.mem_iff_lt_rowLen]
  unfold IsRemovableRow at hr
  omega

theorem colLen_corner (hr : IsRemovableRow ν r) : ν.colLen (ν.rowLen r - 1) = r + 1 :=
  eq_of_forall_lt_iff fun i => by
    rw [← ν.mem_iff_lt_colLen, ν.mem_iff_lt_rowLen]
    have := rowLen_anti' ν i r
    have := rowLen_anti' ν (r + 1) i
    unfold IsRemovableRow at hr
    omega

theorem colLen_succ_corner_le (ν : YoungDiagram) (r : ℕ) : ν.colLen (ν.rowLen r) ≤ r := by
  by_contra h
  have := ν.mem_iff_lt_rowLen.1 (ν.mem_iff_lt_colLen.2 (not_le.1 h))
  omega

theorem colLen_removeCorner (hr : IsRemovableRow ν r) (j : ℕ) :
    (removeCorner ν r).colLen j = if j = ν.rowLen r - 1 then r else ν.colLen j :=
  eq_of_forall_lt_iff fun i => by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_removeCorner, IsCornerOfRow]
    simp only
    split_ifs with hj
    · subst hj
      rw [ν.mem_iff_lt_rowLen]
      have := rowLen_anti' ν i r
      have := rowLen_anti' ν (r + 1) i
      unfold IsRemovableRow at hr
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h3
        exact h2 ⟨by omega, by omega, hr⟩
      · intro h
        exact ⟨by omega, fun h' => by omega⟩
    · rw [← ν.mem_iff_lt_colLen]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, fun h' => hj (by omega)⟩

theorem swap_rowPos_removeCorner (hr : IsRemovableRow ν r) (i : ℕ) :
    Equiv.swap (rowPos ν r - 1) (rowPos ν r - 1 + 1) (rowPos (removeCorner ν r) i) =
      rowPos ν i := by
  have hrl := rowLen_removeCorner ν hr i
  have hrr : ν.rowLen (r + 1) < ν.rowLen r := hr
  by_cases hi : i = r
  · subst hi
    rw [ite_eq_left rfl] at hrl
    have : rowPos (removeCorner ν i) i = rowPos ν i - 1 := by
      unfold rowPos; rw [hrl]; omega
    rw [this, Equiv.swap_apply_left]
    ring
  · rw [ite_eq_right hi] at hrl
    have : rowPos (removeCorner ν r) i = rowPos ν i := by unfold rowPos; rw [hrl]
    rw [this]
    have := rowLen_anti' ν i r
    have := rowLen_anti' ν r i
    have := rowLen_anti' ν (r + 1) i
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> unfold rowPos <;> omega

theorem swap_colPos_removeCorner (hr : IsRemovableRow ν r) (j : ℕ) :
    Equiv.swap (rowPos ν r - 1) (rowPos ν r - 1 + 1) (colPos (removeCorner ν r) j) =
      colPos ν j := by
  have hcl := colLen_removeCorner hr j
  have hc := colLen_corner hr
  have hc' := colLen_succ_corner_le ν r
  have hrr : ν.rowLen (r + 1) < ν.rowLen r := hr
  by_cases hj : j = ν.rowLen r - 1
  · rw [ite_eq_left hj] at hcl
    have h1 : colPos (removeCorner ν r) j = rowPos ν r - 1 + 1 := by
      unfold colPos rowPos; rw [hcl]; omega
    have h2 : colPos ν j = rowPos ν r - 1 := by
      unfold colPos rowPos; rw [hj, hc]; omega
    rw [h1, Equiv.swap_apply_right, h2]
  · rw [ite_eq_right hj] at hcl
    have : colPos (removeCorner ν r) j = colPos ν j := by unfold colPos; rw [hcl]
    rw [this]
    have := colLen_anti' ν j (ν.rowLen r - 1)
    have := colLen_anti' ν (ν.rowLen r - 1) j
    have := colLen_anti' ν (ν.rowLen r) j
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> unfold colPos rowPos <;> omega

theorem cellWeight_removeCorner (hr : IsRemovableRow ν r) (y : ℤ → ℝ) (x : ℕ × ℕ) :
    cellWeight (removeCorner ν r) (swapAt y (rowPos ν r - 1)) x = cellWeight ν y x := by
  simp only [cellWeight, swapAt, swap_rowPos_removeCorner hr, swap_colPos_removeCorner hr]

theorem cellWeight_corner (hr : IsRemovableRow ν r) (y : ℤ → ℝ) :
    cellWeight ν y (r, ν.rowLen r - 1) = y (rowPos ν r - 1 + 1) - y (rowPos ν r - 1) := by
  have hc := colLen_corner hr
  have hrr : ν.rowLen (r + 1) < ν.rowLen r := hr
  unfold cellWeight
  congr 2
  · ring
  · unfold colPos rowPos; rw [hc]; omega

theorem excitedDiagrams_removeCorner (hr : IsRemovableRow ν r) (μ : YoungDiagram) :
    excitedDiagrams (removeCorner ν r) μ =
      (excitedDiagrams ν μ).filter (fun E => (r, ν.rowLen r - 1) ∉ E) := by
  ext E
  rw [mem_filter, mem_excitedDiagrams_iff, mem_excitedDiagrams_iff, cells_removeCorner hr]
  constructor
  · rintro ⟨d, hd, hE, hsub⟩
    exact ⟨⟨d, hd, hE, hsub.trans (erase_subset _ _)⟩, fun h => by
      simpa using hsub h⟩
  · rintro ⟨⟨d, hd, hE, hsub⟩, hc⟩
    exact ⟨d, hd, hE, fun x hx => mem_erase.2 ⟨fun h => hc (h ▸ hx), hsub hx⟩⟩

theorem image_erase_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    {s : Finset α} (hf : Set.InjOn f s) {a : α} (ha : a ∈ s) :
    (s.erase a).image f = (s.image f).erase (f a) := by
  ext b
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨x, ⟨hxa, hx⟩, rfl⟩
    exact ⟨fun h => hxa (hf hx ha h), x, hx, rfl⟩
  · rintro ⟨hb, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hb (h ▸ rfl), hx⟩, rfl⟩

theorem exists_corRows_of_mem (hr : IsRemovableRow ν r) {μ : YoungDiagram}
    {E : Finset (ℕ × ℕ)} (hE : E ∈ excitedDiagrams ν μ) (hc : (r, ν.rowLen r - 1) ∈ E) :
    ∃ q ∈ corRows μ (rowPos ν r - 1),
      E.erase (r, ν.rowLen r - 1) ∈ excitedDiagrams (removeCorner ν r) (removeCorner μ q) := by
  obtain ⟨d, hd, rfl, hsub⟩ := mem_excitedDiagrams_iff.1 hE
  obtain ⟨⟨i, j⟩, hu, hcu⟩ := mem_image.1 hc
  have hcu' := hcu
  simp only [shiftDiag, Prod.mk.injEq] at hcu
  have hu' : (i, j) ∈ μ := (YoungDiagram.mem_cells _).1 hu
  have hrr : ν.rowLen (r + 1) < ν.rowLen r := hr
  have hright : (i, j + 1) ∉ μ := by
    intro h
    have h1 := hd.1 i j h
    have hx := hsub (mem_image_of_mem (shiftDiag d) ((YoungDiagram.mem_cells _).2 h))
    have := corner_eq hr ((YoungDiagram.mem_cells _).1 hx) (by simp only [shiftDiag]; omega)
      (by simp only [shiftDiag]; omega)
    simp only [shiftDiag, Prod.mk.injEq] at this
    omega
  have hbelow : (i + 1, j) ∉ μ := by
    intro h
    have h1 := hd.2 i j h
    have hx := hsub (mem_image_of_mem (shiftDiag d) ((YoungDiagram.mem_cells _).2 h))
    have := corner_eq hr ((YoungDiagram.mem_cells _).1 hx) (by simp only [shiftDiag]; omega)
      (by simp only [shiftDiag]; omega)
    simp only [shiftDiag, Prod.mk.injEq] at this
    omega
  rw [μ.mem_iff_lt_rowLen] at hu' hright hbelow
  have hrem : IsRemovableRow μ i := by unfold IsRemovableRow; omega
  refine ⟨i, mem_corRows.2 ⟨hrem, by unfold rowPos; omega⟩, ?_⟩
  rw [mem_excitedDiagrams_iff]
  refine ⟨d, hd.anti (removeCorner_le μ i), ?_, ?_⟩
  · have hij : (i, μ.rowLen i - 1) = (i, j) := by ext <;> simp only; omega
    rw [cells_removeCorner hrem, ← hcu', hij, image_erase_of_injOn hd.injOn hu]
  · rw [cells_removeCorner hr]
    exact erase_subset_erase _ hsub

theorem insert_mem_of_corRows (hr : IsRemovableRow ν r) {μ : YoungDiagram} {q : ℕ}
    (hq : q ∈ corRows μ (rowPos ν r - 1)) {E : Finset (ℕ × ℕ)}
    (hE : E ∈ excitedDiagrams (removeCorner ν r) (removeCorner μ q)) :
    insert (r, ν.rowLen r - 1) E ∈ excitedDiagrams ν μ := by
  classical
  obtain ⟨hrem, hcont⟩ := mem_corRows.1 hq
  have hle := le_of_mem_excitedDiagrams hE
  obtain ⟨d', hd', rfl, hsub'⟩ := mem_excitedDiagrams_iff.1 hE
  have hrr : ν.rowLen (r + 1) < ν.rowLen r := hr
  have hqq : μ.rowLen (q + 1) < μ.rowLen q := hrem
  unfold rowPos at hcont
  have hνsub : (removeCorner ν r).cells ⊆ ν.cells :=
    YoungDiagram.cells_subset_iff.2 (removeCorner_le ν r)
  have hmemμq : ∀ x, x ∈ removeCorner μ q ↔ x ∈ μ ∧ x ≠ (q, μ.rowLen q - 1) := fun x => by
    rw [← YoungDiagram.mem_cells, cells_removeCorner hrem, mem_erase, YoungDiagram.mem_cells,
      and_comm]
  have himg : ∀ x ∈ removeCorner μ q, shiftDiag d' x ∈ ν := fun x hx =>
    (YoungDiagram.mem_cells _).1 (hνsub (hsub' (mem_image_of_mem _
      ((YoungDiagram.mem_cells _).2 hx))))
  -- the row `q` lies weakly above the row `r`
  have hqr : q ≤ r := by
    by_contra h
    have hw : (q, μ.rowLen q - 2) ∈ removeCorner μ q := by
      rw [hmemμq, μ.mem_iff_lt_rowLen]
      refine ⟨by omega, fun h' => ?_⟩
      simp only [Prod.mk.injEq] at h'
      omega
    have := corner_eq hr (himg _ hw) (by simp only [shiftDiag]; omega)
      (by simp only [shiftDiag]; omega)
    simp only [shiftDiag, Prod.mk.injEq] at this
    omega
  set d := Function.update d' (q, μ.rowLen q - 1) (r - q) with hd
  have hdu : d (q, μ.rowLen q - 1) = r - q := by rw [hd, Function.update_self]
  have hdw : ∀ w, w ≠ (q, μ.rowLen q - 1) → d w = d' w := fun w hw => by
    rw [hd, Function.update_of_ne hw]
  have hmono : DiagMono μ d := by
    constructor
    · intro i j hij
      by_cases h1 : (i, j + 1) = (q, μ.rowLen q - 1)
      · have h1' := h1
        simp only [Prod.mk.injEq] at h1'
        obtain ⟨rfl, hj⟩ := h1'
        have h2 : (i, j) ≠ (i, μ.rowLen i - 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
        rw [hdw _ h2, h1, hdu]
        have hw : (i, j) ∈ removeCorner μ i := by
          rw [hmemμq]; exact ⟨μ.up_left_mem le_rfl (Nat.le_succ j) hij, h2⟩
        by_contra hc
        have := corner_eq hr (himg _ hw) (by simp only [shiftDiag]; omega)
          (by simp only [shiftDiag]; omega)
        simp only [shiftDiag, Prod.mk.injEq] at this
        omega
      · have h2 : (i, j) ≠ (q, μ.rowLen q - 1) := by
          intro h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := μ.mem_iff_lt_rowLen.1 hij
          omega
        rw [hdw _ h1, hdw _ h2]
        exact hd'.1 i j ((hmemμq _).2 ⟨hij, h1⟩)
    · intro i j hij
      by_cases h1 : (i + 1, j) = (q, μ.rowLen q - 1)
      · have h1' := h1
        simp only [Prod.mk.injEq] at h1'
        obtain ⟨hi, rfl⟩ := h1'
        have h2 : (i, μ.rowLen q - 1) ≠ (q, μ.rowLen q - 1) := by
          simp only [ne_eq, Prod.mk.injEq]; omega
        rw [hdw _ h2, h1, hdu]
        have hw : (i, μ.rowLen q - 1) ∈ removeCorner μ q := by
          rw [hmemμq]; exact ⟨μ.up_left_mem (Nat.le_succ i) le_rfl hij, h2⟩
        by_contra hc
        have := corner_eq hr (himg _ hw) (by simp only [shiftDiag]; omega)
          (by simp only [shiftDiag]; omega)
        simp only [shiftDiag, Prod.mk.injEq] at this
        omega
      · have h2 : (i, j) ≠ (q, μ.rowLen q - 1) := by
          intro h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := μ.mem_iff_lt_rowLen.1 hij
          omega
        rw [hdw _ h1, hdw _ h2]
        exact hd'.2 i j ((hmemμq _).2 ⟨hij, h1⟩)
  have huμ : (q, μ.rowLen q - 1) ∈ μ.cells := by
    rw [YoungDiagram.mem_cells, μ.mem_iff_lt_rowLen]; omega
  have himage : μ.cells.image (shiftDiag d) =
      insert (r, ν.rowLen r - 1) ((removeCorner μ q).cells.image (shiftDiag d')) := by
    rw [← insert_erase huμ, image_insert, cells_removeCorner hrem]
    congr 1
    · simp only [shiftDiag, hdu]
      ext <;> simp only <;> omega
    · exact image_congr fun w hw => by
        simp only [shiftDiag, hdw w (ne_of_mem_erase hw)]
  rw [mem_excitedDiagrams_iff]
  refine ⟨d, hmono, himage, insert_subset ((YoungDiagram.mem_cells _).2 (corner_mem hr)) ?_⟩
  exact hsub'.trans hνsub

/-- **The corner recursion**: splitting the excited diagrams of `μ` in `ν` according to whether
they contain the corner `c = (r, ν_r - 1)` of content `p`. -/
theorem exSum_eq_rec (hr : IsRemovableRow ν r) (μ : YoungDiagram) (y : ℤ → ℝ) :
    exSum ν μ y = exSum (removeCorner ν r) μ (swapAt y (rowPos ν r - 1)) +
      (y (rowPos ν r - 1 + 1) - y (rowPos ν r - 1)) *
        ∑ q ∈ corRows μ (rowPos ν r - 1),
          exSum (removeCorner ν r) (removeCorner μ q) (swapAt y (rowPos ν r - 1)) := by
  classical
  set c : ℕ × ℕ := (r, ν.rowLen r - 1) with hc
  have hnot : ∀ (μ' : YoungDiagram), ∀ E ∈ excitedDiagrams (removeCorner ν r) μ', c ∉ E := by
    intro μ' E hE h
    have := subset_of_mem_excitedDiagrams hE h
    rw [cells_removeCorner hr] at this
    simp [hc] at this
  -- the diagrams containing the corner
  have hsplit : ∑ E ∈ (excitedDiagrams ν μ).filter (fun E => c ∈ E),
      ∏ x ∈ E, cellWeight ν y x =
      (y (rowPos ν r - 1 + 1) - y (rowPos ν r - 1)) *
        ∑ q ∈ corRows μ (rowPos ν r - 1),
          exSum (removeCorner ν r) (removeCorner μ q) (swapAt y (rowPos ν r - 1)) := by
    rcases (corRows μ (rowPos ν r - 1)).eq_empty_or_nonempty with h | ⟨q, hq⟩
    · rw [h, sum_empty, mul_zero]
      refine sum_eq_zero fun E hE => ?_
      rw [mem_filter] at hE
      obtain ⟨q, hq, -⟩ := exists_corRows_of_mem hr hE.1 hE.2
      rw [h] at hq
      exact absurd hq (notMem_empty q)
    · have hsing : corRows μ (rowPos ν r - 1) = {q} :=
        eq_singleton_iff_unique_mem.2 ⟨hq, fun q' hq' => eq_of_mem_corRows hq' hq⟩
      have himg : (excitedDiagrams ν μ).filter (fun E => c ∈ E) =
          (excitedDiagrams (removeCorner ν r) (removeCorner μ q)).image (insert c) := by
        ext E
        rw [mem_filter, mem_image]
        constructor
        · rintro ⟨hE, hcE⟩
          obtain ⟨q', hq', hE'⟩ := exists_corRows_of_mem hr hE hcE
          rw [eq_of_mem_corRows hq' hq] at hE'
          exact ⟨E.erase c, hE', insert_erase hcE⟩
        · rintro ⟨E', hE', rfl⟩
          exact ⟨insert_mem_of_corRows hr hq hE', mem_insert_self _ _⟩
      rw [hsing, sum_singleton, himg, sum_image, exSum, mul_sum]
      · refine sum_congr rfl fun E hE => ?_
        rw [prod_insert (hnot _ E hE), hc, cellWeight_corner hr]
        congr 1
        exact prod_congr rfl fun x _ => (cellWeight_removeCorner hr y x).symm
      · intro E₁ h₁ E₂ h₂ h
        rw [← erase_insert (hnot _ E₁ h₁), h, erase_insert (hnot _ E₂ h₂)]
  rw [exSum, ← sum_filter_add_sum_filter_not (excitedDiagrams ν μ) (fun E => c ∈ E), hsplit,
    add_comm, ← excitedDiagrams_removeCorner hr, exSum]
  congr 1
  exact sum_congr rfl fun E _ => prod_congr rfl fun x _ => (cellWeight_removeCorner hr y x).symm

end CornerRec

/-! ### Covers of `μ` and corners of a given content -/

section CornerCombinatorics

variable {μ : YoungDiagram}

theorem mem_corRows_addCorner {t : ℕ} (ht : IsAddableRow μ t) {p : ℤ} {q : ℕ} :
    q ∈ corRows (addCorner μ t) p ↔ (q = t ∧ rowPos μ t = p) ∨
      (q ≠ t ∧ q ∈ corRows μ p ∧ (t = q + 1 → μ.rowLen (q + 1) + 1 < μ.rowLen q)) := by
  rw [mem_corRows, mem_corRows]
  unfold IsRemovableRow rowPos
  have e1 := rowLen_addCorner ht q
  have e2 := rowLen_addCorner ht (q + 1)
  by_cases hq : q = t
  · subst hq
    have := rowLen_anti' μ q (q + 1)
    rw [ite_eq_left rfl] at e1
    rw [ite_eq_right (by omega)] at e2
    rw [e1, e2]
    push_cast
    omega
  · rw [ite_eq_right hq] at e1
    by_cases hq1 : q + 1 = t
    · rw [ite_eq_left hq1] at e2
      rw [e1, e2]
      subst hq1
      omega
    · rw [ite_eq_right hq1] at e2
      rw [e1, e2]
      omega

theorem isAddableRow_removeCorner_iff {q t : ℕ} (hrem : IsRemovableRow μ q) (htq : t ≠ q) :
    IsAddableRow (removeCorner μ q) t ↔
      IsAddableRow μ t ∧ (t = q + 1 → μ.rowLen (q + 1) + 1 < μ.rowLen q) := by
  unfold IsAddableRow
  have e1 := rowLen_removeCorner μ hrem t
  rw [ite_eq_right htq] at e1
  have hr : μ.rowLen (q + 1) < μ.rowLen q := hrem
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    exact ⟨fun _ => ⟨Or.inl rfl, fun h' => by omega⟩, fun _ => Or.inl rfl⟩
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e2 := rowLen_removeCorner μ hrem t'
    by_cases h2 : t' = q
    · subst h2
      rw [ite_eq_left rfl] at e2
      omega
    · rw [ite_eq_right h2] at e2
      omega

theorem corRows_addCorner_of_mem {p : ℤ} {q t : ℕ} (hq : q ∈ corRows μ p)
    (ht : IsAddableRow μ t) :
    corRows (addCorner μ t) p =
      ({q} : Finset ℕ).filter (fun _ => t ≠ q ∧ IsAddableRow (removeCorner μ q) t) := by
  obtain ⟨hrem, hcont⟩ := mem_corRows.1 hq
  ext q'
  rw [mem_corRows_addCorner ht, mem_filter, mem_singleton]
  have hcq : q' ∈ corRows μ p ↔ q' = q := ⟨fun h => eq_of_mem_corRows h hq, fun h => h ▸ hq⟩
  rw [hcq]
  have hr : μ.rowLen (q + 1) < μ.rowLen q := hrem
  have ht' := ht
  unfold IsAddableRow at ht'
  unfold rowPos at hcont
  have hnot : rowPos μ t ≠ p := by
    unfold rowPos
    have := rowLen_anti' μ t q
    have := rowLen_anti' μ (q + 1) t
    omega
  by_cases hq' : q' = q
  · subst hq'
    by_cases htq : t = q'
    · subst htq; simpa using hnot
    · rw [isAddableRow_removeCorner_iff hrem htq]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, -, h⟩)
        · exact absurd h.symm htq
        · exact ⟨rfl, htq, ht, h⟩
      · rintro ⟨-, -, -, h⟩
        exact Or.inr ⟨Ne.symm htq, rfl, h⟩
  · constructor
    · rintro (⟨rfl, h⟩ | ⟨-, h, -⟩)
      · exact absurd h hnot
      · exact absurd h hq'
    · rintro ⟨h, -⟩
      exact absurd h hq'

theorem corRows_addCorner_of_addable {p : ℤ} {q₀ t : ℕ} (hA : corRows μ p = ∅)
    (hq₀ : IsAddableRow μ q₀) (hp : rowPos μ q₀ = p) (ht : IsAddableRow μ t) :
    corRows (addCorner μ t) p = ({q₀} : Finset ℕ).filter (fun _ => t = q₀) := by
  ext q'
  rw [mem_corRows_addCorner ht, mem_filter, mem_singleton, hA]
  simp only [notMem_empty, false_and, and_false, or_false]
  have := (rowPos_injective μ).eq_iff (a := t) (b := q₀)
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨(this.1 (h.trans hp.symm)).symm ▸ rfl, this.1 (h.trans hp.symm)⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, hp⟩

theorem corRows_addCorner_of_none {p : ℤ} {t : ℕ} (hA : corRows μ p = ∅)
    (hB : ∀ q₀, IsAddableRow μ q₀ → rowPos μ q₀ ≠ p) (ht : IsAddableRow μ t) :
    corRows (addCorner μ t) p = ∅ := by
  ext q'
  rw [mem_corRows_addCorner ht, hA]
  simp only [notMem_empty, false_and, and_false, or_false, iff_false, not_and]
  exact fun _ h => hB t ht h

theorem addRows_removeCorner {q : ℕ} (hrem : IsRemovableRow μ q) :
    addRows (removeCorner μ q) =
      insert q ((addRows μ).filter (fun t => t ≠ q ∧ IsAddableRow (removeCorner μ q) t)) := by
  ext t
  rw [mem_insert, mem_filter, mem_addRows, mem_addRows]
  constructor
  · intro h
    by_cases htq : t = q
    · exact Or.inl htq
    · exact Or.inr ⟨((isAddableRow_removeCorner_iff hrem htq).1 h).1, htq, h⟩
  · rintro (rfl | ⟨-, -, h⟩)
    · exact isAddableRow_removeCorner hrem
    · exact h

theorem removeCorner_addCorner_comm {q t : ℕ} (hrem : IsRemovableRow μ q)
    (ht : IsAddableRow μ t) (hcond : t ≠ q ∧ IsAddableRow (removeCorner μ q) t) :
    removeCorner (addCorner μ t) q = addCorner (removeCorner μ q) t := by
  obtain ⟨htq, ht'⟩ := hcond
  have hcond' := (isAddableRow_removeCorner_iff hrem htq).1 ht'
  have hrem' : IsRemovableRow (addCorner μ t) q := by
    have hr : μ.rowLen (q + 1) < μ.rowLen q := hrem
    unfold IsRemovableRow
    have e1 := rowLen_addCorner ht q
    have e2 := rowLen_addCorner ht (q + 1)
    rw [ite_eq_right (Ne.symm htq)] at e1
    rw [e1]
    by_cases h : q + 1 = t
    · rw [ite_eq_left h] at e2; rw [e2]; have := hcond'.2 h.symm; rw [← h]; omega
    · rw [ite_eq_right h] at e2; rw [e2]; exact hr
  refine YoungAux.ext_rowLen fun i => ?_
  rw [rowLen_removeCorner _ hrem', rowLen_addCorner ht, rowLen_addCorner ht,
    rowLen_addCorner ht', rowLen_removeCorner μ hrem, rowLen_removeCorner μ hrem]
  by_cases hi : i = q
  · subst hi; simp [Ne.symm htq]
  · by_cases hit : i = t
    · subst hit; simp [hi]
    · simp [hi, hit]

end CornerCombinatorics

/-! ### The Chevalley recurrence for weighted excited diagrams -/

section Chevalley

/-- `∑_i (y(ν_i - i) - y(μ_i - i))`, the difference of the boundary linear forms of `ν` and `μ`. -/
noncomputable def bdryDiff (ν μ : YoungDiagram) (y : ℤ → ℝ) : ℝ :=
  ∑ i ∈ range (ν.colLen 0 + μ.colLen 0), (y (rowPos ν i) - y (rowPos μ i))

theorem rowPos_of_colLen_le (μ : YoungDiagram) {i : ℕ} (h : μ.colLen 0 ≤ i) :
    rowPos μ i = -i := by
  unfold rowPos
  rw [(YoungAux.rowLen_eq_zero_iff μ i).2 h]
  simp

theorem bdryDiff_eq (ν μ : YoungDiagram) (y : ℤ → ℝ) {M : ℕ} (hν : ν.colLen 0 ≤ M)
    (hμ : μ.colLen 0 ≤ M) :
    bdryDiff ν μ y = ∑ i ∈ range M, (y (rowPos ν i) - y (rowPos μ i)) := by
  have key : ∀ M₁ M₂, M₁ ≤ M₂ → ν.colLen 0 ≤ M₁ → μ.colLen 0 ≤ M₁ →
      ∑ i ∈ range M₁, (y (rowPos ν i) - y (rowPos μ i)) =
        ∑ i ∈ range M₂, (y (rowPos ν i) - y (rowPos μ i)) := by
    intro M₁ M₂ h12 h1 h2
    refine sum_subset (range_subset_range.2 h12) fun i _ hi => ?_
    rw [mem_range, not_lt] at hi
    rw [rowPos_of_colLen_le ν (by omega), rowPos_of_colLen_le μ (by omega), sub_self]
  unfold bdryDiff
  rcases le_total M (ν.colLen 0 + μ.colLen 0) with h | h
  · exact (key _ _ h hν hμ).symm
  · exact key _ _ h (by omega) (by omega)

theorem bdryDiff_self (ν : YoungDiagram) (y : ℤ → ℝ) : bdryDiff ν ν y = 0 := by
  simp [bdryDiff]

theorem rowPos_removeCorner_of_ne {μ : YoungDiagram} {q i : ℕ} (hrem : IsRemovableRow μ q)
    (hi : i ≠ q) : rowPos (removeCorner μ q) i = rowPos μ i := by
  unfold rowPos
  rw [rowLen_removeCorner μ hrem, ite_eq_right hi]

theorem rowPos_removeCorner_self {μ : YoungDiagram} {q : ℕ} (hrem : IsRemovableRow μ q) :
    rowPos (removeCorner μ q) q = rowPos μ q - 1 := by
  have hr : μ.rowLen (q + 1) < μ.rowLen q := hrem
  unfold rowPos
  rw [rowLen_removeCorner μ hrem, ite_eq_left rfl]
  omega

theorem swapAt_left (y : ℤ → ℝ) (p : ℤ) : swapAt y p p = y (p + 1) := by
  simp [swapAt]

theorem swapAt_right (y : ℤ → ℝ) (p : ℤ) : swapAt y p (p + 1) = y p := by
  simp [swapAt]

theorem swapAt_of_ne (y : ℤ → ℝ) {p v : ℤ} (h1 : v ≠ p) (h2 : v ≠ p + 1) :
    swapAt y p v = y v := by
  simp [swapAt, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **The Chevalley recurrence** for weighted excited diagrams (the equivariant Chevalley formula
of Ikeda–Naruse in the Grassmannian case):
`(∑_i (y(ν_i - i) - y(μ_i - i))) ∑_{E ∈ 𝓔(ν, μ)} wt(E) = ∑_{μ ⋖ μ⁺} ∑_{E ∈ 𝓔(ν, μ⁺)} wt(E)`.
The proof is by induction on `|ν|` through the corner recursion `exSum_eq_rec`. -/
theorem bdryDiff_mul_exSum (ν μ : YoungDiagram) (y : ℤ → ℝ) :
    bdryDiff ν μ y * exSum ν μ y = ∑ t ∈ addRows μ, exSum ν (addCorner μ t) y := by
  induction h : ν.card using Nat.strong_induction_on generalizing ν μ y with
  | _ n ih =>
  by_cases hle : μ ≤ ν
  swap
  · rw [exSum_of_not_le hle, mul_zero]
    exact (sum_eq_zero fun t _ =>
      exSum_of_not_le (fun h' => hle ((le_addCorner μ t).trans h')) y).symm
  by_cases heq : μ = ν
  · subst heq
    rw [bdryDiff_self, zero_mul]
    refine (sum_eq_zero fun t ht => exSum_of_not_le (fun h' => ?_) y).symm
    have := card_le_card (YoungDiagram.cells_subset_iff.2 h')
    rw [← YoungDiagram.card, ← YoungDiagram.card, card_addCorner (mem_addRows.1 ht)] at this
    omega
  -- the corner at the bottom of the first column
  have hpos : 0 < ν.colLen 0 := by
    by_contra h0
    refine heq (le_antisymm hle ?_)
    rw [YoungAux.eq_bot_of_colLen_eq_zero (by omega : ν.colLen 0 = 0)]
    exact bot_le
  obtain ⟨r, hrdef⟩ : ∃ r, r + 1 = ν.colLen 0 := ⟨ν.colLen 0 - 1, by omega⟩
  have hr : IsRemovableRow ν r := by
    unfold IsRemovableRow
    have h1 := (YoungAux.rowLen_eq_zero_iff ν (r + 1)).2 (by omega)
    have h2 : ν.rowLen r ≠ 0 := fun h0 => by
      have := (YoungAux.rowLen_eq_zero_iff ν r).1 h0; omega
    omega
  obtain ⟨p, hp⟩ : ∃ p, rowPos ν r - 1 = p := ⟨_, rfl⟩
  have ihν' : ∀ μ' y', bdryDiff (removeCorner ν r) μ' y' * exSum (removeCorner ν r) μ' y' =
      ∑ t ∈ addRows μ', exSum (removeCorner ν r) (addCorner μ' t) y' := fun μ' y' =>
    ih _ (h ▸ by have := card_removeCorner hr; omega) _ μ' y' rfl
  have hR : ∀ μ', exSum ν μ' y = exSum (removeCorner ν r) μ' (swapAt y p) +
      (y (p + 1) - y p) * ∑ q ∈ corRows μ' p,
        exSum (removeCorner ν r) (removeCorner μ' q) (swapAt y p) := by
    subst hp; exact fun μ' => exSum_eq_rec hr μ' y
  have hswapν : ∀ i, swapAt y p (rowPos (removeCorner ν r) i) = y (rowPos ν i) := by
    subst hp; intro i; simp only [swapAt]; rw [swap_rowPos_removeCorner hr]
  rw [hR μ, sum_congr rfl fun t _ => hR (addCorner μ t), sum_add_distrib, ← mul_sum]
  have hμM : μ.colLen 0 ≤ ν.colLen 0 + 1 := by have := colLen_le_of_le hle; omega
  have hνM : ν.colLen 0 ≤ ν.colLen 0 + 1 := by omega
  have hν'M : (removeCorner ν r).colLen 0 ≤ ν.colLen 0 + 1 := by
    have := colLen_le_of_le (removeCorner_le ν r); omega
  have IH1 := ihν' μ (swapAt y p)
  rcases (corRows μ p).eq_empty_or_nonempty with hA | ⟨q, hq⟩
  swap
  · -- `μ` has a corner of content `p`, in row `q`
    obtain ⟨hrem, hcont⟩ := mem_corRows.1 hq
    have hsing : corRows μ p = {q} :=
      eq_singleton_iff_unique_mem.2 ⟨hq, fun q' hq' => eq_of_mem_corRows hq' hq⟩
    have hμqM : (removeCorner μ q).colLen 0 ≤ ν.colLen 0 + 1 :=
      (colLen_le_of_le (removeCorner_le μ q)).trans hμM
    have hswapμ : ∀ i, swapAt y p (rowPos (removeCorner μ q) i) = y (rowPos μ i) := by
      intro i
      have := swap_rowPos_removeCorner hrem i
      rw [hcont] at this
      simp only [swapAt, this]
    have hK1 : bdryDiff ν μ y = bdryDiff (removeCorner ν r) (removeCorner μ q) (swapAt y p) := by
      rw [bdryDiff_eq _ _ _ hνM hμM, bdryDiff_eq _ _ _ hν'M hμqM]
      exact sum_congr rfl fun i _ => by rw [hswapν, hswapμ]
    have hK2 : bdryDiff (removeCorner ν r) μ (swapAt y p) -
        bdryDiff (removeCorner ν r) (removeCorner μ q) (swapAt y p) = y (p + 1) - y p := by
      rw [bdryDiff_eq _ _ _ hν'M hμM, bdryDiff_eq _ _ _ hν'M hμqM, ← sum_sub_distrib]
      rw [sum_eq_single q (fun i _ hiq => ?_) (fun hq' => ?_)]
      · rw [rowPos_removeCorner_self hrem, hcont, show rowPos μ q = p + 1 by omega,
          swapAt_left, swapAt_right]
        ring
      · rw [rowPos_removeCorner_of_ne hrem hiq]; ring
      · exact absurd (mem_range.2 (by have := hrem.lt_colLen; omega)) hq'
    have hcomb : ∑ t ∈ addRows (removeCorner μ q),
          exSum (removeCorner ν r) (addCorner (removeCorner μ q) t) (swapAt y p) =
        exSum (removeCorner ν r) μ (swapAt y p) + ∑ t ∈ addRows μ, ∑ q' ∈ corRows (addCorner μ t) p,
          exSum (removeCorner ν r) (removeCorner (addCorner μ t) q') (swapAt y p) := by
      rw [addRows_removeCorner hrem, sum_insert (by simp), addCorner_removeCorner hrem, sum_filter]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      rw [corRows_addCorner_of_mem hq (mem_addRows.1 ht), sum_filter, sum_singleton]
      split_ifs with hc
      · rw [removeCorner_addCorner_comm hrem (mem_addRows.1 ht) hc]
      · rfl
    have IH2 := ihν' (removeCorner μ q) (swapAt y p)
    rw [hcomb] at IH2
    rw [hsing, sum_singleton, hK1]
    rw [show bdryDiff (removeCorner ν r) μ (swapAt y p) =
      bdryDiff (removeCorner ν r) (removeCorner μ q) (swapAt y p) + (y (p + 1) - y p) by
        linarith] at IH1
    linear_combination IH1 + (y (p + 1) - y p) * IH2
  rcases em (∃ q₀, IsAddableRow μ q₀ ∧ rowPos μ q₀ = p) with ⟨q₀, hq₀, hp₀⟩ | hB
  · -- `μ` has an addable cell of content `p`, in row `q₀`
    have hK : bdryDiff ν μ y - bdryDiff (removeCorner ν r) μ (swapAt y p) = y (p + 1) - y p := by
      rw [bdryDiff_eq _ _ _ hνM hμM, bdryDiff_eq _ _ _ hν'M hμM, ← sum_sub_distrib]
      rw [sum_eq_single q₀ (fun i _ hi => ?_) (fun hq => ?_)]
      · rw [hswapν, hp₀, swapAt_left]; ring
      · have h1 : rowPos μ i ≠ p := fun h' => hi (rowPos_injective μ (h'.trans hp₀.symm))
        have h2 : rowPos μ i ≠ p + 1 := by
          intro h'
          rw [← hp₀] at h'
          unfold rowPos at h'
          unfold IsAddableRow at hq₀
          have := rowLen_anti' μ i q₀
          have := rowLen_anti' μ q₀ i
          have := rowLen_anti' μ (q₀ - 1) i
          have := rowLen_anti' μ i (q₀ - 1)
          omega
        rw [hswapν, swapAt_of_ne y h1 h2]; ring
      · exact absurd (mem_range.2 (by
          have := isAddableRow_of_lt_colLen_succ hq₀; have := colLen_le_of_le hle; omega)) hq
    have hcomb : ∑ t ∈ addRows μ, ∑ q' ∈ corRows (addCorner μ t) p,
        exSum (removeCorner ν r) (removeCorner (addCorner μ t) q') (swapAt y p) =
          exSum (removeCorner ν r) μ (swapAt y p) := by
      rw [sum_congr rfl fun t ht => by
        rw [corRows_addCorner_of_addable hA hq₀ hp₀ (mem_addRows.1 ht), sum_filter,
          sum_singleton]]
      rw [sum_ite_eq' (addRows μ) q₀, ite_eq_left (mem_addRows.2 hq₀),
        removeCorner_addCorner hq₀]
    rw [hA, sum_empty, mul_zero, add_zero, hcomb,
      show bdryDiff ν μ y = bdryDiff (removeCorner ν r) μ (swapAt y p) + (y (p + 1) - y p) by
        linarith]
    linear_combination IH1
  · -- neither
    push Not at hB
    have hK : bdryDiff ν μ y - bdryDiff (removeCorner ν r) μ (swapAt y p) = 0 := by
      rw [bdryDiff_eq _ _ _ hνM hμM, bdryDiff_eq _ _ _ hν'M hμM, ← sum_sub_distrib]
      have hterm : ∀ i, (y (rowPos ν i) - y (rowPos μ i)) -
          (swapAt y p (rowPos (removeCorner ν r) i) - swapAt y p (rowPos μ i)) =
            swapAt y p (rowPos μ i) - y (rowPos μ i) := fun i => by rw [hswapν]; ring
      rw [sum_congr rfl fun i _ => hterm i]
      by_cases hP : ∃ i ∈ range (ν.colLen 0 + 1), rowPos μ i = p + 1
      · obtain ⟨i₀, hi₀, hv⟩ := hP
        have hnr : ¬IsRemovableRow μ i₀ := fun hrem => by
          have := mem_corRows.2 ⟨hrem, (by omega : rowPos μ i₀ - 1 = p)⟩
          rw [hA] at this
          exact notMem_empty _ this
        have hv1 : rowPos μ (i₀ + 1) = p := by
          unfold IsRemovableRow at hnr
          unfold rowPos at hv ⊢
          have := rowLen_anti' μ i₀ (i₀ + 1)
          omega
        have hi₁ : i₀ + 1 ∈ range (ν.colLen 0 + 1) := by
          rw [mem_range] at hi₀ ⊢
          by_contra hc
          have := colLen_le_of_le hle
          have h1 := rowPos_of_colLen_le μ (show μ.colLen 0 ≤ i₀ by omega)
          have hνr : 0 < ν.rowLen r := by
            have : ν.rowLen (r + 1) < ν.rowLen r := hr; omega
          unfold rowPos at hp
          omega
        rw [sum_eq_add_of_mem i₀ (i₀ + 1) hi₀ hi₁ (by omega) (fun i _ hi => ?_)]
        · rw [hv, hv1, swapAt_left, swapAt_right]; ring
        · have h1 : rowPos μ i ≠ p + 1 := fun h' =>
            hi.1 (rowPos_injective μ (h'.trans hv.symm))
          have h2 : rowPos μ i ≠ p := fun h' =>
            hi.2 (rowPos_injective μ (h'.trans hv1.symm))
          rw [swapAt_of_ne y h2 h1, sub_self]
      · push Not at hP
        refine sum_eq_zero fun i hi => ?_
        have h1 : rowPos μ i ≠ p + 1 := hP i hi
        have h2 : rowPos μ i ≠ p := by
          intro hv
          have hna : ¬IsAddableRow μ i := fun ha => hB i ha hv
          unfold IsAddableRow at hna
          push Not at hna
          have : rowPos μ (i - 1) = p + 1 := by
            unfold rowPos at hv ⊢
            have := rowLen_anti' μ (i - 1) i
            omega
          exact hP (i - 1) (mem_range.2 (by rw [mem_range] at hi; omega)) this
        rw [swapAt_of_ne y h2 h1, sub_self]
    have hz : ∑ t ∈ addRows μ, ∑ q' ∈ corRows (addCorner μ t) p,
        exSum (removeCorner ν r) (removeCorner (addCorner μ t) q') (swapAt y p) = 0 :=
      sum_eq_zero fun t ht => by rw [corRows_addCorner_of_none hA hB (mem_addRows.1 ht), sum_empty]
    rw [hA, sum_empty, mul_zero, add_zero, hz, mul_zero, add_zero, show bdryDiff ν μ y =
        bdryDiff (removeCorner ν r) μ (swapAt y p) by linarith]
    exact IH1

end Chevalley

/-! ### Naruse's formula -/

section NaruseFormula

theorem cellWeight_intCast (ν : YoungDiagram) {x : ℕ × ℕ} (hx : x ∈ ν.cells) :
    cellWeight ν (fun z : ℤ => (z : ℝ)) x = hookLength ν x := by
  rw [YoungDiagram.mem_cells] at hx
  have h1 := ν.mem_iff_lt_rowLen.1 hx
  have h2 := ν.mem_iff_lt_colLen.1 hx
  have key : ((hookLength ν x : ℕ) : ℤ) = rowPos ν x.1 - colPos ν x.2 := by
    unfold hookLength rowPos colPos
    omega
  unfold cellWeight
  simp only
  exact_mod_cast key.symm

theorem bdryDiff_intCast (ν μ : YoungDiagram) :
    bdryDiff ν μ (fun z : ℤ => (z : ℝ)) = (ν.card : ℝ) - μ.card := by
  unfold bdryDiff rowPos
  rw [YoungAux.card_eq_sum_rowLen ν (m := ν.colLen 0 + μ.colLen 0) (by omega),
    YoungAux.card_eq_sum_rowLen μ (m := ν.colLen 0 + μ.colLen 0) (by omega)]
  push_cast
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem exSum_intCast (ν μ : YoungDiagram) :
    exSum ν μ (fun z : ℤ => (z : ℝ)) =
      ∑ E ∈ excitedDiagrams ν μ, ∏ u ∈ E, (hookLength ν u : ℝ) :=
  sum_congr rfl fun _ hE => prod_congr rfl fun _ hx =>
    cellWeight_intCast ν (subset_of_mem_excitedDiagrams hE hx)

/-- **The hook-length Chevalley recurrence**: with `N = |ν|`, `k = |μ|` and
`S(μ) = ∑_{E ∈ 𝓔(ν, μ)} ∏_{u ∈ E} h_ν(u)`, we have `(N - k) S(μ) = ∑_{μ ⋖ μ⁺} S(μ⁺)`. -/
theorem card_sub_mul_sum_excitedDiagrams (ν μ : YoungDiagram) :
    ((ν.card : ℝ) - μ.card) * ∑ E ∈ excitedDiagrams ν μ, ∏ u ∈ E, (hookLength ν u : ℝ) =
      ∑ t ∈ addRows μ, ∑ E ∈ excitedDiagrams ν (addCorner μ t),
        ∏ u ∈ E, (hookLength ν u : ℝ) := by
  have := bdryDiff_mul_exSum ν μ (fun z : ℤ => (z : ℝ))
  rw [bdryDiff_intCast, exSum_intCast] at this
  rw [this]
  exact sum_congr rfl fun t _ => exSum_intCast ν _

/-- Naruse's formula in multiplicative form:
`(∑_{E ∈ 𝓔(ν, μ)} ∏_{u ∈ E} h_ν(u)) f^ν = f^{ν/μ} N^{\underline k}`, for all `μ`. -/
theorem sum_excitedDiagrams_mul_sytCount (ν μ : YoungDiagram) :
    (∑ E ∈ excitedDiagrams ν μ, ∏ u ∈ E, (hookLength ν u : ℝ)) * (sytCount ν : ℝ) =
      (skewSYTCount ν μ : ℝ) * (ν.card.descFactorial μ.card : ℝ) := by
  induction h : ν.card - μ.card using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
  by_cases hle : μ ≤ ν
  swap
  · rw [excitedDiagrams_eq_empty hle, skewSYTCount_of_not_le hle]
    simp
  by_cases heq : μ = ν
  · subst heq
    rw [excitedDiagrams_self, sum_singleton, skewSYTCount_self, Nat.descFactorial_self]
    have := sytCount_mul_prod_hookLength μ
    rw [mul_comm] at this
    exact_mod_cast this.trans (one_mul _).symm
  have hk : μ.card < ν.card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨YoungDiagram.cells_subset_iff.2 hle, fun hc => heq (YoungDiagram.ext hc)⟩)
  have hNk : ((ν.card : ℝ) - μ.card) ≠ 0 := by
    have : (μ.card : ℝ) < ν.card := by exact_mod_cast hk
    linarith
  have hfirst : (skewSYTCount ν μ : ℝ) = ∑ t ∈ addRows μ, (skewSYTCount ν (addCorner μ t) : ℝ) := by
    rw [skewSYTCount_eq_first, ite_eq_right heq, zero_add, Nat.cast_sum]
  have hterm : ∀ t ∈ addRows μ,
      (∑ E ∈ excitedDiagrams ν (addCorner μ t), ∏ u ∈ E, (hookLength ν u : ℝ)) *
          (sytCount ν : ℝ) =
        (skewSYTCount ν (addCorner μ t) : ℝ) * (ν.card.descFactorial (μ.card + 1) : ℝ) := by
    intro t ht
    rw [← card_addCorner (mem_addRows.1 ht)]
    exact ih _ (by rw [card_addCorner (mem_addRows.1 ht)]; omega) _ rfl
  apply mul_left_cancel₀ hNk
  calc ((ν.card : ℝ) - μ.card) *
        ((∑ E ∈ excitedDiagrams ν μ, ∏ u ∈ E, (hookLength ν u : ℝ)) * (sytCount ν : ℝ))
      = ∑ t ∈ addRows μ, (∑ E ∈ excitedDiagrams ν (addCorner μ t),
          ∏ u ∈ E, (hookLength ν u : ℝ)) * (sytCount ν : ℝ) := by
        rw [← sum_mul, ← card_sub_mul_sum_excitedDiagrams]; ring
    _ = ∑ t ∈ addRows μ,
          (skewSYTCount ν (addCorner μ t) : ℝ) * (ν.card.descFactorial (μ.card + 1) : ℝ) :=
        sum_congr rfl hterm
    _ = ((ν.card : ℝ) - μ.card) *
          ((skewSYTCount ν μ : ℝ) * (ν.card.descFactorial μ.card : ℝ)) := by
        rw [← sum_mul, ← hfirst, Nat.descFactorial_succ, Nat.cast_mul,
          Nat.cast_sub hk.le]
        ring

/-- **Naruse's skew hook length formula** ([MPP 2018, Theorem 1.2]): for `μ ≤ ν`,
`f^{ν/μ} / f^ν = (N^{\underline k})⁻¹ ∑_{E ∈ 𝓔(ν, μ)} ∏_{u ∈ E} h_ν(u)`. -/
theorem naruseFormula_of_le {ν μ : YoungDiagram} (h : μ ≤ ν) : NaruseFormula ν μ := by
  have hkN : μ.card ≤ ν.card := card_le_card (YoungDiagram.cells_subset_iff.2 h)
  have hf : (sytCount ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sytCount_pos ν).ne'
  have hD : (ν.card.descFactorial μ.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hkN).ne'
  have key := sum_excitedDiagrams_mul_sytCount ν μ
  unfold NaruseFormula
  rw [div_eq_iff hf, inv_mul_eq_div, div_mul_eq_mul_div, eq_div_iff hD, key]

/-- **Stairs-slicing skew-dimension bound**, unconditionally:
if `ν_1 ≤ W`, `ν'_1 ≤ H`, the Durfee rank of `ν` is at most `δ`, and `μ ≤ ν` with
`1 ≤ k = |μ|`, then
`f^{ν/μ} / f^ν ≤ (N^k / N^{\underline k}) ((e (W + H - 1) / N) (1 + 2 δ / √k))^k`. -/
theorem skewSYTCount_div_le {ν μ : YoungDiagram} {W H δ : ℕ}
    (hN : 1 ≤ ν.card) (hW : ν.rowLen 0 ≤ W) (hH : ν.colLen 0 ≤ H) (hδ : durfeeRank ν ≤ δ)
    (hμ : μ ≤ ν) (hk : 1 ≤ μ.card) :
    (skewSYTCount ν μ : ℝ) / (sytCount ν : ℝ) ≤
      ((ν.card : ℝ) ^ μ.card / (ν.card.descFactorial μ.card : ℝ)) *
        (((Real.exp 1 * ((W + H - 1 : ℕ) : ℝ) / (ν.card : ℝ)) *
          (1 + 2 * (δ : ℝ) / Real.sqrt (μ.card : ℝ))) ^ μ.card) :=
  skewSYTCount_div_le_of_naruseFormula hN hW hH hδ hμ hk
    (card_le_card (YoungDiagram.cells_subset_iff.2 hμ)) (naruseFormula_of_le hμ)

end NaruseFormula

end Lieb
