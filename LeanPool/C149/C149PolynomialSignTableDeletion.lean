/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialSignTableExistence

/-! Restriction of polynomial sign tables to retained ordered roots. -/

@[expose] public section

namespace C149.PolynomialSignTable

open Polynomial

/-- The old cell immediately before the right retained boundary; the last cell
is used when the retained cell has no right boundary. -/
def liftCell {n k : ℕ} (e : Fin n ↪o Fin k) (j : Fin (n + 1)) : Fin (k + 1) :=
  if h : j.val < n then ⟨(e ⟨j.val, h⟩).val, Nat.lt_succ_of_lt (e ⟨j.val, h⟩).isLt⟩
  else ⟨k, Nat.lt_succ_self k⟩

lemma cell_lift_subset {n k : ℕ} (e : Fin n ↪o Fin k) (roots : Fin k → ℝ)
    {j : Fin (n + 1)} {t : ℝ} (ht : Cell roots (liftCell e j) t) :
    Cell (roots ∘ e) j t := by
  constructor
  · intro i hi
    apply ht.1 (e i)
    by_cases hj : j.val < n
    · simp only [liftCell, dite_eq_left hj]
      exact e.strictMono (show i < ⟨j.val, hj⟩ from hi)
    · simp only [liftCell, dite_eq_right hj]
      exact (e i).isLt
  · intro i hi
    apply ht.2 (e i)
    have hj : j.val < n := lt_of_le_of_lt hi i.isLt
    simp only [liftCell, dite_eq_left hj]
    exact e.monotone (show (⟨j.val, hj⟩ : Fin n) ≤ i from hi)

/-- Both original augmented rows are retained at the selected prefix boundaries.
The prefix cells are equal after all auxiliary-only boundaries are removed. -/
theorem prefix_alignment {ps qs aux aux' : List ℝ[X]}
    (h : SameTable (ps ++ aux) (qs ++ aux')) (hlen : ps.length = qs.length) :
    ∃ (n : ℕ) (r s : Fin n → ℝ), StrictMono r ∧ StrictMono s ∧
      (∀ t, HasRoot ps t ↔ ∃ i, r i = t) ∧
      (∀ t, HasRoot qs t ↔ ∃ i, s i = t) ∧
      (∀ i, row (ps ++ aux) (r i) = row (qs ++ aux') (s i)) ∧
      (∀ j t u, Cell r j t → Cell s j u → row ps t = row qs u) := by
  classical
  have hz := zero_flags_of_row_transfer hlen (prefix_row_transfer h hlen)
    (fun u => by
      obtain ⟨t, ht⟩ := prefix_row_transfer h.symm hlen.symm u
      exact ⟨t, ht.symm⟩)
  rcases h with ⟨T, ⟨r, hr, hrr, hrp, hrc⟩, ⟨s, hs, hsr, hsp, hsc⟩⟩
  have hpoint (i : Fin T.k) : row (ps ++ aux) (r i) = row (qs ++ aux') (s i) :=
    (hrp i).trans (hsp i).symm
  have hret (i : Fin T.k) : HasRoot ps (r i) ↔ HasRoot qs (s i) :=
    hasRoot_iff_of_rows hz (prefix_row_eq hlen (hpoint i))
  let retained : Finset (Fin T.k) := Finset.univ.filter (fun i => HasRoot ps (r i))
  let e : Fin retained.card ↪o Fin T.k := retained.orderEmbOfFin rfl
  have he_mem (i : Fin retained.card) : HasRoot ps (r (e i)) := by
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem retained rfl i)).2
  have he_range {i : Fin T.k} (hi : HasRoot ps (r i)) : ∃ j, e j = i := by
    have himem : i ∈ retained := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hrange := Finset.range_orderEmbOfFin retained rfl
    have : i ∈ Set.range e := by rw [hrange]; exact himem
    exact this
  have hpr : ∀ t, HasRoot ps t ↔ ∃ i, (r ∘ e) i = t := by
    intro t
    constructor
    · intro ht
      have htfull : HasRoot (ps ++ aux) t := by
        rcases ht with ⟨p, hp, hp0, hpt⟩
        exact ⟨p, List.mem_append_left aux hp, hp0, hpt⟩
      obtain ⟨i, hi⟩ := (hrr t).mp htfull
      obtain ⟨j, hj⟩ := he_range (hi.symm ▸ ht)
      exact ⟨j, by simpa [Function.comp_def, hj] using hi⟩
    · rintro ⟨i, rfl⟩
      exact he_mem i
  have hqs : ∀ t, HasRoot qs t ↔ ∃ i, (s ∘ e) i = t := by
    intro t
    constructor
    · intro ht
      have htfull : HasRoot (qs ++ aux') t := by
        rcases ht with ⟨p, hp, hp0, hpt⟩
        exact ⟨p, List.mem_append_left aux' hp, hp0, hpt⟩
      obtain ⟨i, hi⟩ := (hsr t).mp htfull
      obtain ⟨j, hj⟩ := he_range ((hret i).mpr (hi.symm ▸ ht))
      exact ⟨j, by simpa [Function.comp_def, hj] using hi⟩
    · rintro ⟨i, rfl⟩
      exact (hret (e i)).mp (he_mem i)
  refine ⟨retained.card, r ∘ e, s ∘ e, hr.comp e.strictMono, hs.comp e.strictMono,
    hpr, hqs, fun i => hpoint (e i), ?_⟩
  intro j t u ht hu
  obtain ⟨v, hv⟩ := cell_nonempty hr (liftCell e j)
  obtain ⟨w, hw⟩ := cell_nonempty hs (liftCell e j)
  have htv : row ps t = row ps v := row_eq_on_cell hpr ht (cell_lift_subset e r hv)
  have huw : row qs u = row qs w := row_eq_on_cell hqs hu (cell_lift_subset e s hw)
  exact htv.trans ((prefix_row_eq hlen ((hrc _ _ hv).trans (hsc _ _ hw).symm)).trans huw.symm)

/-- Erasing auxiliary coordinates also erases their otherwise spurious roots. -/
theorem SameTable.delete_aux {ps qs aux aux' : List ℝ[X]}
    (h : SameTable (ps ++ aux) (qs ++ aux')) (hlen : ps.length = qs.length) :
    SameTable ps qs := by
  classical
  obtain ⟨n, r, s, hr, hs, hpr, hqs, hp, hc⟩ := prefix_alignment h hlen
  let sample (j : Fin (n + 1)) : ℝ := Classical.choose (cell_nonempty hr j)
  have hsample (j : Fin (n + 1)) : Cell r j (sample j) :=
    Classical.choose_spec (cell_nonempty hr j)
  let T : Table := ⟨n, fun i => row ps (r i), fun j => row ps (sample j)⟩
  refine ⟨T, ⟨r, hr, hpr, fun _ => rfl, ?_⟩, ⟨s, hs, hqs, ?_, ?_⟩⟩
  · intro j t ht
    exact row_eq_on_cell hpr ht (hsample j)
  · intro i
    exact (prefix_row_eq hlen (hp i)).symm
  · intro j u hu
    exact (hc j (sample j) u (hsample j) hu).symm


end C149.PolynomialSignTable
