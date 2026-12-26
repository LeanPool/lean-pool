/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.IntermediateValue

/-! Concrete finite real polynomial sign tables. Zero polynomials contribute signs,
but never contribute boundaries. -/

@[expose] public section

namespace C149.PolynomialSignTable

open Polynomial

/-- The list of signs of the polynomials evaluated at one real point. -/
noncomputable abbrev row (ps : List ℝ[X]) (t : ℝ) : List SignType :=
  ps.map (fun p => SignType.sign (p.eval t))

/-- Sign rows at ordered roots and on the intervening open cells. -/
structure Table where
  /-- The number of roots recorded by the table. -/
  k : ℕ
  /-- The sign rows at the roots in increasing order. -/
  points : Fin k → List SignType
  /-- The sign rows on the open cells, including the two exterior cells. -/
  cells : Fin (k + 1) → List SignType

/-- Membership in the open cell at an index between consecutive roots. -/
def Cell {k : ℕ} (roots : Fin k → ℝ) (j : Fin (k + 1)) (t : ℝ) : Prop :=
  (∀ i : Fin k, i.val < j.val → roots i < t) ∧
  (∀ i : Fin k, j.val ≤ i.val → t < roots i)

/-- The point is a root of a nonzero polynomial in the list. -/
def HasRoot (ps : List ℝ[X]) (t : ℝ) : Prop :=
  ∃ p ∈ ps, p ≠ 0 ∧ p.eval t = 0

/-- The polynomials have the listed root rows and cell rows. -/
def Realizes (ps : List ℝ[X]) (T : Table) : Prop :=
  ∃ roots : Fin T.k → ℝ, StrictMono roots ∧
    (∀ t, HasRoot ps t ↔ ∃ j, roots j = t) ∧
    (∀ j, row ps (roots j) = T.points j) ∧
    (∀ j t, Cell roots j t → row ps t = T.cells j)

/-- Two polynomial lists realize a common sign table. -/
def SameTable (ps qs : List ℝ[X]) : Prop :=
  ∃ T, Realizes ps T ∧ Realizes qs T

lemma cell_ordConnected {k : ℕ} (roots : Fin k → ℝ) (j : Fin (k + 1)) :
    Set.OrdConnected {t | Cell roots j t} := by
  constructor
  intro x hx y hy z hz
  exact ⟨fun i hi => (hx.1 i hi).trans_le hz.1,
    fun i hi => hz.2.trans_lt (hy.2 i hi)⟩

lemma cell_nonempty {k : ℕ} {roots : Fin k → ℝ} (hm : StrictMono roots)
    (j : Fin (k + 1)) : ∃ t, Cell roots j t := by
  by_cases hj0 : j.val = 0
  · by_cases hk : 0 < k
    · refine ⟨roots ⟨0, hk⟩ - 1, ?_, ?_⟩
      · intro i hi
        omega
      · intro i hi
        have h := hm.monotone (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le i.val)
        linarith
    · refine ⟨0, ?_, ?_⟩ <;> intro i hi <;> omega
  · by_cases hjk : j.val < k
    · let l : Fin k := ⟨j.val - 1, by omega⟩
      let r : Fin k := ⟨j.val, hjk⟩
      have hlr : roots l < roots r := hm (by change j.val - 1 < j.val; omega)
      refine ⟨(roots l + roots r) / 2, ?_, ?_⟩
      · intro i hi
        have h := hm.monotone (show i ≤ l by change i.val ≤ j.val - 1; omega)
        linarith
      · intro i hi
        have h := hm.monotone (show r ≤ i by exact hi)
        linarith
    · let l : Fin k := ⟨k - 1, by omega⟩
      refine ⟨roots l + 1, ?_, ?_⟩
      · intro i hi
        have h := hm.monotone (show i ≤ l by change i.val ≤ k - 1; omega)
        linarith
      · intro i hi
        omega

lemma point_or_cell {k : ℕ} {roots : Fin k → ℝ} (hm : StrictMono roots) (t : ℝ) :
    (∃ i, roots i = t) ∨ ∃ j, Cell roots j t := by
  classical
  by_cases hroot : ∃ i, roots i = t
  · exact Or.inl hroot
  right
  let s : Finset (Fin k) := Finset.univ.filter (fun i => roots i < t)
  have hs : s.card ≤ k := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  refine ⟨⟨s.card, by omega⟩, ?_, ?_⟩
  · intro i hi
    change i.val < s.card at hi
    by_contra h
    have hti : t < roots i := lt_of_le_of_ne (le_of_not_gt h) (by
      intro he
      exact hroot ⟨i, he.symm⟩)
    have hsub : s ⊆ Finset.Iio i := by
      intro a ha
      have hat : roots a < t := (Finset.mem_filter.mp ha).2
      exact Finset.mem_Iio.mpr (hm.lt_iff_lt.mp (hat.trans hti))
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hc
    omega
  · intro i hi
    change s.card ≤ i.val at hi
    by_contra h
    have hit : roots i < t := lt_of_le_of_ne (le_of_not_gt h) (by
      intro he
      exact hroot ⟨i, he⟩)
    have hsub : Finset.Iic i ⊆ s := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hm.monotone (Finset.mem_Iic.mp ha)).trans_lt hit⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    omega

lemma cell_no_root {k : ℕ} {roots : Fin k → ℝ} {j : Fin (k + 1)} {t : ℝ}
    (ht : Cell roots j t) : ¬ ∃ i, roots i = t := by
  rintro ⟨i, hi⟩
  rcases lt_or_ge i.val j.val with hij | hij
  · exact (ht.1 i hij).ne hi
  · exact (ht.2 i hij).ne hi.symm

lemma SameTable.symm {ps qs : List ℝ[X]} (h : SameTable ps qs) : SameTable qs ps := by
  rcases h with ⟨T, hp, hq⟩
  exact ⟨T, hq, hp⟩

lemma SameTable.row_transfer {ps qs : List ℝ[X]} (h : SameTable ps qs) (t : ℝ) :
    ∃ u, row ps t = row qs u := by
  rcases h with ⟨T, ⟨r, hr, hrr, hrp, hrc⟩, ⟨s, hs, hsr, hsp, hsc⟩⟩
  rcases point_or_cell hr t with ⟨i, rfl⟩ | ⟨j, hj⟩
  · exact ⟨s i, (hrp i).trans (hsp i).symm⟩
  · obtain ⟨u, hu⟩ := cell_nonempty hs j
    exact ⟨u, (hrc j t hj).trans (hsc j u hu).symm⟩

lemma SameTable.exists_row_iff {ps qs : List ℝ[X]} (h : SameTable ps qs)
    (v : List SignType) : (∃ t, row ps t = v) ↔ ∃ t, row qs t = v := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu⟩ := h.row_transfer t
    exact ⟨u, hu.symm.trans ht⟩
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu⟩ := h.symm.row_transfer t
    exact ⟨u, hu.symm.trans ht⟩

lemma row_append (ps aux : List ℝ[X]) (t : ℝ) :
    row (ps ++ aux) t = row ps t ++ row aux t := List.map_append

lemma row_take (ps aux : List ℝ[X]) (t : ℝ) :
    (row (ps ++ aux) t).take ps.length = row ps t := by
  simp

lemma prefix_row_eq {ps qs aux aux' : List ℝ[X]} (hlen : ps.length = qs.length)
    {t u : ℝ} (h : row (ps ++ aux) t = row (qs ++ aux') u) : row ps t = row qs u := by
  have := congrArg (List.take ps.length) h
  simpa [row_append, hlen] using this

lemma prefix_row_transfer {ps qs aux aux' : List ℝ[X]}
    (h : SameTable (ps ++ aux) (qs ++ aux')) (hlen : ps.length = qs.length) (t : ℝ) :
    ∃ u, row ps t = row qs u := by
  obtain ⟨u, hu⟩ := h.row_transfer t
  exact ⟨u, prefix_row_eq hlen hu⟩

/-- Transfer of realized rows detects identically zero polynomial coordinates. -/
lemma zero_flags_of_row_transfer {ps qs : List ℝ[X]} (hlen : ps.length = qs.length)
    (hforward : ∀ t, ∃ u, row ps t = row qs u)
    (hback : ∀ u, ∃ t, row ps t = row qs u) :
    List.Forall₂ (fun p q : ℝ[X] => p = 0 ↔ q = 0) ps qs := by
  induction ps generalizing qs with
  | nil => simpa using hlen.symm
  | cons p ps ih =>
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      have hhead : p = 0 ↔ q = 0 := by
        constructor
        · intro hp
          apply Polynomial.funext
          intro u
          obtain ⟨t, ht⟩ := hback u
          have he : SignType.sign (p.eval t) = SignType.sign (q.eval u) :=
            (List.cons.inj ht).1
          simpa [hp] using (sign_eq_zero_iff.mp (he.symm.trans (by simp [hp])))
        · intro hq
          apply Polynomial.funext
          intro t
          obtain ⟨u, ht⟩ := hforward t
          have he : SignType.sign (p.eval t) = SignType.sign (q.eval u) :=
            (List.cons.inj ht).1
          simpa using (sign_eq_zero_iff.mp (he.trans (by simp [hq])))
      exact List.Forall₂.cons hhead (ih (by simpa using hlen)
        (fun t => by obtain ⟨u, hu⟩ := hforward t; exact ⟨u, (List.cons.inj hu).2⟩)
        (fun u => by obtain ⟨t, ht⟩ := hback u; exact ⟨t, (List.cons.inj ht).2⟩))

lemma hasRoot_iff_of_rows {ps qs : List ℝ[X]}
    (hz : List.Forall₂ (fun p q : ℝ[X] => p = 0 ↔ q = 0) ps qs)
    {t u : ℝ} (hrow : row ps t = row qs u) : HasRoot ps t ↔ HasRoot qs u := by
  induction hz with
  | nil => simp [HasRoot]
  | @cons p q ps qs hz hzs ih =>
    have hr := List.cons.inj hrow
    have hes : SignType.sign (p.eval t) = SignType.sign (q.eval u) := hr.1
    have he : p.eval t = 0 ↔ q.eval u = 0 := by
      rw [← sign_eq_zero_iff, hes, sign_eq_zero_iff]
    have ht := ih hr.2
    simpa only [HasRoot, List.mem_cons, exists_eq_or_imp, exists_or, and_or_left] using
      (or_congr (and_congr (not_congr hz) he) ht)


end C149.PolynomialSignTable
