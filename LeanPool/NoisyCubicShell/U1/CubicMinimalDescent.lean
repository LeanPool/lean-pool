/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

/-! # Cubic Minimal Descent -/

@[expose] public section

namespace U1.Chi.Descent
open Finset
variable {ι K : Type*} [Field K]

/--
Nonempty zero relation on the indicated sites with no proper nonempty vanishing subrelation.
-/
def MinimalBlock (f : ι → K) (s : Finset ι) : Prop :=
  s.Nonempty ∧ (∑ i ∈ s, f i) = 0 ∧ ∀ t ⊂ s, t.Nonempty → (∑ i ∈ t, f i) ≠ 0

/--
To transfer a zero sum to a second weighting, it suffices to treat its minimal zero blocks. -/
theorem transfer_of_minimal (f g : ι → K) (s : Finset ι) (hf : (∑ i ∈ s, f i) = 0)
    (hmin : ∀ t ⊆ s, MinimalBlock f t → (∑ i ∈ t, g i) = 0) : (∑ i ∈ s, g i) = 0 := by
  classical
    induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · by_cases h : ∀ t ⊂ s, t.Nonempty → (∑ i ∈ t, f i) ≠ 0
      · exact hmin s Subset.rfl ⟨hs, hf, h⟩
      · push Not at h
        obtain ⟨t, ht, htn, htf⟩ := h
        have htf' : (∑ i ∈ s \ t, f i) = 0 :=
          by
          have e := Finset.sum_sdiff (f := f) ht.le
          rw [htf, hf, add_zero] at e
          exact e
        have gt := ih t ht htf (fun z hz => hmin z (hz.trans ht.le))
        have gu :=
          ih (s \ t) (Finset.sdiff_ssubset ht.le htn) htf'
            (fun z hz => hmin z (hz.trans Finset.sdiff_subset))
        have e := Finset.sum_sdiff (f := g) ht.le
        rw [gu, gt, zero_add] at e
        exact e.symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- The row obtained from logarithmic differentiation by subtracting pivot slope a. -/
def pivotRow (f q : ι → K) (a : K) (i : ι) :=
  f i * (q i - a)

/-- A sum that vanishes in two distinct pivot rows vanishes in the original row. -/
theorem recover_cut (f q : ι → K) (s : Finset ι) {a b : K} (hab : a ≠ b)
    (ha : (∑ i ∈ s, pivotRow f q a i) = 0) (hb : (∑ i ∈ s, pivotRow f q b i) = 0) :
    (∑ i ∈ s, f i) = 0 :=
  by
  have h :
    (∑ i ∈ s, f i) * (b - a) = (∑ i ∈ s, pivotRow f q a i) - ∑ i ∈ s, pivotRow f q b i :=
    by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold pivotRow
    ring
  rw [ha, hb, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hab.symm)

/-- Every proper cut of a minimal original relation crosses a minimal block in at
least one of two distinct vanishing pivot rows. Equivalently their block edges connect
the entire support, even when the two derived rows have different supports. -/
theorem pivot_minimal_blocks_cross (f q : ι → K) {s t : Finset ι} (h : MinimalBlock f s)
    (ht : t ⊂ s) (htn : t.Nonempty) {a b : K} (hab : a ≠ b)
    (ha : (∑ i ∈ s, pivotRow f q a i) = 0) (hb : (∑ i ∈ s, pivotRow f q b i) = 0) :
    ∃ c,
      (c = a ∨ c = b) ∧
        ∃ u ⊆ s, MinimalBlock (pivotRow f q c) u ∧ (∃ i ∈ u, i ∈ t) ∧ (∃ j ∈ u, j ∉ t) :=
  by
  classical
  by_contra hn
  have cut (c : K) (hc : c = a ∨ c = b) (hz : (∑ i ∈ s, pivotRow f q c i) = 0) :
    (∑ i ∈ t, pivotRow f q c i) = 0 :=
    by
    have e :=
      transfer_of_minimal (pivotRow f q c) (fun i => if i ∈ t then pivotRow f q c i else 0) s
        hz
        (by
          intro u hu hm
          by_cases all : ∀ i ∈ u, i ∈ t
          · exact (Finset.sum_congr rfl (fun i hi => ite_eq_left (all i hi))).trans hm.2.1
          · push Not at all
            apply Finset.sum_eq_zero
            intro i hi
            exact ite_eq_right (fun hit => hn ⟨c, hc, u, hu, hm, ⟨i, hi, hit⟩, all⟩))
    rw [← Finset.sum_filter] at e
    have eq : s.filter (· ∈ t) = t := by
      ext i
      simp [and_iff_right_of_imp (fun hi => ht.le hi)]
    simpa [eq] using e
  exact (h.2.2 t ht htn) (recover_cut f q t hab (cut a (by simp) ha) (cut b (by simp) hb))

/-- If row-coordinate vanishing detects the original sum on every cut, every proper
cut of a minimal original relation crosses a minimal zero block of some row.  This
is independent of how many Frobenius-coordinate rows the low residue basis has. -/
theorem rows_cross {J : Type*} (f : ι → K) (row : J → ι → K) {s t : Finset ι}
    (h : MinimalBlock f s) (ht : t ⊂ s) (htn : t.Nonempty) (hz : ∀ j, (∑ i ∈ s, row j i) = 0)
    (hrec : (∀ j, (∑ i ∈ t, row j i) = 0) → (∑ i ∈ t, f i) = 0) :
    ∃ j, ∃ u ⊆ s, MinimalBlock (row j) u ∧ (∃ i ∈ u, i ∈ t) ∧ (∃ i ∈ u, i ∉ t) := by
  classical
  by_contra hn
  apply (h.2.2 t ht htn) (hrec ?_)
  intro j
  have e :=
    transfer_of_minimal (row j) (fun i => if i ∈ t then row j i else 0) s (hz j)
      (by
        intro u hu hm
        by_cases all : ∀ i ∈ u, i ∈ t
        · exact (Finset.sum_congr rfl (fun i hi => ite_eq_left (all i hi))).trans hm.2.1
        · push Not at all
          apply Finset.sum_eq_zero
          intro i hi
          exact ite_eq_right (fun hit => hn ⟨j, u, hu, hm, ⟨i, hi, hit⟩, all⟩))
  rw [← Finset.sum_filter] at e
  have eq : s.filter (· ∈ t) = t := by ext i; simp [and_iff_right_of_imp (fun hi => ht.le hi)]
  simpa [eq] using e

/-- A pivot row with a zero at an original index has no nonsingleton minimal block
equal to the original support. Thus a crossing coordinate block has smaller length. -/
theorem crossing_block_smaller (g : ι → K) {s u t : Finset ι} (hu : MinimalBlock g u)
    (hus : u ⊆ s) (h₁ : ∃ i ∈ u, i ∈ t) (h₂ : ∃ i ∈ u, i ∉ t) (pivot : ∃ i ∈ s, g i = 0) :
    u ⊂ s := by
  classical
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hus, ?_⟩
  rintro rfl
  obtain ⟨i, hi, h0⟩ := pivot
  obtain ⟨j, hj, hjt⟩ := h₁
  obtain ⟨l, hl, hlt⟩ := h₂
  have hji : ({ i } : Finset ι) ⊂ u :=
    by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, ?_⟩
    intro e
    rw [← e, Finset.mem_singleton] at hj hl
    exact hlt (hl.trans hj.symm ▸ hjt)
  exact (hu.2.2 { i } hji (Finset.singleton_nonempty _)) (by simp [h0])


end U1.Chi.Descent
