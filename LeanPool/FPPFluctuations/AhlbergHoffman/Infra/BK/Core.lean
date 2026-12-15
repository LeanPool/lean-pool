/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.UpperLower.Basic

/-!
# The van den Berg–Kesten inequality for families of finite sets

Core of the induction proving the BK inequality. Configurations are finite sets `ω` of open
coordinates, an event is a family `F : Set (Finset ι)`, and the probability of `E` on the finite
set `S` of coordinates is the sum over `ω ⊆ S` of `∏ i ∈ ω, p i * ∏ i ∈ S \ ω, (1 - p i)`.
The disjoint occurrence `F □ G` of two increasing events is the set of `ω` containing disjoint
members `X ∈ F` and `Y ∈ G`.

For coordinate probabilities `p i ≤ 1/2` (or `= 1`), the induction on `S` splits one coordinate
`m` and uses `P(F □ G) ≤ (1-p) P(F₀ □ G₀) + p P((F₁ □ G₀) ∪ (F₀ □ G₁))` together with
inclusion-exclusion, where `F₀` ignores `m` and `F₁` forces it open.

* `AhlbergHoffman.BK.Core.prob_disjOcc_le`: the inequality `P(F □ G) ≤ P(F) P(G)`.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.BK.Core

variable {ι : Type*} [DecidableEq ι]

/-- Disjoint occurrence of two families of finite sets: `ω` contains disjoint members of `F`
and `G`. -/
def disjOcc (F G : Set (Finset ι)) : Set (Finset ι) :=
  {ω | ∃ X Y : Finset ι, X ⊆ ω ∧ Y ⊆ ω ∧ Disjoint X Y ∧ X ∈ F ∧ Y ∈ G}

/-- The event `F` with coordinate `m` ignored (forced closed). -/
def below (m : ι) (F : Set (Finset ι)) : Set (Finset ι) := {ω | ω.erase m ∈ F}

/-- The event `F` with coordinate `m` forced open. -/
def above (m : ι) (F : Set (Finset ι)) : Set (Finset ι) := {ω | insert m ω ∈ F}

/-- Weight of the configuration `ω` for independent coordinates in `S` with open probabilities
`p`. -/
def wt (p : ι → ℝ) (S ω : Finset ι) : ℝ := ∏ i ∈ S, if i ∈ ω then p i else 1 - p i

/-- Probability of `E` for independent coordinates in `S`. -/
noncomputable def prob (p : ι → ℝ) (S : Finset ι) (E : Set (Finset ι)) : ℝ :=
  ∑ ω ∈ S.powerset, E.indicator (wt p S) ω

variable {p : ι → ℝ}

lemma wt_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (S ω : Finset ι) : 0 ≤ wt p S ω := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

lemma indicator_wt_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (S ω : Finset ι) (E : Set (Finset ι)) :
    0 ≤ E.indicator (wt p S) ω := by
  by_cases h : ω ∈ E
  · rw [Set.indicator_of_mem h]; exact wt_nonneg hp S ω
  · rw [Set.indicator_of_notMem h]

lemma prob_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (S : Finset ι) (E : Set (Finset ι)) :
    0 ≤ prob p S E :=
  Finset.sum_nonneg fun ω _ => indicator_wt_nonneg hp S ω E

lemma prob_mono (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {S : Finset ι} {E E' : Set (Finset ι)}
    (h : ∀ ω ⊆ S, ω ∈ E → ω ∈ E') : prob p S E ≤ prob p S E' := by
  refine Finset.sum_le_sum fun ω hω => ?_
  have hω' := Finset.mem_powerset.1 hω
  by_cases hE : ω ∈ E
  · rw [Set.indicator_of_mem hE, Set.indicator_of_mem (h ω hω' hE)]
  · rw [Set.indicator_of_notMem hE]; exact indicator_wt_nonneg hp S ω E'

lemma prob_union_add_inter (S : Finset ι) (E E' : Set (Finset ι)) :
    prob p S (E ∪ E') + prob p S (E ∩ E') = prob p S E + prob p S E' := by
  unfold prob
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h1 : ω ∈ E <;> by_cases h2 : ω ∈ E' <;> simp [Set.indicator, h1, h2]

lemma wt_insert_left {m : ι} {S : Finset ι} (hm : m ∉ S) {ω : Finset ι} (hω : ω ⊆ S) :
    wt p (insert m S) ω = (1 - p m) * wt p S ω := by
  have hmω : m ∉ ω := fun h => hm (hω h)
  unfold wt
  rw [Finset.prod_insert hm]
  simp [hmω]

lemma wt_insert_right {m : ι} {S : Finset ι} (hm : m ∉ S) (ω : Finset ι) :
    wt p (insert m S) (insert m ω) = p m * wt p S ω := by
  unfold wt
  rw [Finset.prod_insert hm]
  simp only [Finset.mem_insert_self, ite_true]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have : i ≠ m := fun h => hm (h ▸ hi)
  simp [this]

lemma prob_insert {m : ι} {S : Finset ι} (hm : m ∉ S) (E : Set (Finset ι)) :
    prob p (insert m S) E = (1 - p m) * prob p S E + p m * prob p S (above m E) := by
  unfold prob
  rw [Finset.sum_powerset_insert hm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ω hω => ?_
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
        wt_insert_left hm (Finset.mem_powerset.1 hω)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  · refine Finset.sum_congr rfl fun ω hω => ?_
    by_cases h : insert m ω ∈ E
    · have h' : ω ∈ above m E := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h', wt_insert_right hm]
    · have h' : ω ∉ above m E := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']; simp

lemma prob_univ (p : ι → ℝ) (S : Finset ι) : prob p S Set.univ = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [prob, wt]
  | insert m S hm ih =>
    have : above m (Set.univ : Set (Finset ι)) = Set.univ := rfl
    rw [prob_insert hm, this, ih]; ring

lemma prob_below {m : ι} {S : Finset ι} (hm : m ∉ S) (F : Set (Finset ι)) :
    prob p S (below m F) = prob p S F := by
  unfold prob
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hmω : m ∉ ω := fun h => hm (Finset.mem_powerset.1 hω h)
  have : (ω ∈ below m F) ↔ ω ∈ F := by
    simp [below, Finset.erase_eq_of_notMem hmω]
  by_cases h : ω ∈ F
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (this.1 h'))]

lemma isUpperSet_below {m : ι} {F : Set (Finset ι)} (hF : IsUpperSet F) :
    IsUpperSet (below m F) :=
  fun _ _ hab ha => hF (Finset.erase_subset_erase m hab) ha

lemma isUpperSet_above {m : ι} {F : Set (Finset ι)} (hF : IsUpperSet F) :
    IsUpperSet (above m F) :=
  fun _ _ hab ha => hF (Finset.insert_subset_insert m hab) ha

lemma below_subset_above {m : ι} {F : Set (Finset ι)} (hF : IsUpperSet F) :
    below m F ⊆ above m F := fun ω h =>
  hF ((Finset.erase_subset m ω).trans (Finset.subset_insert m ω)) h

omit [DecidableEq ι] in
lemma disjOcc_mono {F F' G G' : Set (Finset ι)} (hF : F ⊆ F') (hG : G ⊆ G') :
    disjOcc F G ⊆ disjOcc F' G' := fun _ ⟨X, Y, hX, hY, hd, hXF, hYG⟩ =>
  ⟨X, Y, hX, hY, hd, hF hXF, hG hYG⟩

lemma mem_disjOcc_below {m : ι} {ω : Finset ι} (hm : m ∉ ω) {F G : Set (Finset ι)}
    (h : ω ∈ disjOcc F G) : ω ∈ disjOcc (below m F) (below m G) := by
  obtain ⟨X, Y, hX, hY, hd, hXF, hYG⟩ := h
  refine ⟨X, Y, hX, hY, hd, ?_, ?_⟩
  · simpa [below, Finset.erase_eq_of_notMem fun h => hm (hX h)] using hXF
  · simpa [below, Finset.erase_eq_of_notMem fun h => hm (hY h)] using hYG

lemma mem_disjOcc_above {m : ι} {ω : Finset ι} {F G : Set (Finset ι)}
    (hG : IsUpperSet G) (h : insert m ω ∈ disjOcc F G) :
    ω ∈ disjOcc (above m F) (below m G) ∨ ω ∈ disjOcc (below m F) (above m G) := by
  obtain ⟨X, Y, hX, hY, hd, hXF, hYG⟩ := h
  by_cases hmX : m ∈ X
  · have hmY : m ∉ Y := fun h => Finset.disjoint_left.1 hd hmX h
    left
    refine ⟨X.erase m, Y, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have := hX (Finset.mem_of_mem_erase hi)
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd h (Finset.ne_of_mem_erase hi)
      · exact h
    · exact (Finset.subset_insert_iff_of_notMem hmY).1 hY
    · exact Finset.disjoint_of_subset_left (Finset.erase_subset m X) hd
    · simpa [above, Finset.insert_erase hmX] using hXF
    · simpa [below, Finset.erase_eq_of_notMem hmY] using hYG
  · right
    have hXω : X ⊆ ω := (Finset.subset_insert_iff_of_notMem hmX).1 hX
    by_cases hmY : m ∈ Y
    · refine ⟨X, Y.erase m, hXω, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have := hY (Finset.mem_of_mem_erase hi)
        rcases Finset.mem_insert.1 this with h | h
        · exact absurd h (Finset.ne_of_mem_erase hi)
        · exact h
      · exact Finset.disjoint_of_subset_right (Finset.erase_subset m Y) hd
      · simpa [below, Finset.erase_eq_of_notMem hmX] using hXF
      · simpa [above, Finset.insert_erase hmY] using hYG
    · refine ⟨X, Y, hXω, (Finset.subset_insert_iff_of_notMem hmY).1 hY, hd, ?_, ?_⟩
      · simpa [below, Finset.erase_eq_of_notMem hmX] using hXF
      · exact hG (Finset.subset_insert m Y) hYG

/-- The BK inequality for families of finite sets when every coordinate has open probability at
most `1/2` or equal to `1`. -/
theorem prob_disjOcc_le (hp : ∀ i, 0 ≤ p i ∧ (p i ≤ 1 / 2 ∨ p i = 1)) (S : Finset ι) :
    ∀ F G : Set (Finset ι), IsUpperSet F → IsUpperSet G →
      prob p S (disjOcc F G) ≤ prob p S F * prob p S G := by
  have hp' : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    refine ⟨(hp i).1, ?_⟩
    rcases (hp i).2 with h | h
    · linarith
    · exact h.le
  induction S using Finset.induction_on with
  | empty =>
    intro F G _ _
    classical
    have base : ∀ E : Set (Finset ι), prob p ∅ E = if (∅ : Finset ι) ∈ E then 1 else 0 := by
      intro E
      by_cases h : (∅ : Finset ι) ∈ E <;> simp [prob, wt, h]
    have hiff : (∅ : Finset ι) ∈ disjOcc F G ↔ (∅ : Finset ι) ∈ F ∧ (∅ : Finset ι) ∈ G := by
      constructor
      · rintro ⟨X, Y, hX, hY, -, hXF, hYG⟩
        rw [Finset.subset_empty.1 hX] at hXF
        rw [Finset.subset_empty.1 hY] at hYG
        exact ⟨hXF, hYG⟩
      · rintro ⟨h1, h2⟩
        exact ⟨∅, ∅, subset_rfl, subset_rfl, disjoint_empty_left _, h1, h2⟩
    rw [base, base, base]
    by_cases h1 : (∅ : Finset ι) ∈ F <;> by_cases h2 : (∅ : Finset ι) ∈ G <;>
      simp [hiff, h1, h2]
  | insert m S hm ih =>
    intro F G hF hG
    have hF0 := isUpperSet_below (m := m) hF
    have hG0 := isUpperSet_below (m := m) hG
    have hF1 := isUpperSet_above (m := m) hF
    have hG1 := isUpperSet_above (m := m) hG
    have e0F := prob_below (p := p) hm F
    have e0G := prob_below (p := p) hm G
    have hx : prob p S (disjOcc F G) ≤ prob p S (disjOcc (below m F) (below m G)) :=
      prob_mono hp' fun ω hω h => mem_disjOcc_below (fun h' => hm (hω h')) h
    have hx2 := ih (below m F) (below m G) hF0 hG0
    have hX := ih (above m F) (below m G) hF1 hG0
    have hY := ih (below m F) (above m G) hF0 hG1
    have hZ := ih (above m F) (above m G) hF1 hG1
    rw [e0F, e0G] at hx2
    rw [e0G] at hX
    rw [e0F] at hY
    have hsl : prob p S (above m (disjOcc F G)) ≤
        prob p S (disjOcc (above m F) (below m G) ∪ disjOcc (below m F) (above m G)) :=
      prob_mono hp' fun ω hω h =>
        (mem_disjOcc_above hG h).elim Or.inl Or.inr
    have hinc : prob p S (disjOcc (below m F) (below m G)) ≤
        prob p S (disjOcc (above m F) (below m G) ∩ disjOcc (below m F) (above m G)) :=
      prob_mono hp' fun ω _ h =>
        ⟨disjOcc_mono (below_subset_above hF) subset_rfl h,
          disjOcc_mono subset_rfl (below_subset_above hG) h⟩
    have hu := prob_union_add_inter (p := p) S (disjOcc (above m F) (below m G))
      (disjOcc (below m F) (above m G))
    have ha : prob p S F ≤ prob p S (above m F) := by
      rw [← e0F]; exact prob_mono hp' fun ω _ h => below_subset_above hF h
    have hb : prob p S G ≤ prob p S (above m G) := by
      rw [← e0G]; exact prob_mono hp' fun ω _ h => below_subset_above hG h
    rw [prob_insert hm, prob_insert hm F, prob_insert hm G]
    have ha0 := prob_nonneg hp' S F
    have hb0 := prob_nonneg hp' S G
    have hp0 := (hp m).1
    rcases (hp m).2 with h | h
    · set a0 := prob p S F
      set a1 := prob p S (above m F)
      set b0 := prob p S G
      set b1 := prob p S (above m G)
      set u := prob p S (disjOcc F G)
      set x := prob p S (disjOcc (below m F) (below m G))
      set s := prob p S (above m (disjOcc F G))
      set PX := prob p S (disjOcc (above m F) (below m G))
      set PY := prob p S (disjOcc (below m F) (above m G))
      have h1 : (1 - p m) * u ≤ (1 - p m) * x :=
        mul_le_mul_of_nonneg_left hx (by linarith)
      have h2 : p m * s ≤ p m * (PX + PY - x) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0
      have h3 : (1 - 2 * p m) * x ≤ (1 - 2 * p m) * (a0 * b0) :=
        mul_le_mul_of_nonneg_left hx2 (by linarith)
      have h4 : p m * PX ≤ p m * (a1 * b0) := mul_le_mul_of_nonneg_left hX hp0
      have h5 : p m * PY ≤ p m * (a0 * b1) := mul_le_mul_of_nonneg_left hY hp0
      have h6 : 0 ≤ p m ^ 2 * ((a1 - a0) * (b1 - b0)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
      nlinarith [h1, h2, h3, h4, h5, h6]
    · rw [h]
      have hsub : disjOcc (above m F) (below m G) ∪ disjOcc (below m F) (above m G) ⊆
          disjOcc (above m F) (above m G) :=
        Set.union_subset (disjOcc_mono subset_rfl (below_subset_above hG))
          (disjOcc_mono (below_subset_above hF) subset_rfl)
      have := (hsl.trans (prob_mono hp' fun ω _ hω => hsub hω)).trans hZ
      linarith

end AhlbergHoffman.BK.Core
