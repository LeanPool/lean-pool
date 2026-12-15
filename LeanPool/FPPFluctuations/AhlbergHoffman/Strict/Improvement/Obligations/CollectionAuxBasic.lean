/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Elementary helpers for `collection`: a measurable selection of a maximizing list

Source: Part V, Section 7.1 ("Choose a maximizing list lexicographically and omit sites with `Y_z =
0`").

Given a finite set `V` of lists (containing the empty list) and a family `f l : Ω → [0, ∞]` of
measurable functions, the
selection `Γ x` is the shortest list `l ∈ V` with `f l x = max_{V} f · x`, with ties between lists
of equal length
broken by the code of the list. It is a function of the profile `l ↦ f l x` on `V` only, has
measurable fibres, and
two comparable lists (a sublist, hence shorter) never reach the maximum when the longer one is
selected and the
omitted sites contribute zero.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.CollectionAux

section Selection

variable {α : Type*} [Encodable α]

/-- The tie-breaking key of a list: its length, then its code. -/
def key (l : List α) : ℕ ×ₗ ℕ := toLex (l.length, Encodable.encode l)

theorem key_injective : Function.Injective (key (α := α)) := by
  intro l l' h
  have h2 : Encodable.encode l = Encodable.encode l' := by
    have := congrArg (fun p : ℕ ×ₗ ℕ => (ofLex p).2) h
    simpa [key] using this
  exact Encodable.encode_injective h2

theorem key_lt_of_length_lt {l l' : List α} (h : l.length < l'.length) : key l < key l' := by
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

/-- The maximum of a profile over `V`. -/
noncomputable def maxOver (V : Set (List α)) (m : List α → ℝ≥0∞) : ℝ≥0∞ := ⨆ l ∈ V, m l

/-- The selected list for the profile `m`: a maximizer in `V`, of minimal key. -/
def IsSel (V : Set (List α)) (m : List α → ℝ≥0∞) (l : List α) : Prop :=
  l ∈ V ∧ m l = maxOver V m ∧ ∀ l' ∈ V, key l' < key l → m l' < maxOver V m

theorem exists_isSel {V : Set (List α)} (hV : V.Finite) (h0 : [] ∈ V) (m : List α → ℝ≥0∞) :
    ∃ l, IsSel V m l := by
  classical
  obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image hV.toFinset m ⟨[], hV.mem_toFinset.2 h0⟩
  have hM : maxOver V m = m l₀ :=
    le_antisymm (iSup₂_le fun l hl => hmax l (hV.mem_toFinset.2 hl))
      (le_iSup₂ (f := fun l (_ : l ∈ V) => m l) l₀ (hV.mem_toFinset.1 hl₀))
  let T : Set (List α) := {l | l ∈ V ∧ m l = maxOver V m}
  have hTf : T.Finite := hV.subset fun l hl => hl.1
  have hTne : T.Nonempty := ⟨l₀, hV.mem_toFinset.1 hl₀, hM.symm⟩
  obtain ⟨l, hlT, hlmin⟩ := Set.exists_min_image T key hTf hTne
  refine ⟨l, hlT.1, hlT.2, fun l' hl' hk => ?_⟩
  refine lt_of_le_of_ne (le_iSup₂ (f := fun l (_ : l ∈ V) => m l) l' hl') fun heq => ?_
  have := hlmin l' ⟨hl', heq⟩
  exact absurd hk (not_lt.2 this)

theorem isSel_unique {V : Set (List α)} {m : List α → ℝ≥0∞} {l l' : List α} (h : IsSel V m l)
    (h' : IsSel V m l') : l = l' := by
  apply key_injective
  rcases lt_trichotomy (key l) (key l') with hk | hk | hk
  · have := h'.2.2 l h.1 hk
    rw [h.2.1] at this
    exact absurd this (lt_irrefl _)
  · exact hk
  · have := h.2.2 l' h'.1 hk
    rw [h'.2.1] at this
    exact absurd this (lt_irrefl _)

theorem isSel_congr {V : Set (List α)} {m m' : List α → ℝ≥0∞} (hmm : ∀ l ∈ V, m l = m' l) (l : List
  α) :
    IsSel V m l ↔ IsSel V m' l := by
  have hM : maxOver V m = maxOver V m' := iSup_congr fun l => iSup_congr fun hl => hmm l hl
  unfold IsSel
  rw [hM]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun l' hl' hk => ?_⟩
    · rw [← hmm l h1]
      exact h2
    · rw [← hmm l' hl']
      exact h3 l' hl' hk
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [hmm l h1]; exact h2, fun l' hl' hk => by rw [hmm l' hl']; exact h3 l' hl' hk⟩

/-- A measurable selection of a shortest maximizing list among finitely many lists. -/
theorem exists_selection {Ω : Type*} [MeasurableSpace Ω] (V : Set (List α)) (hV : V.Finite) (h0 :
  [] ∈ V)
    (f : List α → Ω → ℝ≥0∞) (hf : ∀ l, Measurable (f l)) :
    ∃ Γ : Ω → List α, (∀ x, Γ x ∈ V) ∧ (∀ x, f (Γ x) x = ⨆ l ∈ V, f l x) ∧
      (∀ x, ∀ l ∈ V, l.length < (Γ x).length → f l x < f (Γ x) x) ∧
      (∀ l, MeasurableSet {x | Γ x = l}) ∧
      (∀ x x', (∀ l ∈ V, f l x = f l x') → Γ x = Γ x') := by
  classical
  have hex : ∀ x, ∃ l, IsSel V (fun l => f l x) l := fun x => exists_isSel hV h0 _
  choose Γ hΓ using hex
  have hM : ∀ x, maxOver V (fun l => f l x) = ⨆ l ∈ V, f l x := fun _ => rfl
  refine ⟨Γ, fun x => (hΓ x).1, fun x => ?_, fun x l hl hlen => ?_, fun l => ?_, fun x x' hxx => ?_⟩
  · exact (hΓ x).2.1
  · have h1 : f l x < maxOver V (fun l => f l x) := (hΓ x).2.2 l hl (key_lt_of_length_lt hlen)
    have h2 : f (Γ x) x = maxOver V (fun l => f l x) := (hΓ x).2.1
    rw [h2]
    exact h1
  · have hmeasM : Measurable fun x => maxOver V (fun l => f l x) :=
      Measurable.iSup fun l' => Measurable.iSup_Prop _ (hf l')
    have hset : {x | Γ x = l} = {x | IsSel V (fun l => f l x) l} := by
      ext x
      constructor
      · intro h
        rw [Set.mem_ofPred_eq] at h
        rw [← h]
        exact hΓ x
      · intro h
        exact isSel_unique (hΓ x) h
    rw [hset]
    by_cases hl : l ∈ V
    · have : {x | IsSel V (fun l => f l x) l} =
          {x | f l x = maxOver V (fun l => f l x)} ∩
            ⋂ l' ∈ {l' | l' ∈ V ∧ key l' < key l}, {x | f l' x < maxOver V (fun l => f l x)} := by
        ext x
        simp only [IsSel, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hl, true_and,
          and_imp]
      rw [this]
      refine (measurableSet_eq_fun (hf l) hmeasM).inter ?_
      have hfinite : {l' | l' ∈ V ∧ key l' < key l}.Finite := hV.subset fun _ h => h.1
      exact MeasurableSet.biInter hfinite.countable fun l' _ => measurableSet_lt (hf l') hmeasM
    · have : {x | IsSel V (fun l => f l x) l} = ∅ := by
        ext x
        simp only [IsSel, Set.mem_ofPred_eq, hl, false_and, Set.mem_empty_iff_false]
      rw [this]
      exact MeasurableSet.empty
  · have h1 : IsSel V (fun l => f l x') (Γ x) :=
      (isSel_congr (fun l hl => hxx l hl) _).1 (hΓ x)
    exact isSel_unique h1 (hΓ x')

end Selection

/-! ### Two list-sum identities -/

/-- `ofReal` of a list sum of nonnegative reals. -/
theorem ofReal_list_sum {ι : Type*} (g : ι → ℝ) :
    ∀ l : List ι, (∀ i ∈ l, 0 ≤ g i) →
      (l.map fun i => ENNReal.ofReal (g i)).sum = ENNReal.ofReal ((l.map g).sum)
  | [], _ => by simp
  | i :: l, h => by
    have h1 : 0 ≤ g i := h i (by simp)
    have h2 : ∀ j ∈ l, 0 ≤ g j := fun j hj => h j (by simp [hj])
    have h3 : 0 ≤ (l.map g).sum := List.sum_nonneg fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact h2 j hj
    simp only [List.map_cons, List.sum_cons]
    rw [ofReal_list_sum g l h2, ENNReal.ofReal_add h1 h3]

/-- A list sum of negated multiples. -/
theorem sum_map_neg_mul {ι : Type*} (a : ℝ) (g : ι → ℝ) :
    ∀ l : List ι, (l.map fun i => -(a * g i)).sum = -a * (l.map g).sum
  | [] => by simp
  | i :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_neg_mul a g l]
    ring

end AhlbergHoffman.Strict.Improvement.CollectionAux
