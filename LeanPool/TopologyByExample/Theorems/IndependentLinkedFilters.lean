/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Finset.Card

/-!
# Filter extensions preserving an independent linked matrix

Finite patterns use finitely many columns. Deciding an arbitrary subset costs
only finitely many columns, leaving all other patterns compatible with the
extended filter.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter
namespace TopologyByExample.LinkedFilters

variable {ι α : Type*}

/-- A finite admissible pattern of rows and linking degrees in finitely many columns. -/
structure Pattern (ι : Type*) where
  /-- The columns used by the pattern. -/
  columns : Finset ι
  /-- The finite collection of rows used in each column. -/
  rows : ι → Finset ι
  /-- The linking degree used in each column. -/
  degree : ι → ℕ
  /-- The number of chosen rows does not exceed the linking degree. -/
  admissible : ∀ y ∈ columns, (rows y).card ≤ degree y

/-- The subset prescribed by a finite pattern. -/
def Pattern.realization (p : Pattern ι) (A : ι → ι → ℕ → Set α) : Set α :=
  {z | ∀ y ∈ p.columns, ∀ x ∈ p.rows y, z ∈ A x y (p.degree y)}

/-- An empty pattern imposes no condition. -/
def Pattern.empty : Pattern ι := ⟨∅, fun _ ↦ ∅, fun _ ↦ 0, by simp⟩

@[simp] theorem Pattern.realization_empty (A : ι → ι → ℕ → Set α) :
    (Pattern.empty : Pattern ι).realization A = univ := by ext; simp [realization, empty]

/-- Patterns supported on disjoint columns can be combined. -/
def Pattern.combine (p q : Pattern ι) : Pattern ι := by
  classical
  exact ⟨p.columns ∪ q.columns,
    fun y ↦ if y ∈ p.columns then p.rows y else q.rows y,
    fun y ↦ if y ∈ p.columns then p.degree y else q.degree y,
    fun y hy ↦ by
      by_cases hp : y ∈ p.columns
      · simpa [hp] using p.admissible y hp
      · simpa [hp] using q.admissible y
          ((Finset.mem_union.mp hy).resolve_left hp)⟩

/-- Combining disjoint patterns intersects their realizations. -/
theorem Pattern.realization_combine (p q : Pattern ι)
    (h : Disjoint p.columns q.columns) (A : ι → ι → ℕ → Set α) :
    (p.combine q).realization A = p.realization A ∩ q.realization A := by
  classical
  ext z
  constructor
  · intro hz
    constructor
    · intro y hy x hx
      simpa [combine, hy] using
        hz y (Finset.mem_union_left _ hy) x (by simpa [combine, hy] using hx)
    · intro y hy x hx
      have hp : y ∉ p.columns := fun hp ↦ Finset.disjoint_left.mp h hp hy
      simpa [combine, hp] using
        hz y (Finset.mem_union_right _ hy) x (by simpa [combine, hp] using hx)
  · rintro ⟨hp, hq⟩ y hy x hx
    by_cases hpy : y ∈ p.columns
    · simpa [combine, hpy] using hp y hpy x (by simpa [combine, hpy] using hx)
    · have hqy := (Finset.mem_union.mp hy).resolve_left hpy
      simpa [combine, hpy] using hq y hqy x (by simpa [combine, hpy] using hx)

/-- Every admissible pattern on the available columns remains compatible with the filter. -/
def Independent (A : ι → ι → ℕ → Set α) (F : Filter α) (K : Set ι) : Prop :=
  ∀ p : Pattern ι, (p.columns : Set ι) ⊆ K → NeBot (F ⊓ 𝓟 (p.realization A))

/-- Independence in particular guarantees a proper filter. -/
theorem Independent.neBot {A : ι → ι → ℕ → Set α} {F : Filter α} {K : Set ι}
    (h : Independent A F K) : NeBot F := by
  simpa using h Pattern.empty (by simp [Pattern.empty])

/-- Restricting the collection of available columns preserves independence. -/
theorem Independent.restrict {A : ι → ι → ℕ → Set α} {F : Filter α} {K L : Set ι}
    (h : Independent A F K) (hLK : L ⊆ K) : Independent A F L :=
  fun p hp ↦ h p (hp.trans hLK)

/-- Adding one finite pattern to the filter costs only the columns of that pattern. -/
theorem Independent.extend_pattern {A : ι → ι → ℕ → Set α} {F : Filter α}
    {K : Set ι} (h : Independent A F K) (p : Pattern ι)
    (hp : (p.columns : Set ι) ⊆ K) :
    Independent A (F ⊓ 𝓟 (p.realization A)) (K \ p.columns) := by
  classical
  intro q hq
  have hd : Disjoint p.columns q.columns := Finset.disjoint_left.mpr fun x hx hxq ↦
    (hq hxq).2 hx
  have hc : ((p.combine q).columns : Set ι) ⊆ K := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hp hx
    · exact (hq hx).1
  have hn := h (p.combine q) hc
  rwa [Pattern.realization_combine p q hd, ← inf_principal, ← inf_assoc] at hn

/-- An arbitrary subset can be decided while sacrificing only finitely many columns. -/
theorem Independent.reject {A : ι → ι → ℕ → Set α} {F : Filter α} {K : Set ι}
    (h : Independent A F K) (s : Set α) (hs : ¬Independent A (F ⊓ 𝓟 s) K) :
    ∃ G : Filter α, ∃ D : Finset ι, G ≤ F ∧ (D : Set ι) ⊆ K ∧
      Independent A G (K \ D) ∧ sᶜ ∈ G := by
  classical
  unfold Independent at hs
  push Not at hs
  obtain ⟨p, hp, hbad⟩ := hs
  refine ⟨F ⊓ 𝓟 (p.realization A), p.columns, inf_le_left, hp,
    h.extend_pattern p hp, ?_⟩
  apply inf_principal_eq_bot.mp
  have he : (F ⊓ 𝓟 s) ⊓ 𝓟 (p.realization A) = ⊥ := by
    simpa only [neBot_iff, not_not] using hbad
  simpa only [inf_assoc, inf_comm, inf_left_comm] using he

/-- An arbitrary subset can be decided while sacrificing only finitely many columns. -/
theorem Independent.decide {A : ι → ι → ℕ → Set α} {F : Filter α} {K : Set ι}
    (h : Independent A F K) (s : Set α) :
    ∃ G : Filter α, ∃ D : Finset ι, G ≤ F ∧ (D : Set ι) ⊆ K ∧
      Independent A G (K \ D) ∧ (s ∈ G ∨ sᶜ ∈ G) := by
  by_cases hs : Independent A (F ⊓ 𝓟 s) K
  · refine ⟨F ⊓ 𝓟 s, ∅, inf_le_left, by simp, ?_, Or.inl ?_⟩
    · simpa using hs
    · exact mem_inf_of_right (mem_principal_self s)
  · obtain ⟨G, D, hGF, hDK, hG, hsG⟩ := h.reject s hs
    exact ⟨G, D, hGF, hDK, hG, Or.inr hsG⟩

/-- A directed limit preserves independence on every common collection of columns. -/
theorem Independent.iInf {τ : Type*} [Nonempty τ] {A : ι → ι → ℕ → Set α}
    {F : τ → Filter α} {K : Set ι} (h : ∀ t, Independent A (F t) K)
    (hd : Directed (· ≥ ·) F) : Independent A (⨅ t, F t) K := by
  intro p hp
  have hd' : Directed (· ≥ ·) (fun t ↦ F t ⊓ 𝓟 (p.realization A)) := by
    intro s t
    obtain ⟨u, hus, hut⟩ := hd s t
    exact ⟨u, inf_le_inf_right _ hus, inf_le_inf_right _ hut⟩
  have hn := iInf_neBot_of_directed' hd' (fun t ↦ h t p hp)
  apply hn.mono
  refine le_inf (le_iInf fun t ↦ (iInf_le _ t).trans inf_le_left) ?_
  exact (iInf_le _ (Classical.arbitrary τ)).trans inf_le_right

end TopologyByExample.LinkedFilters
