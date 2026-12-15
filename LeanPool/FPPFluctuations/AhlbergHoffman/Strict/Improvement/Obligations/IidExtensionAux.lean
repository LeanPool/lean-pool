/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Helpers for `iid_extension`

Source: Part V, Section 6.2. Doubling the probability space: on `Ω × Ω` with `P ⊗ P` the family
`k ↦ Y k ∘ fst`, `k ↦ Y k ∘ snd` (indexed by `ι ⊕ ι`) is independent when `Y` is
(`iIndepFun_sumFam`). Re-laying along an injection `e` of a subset `A` of the index set is the
reindexing `reindex A e : ι → ι ⊕ ι` (`reindex_injective`), which sends `e k` to the left copy of
`k`
for `k ∈ A`, and every other site to the right copy of itself.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.IidExtensionAux

variable {ι Ω β : Type*}

/-- The doubled family on `Ω × Ω`: the left copy of `Y k` is `Y k ∘ fst`, the right copy is `Y k ∘
snd`.
-/
def sumFam (Y : ι → Ω → β) : ι ⊕ ι → Ω × Ω → β
  | .inl k => fun ω => Y k ω.1
  | .inr k => fun ω => Y k ω.2

@[simp] lemma sumFam_inl (Y : ι → Ω → β) (k : ι) : sumFam Y (.inl k) = fun ω => Y k ω.1 := rfl

@[simp] lemma sumFam_inr (Y : ι → Ω → β) (k : ι) : sumFam Y (.inr k) = fun ω => Y k ω.2 := rfl

lemma measurable_sumFam [MeasurableSpace Ω] [MeasurableSpace β] {Y : ι → Ω → β} (hY : ∀ k,
  Measurable (Y k)) (i : ι ⊕ ι) :
    Measurable (sumFam Y i) := by
  rcases i with k | k
  · exact (hY k).comp measurable_fst
  · exact (hY k).comp measurable_snd

/-- The doubled family of an independent family is independent for the product measure. -/
lemma iIndepFun_sumFam [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : ι → Ω → β}
    (hind : iIndepFun Y P) : iIndepFun (sumFam Y) (P.prod P) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have hset : (⋂ i ∈ S, sumFam Y i ⁻¹' sets i) =
      (⋂ k ∈ S.toLeft, Y k ⁻¹' sets (.inl k)) ×ˢ (⋂ k ∈ S.toRight, Y k ⁻¹' sets (.inr k)) := by
    ext ω
    simp only [mem_iInter, mem_preimage, mem_prod, Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · intro h
      exact ⟨fun k hk => h _ hk, fun k hk => h _ hk⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases i with k | k
      · exact h1 k hi
      · exact h2 k hi
  have hL : ∀ k, (P.prod P) (sumFam Y (.inl k) ⁻¹' sets (.inl k)) = P (Y k ⁻¹' sets (.inl k)) := by
    intro k
    have : sumFam Y (.inl k) ⁻¹' sets (.inl k) = (Y k ⁻¹' sets (.inl k)) ×ˢ univ := by
      ext ω; simp
    rw [this, Measure.prod_prod]
    simp
  have hR : ∀ k, (P.prod P) (sumFam Y (.inr k) ⁻¹' sets (.inr k)) = P (Y k ⁻¹' sets (.inr k)) := by
    intro k
    have : sumFam Y (.inr k) ⁻¹' sets (.inr k) = univ ×ˢ (Y k ⁻¹' sets (.inr k)) := by
      ext ω; simp
    rw [this, Measure.prod_prod]
    simp
  have hprod := Finset.prod_disjSum S.toLeft S.toRight
    (fun i => (P.prod P) (sumFam Y i ⁻¹' sets i))
  rw [Finset.toLeft_disjSum_toRight] at hprod
  rw [hset, Measure.prod_prod, hprod]
  simp only [hL, hR]
  rw [hind.measure_inter_preimage_eq_mul S.toLeft (sets := fun k => sets (.inl k))
      (fun k hk => hs _ (Finset.mem_toLeft.1 hk)),
    hind.measure_inter_preimage_eq_mul S.toRight (sets := fun k => sets (.inr k))
      (fun k hk => hs _ (Finset.mem_toRight.1 hk))]

/-- Every copy in the doubled family has the law of `Y k₀`, if all `Y k` have the same law. -/
lemma map_sumFam [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ι → Ω → β}
    (hY : ∀ k, Measurable (Y k)) (k₀ : ι) (hid : ∀ k, IdentDistrib (Y k) (Y k₀) P P)
    (i : ι ⊕ ι) : (P.prod P).map (sumFam Y i) = P.map (Y k₀) := by
  rcases i with k | k
  · have h1 : sumFam Y (.inl k) = Y k ∘ Prod.fst := rfl
    rw [h1, ← Measure.map_map (hY k) measurable_fst, Measure.map_fst_prod]
    simpa using (hid k).map_eq
  · have h1 : sumFam Y (.inr k) = Y k ∘ Prod.snd := rfl
    rw [h1, ← Measure.map_map (hY k) measurable_snd, Measure.map_snd_prod]
    simpa using (hid k).map_eq

open Classical in
/-- Re-laying along `e` on `A`: `e k` goes to the left copy of `k` (`k ∈ A`), every other site to
the right
copy of itself. -/
noncomputable def reindex (A : Set ι) (e : ι → ι) (t : ι) : ι ⊕ ι :=
  if h : ∃ k ∈ A, e k = t then .inl h.choose else .inr t

lemma reindex_of_exists {A : Set ι} {e : ι → ι} {t : ι} (h : ∃ k ∈ A, e k = t) :
    ∃ k ∈ A, e k = t ∧ reindex A e t = .inl k := by
  classical
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  simp [reindex, h]

lemma reindex_of_not_exists {A : Set ι} {e : ι → ι} {t : ι} (h : ¬ ∃ k ∈ A, e k = t) :
    reindex A e t = .inr t := by
  classical
  simp [reindex, h]

lemma reindex_of_mem {A : Set ι} {e : ι → ι} (he : Set.InjOn e A) {k : ι} (hk : k ∈ A) :
    reindex A e (e k) = .inl k := by
  obtain ⟨k', hk', hek, h⟩ := reindex_of_exists (A := A) (e := e) (t := e k) ⟨k, hk, rfl⟩
  rw [h, he hk' hk hek]

lemma reindex_injective {A : Set ι} {e : ι → ι} (he : Set.InjOn e A) :
    Function.Injective (reindex A e) := by
  intro t t' htt
  by_cases h : ∃ k ∈ A, e k = t <;> by_cases h' : ∃ k ∈ A, e k = t'
  · obtain ⟨k, hk, rfl⟩ := h
    obtain ⟨k', hk', rfl⟩ := h'
    rw [reindex_of_mem he hk, reindex_of_mem he hk'] at htt
    rw [Sum.inl_injective htt]
  · rw [(reindex_of_exists h).choose_spec.2.2, reindex_of_not_exists h'] at htt
    exact absurd htt (by simp)
  · rw [reindex_of_not_exists h, (reindex_of_exists h').choose_spec.2.2] at htt
    exact absurd htt (by simp)
  · rw [reindex_of_not_exists h, reindex_of_not_exists h'] at htt
    exact Sum.inr_injective htt

end AhlbergHoffman.Strict.Improvement.IidExtensionAux
