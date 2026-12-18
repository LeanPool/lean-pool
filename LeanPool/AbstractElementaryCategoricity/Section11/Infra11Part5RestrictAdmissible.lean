/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Maps

/-!
- result: Lemma 11.2 (Combinatorics of shapes), restriction clause, used by Lemma 11.5's restriction
- excerpt: aec.tex 4344 "Its restriction to any subset of the axes is admissible, with the inherited
  order."; proof 4348 "Restriction to a set of axes replaces L and Q, at every retained step, by
  their restrictions. The restricted Q is upward closed in the restricted L. Steps on discarded axes
  make no contribution."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem castUp_injective {n : ℕ} : Function.Injective (castUp n) := fun a b h => by
  rw [← toOld_castUp a, h, toOld_castUp]

theorem withLast_injective {n : ℕ} : Function.Injective (withLast n) := fun a b h => by
  rw [← toOld_withLast a, h, toOld_withLast]

theorem castUp_ne_withLast {n : ℕ} (a b : Finset (Fin n)) : castUp n a ≠ withLast n b :=
  fun h => last_not_mem_castUp n a (h ▸ last_mem_withLast n b)

theorem castUp_mem_extendFamily_iff {n : ℕ} {L Q : Set (Finset (Fin n))} {a : Finset (Fin n)} :
    castUp n a ∈ extendFamily n L Q ↔ a ∈ L := by
  rw [mem_extendFamily]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · rwa [castUp_injective h]
    · exact absurd h (castUp_ne_withLast _ _)
  · intro h; exact Or.inl ⟨a, h, rfl⟩

theorem withLast_mem_extendFamily_iff {n : ℕ} {L Q : Set (Finset (Fin n))} {a : Finset (Fin n)} :
    withLast n a ∈ extendFamily n L Q ↔ a ∈ Q := by
  rw [mem_extendFamily]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact absurd h.symm (castUp_ne_withLast _ _)
    · rwa [withLast_injective h]
  · intro h; exact Or.inr ⟨a, h, rfl⟩

theorem infra_11_5_restrict_admissible {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    {m : ℕ} (ι : Fin m ↪o Fin n) : Admissible m (restrictFamily ι L) := by
  revert m
  induction hL with
  | nil =>
    intro m ι
    cases m with
    | succ m => exact (ι 0).elim0
    | zero =>
      have h : restrictFamily ι ({∅} : Set (Finset (Fin 0))) = {∅} := by
        ext s
        simp only [Set.mem_singleton_iff, restrictFamily, Set.mem_ofPred_eq]
        rw [Finset.eq_empty_of_isEmpty s, Finset.eq_empty_of_isEmpty (Finset.map _ _)]
      rw [h]; exact Admissible.nil
  | @step n L Q hL hQ hup ih =>
    intro m ι
    by_cases hlast : ∃ j, ι j = Fin.last n
    · obtain ⟨j, hj⟩ := hlast
      cases m with
      | zero => exact j.elim0
      | succ m =>
        have hιl : ι (Fin.last m) = Fin.last n :=
          le_antisymm (Fin.le_last _) (hj ▸ ι.monotone (Fin.le_last j))
        have hne : ∀ i : Fin m, ι i.castSucc ≠ Fin.last n := fun i h =>
          (ne_of_lt (Fin.castSucc_lt_last i)) (ι.injective (h.trans hιl.symm))
        let ι₀ : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
          (fun i => (ι i.castSucc).castPred (hne i)) (fun a b hab => by
            rw [← Fin.castSucc_lt_castSucc_iff]
            simpa using ι.strictMono (Fin.castSucc_lt_castSucc_iff.2 hab))
        have k1 : ∀ a : Finset (Fin m),
            (castUp m a).map ι.toEmbedding = castUp n (a.map ι₀.toEmbedding) := by
          intro a
          simp only [castUp, Finset.map_map]
          congr 1
        have k2 : ∀ a : Finset (Fin m),
            (withLast m a).map ι.toEmbedding = withLast n (a.map ι₀.toEmbedding) := by
          intro a
          simp only [withLast, Finset.map_insert]
          rw [show ι.toEmbedding (Fin.last m) = Fin.last n from hιl]
          congr 1
          exact k1 a
        have heq : restrictFamily ι (extendFamily n L Q) =
            extendFamily m (restrictFamily ι₀ L) (restrictFamily ι₀ Q) := by
          ext s
          rcases infra_11_5_label_cases s with ⟨-, h⟩ | ⟨-, h⟩
          · rw [← h]
            change (castUp m (toOld m s)).map ι.toEmbedding ∈ extendFamily n L Q ↔
              castUp m (toOld m s) ∈ extendFamily m (restrictFamily ι₀ L) (restrictFamily ι₀ Q)
            rw [k1, castUp_mem_extendFamily_iff, castUp_mem_extendFamily_iff]
            rfl
          · rw [← h]
            change (withLast m (toOld m s)).map ι.toEmbedding ∈ extendFamily n L Q ↔
              withLast m (toOld m s) ∈ extendFamily m (restrictFamily ι₀ L) (restrictFamily ι₀ Q)
            rw [k2, withLast_mem_extendFamily_iff, withLast_mem_extendFamily_iff]
            rfl
        rw [heq]
        exact Admissible.step (ih ι₀) (fun s hs => hQ hs)
          (fun s t hs hst ht => hup _ _ hs (Finset.map_subset_map.2 hst) ht)
    · have hne : ∀ i, ι i ≠ Fin.last n := fun i h => hlast ⟨i, h⟩
      let ι₀ : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun i => (ι i).castPred (hne i)) (fun a b hab => by
          rw [← Fin.castSucc_lt_castSucc_iff]
          simpa using ι.strictMono hab)
      have k1 : ∀ a : Finset (Fin m), a.map ι.toEmbedding = castUp n (a.map ι₀.toEmbedding) := by
        intro a
        simp only [castUp, Finset.map_map]
        congr 1
      have heq : restrictFamily ι (extendFamily n L Q) = restrictFamily ι₀ L := by
        ext s
        change s.map ι.toEmbedding ∈ extendFamily n L Q ↔ s.map ι₀.toEmbedding ∈ L
        rw [k1, castUp_mem_extendFamily_iff]
      rw [heq]
      exact ih ι₀

end
end AEC
