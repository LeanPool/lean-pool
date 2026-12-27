/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Basic
public import Mathlib.Tactic.FinCases

/-! The zero index permits all base homomorphisms. Positive indices exclude
identifications between any two base vertices. -/

@[expose] public section

namespace Apex
open Finset

variable {n t : ℕ} {G : Host n}

private theorem distinct (hu : Uniform 5 G) {a x y : Fin n} {p : Pair n}
    (he : E G a x y p) : [a, x, y, p.1, p.2].Nodup := by
  rw [List.nodup_iff_length_dedup_eq, ← List.card_toFinset]
  simpa using hu {a, x, y, p.1, p.2} he

private def labels (f : Fin 9 → Fin n) := [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8]

private theorem labels_injective (f : Fin 9 → Fin n) :
    (labels f).Nodup ↔ Function.Injective f := by
  have he : (labels f).get = f := by funext i; fin_cases i <;> rfl
  rw [List.nodup_iff_injective_get, he]
  exact Iff.rfl

private theorem fresh_iff (hu : Uniform 5 G) (j : ℕ) (f : Fin 9 → Fin n) (a : Fin n)
    (hp : E G a (f 0) (f 1) (f 3, f 4)) (hq : E G a (f 0) (f 2) (f 5, f 6))
    (hr : E G a (f 1) (f 2) (f 7, f 8)) :
    (Fresh (veto j {f 2}) (f 3, f 4) ∧
      Fresh (veto j {f 1, f 3, f 4}) (f 5, f 6) ∧
      Fresh (veto j {f 0, f 3, f 4, f 5, f 6}) (f 7, f 8)) ↔ (j ≠ 0 → Function.Injective f) := by
  by_cases hj : j = 0
  · simp [veto, hj, Fresh]
  have dp := (List.nodup_cons.mp (distinct hu hp)).2
  have dq := (List.nodup_cons.mp (distinct hu hq)).2
  have dr := (List.nodup_cons.mp (distinct hu hr)).2
  rw [← labels_injective]
  simp only [labels, Fresh, veto, hj, ite_false, mem_insert, mem_singleton, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true, or_false, and_true,
    not_or] at dp dq dr ⊢
  grind

private theorem excludes_apex (hu : Uniform 5 G) (f : Fin 9 → Fin n) (a : Fin n)
    (he : ∀ e ∈ triangle, insert a (e.image f) ∈ G) (i : Fin 9) : f i ≠ a := by
  have covered : ∀ x : Fin 9, ∃ e ∈ triangle, x ∈ e ∧ e.card = 4 := by decide +kernel
  obtain ⟨e, h, hi, hc⟩ := covered i
  rintro rfl
  have h5 := hu _ (he e h)
  rw [insert_eq_of_mem (mem_image_of_mem f hi)] at h5
  have h4 : (e.image f).card ≤ 4 := card_image_le.trans_eq hc
  omega

theorem mem_apices (hu : Uniform 5 G) (j : ℕ) (f : Fin 9 → Fin n) (a : Fin n) :
    a ∈ apices G j f ↔ (j ≠ 0 → Function.Injective f) ∧ (∀ i, f i ≠ a) ∧
      ∀ e ∈ triangle, insert a (e.image f) ∈ G := by
  have edges : (∀ e ∈ triangle, insert a (e.image f) ∈ G) ↔
      E G a (f 0) (f 1) (f 3, f 4) ∧ E G a (f 0) (f 2) (f 5, f 6) ∧
        E G a (f 1) (f 2) (f 7, f 8) := by
    simp [triangle, row, E]
  classical
  rw [apices, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨⟨hp, fp⟩,⟨hq, fq⟩,⟨hr, fr⟩⟩
    have he := edges.mpr ⟨hp, hq, hr⟩
    exact ⟨(fresh_iff hu j f a hp hq hr).mp ⟨fp, fq, fr⟩, excludes_apex hu f a he, he⟩
  · rintro ⟨hi, _, he⟩
    obtain ⟨hp, hq, hr⟩ := edges.mp he
    obtain ⟨fp, fq, fr⟩ := (fresh_iff hu j f a hp hq hr).mpr hi
    exact ⟨⟨hp, fp⟩,⟨hq, fq⟩,⟨hr, fr⟩⟩

theorem free_of_no_cone (hu : Uniform 5 G) (hc : ¬Cone G (t + 1)) (f : Fin 9 → Fin n) :
    (apices G 1 f).card ≤ t := by
  by_contra! hcount
  apply hc
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (t + 1)) ≤ Fintype.card (apices G 1 f) by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hcount)
  let b : Fin (t + 1) ↪ Fin n :=
    ⟨fun j => (g j).val, fun _ _ he => g.injective (Subtype.ext he)⟩
  have hb (j : Fin (t + 1)) := (mem_apices hu 1 f (b j)).mp (g j).property
  exact ⟨⟨f, (hb 0).1 one_ne_zero⟩, b, fun i j => (hb j).2.1 i,
    fun e he j => (hb j).2.2 e he⟩

end Apex
