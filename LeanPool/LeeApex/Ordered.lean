/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Basic
public import LeanPool.LeeApex.Density
public import Mathlib.Data.Fintype.CardEmbedding

/-! The ordered adjacency sums count each uniform edge once per ordering. -/

@[expose] public section

namespace Apex
open Finset

variable {n : ℕ}

private theorem orderings {k : ℕ} (e : Finset (Fin n)) (he : e.card = k) :
    (univ.filter (fun f : Fin k → Fin n => univ.image f = e)).card = k.factorial := by
  let val (g : Fin k ↪ e) (i : Fin k) := (g i).val
  have hc : (univ : Finset (Fin k ↪ e)).card = k.factorial := by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, he,
      Nat.descFactorial_self]
  rw [← hc]
  symm
  refine card_bij (fun g _ => val g) ?_ ?_ ?_
  · intro g _
    refine mem_filter.mpr ⟨mem_univ _, eq_of_subset_of_card_le ?_ ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (g i).property
    · have hi : Function.Injective (val g) := Subtype.val_injective.comp g.injective
      rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, he]
  · intro g _ h _ hgh
    exact Function.Embedding.ext fun i => Subtype.ext (congrFun hgh i)
  · intro f hf
    have him := (mem_filter.mp hf).2
    have hi : Set.InjOn f ↑(univ : Finset (Fin k)) :=
      card_image_iff.mp (by rw [him, he, card_univ, Fintype.card_fin])
    have hm (i : Fin k) : f i ∈ e := by
      rw [← him]
      exact mem_image_of_mem f (mem_univ _)
    let g : Fin k ↪ e := ⟨fun i => ⟨f i, hm i⟩, fun _ _ heq =>
      hi (mem_univ _) (mem_univ _) (congrArg Subtype.val heq)⟩
    exact ⟨g, mem_univ _, rfl⟩

private theorem ordered_sum (G : Host n) {k : ℕ} (hu : Uniform k G) :
    (∑ f : Fin k → Fin n, if univ.image f ∈ G then (1 : ℝ) else 0) =
      (k.factorial : ℝ) * G.card := by
  calc
    _ = ∑ f : Fin k → Fin n, ∑ e ∈ G, if univ.image f = e then (1 : ℝ) else 0 := by
      simp only [sum_ite_eq]
    _ = ∑ _ ∈ G, (k.factorial : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [sum_boole, orderings e (hu e he)]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private theorem sum_tuples (k : ℕ) (F : (Fin (k + 1) → Fin n) → ℝ) :
    ∑ f, F f = ∑ x : Fin n, ∑ g : Fin k → Fin n, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n)).sum_comp F, Fintype.sum_prod_type]
  rfl

private theorem image_cons {k : ℕ} (x : Fin n) (f : Fin k → Fin n) :
    univ.image (Fin.cons x f : Fin (k + 1) → Fin n) = insert x (univ.image f) := by
  ext z
  simp [Fin.exists_fin_succ, eq_comm]

private theorem sum_four (F : Finset (Fin n) → ℝ) :
    (∑ f : Fin 4 → Fin n, F (univ.image f)) = ∑ x, ∑ y, ∑ z, ∑ w, F {x, y, z, w} := by
  simp only [sum_tuples 3, sum_tuples 2, sum_tuples 1, sum_tuples 0, Fintype.sum_unique,
    image_cons]
  simp

theorem volume_eq (G : Host n) (hu : Uniform 4 G) : volume G = 24 * (G.card : ℝ) := by
  have h := ordered_sum G hu
  rw [sum_four (fun e => if e ∈ G then (1 : ℝ) else 0)] at h
  rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial]] at h
  exact h

theorem mass_eq (G : Host n) (hu : Uniform 5 G) : mass G = 120 * (G.card : ℝ) := by
  have h := ordered_sum G hu
  rw [sum_tuples 4] at h
  simp only [image_cons] at h
  rw [show ((5 : ℕ).factorial : ℝ) = 120 by norm_num [Nat.factorial]] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun a _ => ?_
  rw [sum_four (fun e => if insert a e ∈ G then (1 : ℝ) else 0)]
  unfold D
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  by_cases he : ({a, x, y, z, w} : Finset (Fin n)) ∈ G <;> simp [edge, E, he]

end Apex
