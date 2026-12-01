/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Erase

/-! # Finite order independence from an invariant and active diamonds -/

@[expose] public section

namespace ART

/-- Permuting a list of distinct active labels preserves the resulting
state. The pairwise diamond is required only in states satisfying the
invariant and for labels still active there. This is the finite induction
used after the geometric stable-family invariant is established. -/
theorem foldl_eq_of_active_diamonds {ι σ : Type*} [DecidableEq ι]
    (step : ι → σ → σ) (P : Finset ι → σ → Prop)
    (hstep : ∀ S x, P S x → ∀ i ∈ S, P (S.erase i) (step i x))
    (hdiamond : ∀ S x, P S x → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      step j (step i x) = step i (step j x))
    {l₁ l₂ : List ι} (hperm : l₁.Perm l₂) (S : Finset ι) (x : σ)
    (hP : P S x) (hnodup : l₁.Nodup) (hmem : ∀ i ∈ l₁, i ∈ S) :
    l₁.foldl (fun y i => step i y) x = l₂.foldl (fun y i => step i y) x := by
  induction hperm generalizing S x with
  | nil => rfl
  | @cons a l₁ l₂ hperm ih =>
    have ha : a ∈ S := hmem a (List.mem_cons_self)
    have htail := (List.nodup_cons.mp hnodup)
    simp only [List.foldl_cons]
    apply ih (S.erase a) (step a x) (hstep S x hP a ha) htail.2
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun heq => htail.1 (heq ▸ hi), hmem i (List.mem_cons_of_mem a hi)⟩
  | swap a b l =>
    have hb : b ∈ S := hmem b List.mem_cons_self
    have ha : a ∈ S := hmem a (List.mem_cons_of_mem b List.mem_cons_self)
    have hne : b ≠ a := by
      intro heq
      exact (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self)
    simp only [List.foldl_cons]
    rw [hdiamond S x hP b hb a ha hne]
  | @trans l₁ l₂ l₃ hperm₁ hperm₂ ih₁ ih₂ =>
    apply (ih₁ S x hP hnodup hmem).trans
    apply ih₂ S x hP (hperm₁.nodup_iff.mp hnodup)
    intro i hi
    exact hmem i (hperm₁.mem_iff.mpr hi)

end ART
