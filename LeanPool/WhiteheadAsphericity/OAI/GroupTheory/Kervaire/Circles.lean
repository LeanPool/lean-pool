/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.VertexJoin

/-!
# Cycles of the face permutation

A circle records a complete face walk in the ribbon. We relate the circle to the orbit of
its initial dart and analyze how it changes under capping.
-/

@[expose] public section

namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Finite D]

/-- A closed walk following the permutation from a chosen starting dart. -/
def Circle (σ : Perm D) (o : D) (l : List D) : Prop :=
  (o :: (l ++ [o])).IsChain (fun x y ↦ σ x = y)

omit [Finite D] [DecidableEq D] in
lemma chain_mem_next (σ : Perm D) (o x : D) (l : List D)
    (hc : (x :: (l ++ [o])).IsChain (fun x y ↦ σ x = y)) {d : D} (hd : d ∈ x::l) :
    σ d ∈ l ++ [o] := by
  induction l generalizing x with
  | nil =>
    have hd' : d = x := by simpa using hd
    have hh : σ x = o := by simpa using hc
    simp [hd',hh]
  | cons y l ih =>
    have hh := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [hh.1,List.cons_append,List.mem_cons,true_or]
    · exact List.mem_cons_of_mem _ (ih y hh.2 hd)

omit [DecidableEq D] in
lemma circle_cycles (σ : Perm D) (o : D) (l : List D) (hc : Circle σ o l) (d : D) :
    σ.SameCycle o d ↔ d ∈ o::l := by
  have hm : ∀ d ∈ o::l, σ d ∈ o::l := by
    intro d hd
    have hh := chain_mem_next σ o o l hc hd
    simpa [or_comm] using hh
  constructor
  · intro hd
    obtain ⟨n,hn⟩ := hd.exists_nat_pow_eq
    have hi : ∀ n : ℕ, (σ^n) o ∈ o::l := by
      intro n; induction n with
      | zero => exact List.mem_cons_self
      | succ n ih => rw [pow_succ',mul_apply]; exact hm _ ih
    exact hn ▸ hi n
  · intro hd
    let : Trans σ.SameCycle σ.SameCycle σ.SameCycle := ⟨fun h₁ h₂ ↦ h₁.trans h₂⟩
    have hcc : (o :: (l++[o])).IsChain σ.SameCycle :=
      List.IsChain.imp (R := fun x y ↦ σ x = y) (fun x y h ↦ h ▸ SameCycle.rfl.apply_right) hc
    rcases List.mem_cons.mp hd with rfl | hd
    · exact SameCycle.rfl
    · exact hcc.rel_cons (List.mem_append.mpr (Or.inl hd))

omit [DecidableEq D] in
lemma circle_mem_apply (σ : Perm D) (o : D) (l : List D) (hc : Circle σ o l) {d : D}
    (hd : d ∈ o::l) : σ d ∈ o::l :=
  (circle_cycles σ o l hc _).mp (((circle_cycles σ o l hc _).mpr hd).apply_right)

omit [DecidableEq D] in
lemma sameCycle_two (σ : Perm D) {x y z : D} (hx : σ x = y) (hy : σ y = x)
    (hz : σ.SameCycle x z) : z = x ∨ z = y := by
  obtain ⟨n,hn⟩ := hz.exists_nat_pow_eq
  have hi : ∀ n : ℕ, (σ^n) x = x ∨ (σ^n) x = y := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rw [pow_succ',mul_apply]; rcases ih with h | h <;> simp only
      [h,hx,hy,true_or,or_true]
  simpa only [hn] using hi n

omit [Finite D] in
lemma chain_cap (σ : Perm D) (pre post : List D) {d x y : D}
    (hc : (pre ++ d::x::y::post).IsChain (fun x y ↦ σ x = y))
    (hxy : x ≠ y) (hno : ∀ z ∈ pre ++ d::post, z ≠ x ∧ z ≠ y) :
    (pre ++ d::post).IsChain (fun a b ↦ erase (erase σ x) y a = b) := by
  obtain ⟨hpre,hd,hxy',hpost⟩ := by
    simpa only [List.isChain_append_cons_cons,List.isChain_cons_cons] using hc
  apply List.isChain_split.mpr
  constructor
  · apply hpre.imp_of_mem_imp
    intro a b ha hb hab
    have hma : a ∈ pre ++ d::post := by
      simpa only [List.mem_append,List.mem_singleton,List.mem_cons] using
        (List.mem_append.mp ha).imp_right (fun h ↦ Or.inl (List.mem_singleton.mp h))
    have hmb : b ∈ pre ++ d::post := by
      simpa only [List.mem_append,List.mem_singleton,List.mem_cons] using
        (List.mem_append.mp hb).imp_right (fun h ↦ Or.inl (List.mem_singleton.mp h))
    rw [cap_vertex_other σ hxy hxy' (hno a hma).1 (hno a hma).2, hab,
          ite_eq_right (hno b hmb).1]
  · cases post with
    | nil => exact List.IsChain.singleton _
    | cons z post =>
      obtain ⟨hyz,htail⟩ := List.isChain_cons_cons.mp hpost
      apply List.isChain_cons_cons.mpr
      constructor
      · rw [cap_vertex_other σ hxy hxy' (hno d (by simp)).1 (hno d (by simp)).2,hd,ite_eq_left
        rfl,hyz]
      · apply htail.imp_of_mem_imp
        intro a b ha hb hab
        have hma : a ∈ pre ++ d::z::post :=
          List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ha))
        have hmb : b ∈ pre ++ d::z::post :=
          List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hb))
        rw [cap_vertex_other σ hxy hxy' (hno a hma).1 (hno a hma).2, hab,
          ite_eq_right (hno b hmb).1]
end

-- The single-variable word reduction is omitted from this excerpt.
end KervaireRibbon
end
end OAI
