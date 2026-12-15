/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GlobalSeries
public import LeanPool.EffectiveBGT.Volume

/-! The first direction is adapted from SCTree in the constant-power project.
Class bounds give all bracket trees of the prescribed weight,
including bracketings other than iterated left commutators. -/
@[expose] public noncomputable section
namespace BGT.Layers
open Subgroup Global.Window Local.Chart
open scoped commutatorElement

variable {G M : Type} [Group G] [Group M] {r n : ℕ}

open Classical in
theorem rotate {A B C I : Subgroup M} [I.Normal] (a : ⁅⁅B, C⁆, A⁆ ≤ I)
    (b : ⁅⁅C, A⁆, B⁆ ≤ I) : ⁅⁅A, B⁆, C⁆ ≤ I := by
  let f := QuotientGroup.mk' I
  have e (U V W : Subgroup M) :
      ⁅⁅U, V⁆, W⁆ ≤ I ↔ ⁅⁅U.map f, V.map f⁆, W.map f⁆ = ⊥ := by
    rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact (e A B C).mpr (commutator_commutator_eq_bot_of_rotate
    ((e B C A).mp a) ((e C A B).mp b))

open Classical in
theorem lower_comm (M : Type) [Group M] (a b : ℕ) :
    ⁅(⊤ : Subgroup M).lowerCentralSeries a, (⊤ : Subgroup M).lowerCentralSeries b⁆ ≤ (⊤ : Subgroup
        M).lowerCentralSeries (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    rw [commutator_comm, Nat.zero_add]
    exact le_rfl
  | succ a ih =>
    change ⁅⁅(⊤ : Subgroup M).lowerCentralSeries a,⊤⁆, (⊤ : Subgroup M).lowerCentralSeries b⁆ ≤ _
    apply rotate
    · rw [commutator_comm (⊤ : Subgroup M), commutator_comm,
        show a + 1 + b + 1 = a + (b + 1) + 1 by omega]
      exact ih (b + 1)
    rw [commutator_comm ((⊤ : Subgroup M).lowerCentralSeries b), show a + 1 + b + 1 = a + b + 1 +
        1 by omega]
    exact commutator_mono (ih b) le_rfl

open Classical in
theorem flip_letter (g : Fin r → M) (l : Local.Letter r) :
    signed g (l.1,!l.2) = (signed g l)⁻¹ := by
  rcases l with ⟨i, _|_⟩ <;> simp [Global.Window.signed]

open Classical in
theorem reverse_eval (g : Fin r → M) (w : Local.Word r) :
    eval g (Local.reverseSigns w) = (eval g w)⁻¹ := by
  induction w with
  | nil => simp [eval, Local.reverseSigns]
  | cons a w ih =>
    change eval g (Local.reverseSigns (a::w)) = (signed g a * eval g w)⁻¹
    rw [show Local.reverseSigns (a::w) = Local.reverseSigns w ++ [(a.1,!a.2)] by
      simp [Local.reverseSigns]]
    simp only [eval, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      mul_inv_rev, flip_letter] at ih ⊢
    rw [ih]

open Classical in
theorem eval_tree (g : Fin r → M) {w : Local.Word r} (h : Local.Tree n w) :
    eval g w ∈ (⊤ : Subgroup M).lowerCentralSeries (n - 1) := by
  induction h with
  | leaf => exact mem_top _
  | @node i j v w a b ih kh =>
    have e : eval g (Local.bracket v w) = ⁅(eval g v)⁻¹, (eval g w)⁻¹⁆ := by
      have u := reverse_eval g v
      have z := reverse_eval g w
      simp only [Local.bracket, eval, List.map_append, List.prod_append, commutatorElement_def,
        _root_.inv_inv] at u z ⊢
      rw [u, z]
    rw [e, show i + j - 1 = i - 1 + (j - 1) + 1 by have := a.bound.1; have := b.bound.1; omega]
    exact lower_comm M _ _ (commutator_mem_commutator
      (((⊤ : Subgroup M).lowerCentralSeries _).inv_mem ih) (((⊤ : Subgroup M).lowerCentralSeries
          _).inv_mem kh))

open Classical in
theorem tree_nil [Group.IsNilpotent M] (g : Fin r → M)
    (cls : Group.nilpotencyClass M ≤ n) {w : Local.Word r} (h : Local.Tree (n + 1) w) :
    eval g w = 1 := by
  have z : eval g w ∈ (⊤ : Subgroup M).lowerCentralSeries n := eval_tree g h
  rw [Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr cls] at z
  exact mem_bot.mp z

open Classical in
theorem series_tree {g : Fin r → M} (gen : closure (Set.range g) = ⊤)
    (nil : ∀ w, Local.Tree (n + 1) w → eval g w = 1) :
    upperCentralSeries M n = ⊤ := by
  have lemma' (i j : ℕ) (e : i + j = n + 1) (w : Local.Word r) (tree : Local.Tree i w) :
      eval g w ∈ upperCentralSeries M j := by
    induction j generalizing i w with
    | zero =>
      rw [Nat.add_zero] at e
      exact nil _ (e ▸ tree)
    | succ j ih =>
      apply inv_mem_iff.mp
      apply Global.central_step gen
      intro a
      have z := ih (i + 1) (by omega) _ (Local.Tree.node tree (.leaf (a, false)))
      have q := reverse_eval g w
      simp only [Local.bracket, eval, List.map_append, List.prod_append] at q z
      rw [q] at z
      simpa [eval, Global.Window.signed, Local.reverseSigns, mul_assoc] using z
  apply top_unique
  rw [← gen]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨i, rfl⟩
  simpa [eval, Global.Window.signed] using lemma' 1 n (by omega) _ (.leaf (i, true))

end BGT.Layers
