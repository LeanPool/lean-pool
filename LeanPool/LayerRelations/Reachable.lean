/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.CycleRows

/-!
# Reaching every letter from one start

Cyclic routing and transport to a fixed alphabet Fin (n+1).
-/

@[expose] public section

namespace NP13
variable {Q Q' : Type}

/-- A binary substitution with all letters reachable, a fixed first letter,
    a surjective binary coding, and a divisibility test on repeated levels. -/
def Witness (n d : ℕ) : Prop :=
  ∃ (φ : Fin (n + 1) → List (Fin (n + 1))) (h : Fin (n + 1) → Bool),
    (∀ x, (φ x).length = 2) ∧
    (∃ y, φ 0 = [0, y]) ∧
    (∀ x, ∃ r, x ∈ image φ r [0]) ∧
    (h 0 = false ∧ ∃ x, h x = true) ∧
    (∀ i j, i ≤ j → At φ h i = At φ h j → d ∣ j - i) ∧
    d ≤ R φ h

theorem mem_image (δ : Q → Bool → Q) (w : List Bool) (x : Q) :
    w.foldl δ x ∈ image (binary δ) w.length [x] := by
  induction w generalizing x with
  | nil => exact List.mem_singleton_self x
  | cons d w ih =>
    rw [List.length_cons, image_binary, List.foldl_cons, List.mem_append]
    cases d
    · exact Or.inl (ih _)
    · exact Or.inr (ih _)

/-- Transport the two transitions along a bijection of alphabets. -/
def rename (e : Q ≃ Q') (δ : Q → Bool → Q) (x : Q') (d : Bool) : Q' :=
  e (δ (e.symm x) d)

theorem rename_walk (e : Q ≃ Q') (δ : Q → Bool → Q) (w : List Bool) (x : Q) :
    w.foldl (rename e δ) (e x) = e (w.foldl δ x) := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [List.foldl_cons, List.foldl_cons]
    simp only [rename, Equiv.symm_apply_apply]
    exact ih _

theorem rename_at (e : Q ≃ Q') (δ : Q → Bool → Q) (h : Q → Bool)
    (n : ℕ) (x y : Q) :
    At (binary (rename e δ)) (h ∘ e.symm) n (e x) (e y) ↔
    At (binary δ) h n x y := by
  simp only [at_iff_rel, Rel, rename_walk, Function.comp_apply, Equiv.symm_apply_apply]

theorem realize [Fintype Q] {n d : ℕ} (card : Fintype.card Q = n + 1)
    (δ : Q → Bool → Q) (h : Q → Bool) (z : Q)
    (loop : δ z false = z) (reach : ∀ x, ∃ w : List Bool, w.foldl δ z = x)
    (blue : h z = false) (red : ∃ x, h x = true)
    (sep : ∀ i j, i ≤ j → At (binary δ) h i = At (binary δ) h j → d ∣ j - i) :
    Witness n d := by
  classical
  let e₀ := Fintype.equivFinOfCardEq card
  let e := e₀.trans (Equiv.swap (e₀ z) 0)
  have start : e z = 0 := Equiv.swap_apply_left _ _
  have sep' : ∀ i j, i ≤ j →
      At (binary (rename e δ)) (h ∘ e.symm) i = At (binary (rename e δ)) (h ∘ e.symm) j →
      d ∣ j - i := by
    intro i j le eq
    apply sep i j le
    funext x y
    apply propext
    rw [← rename_at e, ← rename_at e, eq]
  refine ⟨binary (rename e δ), h ∘ e.symm, fun _ => rfl, ?_, ?_, ?_, sep',
    count_ge _ _ _ sep'⟩
  · refine ⟨e (δ z true), ?_⟩
    rw [← start]
    simp only [binary, rename, Equiv.symm_apply_apply, loop]
  · intro x
    obtain ⟨w, hw⟩ := reach (e.symm x)
    have hmem := mem_image (rename e δ) w (e z)
    rw [rename_walk, hw, Equiv.apply_symm_apply, start] at hmem
    exact ⟨w.length, hmem⟩
  · obtain ⟨x, hx⟩ := red
    constructor
    · rw [← start, Function.comp_apply, Equiv.symm_apply_apply, blue]
    · exact ⟨e x, by rw [Function.comp_apply, Equiv.symm_apply_apply, hx]⟩

namespace Cycles
variable {t : ℕ} (q : ZMod t → ℕ) (base : ZMod t)

/-- Move cyclically to the next ring index. -/
def succIndex (i : ZMod t) : ZMod t := i + 1

theorem walk_true (i : ZMod t) (n : ℕ) :
    (List.replicate n true).foldl (step q succIndex base) (slot q i 0) =
      slot q (i + n) 0 := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero]; rfl
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih, Nat.cast_succ, ← add_assoc]
    rfl

theorem walk_false (i : ZMod t) (n : ℕ) :
    (List.replicate n false).foldl (step q succIndex base) (slot q i 0) =
      slot q i n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih, Nat.cast_succ]
    rfl

theorem reachable [NeZero t] [∀ i, NeZero (q i)] (x : State q) :
    ∃ w : List Bool, w.foldl (step q succIndex base) none = x := by
  rcases x with _ | ⟨i, u⟩
  · exact ⟨[], rfl⟩
  · refine ⟨true :: (List.replicate (i - succIndex base).val true ++
                     List.replicate u.val false), ?_⟩
    rw [List.foldl_cons, List.foldl_append]
    change (List.replicate u.val false).foldl (step q succIndex base)
      ((List.replicate (i - succIndex base).val true).foldl (step q succIndex base)
        (slot q (succIndex base) 0)) = _
    rw [walk_true, ZMod.natCast_zmod_val, add_sub_cancel, walk_false, ZMod.natCast_zmod_val]
    rfl

/-- Arbitrary nonempty families of positive lengths. No restrictions on
    multiplicities or coprimality. -/
theorem rings [NeZero t] [∀ i, NeZero (q i)] :
    Witness (∑ i, q i) (Finset.univ.lcm q) := by
  have pin : ∃ b, ∀ i, q i = 2 → q b = 2 := by
    by_cases hit : ∃ i, q i = 2
    · obtain ⟨b, hb⟩ := hit
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨0, fun i hi => (hit ⟨i, hi⟩).elim⟩
  obtain ⟨b, hb⟩ := pin
  apply realize (size q) (step q succIndex b) (color q) none rfl (reachable q b) rfl
  · exact ⟨slot q b 0, by simp [slot, color]⟩
  · exact fun _ _ le eq => recover hb le eq

end Cycles
end NP13
