/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.ColorCount

/-!
# A product lower bound for unequal row widths

Count injections independently on each row and account for a common permutation of the colours
just once. The number of distinct partitions also enters the input base.
-/

@[expose] public section

namespace FactorBound.Many

theorem palette {I : Type} [Fintype I] (rowEq : DecidableEq I)
    (p t : I → ℕ) (b : ℕ) (hn : 0 < ∑ i, t i)
    (colors : ∀ i, t i ≤ b) (room : ∀ i, t i < p i)
    (cop : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    ∃ c : ℕ, 0 < c ∧ (∏ i, b.descFactorial (t i)) ≤ c * b.factorial ∧
      let k := 1 + (∑ i, t i) + (∑ i, t i) * c
      let m := (∑ i, p i) + 1
      ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
        Generates h q δ τ ∧
        ∀ (v : ℕ) (s : Fin v) (f : Fin v → Col k → Option (Fin v)) (out : Fin v → Bool),
          (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → c ≤ v := by
  let _ : DecidableEq I := rowEq
  let n := ∑ i, t i
  let J := (i : I) → (Fin (t i) ↪ Fin b)
  let e : Fin n ≃ Σ i, Fin (t i) :=
    (Fintype.equivFinOfCardEq (by simp [n] : Fintype.card (Σ i, Fin (t i)) = n)).symm
  let mark (u : J) (z : Σ i, Fin (t i)) := u z.1 z.2
  let F (u : J) (x : Fin n) := mark u (e x)
  have inj : Function.Injective F := by
    intro u v h
    funext i
    apply Function.Embedding.ext
    intro r
    have h' := congrFun h (e.symm ⟨i, r⟩)
    unfold F at h'
    rw [e.apply_symm_apply] at h'
    exact h'
  obtain ⟨c, g, size, apart⟩ := unlabeled F inj
  have card : Fintype.card J = ∏ i, b.descFactorial (t i) := by
    simp [J, Fintype.card_pi]
  rw [card] at size
  have hpos : 0 < ∏ i, b.descFactorial (t i) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (Nat.descFactorial_pos.mpr (colors i)).ne')
  refine ⟨c, Nat.pos_of_mul_pos_right (hpos.trans_le size), size, ?_⟩
  have aux (u : J) (x y : Σ i, Fin (t i))
      (h : x.1 = y.1) (eq : mark u x = mark u y) : x = y := by
    obtain ⟨i, r⟩ := x
    obtain ⟨j, s⟩ := y
    change i = j at h
    subst j
    have : r = s := (u i).injective eq
    rw [this]
  apply partitions rowEq hn p (fun i => (Nat.zero_le _).trans_lt (room i)) cop
    (fun x => (e x).1) (fun x => (e x).2.val)
    (fun x => lt_of_le_of_lt (e x).2.isLt (room _)) _ (fun i => F (g i))
  · exact fun i x y h eq => e.injective (aux _ _ _ h eq)
  · exact apart
  · intro x y h e'
    apply e.injective
    generalize e x = a at *
    generalize e y = d at *
    obtain ⟨i, r⟩ := a
    obtain ⟨j, s⟩ := d
    change i = j at h
    subst j
    have : r = s := Fin.ext e'
    rw [this]

end FactorBound.Many
