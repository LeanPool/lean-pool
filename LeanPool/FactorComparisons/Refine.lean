/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput

/-!
# How many classes split at a visible layer

Exactly count the classes split off by a layer of visible residues.
-/

@[expose] public section

namespace MarkerWindows

/-- A surjective labeling by numbers below n, with fibers described by E. -/
def Counts (E : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ a, f a < n) ∧ (∀ i < n, ∃ a, f a = i) ∧
    ∀ x y, f x = f y ↔ E x y

/-- Equal labels or two labels outside the visible range. -/
def hit (v a b : ℕ) : Prop := a = b ∨ (v ≤ a ∧ v ≤ b)

theorem same_hits (v a b : ℕ) :
    (∀ i < v, i = a ↔ i = b) ↔ hit v a b := by
  constructor
  · intro h
    by_cases x : a < v
    · exact Or.inl ((h a x).mp rfl)
    by_cases y : b < v
    · exact Or.inl ((h b y).mpr rfl).symm
    exact Or.inr ⟨by omega, by omega⟩
  · rintro (rfl|⟨_, _⟩) i hi <;> omega

theorem step {M m v n : ℕ} {E : ℕ → ℕ → Prop} {coord : ℕ → ℕ}
    (hm : 0 < m) (h : m ∣ M) (small : ∀ a, coord a < M)
    (onto : ∀ u < M, ∃ a, coord a = u)
    (respect : ∀ a b, coord a ≡ coord b [MOD m] → E a b)
    (recover : ∀ a b, coord a < v → E a b → coord a ≡ coord b [MOD m])
    (prev : Counts E n) :
    Counts (fun x y => hit v (coord x) (coord y) ∧ E x y) (min v (M-m) + n) := by
  obtain ⟨f, lt, sur, ker⟩ := prev
  have le := Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le _) (small 0)) h
  have sub : m ∣ M-m := Nat.dvd_sub h (dvd_refl _)
  let D := min v (M-m)
  let tag := fun a => if coord a < D then coord a else D + f a
  have eq (a b : ℕ) (l : D ≤ coord a) (r : D ≤ coord b)
      (g : E a b) (s : coord a < v) : coord a = coord b := by
    have congr := recover a b s g
    have p : D = M-m := by unfold D at *; omega
    have aa := small a
    have bb := small b
    have x := Nat.ModEq.add_left_cancel' (M-m) (a:=coord a-(M-m)) (b:=coord b-(M-m))
      (n:=m) (by rw [Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega)]; exact congr)
    unfold Nat.ModEq at x
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at x
    omega
  refine ⟨tag, ?_, ?_, ?_⟩
  · intro a
    have := lt a
    change tag a < D+n
    unfold tag
    split <;> omega
  · intro i hi
    change i < D+n at hi
    by_cases a : i < D
    · obtain ⟨x, e⟩ := onto i (by unfold D at *; omega)
      exact ⟨x, by simp [tag, e, a]⟩
    obtain ⟨x, g⟩ := sur (i-D) (by omega)
    have b := Nat.mod_lt (coord x) hm
    obtain ⟨y, e⟩ := onto (M-m + coord x % m) (by omega)
    have c : f y = f x := by
      apply (ker y x).mpr
      apply respect
      rw [e]
      unfold Nat.ModEq
      simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd sub]
    refine ⟨y, ?_⟩
    have d : D ≤ coord y := by unfold D; omega
    rw [show tag y = D + f y by simp [tag, Nat.not_lt.mpr d], c, g]
    omega
  · intro x y
    by_cases a : coord x < D
    · have c : coord x < v := by unfold D at a; omega
      unfold tag hit
      rw [ite_eq_left a]
      split
      · exact ⟨fun e => ⟨Or.inl e, respect x y (by rw [e])⟩,
          fun e => by rcases e.1 with h|h <;> omega⟩
      · omega
    by_cases b : coord y < D
    · have c : coord y < v := by unfold D at b; omega
      unfold tag hit
      rw [ite_eq_right a, ite_eq_left b]
      omega
    rw [show tag x = D+f x by simp [tag, a], show tag y = D+f y by simp [tag, b],
        Nat.add_left_cancel_iff, ker]
    refine ⟨fun e => ⟨?_, e⟩, And.right⟩
    by_cases p : coord x < v
    · exact Or.inl (eq x y (by omega) (by omega) e p)
    by_cases q : coord y < v
    · have r := (ker y x).mp ((ker x y).mpr e).symm
      exact Or.inl (eq y x (by omega) (by omega) r q).symm
    exact Or.inr ⟨by omega, by omega⟩

end MarkerWindows
