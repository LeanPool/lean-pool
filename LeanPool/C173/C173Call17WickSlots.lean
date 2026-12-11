/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Init.Grind

/-! # Finite labeled Wick contractions for C173

The list contains *occurrences*. Equal labels (including coincident times,
sites, or transformed legs) do not merge distinct occurrences.
-/

@[expose] public section
namespace C173.Call17

/-- Choose one occurrence and delete just that one, retaining order in the rest.
Duplicate outputs are intentional when distinct occurrences have equal labels. -/
def chooseOne {L : Type} : List L → List (L × List L)
  | [] => []
  | a :: as => (a, as) :: (chooseOne as).map (fun p => (p.1, a :: p.2))

/-- Each alternative deletes one occurrence, including when labels are repeated. -/
theorem chooseOne_length {L : Type} (xs : List L) (p : L × List L)
    (hp : p ∈ chooseOne xs) : p.2.length + 1 = xs.length := by
  induction xs generalizing p with
  | nil => simp [chooseOne] at hp
  | cons a as ih =>
    simp only [chooseOne, List.mem_cons, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, he⟩
    · subst p
      simp
    · subst p
      simp only [List.length_cons]
      have := ih q hq
      omega

/-- A list of n occurrences gives n choices, not a set of distinct labels. -/
theorem chooseOne_card {L : Type} (xs : List L) :
    (chooseOne xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [chooseOne, ih]

open Lean.Grind

/-- Finite partial matchings: the first occurrence is a mean singleton or
is contracted with one later occurrence; recurse after deleting used occurrences. -/
def wickFuel {L R : Type} [CommRing R] (μ : L → R) (C : L → L → R) :
    Nat → List L → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | n+1, a :: as => μ a * wickFuel μ C n as +
    ((chooseOne as).map (fun p => C a p.1 * wickFuel μ C n p.2)).sum

private theorem sum_map_congr {A R : Type} [CommRing R] (l : List A)
    (f g : A → R) (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, ha, hs]

/-- The exact finite Wick polynomial implements any moment functional with the
Gaussian first-occurrence recursion. Stein/MGF for the actual finite Gaussian
law is an explicit premise, not an assumption hidden in the data. -/
theorem wick_matches_moment {L R : Type} [CommRing R]
    (μ : L → R) (C : L → L → R) (M : List L → R)
    (h0 : M [] = 1)
    (hrec : ∀ a as, M (a :: as) = μ a * M as +
      ((chooseOne as).map (fun p => C a p.1 * M p.2)).sum) :
    ∀ n xs, xs.length ≤ n → wickFuel μ C n xs = M xs := by
  intro n
  induction n with
  | zero =>
    intro xs hxs
    cases xs with
    | nil => exact h0.symm
    | cons a as => simp at hxs
  | succ n ih =>
    intro xs hxs
    cases xs with
    | nil => exact h0.symm
    | cons a as =>
      have hlen : as.length ≤ n := by simpa using hxs
      simp only [wickFuel, hrec, ih as hlen]
      have hs := sum_map_congr (chooseOne as)
        (fun p => C a p.1 * wickFuel μ C n p.2)
        (fun p => C a p.1 * M p.2) (fun p hp => by
          have hlen' := chooseOne_length as p hp
          rw [ih p.2 (by omega)])
      rw [hs]

/-- Gaussian MGF's mixed coefficient has no residual half when the covariance is
symmetric and the two labeled occurrences differ. -/
theorem symmetric_mixed_covariance {R : Type} [CommRing R] (half c x y : R)
    (hhalf : 2*half = 1) :
    half * (c*x*y + c*y*x) = c*x*y := by
  grind

end C173.Call17
