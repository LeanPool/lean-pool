/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Absence

/-!
# A smallest generator for multiples of a power of the radix

Count trailing zero digits up to the exponent. Leading zeros and the empty word are allowed.
-/

@[expose] public section

namespace FactorBound.PowerTests

variable {s k : ℕ} (hk : 2 ≤ k)

/-- Increment a trailing-zero counter up to s, resetting it on every nonzero digit. -/
def step (u : Fin (s + 1)) (d : Fin k) : Fin (s + 1) :=
  if d.val = 0 then ⟨min s (u.val+1), by omega⟩ else 0

/-- The counter records divisibility by each tested power. -/
def good (u : Fin (s + 1)) (a : ℕ) (k : ℕ) : Prop :=
  ∀ i ≤ s, i ≤ u.val ↔ k^i ∣ a

include hk in
lemma advance {u : Fin (s + 1)} {a : ℕ} (h : good u a k) (d : Fin k) :
    good (step u d) (appendDigit a d) k := by
  intro i hi
  unfold step appendDigit
  cases i with
  | zero => simp
  | succ i =>
    split
    next z =>
      rw [z, Nat.add_zero (a*k), pow_succ, Nat.mul_dvd_mul_iff_right (by omega : 0 < k),
        ←h i (by omega)]
      dsimp
      omega
    next nz =>
      have no : ¬ k^(i+1) ∣ a*k+d.val := by
        intro hv
        have hd := dvd_trans (Nat.pow_dvd_pow k (show 1 ≤ i+1 by omega)) hv
        rw [pow_one, Nat.dvd_add_right (dvd_mul_left k a)] at hd
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) d.isLt hd
      simp [no]

include hk in
theorem generates (s : ℕ) :
    Generates (mark (k ^ s)) (Fin.last s) (step (k:=k)) (fun u => decide (s ≤ u.val)) := by
  have ok (w : List (Fin k)) :
      good (w.foldl step (Fin.last s)) (w.foldl appendDigit 0) k := by
    induction w using List.reverseRecOn with
    | nil =>
      intro i hi
      simp [hi]
    | append_singleton w d ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact advance hk ih d
  intro w
  exact decide_eq_decide.mpr (ok w s le_rfl)

/-- The word with first digit one followed by i zeros. -/
def powerWord (i : ℕ) : List (Fin k) :=
  [⟨1, by omega⟩] ++ List.replicate i ⟨0, by omega⟩

lemma value (i : ℕ) : (powerWord hk i).foldl appendDigit 0 = k ^ i := by
  induction i with
  | zero => simp [powerWord, appendDigit]
  | succ i ih =>
    unfold powerWord at *
    rw [List.replicate_succ', ←List.append_assoc, List.foldl_append, ih]
    simp [appendDigit, pow_succ]

include hk in
theorem generator_minimum (s : ℕ) :
    IsLeast {m : ℕ | ∃ (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
           Generates (mark (k ^ s)) q δ τ} (s + 1) := by
  refine ⟨⟨_, _, _, generates hk s⟩, ?_⟩
  rintro m ⟨q, δ, τ, h⟩
  let reach (i : Fin (s+1)) := (powerWord hk i.val).foldl δ q
  have suffix (i j : Fin (s+1)) :
      τ ((List.replicate (s-j.val) ⟨0, by omega⟩).foldl δ (reach i)) = true ↔
      j.val ≤ i.val := by
    have p := h (powerWord hk (i.val+(s-j.val)))
    rw [value] at p
    have eq : powerWord hk (i.val+(s-j.val)) =
        powerWord hk i.val ++ List.replicate (s-j.val) ⟨0, by omega⟩ := by
      simp only [powerWord, List.replicate_add, List.append_assoc]
    rw [eq, List.foldl_append] at p
    unfold reach
    rw [p, mark, decide_eq_true_eq, Nat.pow_dvd_pow_iff_le_right hk]
    omega
  have inj : Function.Injective reach := by
    intro i j equal
    have test (r : Fin (s+1)) : r.val ≤ i.val ↔ r.val ≤ j.val := by
      rw [←suffix i r, ←suffix j r, equal]
    exact Fin.ext (le_antisymm ((test i).mp le_rfl) ((test j).mpr le_rfl))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective reach inj

end FactorBound.PowerTests
