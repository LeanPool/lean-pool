/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Helpers for `chain_journey_budget`

The journeys joining a chain of boxes are the consecutive pairs of the zip of the list of starts `s₀
:: map q l` with the
list of ends `map p l ++ [e]`. This file proves the three elementary facts about such zips used for
the budget:
the sum of any potential difference telescopes, a pair predicate holds on every consecutive pair as
soon as it holds
for the first pair, the last pair, and the pairs forced by the ordering of the list, and a list of
integers with
increments at least `2S` inside an interval of length `L` has at most `L / (2S) + 1` entries. It
also picks
the exterior corners of the grid.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ChainJourneyBudgetAux

/-- The sum of the potential differences over the journeys telescopes. -/
theorem zip_sum_telescope {α : Type*} (f g : α → ℤ × ℤ) (ψ : ℤ × ℤ → ℝ) (e : ℤ × ℤ) :
    ∀ (l : List α) (s₀ : ℤ × ℤ),
      (((s₀ :: l.map g).zip (l.map f ++ [e])).map fun pr => ψ pr.2 - ψ pr.1).sum =
        ψ e - ψ s₀ - (l.map fun z => ψ (g z) - ψ (f z)).sum := by
  intro l
  induction l with
  | nil => intro s₀; simp
  | cons z l ih =>
    intro s₀
    have h1 : ((s₀ :: (z :: l).map g).zip ((z :: l).map f ++ [e])) =
        (s₀, f z) :: (((g z) :: l.map g).zip (l.map f ++ [e])) := by
      simp [List.map_cons, List.zip_cons_cons]
    rw [h1, List.map_cons, List.sum_cons, ih (g z), List.map_cons, List.sum_cons]
    ring

/-- A predicate on pairs which holds on the first pair, the last pair and the pairs forced by the
ordering of the
list holds on every consecutive pair. -/
theorem zip_forall {α : Type*} (f g : α → ℤ × ℤ) (e : ℤ × ℤ) (Q : ℤ × ℤ → ℤ × ℤ → Prop)
    (R : α → α → Prop) :
    ∀ (l : List α), (∀ z ∈ l, ∀ z' ∈ l, R z z' → Q (g z) (f z')) → l.Pairwise R →
      (∀ z ∈ l, Q (g z) e) → ∀ s₀ : ℤ × ℤ, Q s₀ e →
      (∀ z ∈ l, Q s₀ (f z)) → ∀ pr ∈ (s₀ :: l.map g).zip (l.map f ++ [e]), Q pr.1 pr.2 := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ s₀ hs _ pr hpr
    simp only [List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hpr
    subst hpr
    exact hs
  | cons z l ih =>
    intro hR hpw hend s₀ hs hstart pr hpr
    have h1 : ((s₀ :: (z :: l).map g).zip ((z :: l).map f ++ [e])) =
        (s₀, f z) :: (((g z) :: l.map g).zip (l.map f ++ [e])) := by
      simp [List.map_cons, List.zip_cons_cons]
    rw [h1, List.mem_cons] at hpr
    rcases hpr with hpr | hpr
    · subst hpr
      exact hstart z List.mem_cons_self
    · rw [List.pairwise_cons] at hpw
      exact ih (fun z₁ h₁ z₂ h₂ => hR z₁ (List.mem_cons_of_mem _ h₁) z₂ (List.mem_cons_of_mem _ h₂))
        hpw.2 (fun z' hz' => hend z' (List.mem_cons_of_mem _ hz')) (g z)
        (hend z List.mem_cons_self)
        (fun z' hz' => hR z List.mem_cons_self z' (List.mem_cons_of_mem _ hz') (hpw.1 z' hz')) pr
        hpr

/-- A list of reals with increments at least `δ` inside an interval has at most `(hi - lo) / δ + 1`
entries.
-/
theorem length_mul_le {α : Type*} (x : α → ℝ) (δ : ℝ) :
    ∀ (l : List α) (lo hi : ℝ), l.Pairwise (fun u v => δ ≤ x v - x u) → lo ≤ hi + δ →
      (∀ z ∈ l, lo ≤ x z ∧ x z ≤ hi) → (l.length : ℝ) * δ ≤ hi - lo + δ := by
  intro l
  induction l with
  | nil =>
    intro lo hi _ hlo _
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    linarith
  | cons z l ih =>
    intro lo hi hpw hlo hmem
    rw [List.pairwise_cons] at hpw
    have hz := hmem z List.mem_cons_self
    have hrec := ih (x z + δ) hi hpw.2 (by linarith [hz.2])
      (fun z' hz' => ⟨by linarith [hpw.1 z' hz'], (hmem z' (List.mem_cons_of_mem _ hz')).2⟩)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [hz.1, hrec]

/-- A level of the grid at distance less than one spacing below a given height. -/
theorem exists_aligned (S : ℕ) (hS : 0 < S) (c : ℤ) (x : ℝ) :
    ∃ t : ℤ, (S : ℤ) ∣ t - c ∧ x - S < (t : ℝ) ∧ (t : ℝ) ≤ x := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  refine ⟨c + (S : ℤ) * ⌊(x - c) / S⌋, ?_, ?_, ?_⟩
  · simp
  · have h1 := Int.lt_floor_add_one ((x - c) / S)
    have h2 : (x - c) / S * S = x - c := by field_simp
    push_cast
    nlinarith
  · have h1 := Int.floor_le ((x - c) / S)
    have h2 : (x - c) / S * S = x - c := by field_simp
    push_cast
    nlinarith

/-- The sum over the journeys of the increments plus six, in closed form. -/
theorem budget_sum (h : ℤ) (e : ℤ × ℤ) :
    ∀ (l : List (ℤ × ℤ)) (s₀ : ℤ × ℤ),
      (((s₀ :: l.map (fun z => (z.1 + h, z.2 + h))).zip
          (l.map (fun z => (z.1 - h, z.2 - h)) ++ [e])).map
        fun pr => (((pr.2.1 - pr.1.1 : ℤ) : ℝ) + ((pr.2.2 - pr.1.2 : ℤ) : ℝ) + 6)).sum =
        ((e.1 : ℝ) + e.2 - s₀.1 - s₀.2) + 6 + (l.length : ℝ) * (6 - 4 * h) := by
  intro l
  induction l with
  | nil => intro s₀; simp; ring
  | cons z l ih =>
    intro s₀
    have h1 : ((s₀ :: (z :: l).map (fun z => (z.1 + h, z.2 + h))).zip
        ((z :: l).map (fun z => (z.1 - h, z.2 - h)) ++ [e])) =
        (s₀, (z.1 - h, z.2 - h)) ::
          (((z.1 + h, z.2 + h) :: l.map (fun z => (z.1 + h, z.2 + h))).zip
            (l.map (fun z => (z.1 - h, z.2 - h)) ++ [e])) := by
      simp [List.map_cons, List.zip_cons_cons]
    rw [h1, List.map_cons, List.sum_cons, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    push_cast
    ring

/-- The main statement with the half spacing `h` as a free integer with `S = 2h`. -/
theorem chain_journey_budget_aux (S : ℕ) (h : ℤ) (hSh : (S : ℤ) = 2 * h) (hS : 2 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ), 0 ≤ L →
      ∃ s₀ e : ℤ × ℤ,
        (S : ℤ) ∣ s₀.1 - c.1 - h ∧ (S : ℤ) ∣ s₀.2 - c.2 - h ∧
        (S : ℤ) ∣ e.1 - c.1 - h ∧ (S : ℤ) ∣ e.2 - c.2 - h ∧
        ∀ l : List (ℤ × ℤ),
          l.Pairwise (fun u v => 2 * (S : ℤ) ≤ v.1 - u.1 ∧ 2 * (S : ℤ) ≤ v.2 - u.2) →
          (∀ z ∈ l, (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2 ∧
            a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L) →
          let starts : List (ℤ × ℤ) :=
            s₀ :: l.map (fun z => (z.1 + h, z.2 + h))
          let ends : List (ℤ × ℤ) :=
            l.map (fun z => (z.1 - h, z.2 - h)) ++ [e]
          (∀ pr ∈ starts.zip ends,
            pr.1.1 ≤ pr.2.1 ∧ pr.1.2 ≤ pr.2.2 ∧
            (S : ℤ) ∣ pr.1.1 - c.1 - h ∧ (S : ℤ) ∣ pr.1.2 - c.2 - h ∧
            (S : ℤ) ∣ pr.2.1 - c.1 - h ∧ (S : ℤ) ∣ pr.2.2 - c.2 - h) ∧
          ((starts.zip ends).map
              fun pr => (((pr.2.1 - pr.1.1 : ℤ) : ℝ) + ((pr.2.2 - pr.1.2 : ℤ) : ℝ) + 6)).sum ≤ C *
              (L + 1) ∧
          ∀ φ : ℤ × ℤ → ℝ,
            ((starts.zip ends).map fun pr => φ pr.2 - φ pr.1).sum =
              φ e - φ s₀ - (l.map fun z =>
                φ (z.1 + h, z.2 + h) - φ (z.1 - h, z.2 - h)).sum := by
  have hSpos : 0 < S := by omega
  have hSr : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hSz : (2 : ℤ) ≤ S := by exact_mod_cast hS
  have hhr : (S : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hSh
  refine ⟨12 * (S : ℝ) + 16, by positivity, ?_⟩
  intro c a L hL
  obtain ⟨s1, hs1d, hs1a, hs1b⟩ := exists_aligned S hSpos (c.1 + h) (a.1 - S)
  obtain ⟨s2, hs2d, hs2a, hs2b⟩ := exists_aligned S hSpos (c.2 + h) (a.2 - S)
  obtain ⟨e1, he1d, he1a, he1b⟩ := exists_aligned S hSpos (c.1 + h) (a.1 + L + 2 * S)
  obtain ⟨e2, he2d, he2a, he2b⟩ := exists_aligned S hSpos (c.2 + h) (a.2 + L + 2 * S)
  have hs1d' : (S : ℤ) ∣ s1 - c.1 - h := by simpa [sub_sub] using hs1d
  have hs2d' : (S : ℤ) ∣ s2 - c.2 - h := by simpa [sub_sub] using hs2d
  have he1d' : (S : ℤ) ∣ e1 - c.1 - h := by simpa [sub_sub] using he1d
  have he2d' : (S : ℤ) ∣ e2 - c.2 - h := by simpa [sub_sub] using he2d
  refine ⟨(s1, s2), (e1, e2), hs1d', hs2d', he1d', he2d', ?_⟩
  intro l hpw hmem
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- forward, aligned
    refine zip_forall (fun z : ℤ × ℤ => (z.1 - h, z.2 - h)) (fun z : ℤ × ℤ => (z.1 + h, z.2 + h))
      (e1, e2)
      (fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧
        (S : ℤ) ∣ x.1 - c.1 - h ∧ (S : ℤ) ∣ x.2 - c.2 - h ∧
        (S : ℤ) ∣ y.1 - c.1 - h ∧ (S : ℤ) ∣ y.2 - c.2 - h)
      (fun u v => 2 * (S : ℤ) ≤ v.1 - u.1 ∧ 2 * (S : ℤ) ≤ v.2 - u.2) l ?_ hpw ?_ (s1, s2) ?_ ?_
    · intro z hz z' hz' hzz
      obtain ⟨hz1, hz2, -⟩ := hmem z hz
      obtain ⟨hz1', hz2', -⟩ := hmem z' hz'
      refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_⟩
      · have : z.1 + h - c.1 - h = z.1 - c.1 := by ring
        simpa [this] using hz1
      · have : z.2 + h - c.2 - h = z.2 - c.2 := by ring
        simpa [this] using hz2
      · have : z'.1 - h - c.1 - h = (z'.1 - c.1) - S := by omega
        simpa [this] using dvd_sub hz1' (dvd_refl (S : ℤ))
      · have : z'.2 - h - c.2 - h = (z'.2 - c.2) - S := by omega
        simpa [this] using dvd_sub hz2' (dvd_refl (S : ℤ))
    · intro z hz
      obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩ := hmem z hz
      have hh : (h : ℝ) ≤ S := by linarith
      have k1 : ((z.1 + h : ℤ) : ℝ) ≤ (e1 : ℝ) := by push_cast; linarith
      have k2 : ((z.2 + h : ℤ) : ℝ) ≤ (e2 : ℝ) := by push_cast; linarith
      refine ⟨by exact_mod_cast k1, by exact_mod_cast k2, ?_, ?_, he1d', he2d'⟩
      · have : z.1 + h - c.1 - h = z.1 - c.1 := by ring
        simpa [this] using hz1
      · have : z.2 + h - c.2 - h = z.2 - c.2 := by ring
        simpa [this] using hz2
    · have k1 : (s1 : ℝ) ≤ (e1 : ℝ) := by linarith
      have k2 : (s2 : ℝ) ≤ (e2 : ℝ) := by linarith
      exact ⟨by exact_mod_cast k1, by exact_mod_cast k2, hs1d', hs2d', he1d', he2d'⟩
    · intro z hz
      obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩ := hmem z hz
      have hh : (h : ℝ) ≤ S := by linarith
      have k1 : (s1 : ℝ) ≤ ((z.1 - h : ℤ) : ℝ) := by push_cast; linarith
      have k2 : (s2 : ℝ) ≤ ((z.2 - h : ℤ) : ℝ) := by push_cast; linarith
      refine ⟨by exact_mod_cast k1, by exact_mod_cast k2, hs1d', hs2d', ?_, ?_⟩
      · have : z.1 - h - c.1 - h = (z.1 - c.1) - S := by omega
        simpa [this] using dvd_sub hz1 (dvd_refl (S : ℤ))
      · have : z.2 - h - c.2 - h = (z.2 - c.2) - S := by omega
        simpa [this] using dvd_sub hz2 (dvd_refl (S : ℤ))
  · -- budget
    refine le_of_eq_of_le (budget_sum h (e1, e2) l (s1, s2)) ?_
    have hlen := length_mul_le (fun z : ℤ × ℤ => (z.1 : ℝ)) (2 * (S : ℝ)) l a.1 (a.1 + L)
      (hpw.imp (fun {u v} huv => by
        have := huv.1
        exact_mod_cast this))
      (by linarith)
      (fun z hz => by
        obtain ⟨-, -, hz3, hz4, -⟩ := hmem z hz
        exact ⟨hz3, hz4⟩)
    have hm0 : (0 : ℝ) ≤ (l.length : ℝ) := Nat.cast_nonneg _
    have hm4 : 4 * (l.length : ℝ) ≤ (l.length : ℝ) * (2 * S) := by nlinarith
    have hmh : (l.length : ℝ) * (6 - 4 * h) = 6 * l.length - (l.length : ℝ) * (2 * S) := by
      rw [hhr]; ring
    have hSL : 0 ≤ (S : ℝ) * L := mul_nonneg (by linarith) hL
    dsimp only at hlen ⊢
    rw [hmh]
    nlinarith
  · -- telescoping
    intro φ
    exact zip_sum_telescope (fun z : ℤ × ℤ => (z.1 - h, z.2 - h))
      (fun z : ℤ × ℤ => (z.1 + h, z.2 + h)) φ (e1, e2) l (s1, s2)

end AhlbergHoffman.Strict.Improvement.ChainJourneyBudgetAux
