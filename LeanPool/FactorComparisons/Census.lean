/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Saturated
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counts for zero length and saturated lengths

Count the actual sets of residual languages, with independent start coordinates.
-/

@[expose] public section

namespace MarkerWindows

variable {p k R : ℕ}

theorem rank_range {X Y Z : Type} (f : X → Y) (tag : X → Z)
    (surj : Function.Surjective tag)
    (ker : ∀ x y, tag x = tag y ↔ f x = f y) :
    Nat.card (Set.range f) = Nat.card Z := by
  obtain ⟨g, hg⟩ := surj.hasRightInverse
  let t : Z → Set.range f := fun z => ⟨f (g z), g z, rfl⟩
  have inj : Function.Injective t := by
    intro x y q
    have e := (ker (g x) (g y)).mpr (congrArg Subtype.val q)
    exact (hg x).symm.trans (e.trans (hg y))
  have onto : Function.Surjective t := by
    rintro ⟨_, x, rfl⟩
    exact ⟨tag x, Subtype.ext ((ker _ _).mp (hg _))⟩
  exact (Nat.card_congr (Equiv.ofBijective t ⟨inj, onto⟩)).symm

theorem Counts.tag {n : ℕ} {E : ℕ → ℕ → Prop} (h : Counts E n) :
    ∃ tag : ℕ → Fin n, Function.Surjective tag ∧ ∀ x y, tag x = tag y ↔ E x y := by
  obtain ⟨f, b, s, e⟩ := h
  refine ⟨fun x => ⟨f x, b x⟩, ?_, fun x y => ?_⟩
  · intro i
    obtain ⟨a, l⟩ := s i.val i.isLt
    exact ⟨a, Fin.ext l⟩
  exact ⟨fun u => (e x y).mp (congrArg Fin.val u), fun u => Fin.ext ((e x y).mpr u)⟩

/-- Residual for a zero-length query at the given pair of starts. -/
def atZero (p k : ℕ) (w : ℕ × ℕ) := zres k p w.1 w.2

/-- Residual for a length covering at least one whole period. -/
def atFull (p k : ℕ) (w : ℕ × ℕ × {n : ℕ // p ≤ n}) :=
  residual k p (query w.1 w.2.1 w.2.2.val)

theorem zero_size (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R) :
    Nat.card (Set.range (atZero p k)) = total p k (vz p) 1 R ^ 2 := by
  have pp : 0 < p := by omega
  have h : Counts (zh p k) (total p k (vz p) 1 R) :=
    history_count (b:=fun _ => 0) pp hk (zNest pp hk) R (by decide)
      (zTop hp (by simpa using big))
  obtain ⟨f, s, e⟩ := h.tag
  let t (x : ℕ) := f (opp p x)
  have u : Function.Surjective t := by
    intro i
    obtain ⟨x, rfl⟩ := s i
    refine ⟨opp p x, (e _ _).mpr ?_⟩
    exact respects pp ((flip_twice pp x).of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  let g (w : ℕ × ℕ) := (t w.1, t w.2)
  have w : Function.Surjective g := by
    rintro ⟨i, j⟩
    obtain ⟨a, rfl⟩ := u i
    obtain ⟨b, rfl⟩ := u j
    exact ⟨(a, b), rfl⟩
  have v (x y : ℕ × ℕ) : g x = g y ↔ atZero p k x = atZero p k y := by
    simp only [g, t, Prod.mk.injEq, e, atZero, zsplit hp hk big]
  rw [rank_range _ _ w v, Nat.card_prod, Nat.card_fin, pow_two]

theorem full_size (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R) :
    Nat.card (Set.range (atFull p k)) = total p k (va p) 1 R := by
  have pp : 0 < p := by omega
  have h : Counts (ah p k) (total p k (va p) 1 R) :=
    history_count pp hk (aNest pp hk) R (by decide) (aTop pp (by simpa using big))
  obtain ⟨f, s, e⟩ := h.tag
  let g (w : ℕ × ℕ × {n : ℕ // p ≤ n}) := f (delta p w.1 w.2.1)
  have w : Function.Surjective g := by
    intro i
    obtain ⟨x, rfl⟩ := s i
    refine ⟨(0, x, ⟨p, le_rfl⟩), (e (delta p 0 x) x).mpr ?_⟩
    have z : delta p 0 x ≡ x [MOD p] := by
      simp [delta, opp]
    exact respects pp (z.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  have v (x y : ℕ × ℕ × {n : ℕ // p ≤ n}) : g x = g y ↔ atFull p k x = atFull p k y := by
    rw [atFull, atFull, asplit pp hk x.2.2.property y.2.2.property]
    exact e _ _
  rw [rank_range _ _ w v, Nat.card_fin]

end MarkerWindows
