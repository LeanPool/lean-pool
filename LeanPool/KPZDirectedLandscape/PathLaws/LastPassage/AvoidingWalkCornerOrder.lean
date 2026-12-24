/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! Pointwise order for the synchronous corner-flip construction of Corwin–Hammond,
Lemmas 2.6 and 2.7, §6. -/

@[expose] public section

namespace PathLaws.AvoidingWalk

/-- Integer heights of the walk rows at the labelled observation columns. -/
abbrev Heights (n m : ℕ) := Fin n → Fin (m + 2) → ℤ

/-- Corwin–Hammond, Lemmas 2.6 and 2.7: nearest-neighbor bridges with strict
row and lower-barrier constraints on the specified mesh times. -/
def Admissible {n m : ℕ} (S : Set (Fin (m + 2))) (barrier : Fin (m + 2) → ℤ)
    (left right : Fin n → ℤ) (parity : Fin (m + 2) → ℤ)
    (x : Heights n m) : Prop :=
  (∀ i, x i 0 = left i) ∧
  (∀ i, x i (Fin.last (m + 1)) = right i) ∧
  (∀ i s t, t.val = s.val + 1 →
    x i t = x i s + 1 ∨ x i t = x i s - 1) ∧
  (∀ i t, x i t % 2 = parity t % 2) ∧
  (∀ i j t, j.val = i.val + 1 → t ∈ S → x j t < x i t) ∧
  (∀ i t, t ∈ S → barrier t < x i t)

/-- Corwin–Hammond, §6: a proposed height change at one space-time site. -/
def propose {n m : ℕ} (x : Heights n m) (i : Fin n) (t : Fin (m + 2))
    (d : ℤ) : Heights n m :=
  fun j s => if j = i ∧ s = t then x j s + d else x j s

/-- Corwin–Hammond, §6: accept a proposed corner flip exactly when it remains
admissible; endpoint sites are never updated. -/
noncomputable def update {n m : ℕ} (S : Set (Fin (m + 2)))
    (barrier : Fin (m + 2) → ℤ) (left right : Fin n → ℤ)
    (parity : Fin (m + 2) → ℤ) (x : Heights n m)
    (i : Fin n) (t : Fin (m + 2)) (d : ℤ) : Heights n m :=
  by
    classical
    exact if 0 < t.val ∧ t.val < m + 1 ∧ Admissible S barrier left right parity (propose x i t d)
      then propose x i t d else x

end PathLaws.AvoidingWalk

namespace PathLaws.AvoidingWalk

private theorem up_transfer {n m : ℕ} {S : Set (Fin (m + 2))}
    {b c : Fin (m + 2) → ℤ} {l r L R : Fin n → ℤ}
    {p : Fin (m + 2) → ℤ} {x y : Heights n m} {i : Fin n} {t : Fin (m + 2)}
    (hx : Admissible S b l r p x) (hy : Admissible S c L R p y)
    (hxp : Admissible S b l r p (propose x i t 2))
    (hord : ∀ j s, x j s ≤ y j s) (heq : x i t = y i t)
    (ht : 0 < t.val ∧ t.val < m + 1) :
    Admissible S c L R p (propose y i t 2) := by
  -- Unpack the two admissible bridges and the accepted low proposal.
  rcases hx with ⟨_, _, hxstep, _, hxrow, _⟩
  rcases hy with ⟨hyl, hyr, hystep, hypar, hyrow, hybar⟩
  rcases hxp with ⟨_, _, hpstep, _, hprow, _⟩
  have ht0 : t ≠ 0 := by intro h; subst t; simp at ht
  have htlast : t ≠ Fin.last (m + 1) := by
    intro h; subst t; simp at ht
  -- Check endpoints, time steps, parity, row order, and the barrier in turn.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa [propose, Ne.symm ht0] using hyl j
  · intro j
    simpa [propose, Ne.symm htlast] using hyr j
  · -- At a changed time, nearest-neighbor steps and order force the corner.
    intro j s u hsu
    have hs := hystep j s u hsu
    have hxsu := hxstep j s u hsu
    have hp := hpstep j s u hsu
    have hoS := hord j s
    have hoU := hord j u
    by_cases hj : j = i
    · subst j
      by_cases hst : s = t
      · subst s
        have hut : u ≠ t := by intro h; subst u; omega
        simp [propose, hut] at hp ⊢
        omega
      · by_cases hut : u = t
        · subst u
          simp [propose, hst] at hp ⊢
          omega
        · simpa [propose, hst, hut] using hs
    · simpa [propose, hj] using hs
  · intro j s
    by_cases h : j = i ∧ s = t
    · rcases h with ⟨rfl, rfl⟩
      simp [propose, hypar]
    · simpa [propose, h] using hypar j s
  · -- Compare the affected adjacent row using the accepted proposal.
    intro j k s hjk hs
    have hyjk := hyrow j k s hjk hs
    have hxjk := hxrow j k s hjk hs
    have hpjk := hprow j k s hjk hs
    have hoj := hord j s
    have hok := hord k s
    by_cases hj : j = i ∧ s = t
    · rcases hj with ⟨rfl, rfl⟩
      have hk : k ≠ j := by intro h; subst k; omega
      simp [propose, hk] at hpjk ⊢
      omega
    · by_cases hk : k = i ∧ s = t
      · rcases hk with ⟨rfl, rfl⟩
        have hj' : j ≠ k := by intro h; subst j; omega
        simp [propose, hj'] at hpjk ⊢
        omega
      · simpa [propose, hj, hk] using hyjk
  · -- Transfer the barrier inequality at the changed site.
    intro j s hs
    have hb := hybar j s hs
    by_cases h : j = i ∧ s = t
    · rcases h with ⟨rfl, rfl⟩; simp [propose] at hb ⊢; omega
    · simpa [propose, h] using hb

end PathLaws.AvoidingWalk

namespace PathLaws.AvoidingWalk

private theorem down_transfer {n m : ℕ} {S : Set (Fin (m + 2))}
    {b c : Fin (m + 2) → ℤ} {l r L R : Fin n → ℤ}
    {p : Fin (m + 2) → ℤ} {x y : Heights n m} {i : Fin n} {t : Fin (m + 2)}
    (hx : Admissible S b l r p x) (hy : Admissible S c L R p y)
    (hyp : Admissible S c L R p (propose y i t (-2)))
    (hord : ∀ j s, x j s ≤ y j s) (hbar : ∀ s ∈ S, b s ≤ c s)
    (heq : x i t = y i t) (ht : 0 < t.val ∧ t.val < m + 1) :
    Admissible S b l r p (propose x i t (-2)) := by
  -- Unpack the two admissible bridges and the accepted high proposal.
  rcases hx with ⟨hxl, hxr, hxstep, hxpar, hxrow, hxbar⟩
  rcases hy with ⟨_, _, hystep, _, hyrow, _⟩
  rcases hyp with ⟨_, _, hpstep, _, hprow, hpbar⟩
  have ht0 : t ≠ 0 := by intro h; subst t; simp at ht
  have htlast : t ≠ Fin.last (m + 1) := by
    intro h; subst t; simp at ht
  -- Check endpoints, time steps, parity, row order, and the barrier in turn.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa [propose, Ne.symm ht0] using hxl j
  · intro j
    simpa [propose, Ne.symm htlast] using hxr j
  · -- At a changed time, nearest-neighbor steps and order force the corner.
    intro j s u hsu
    have hs := hxstep j s u hsu
    have hysu := hystep j s u hsu
    have hp := hpstep j s u hsu
    have hoS := hord j s
    have hoU := hord j u
    by_cases hj : j = i
    · subst j
      by_cases hst : s = t
      · subst s
        have hut : u ≠ t := by intro h; subst u; omega
        simp [propose, hut] at hp ⊢
        omega
      · by_cases hut : u = t
        · subst u
          simp [propose, hst] at hp ⊢
          omega
        · simpa [propose, hst, hut] using hs
    · simpa [propose, hj] using hs
  · intro j s
    by_cases h : j = i ∧ s = t
    · rcases h with ⟨rfl, rfl⟩
      simp [propose, hxpar]
    · simpa [propose, h] using hxpar j s
  · -- Compare the affected adjacent row using the accepted proposal.
    intro j k s hjk hs
    have hxjk := hxrow j k s hjk hs
    have hyjk := hyrow j k s hjk hs
    have hpjk := hprow j k s hjk hs
    have hoj := hord j s
    have hok := hord k s
    by_cases hj : j = i ∧ s = t
    · rcases hj with ⟨rfl, rfl⟩
      have hk : k ≠ j := by intro h; subst k; omega
      simp [propose, hk] at hpjk ⊢
      omega
    · by_cases hk : k = i ∧ s = t
      · rcases hk with ⟨rfl, rfl⟩
        have hj' : j ≠ k := by intro h; subst j; omega
        simp [propose, hj']
        omega
      · simpa [propose, hj, hk] using hxjk
  · -- Transfer the barrier inequality at the changed site.
    intro j s hs
    have hb := hxbar j s hs
    by_cases h : j = i ∧ s = t
    · rcases h with ⟨rfl, rfl⟩
      have hp := hpbar j s hs
      have hc := hbar s hs
      simp [propose] at hp ⊢
      omega
    · simpa [propose, h] using hb

end PathLaws.AvoidingWalk

namespace PathLaws.AvoidingWalk

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: synchronous admissible corner
flips preserve pointwise order, including when avoidance is imposed only on `S`. -/
theorem update_preserves_order {n m : ℕ} (S : Set (Fin (m + 2)))
    (b c : Fin (m + 2) → ℤ) (l r L R : Fin n → ℤ)
    (p : Fin (m + 2) → ℤ) (x y : Heights n m)
    (hx : Admissible S b l r p x) (hy : Admissible S c L R p y)
    (hord : ∀ j s, x j s ≤ y j s) (hbar : ∀ s ∈ S, b s ≤ c s)
    (i : Fin n) (t : Fin (m + 2)) (d : ℤ) (hd : d = 2 ∨ d = -2) :
    ∀ j s, update S b l r p x i t d j s ≤ update S c L R p y i t d j s := by
  classical
  -- Common parity makes any strict gap at least two.
  have hgap : ∀ j s, x j s < y j s → x j s + 2 ≤ y j s := by
    intro j s h
    have hxp := hx.2.2.2.1 j s
    have hyp := hy.2.2.2.1 j s
    omega
  intro j s
  by_cases hsite : j = i ∧ s = t
  · rcases hsite with ⟨rfl, rfl⟩
    by_cases heq : x j s = y j s
    · rcases hd with rfl | rfl
      · -- At equality an accepted low up-flip is also accepted above.
        by_cases ha : 0 < s.val ∧ s.val < m + 1 ∧
            Admissible S b l r p (propose x j s 2)
        · have hb : 0 < s.val ∧ s.val < m + 1 ∧
              Admissible S c L R p (propose y j s 2) :=
            ⟨ha.1, ha.2.1, up_transfer hx hy ha.2.2 hord heq ⟨ha.1, ha.2.1⟩⟩
          simp [update, ha, hb, propose, heq]
        · simp only [update, ite_eq_right ha]
          split <;> simp [propose, heq]
      · -- At equality an accepted high down-flip is also accepted below.
        by_cases hb : 0 < s.val ∧ s.val < m + 1 ∧
            Admissible S c L R p (propose y j s (-2))
        · have ha : 0 < s.val ∧ s.val < m + 1 ∧
              Admissible S b l r p (propose x j s (-2)) :=
            ⟨hb.1, hb.2.1, down_transfer hx hy hb.2.2 hord hbar heq ⟨hb.1, hb.2.1⟩⟩
          simp [update, ha, hb, propose, heq]
        · simp only [update, ite_eq_right hb]
          split <;> simp [propose, heq]
    · have hg := hgap j s (lt_of_le_of_ne (hord j s) heq)
      rcases hd with rfl | rfl <;> simp only [update] <;>
        split <;> split <;> simp [propose] <;> omega
  · -- Away from the selected site both configurations are unchanged.
    simp only [update]
    split <;> split <;> simpa [propose, hsite] using hord j s

end PathLaws.AvoidingWalk
