/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.HexBoard
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Two crossing nets meet, from the Hex board

Index board `{0..K} × {0..L}` and the displacement `F(k, l) = ((p k).1 - (q l).1, (q l).2 - (p
k).2)`.
Colour a cell black when the first coordinate of `F` dominates in absolute value and white
otherwise.
Along a chain of cells in the triangulated grid, `F` moves by at most `2h` in each coordinate.
A black chain from the column `0` to the column `K` carries the first coordinate of `F` from a
nonpositive
to a nonnegative value, so it contains a cell where that coordinate is at most `2h` in absolute
value, and
the second coordinate is no larger.
A white chain from the row `0` to the row `L` does the same with the roles of the coordinates
exchanged.
`hexBoard` supplies one of the two chains.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.PlanarCrossingNetAux

/-- Along a chain whose real-valued function moves by at most `d` at each step, a function that is
nonpositive at the head and nonnegative at the last element is at most `d` in absolute value
somewhere on the chain. -/
lemma exists_small_of_isChain {α : Type*} (R : α → α → Prop) (f : α → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hstep : ∀ a b, R a b → |f b - f a| ≤ d) :
    ∀ (l : List α), l ≠ [] → l.IsChain R → (∀ a, l.head? = some a → f a ≤ 0) →
      (∀ a, l.getLast? = some a → 0 ≤ f a) → ∃ x ∈ l, |f x| ≤ d
  | [], h, _, _, _ => absurd rfl h
  | [a], _, _, h0, h1 => by
      have h2 : f a ≤ 0 := h0 a rfl
      have h3 : 0 ≤ f a := h1 a rfl
      refine ⟨a, by simp, ?_⟩
      rw [le_antisymm h2 h3, abs_zero]
      exact hd
  | a :: b :: l, _, hc, h0, h1 => by
      rw [List.isChain_cons_cons] at hc
      have h2 : f a ≤ 0 := h0 a rfl
      by_cases hb : f b ≤ 0
      · obtain ⟨x, hx, hxd⟩ := exists_small_of_isChain R f d hd hstep (b :: l) (by simp) hc.2
          (fun c hc' => by simpa using (by simpa using hc' : b = c) ▸ hb)
          (fun c hc' => h1 c (by simpa using hc'))
        exact ⟨x, List.mem_cons_of_mem _ hx, hxd⟩
      · refine ⟨b, by simp, ?_⟩
        have h3 := hstep a b hc.1
        rw [abs_le] at h3
        rw [abs_of_pos (not_le.mp hb)]
        linarith [h3.2]

/-- The net form of planar crossing, with the sharper constant `2h`. -/
theorem planarCrossing_net_aux (h x₀ x₁ y₀ y₁ : ℝ) (hh : 0 < h) (K L : ℕ) (p q : ℕ → ℝ × ℝ)
    (hp : ∀ k < K, ‖p (k + 1) - p k‖ ≤ h) (hq : ∀ l < L, ‖q (l + 1) - q l‖ ≤ h)
    (hp₀ : (p 0).1 ≤ x₀) (hpK : x₁ ≤ (p K).1) (hpy : ∀ k ≤ K, (p k).2 ∈ Icc y₀ y₁)
    (hq₀ : (q 0).2 ≤ y₀) (hqL : y₁ ≤ (q L).2) (hqx : ∀ l ≤ L, (q l).1 ∈ Icc x₀ x₁) :
    ∃ k ≤ K, ∃ l ≤ L, ‖p k - q l‖ ≤ 2 * h := by
  classical
  have step : ∀ (r : ℕ → ℝ × ℝ) (M : ℕ), (∀ k < M, ‖r (k + 1) - r k‖ ≤ h) →
      ∀ i j : ℕ, i ≤ M → j ≤ M → ((j : ℤ) - i = 0 ∨ (j : ℤ) - i = 1 ∨ (j : ℤ) - i = -1) →
        ‖r j - r i‖ ≤ h := by
    intro r M hr i j hi hj hij
    rcases hij with hij | hij | hij
    · have : j = i := by omega
      subst this
      simp [hh.le]
    · have : j = i + 1 := by omega
      subst this
      exact hr i (by omega)
    · have : i = j + 1 := by omega
      subst this
      rw [norm_sub_rev]
      exact hr j (by omega)
  let F₁ : Fin (K + 1) × Fin (L + 1) → ℝ := fun c => (p c.1).1 - (q c.2).1
  let F₂ : Fin (K + 1) × Fin (L + 1) → ℝ := fun c => (q c.2).2 - (p c.1).2
  have hstep : ∀ a b : Fin (K + 1) × Fin (L + 1),
      (((b.1 : ℕ) : ℤ) - (a.1 : ℕ) = 0 ∨ ((b.1 : ℕ) : ℤ) - (a.1 : ℕ) = 1 ∨
        ((b.1 : ℕ) : ℤ) - (a.1 : ℕ) = -1) →
      (((b.2 : ℕ) : ℤ) - (a.2 : ℕ) = 0 ∨ ((b.2 : ℕ) : ℤ) - (a.2 : ℕ) = 1 ∨
        ((b.2 : ℕ) : ℤ) - (a.2 : ℕ) = -1) →
      |F₁ b - F₁ a| ≤ 2 * h ∧ |F₂ b - F₂ a| ≤ 2 * h := by
    intro a b hk hl
    have h1 := step p K hp a.1 b.1 (Nat.lt_succ_iff.mp a.1.isLt) (Nat.lt_succ_iff.mp b.1.isLt) hk
    have h2 := step q L hq a.2 b.2 (Nat.lt_succ_iff.mp a.2.isLt) (Nat.lt_succ_iff.mp b.2.isLt) hl
    have e1 : |(p b.1).1 - (p a.1).1| ≤ h := by
      have := norm_fst_le (p b.1 - p a.1)
      rw [Real.norm_eq_abs] at this
      exact this.trans h1
    have e2 : |(p b.1).2 - (p a.1).2| ≤ h := by
      have := norm_snd_le (p b.1 - p a.1)
      rw [Real.norm_eq_abs] at this
      exact this.trans h1
    have e3 : |(q b.2).1 - (q a.2).1| ≤ h := by
      have := norm_fst_le (q b.2 - q a.2)
      rw [Real.norm_eq_abs] at this
      exact this.trans h2
    have e4 : |(q b.2).2 - (q a.2).2| ≤ h := by
      have := norm_snd_le (q b.2 - q a.2)
      rw [Real.norm_eq_abs] at this
      exact this.trans h2
    rw [abs_le] at e1 e2 e3 e4
    constructor
    · rw [abs_le]
      simp only [F₁]
      constructor <;> linarith [e1.1, e1.2, e3.1, e3.2]
    · rw [abs_le]
      simp only [F₂]
      constructor <;> linarith [e2.1, e2.2, e4.1, e4.2]
  have hnorm : ∀ c : Fin (K + 1) × Fin (L + 1),
      ‖p c.1 - q c.2‖ = max |F₁ c| |F₂ c| := by
    intro c
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Prod.fst_sub, Prod.snd_sub, F₁, F₂]
    rw [← abs_neg ((p c.1).2 - (q c.2).2)]
    congr 2
    ring
  have hdiff : ∀ a b : Fin (K + 1) × Fin (L + 1),
      (((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) = (1, 0) ∨ ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) = (-1, 0) ∨
        ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) = (0, 1) ∨ ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) = (0, -1) ∨
        ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) = (1, 1) ∨ ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) = (-1, -1))
        →
      (((b.1 : ℕ) : ℤ) - (a.1 : ℕ) = 0 ∨ ((b.1 : ℕ) : ℤ) - (a.1 : ℕ) = 1 ∨
        ((b.1 : ℕ) : ℤ) - (a.1 : ℕ) = -1) ∧
      (((b.2 : ℕ) : ℤ) - (a.2 : ℕ) = 0 ∨ ((b.2 : ℕ) : ℤ) - (a.2 : ℕ) = 1 ∨
        ((b.2 : ℕ) : ℤ) - (a.2 : ℕ) = -1) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    omega
  rcases hexBoard K L (fun c => decide (|F₂ c| ≤ |F₁ c|)) with
    ⟨l, hl, hc, hhead, hlast, hchain⟩ | ⟨l, hl, hc, hhead, hlast, hchain⟩
  · obtain ⟨x, hx, hxd⟩ := exists_small_of_isChain _ F₁ (2 * h) (by positivity)
      (fun a b hab => (hstep a b (hdiff a b hab).1 (hdiff a b hab).2).1) l hl hchain
      (fun a ha => by
        rw [ha] at hhead
        have h0 : (a.1 : ℕ) = 0 := by simpa using hhead
        have := (hqx a.2 (Nat.lt_succ_iff.mp a.2.isLt)).1
        simp only [F₁, h0]
        linarith)
      (fun a ha => by
        rw [ha] at hlast
        have h0 : (a.1 : ℕ) = K := by simpa using hlast
        have := (hqx a.2 (Nat.lt_succ_iff.mp a.2.isLt)).2
        simp only [F₁, h0]
        linarith)
    have hxc := hc x hx
    have hxc' : |F₂ x| ≤ |F₁ x| := by simpa using hxc
    refine ⟨x.1, Nat.lt_succ_iff.mp x.1.isLt, x.2, Nat.lt_succ_iff.mp x.2.isLt, ?_⟩
    rw [hnorm]
    exact max_le hxd (hxc'.trans hxd)
  · obtain ⟨x, hx, hxd⟩ := exists_small_of_isChain _ F₂ (2 * h) (by positivity)
      (fun a b hab => (hstep a b (hdiff a b hab).1 (hdiff a b hab).2).2) l hl hchain
      (fun a ha => by
        rw [ha] at hhead
        have h0 : (a.2 : ℕ) = 0 := by simpa using hhead
        have := (hpy a.1 (Nat.lt_succ_iff.mp a.1.isLt)).1
        simp only [F₂, h0]
        linarith)
      (fun a ha => by
        rw [ha] at hlast
        have h0 : (a.2 : ℕ) = L := by simpa using hlast
        have := (hpy a.1 (Nat.lt_succ_iff.mp a.1.isLt)).2
        simp only [F₂, h0]
        linarith)
    have hxc := hc x hx
    have hxc' : |F₁ x| < |F₂ x| := by simpa using hxc
    refine ⟨x.1, Nat.lt_succ_iff.mp x.1.isLt, x.2, Nat.lt_succ_iff.mp x.2.isLt, ?_⟩
    rw [hnorm]
    exact max_le (hxc'.le.trans hxd) hxd

end AhlbergHoffman.Strict.Improvement.PlanarCrossingNetAux
