/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Skiving
public import LeanPool.SlotTrees.Volume
public import LeanPool.SlotTrees.Exact

/-!
# Exact volume and skiving together

The packing and skiving witnesses share the same labels. The skiving
numerators are C-w i and the new target is 2*C. No distinctness condition.
-/

@[expose] public section

namespace SlotTree
open Bins Skiving ThreeLists Finset Filter
noncomputable section

open scoped Classical in
/-- Exact-volume packing and reflected skiving instances on the same number of labels. -/
def MirrorPair (m p c : ℕ) (ε : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ),
    Fintype.card I = 3 * m ∧ 0 < C ∧ TwoThree C w ∧ TwoThree (2 * C) (mirror C w) ∧
    (∀ i, |(w i : ℝ) / C - 1 / 3| < ε) ∧
    (∀ i, |(mirror C w i : ℝ) / ↑(2 * C : ℕ) - 1 / 3| < ε) ∧
    (∑ i, w i) = m * C ∧ (∑ i, mirror C w i) = m * (2 * C) ∧
    IsLeast {d | Packs C w d} p ∧ IsGreatest {d | Skives (2 * C) (mirror C w) d} c ∧
    (∀ M : Model, IsLeast (Costs M C w) (m : ℝ)) ∧
    ∀ M : Model, IsGreatest (Scores M (2 * C) (mirror C w)) (m : ℝ)

variable {m p c k q t G : ℕ} {ε : ℝ}

open scoped Classical in
theorem ExactVolume.reflect (h : ExactVolume m p ε) :
    MirrorPair m p ((3 * m - p) / 2) ε ∧ p ≤ 3 * m := by
  obtain ⟨I, hI, C, w, card, pos, range, close, vol, opt, lp⟩ := h
  have third : (Fintype.card I : ℝ) / 3 = m := by rw [card]; push_cast; ring
  have full : Full C w := by
    change (Fintype.card I : ℝ) / 3 ∈ Costs .BP C w
    rw [third]
    exact (lp .BP).1
  refine ⟨⟨I, hI, C, w, card, pos, range, mirror_range range, close, mirror_close pos range close,
    vol, ?_, opt, ?_, lp, ?_⟩, ?_⟩
  · have hh := Skiving.total range univ
    rw [card_univ, card, vol] at hh
    nlinarith
  · have hh := integer_mirror range pos opt
    rw [card] at hh
    exact hh
  · intro M
    have hh := fractional_mirror range pos full M
    rw [third] at hh
    exact hh
  · exact opt.2 (Place.total (pairs range univ _ (by rw [card_univ, card]; omega)))

open scoped Classical in
/-- Finite version of the combined transfer, with the two roundings
left in integer arithmetic. -/
theorem combined_finite {P : ThreeLists k} (ht : 0 < t) (plan : P.Plan t)
    (loss : P.deficit q) (room : k * (1 + t ^ 2) ≤ m) (pos : 0 < ε) :
    ∃ p c, MirrorPair m p c ε ∧ c = (3 * m - p) / 2 ∧
      16 * m + q ≤ 16 * p ∧ 32 * c + q ≤ 32 * m := by
  obtain ⟨p, h, hp⟩ := exact_volume_finite ht plan loss room pos
  obtain ⟨pair, le⟩ := h.reflect
  exact ⟨p, _, pair, rfl, hp, by omega⟩

open scoped Classical in
/-- §7, exact volume. Packing and skiving are realized on the same
labels, including the precise relation between the two integer optima. -/
theorem exact_volume_skiving {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ p c, MirrorPair m p c ε ∧ c = (3 * m - p) / 2 ∧
        (1 / 8 - δ) * F (3 * m) ≤ (p : ℝ) - m ∧ (1 / 16 - δ) * F (3 * m) ≤ (m : ℝ) - c := by
  filter_upwards [exact_volume hd] with m h
  intro ε pos
  obtain ⟨p, hp, bound⟩ := h ε pos
  obtain ⟨pair, le⟩ := hp.reflect
  refine ⟨p, _, pair, rfl, bound, ?_⟩
  have g : (p : ℝ) + 2 * ↑((3 * m - p) / 2 : ℕ) ≤ 3 * m := by
    exact_mod_cast (show p + 2 * ((3 * m - p) / 2) ≤ 3 * m by omega)
  nlinarith only [g, bound, mul_nonneg hd.le (show 0 ≤ F (3 * m) from Real.sqrt_nonneg _)]

open scoped Classical in
/-- Last paragraph of §7: without completion the exact skiving gap
for three lists of attained deficiency q is ceil(q/16). -/
theorem skiving_lists {P : ThreeLists k} (h : Strong P G) (ht : 0 < t)
    (plan : P.Plan t) (loss : P.deficit q) (attained : Nonempty (P.Matching (k - q))) :
    IsGreatest {d | Skives (2 * (144 * G)) (mirror (144 * G) (weights P G 0)) d}
        (k - (q + 15) / 16) ∧
    ∀ M : Model, IsGreatest (Scores M (2 * (144 * G)) (mirror (144 * G) (weights P G 0)))
        (k : ℝ) := by
  have card : Fintype.card (Items k 0) = 3 * k := by simp [Items]; omega
  have pos : 0 < 144 * G := by have := h.1; omega
  have range := size_range (r := 0) h
  have opt := (exact_transfer h ht plan loss attained).1
  have ss := integer_mirror range pos opt
  rw [card, show (3 * k - (k + (q + 7) / 8)) / 2 = k - (q + 15) / 16 by omega] at ss
  refine ⟨ss, fun M => ?_⟩
  have lp := fractional_mirror range pos (fractional_core h ht plan) M
  rw [card, show (↑(3 * k : ℕ) : ℝ) / 3 = k by push_cast; ring] at lp
  exact lp

end
end SlotTree
