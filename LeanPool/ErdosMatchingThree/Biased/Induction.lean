/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Biased.TableStep
public import LeanPool.ErdosMatchingThree.Biased.Shifting

/-!
Induction.lean — the induction on the number of points (the "supermartingale" lemma).

  The state of a family L of subsets of [m] is (a, b) = (μ(L¹), μ(L⁰)),
    the measures of its link and its deletion at the first point
  (p = 1/3); for m = 0 both numbers are μ(L).  The potential of L is Ψ(a, b) (`Potential.lean`).

  * `closure`     the inequality for one step, for arbitrary numbers: `SmallStep.lean` for r ≤ 1/2,
    `TableStep.lean` for r > 1/2
  * `lemma1`      pot(L₁) + pot(L₂) + pot(L₃) ≤ 0 for all cross-dependent triples of shifted
    up-sets on every [m]
  * `root`        Y(a, b) ≤ 5/9 implies (a + 2b)/3 ≤ 5/9
  * `shifted_third`   μ_{1/3}(A) ≤ 5/9 for shifted up-sets A with (A, A, A) cross-dependent
-/

@[expose] public section

open Set

namespace FullEMC

/-! ### One step, for numbers -/

/-- The states of link and deletion of a shifted up-set: `1 ≥ a₁ ≥ b₁ ≥ a₀ ≥ b₀ ≥ 0`. -/
def Chain (a₁ b₁ a₀ b₀ : ℝ) : Prop := a₁ ≤ 1 ∧ b₁ ≤ a₁ ∧ a₀ ≤ b₁ ∧ b₀ ≤ a₀ ∧ 0 ≤ b₀

lemma Chain.link {a₁ b₁ a₀ b₀ : ℝ} (h : Chain a₁ b₁ a₀ b₀) : St a₁ b₁ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by linarith, h2, h1⟩

lemma Chain.del {a₁ b₁ a₀ b₀ : ℝ} (h : Chain a₁ b₁ a₀ b₀) : St a₀ b₀ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h5, h4, by linarith⟩

lemma Chain.parent {a₁ b₁ a₀ b₀ : ℝ} (h : Chain a₁ b₁ a₀ b₀) : St ((a₁ + 2 * b₁) / 3) ((a₀ + 2 *
    b₀) / 3) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- If the potential of the link is at most `s + r`, where `s` is the potential of the deletion,
  then the value `Y` of the family
satisfies the bounds of `Potential.lean`. -/
lemma slot_of_chain {a₁ b₁ a₀ b₀ r : ℝ} (h : Chain a₁ b₁ a₀ b₀) (hr : 0 ≤ r) (hl : Ψ a₁ b₁ ≤ Ψ a₀
    b₀ + r) :
    Slot (min 1 (Ψ a₀ b₀ + r)) (Ψ a₀ b₀) (Y ((a₁ + 2 * b₁) / 3) ((a₀ + 2 * b₀) / 3)) := by
  have m₁ := Ψ_mem h.link
  have m₀ := Ψ_mem h.del
  refine slot_of_children h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 ?_ (G_Ψ h.del).ge
  exact (Ψ_le_iff h.link ⟨le_min (by norm_num) (by linarith [m₀.1]), min_le_left _ _⟩).mp (le_min
    m₁.2 hl)

/-- **Closure.**  Three families with potentials `s₁, s₂, s₃` of the deletions,
  `s₁ + s₂ + s₃ ≤ 0`.  If each link together with the
other two deletions has total potential `≤ 0`, then the three families have total potential `≤ 0`.
-/
theorem closure {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ} (h₁ : Chain a₁ b₁ c₁ d₁) (h₂ : Chain a₂
    b₂ c₂ d₂) (h₃ : Chain a₃ b₃ c₃ d₃)
    (h0 : Ψ c₁ d₁ + Ψ c₂ d₂ + Ψ c₃ d₃ ≤ 0) (k₁ : Ψ a₁ b₁ + Ψ c₂ d₂ + Ψ c₃ d₃ ≤ 0) (k₂ : Ψ a₂ b₂ + Ψ
      c₃ d₃ + Ψ c₁ d₁ ≤ 0)
    (k₃ : Ψ a₃ b₃ + Ψ c₁ d₁ + Ψ c₂ d₂ ≤ 0) :
    Ψ ((a₁ + 2 * b₁) / 3) ((c₁ + 2 * d₁) / 3) + Ψ ((a₂ + 2 * b₂) / 3) ((c₂ + 2 * d₂) / 3) +
      Ψ ((a₃ + 2 * b₃) / 3) ((c₃ + 2 * d₃) / 3) ≤ 0 := by
  have m₁ := Ψ_mem h₁.del
  have m₂ := Ψ_mem h₂.del
  have m₃ := Ψ_mem h₃.del
  obtain ⟨r, hr⟩ : ∃ r, Ψ c₁ d₁ + Ψ c₂ d₂ + Ψ c₃ d₃ + r = 0 := ⟨-(Ψ c₁ d₁ + Ψ c₂ d₂ + Ψ c₃ d₃),
    by ring⟩
  have hr0 : 0 ≤ r := by linarith
  have s₁ := slot_of_chain h₁ hr0 (by linarith)
  have s₂ := slot_of_chain h₂ hr0 (by linarith)
  have s₃ := slot_of_chain h₃ hr0 (by linarith)
  -- it is enough to find t₁ + t₂ + t₃ ≤ 0 with Y(parent_j) ≤ G(t_j)
  suffices h : ∃ t₁ ∈ Icc (-2 : ℝ) 1, ∃ t₂ ∈ Icc (-2 : ℝ) 1, ∃ t₃ ∈ Icc (-2 : ℝ) 1,
    Y ((a₁ + 2 * b₁) / 3) ((c₁ + 2 * d₁) / 3) ≤ G t₁ ∧
      Y ((a₂ + 2 * b₂) / 3) ((c₂ + 2 * d₂) / 3) ≤ G t₂ ∧ Y ((a₃ + 2 * b₃) / 3) ((c₃ + 2 * d₃) / 3)
        ≤ G t₃ ∧ t₁ + t₂ + t₃ ≤ 0 by
    obtain ⟨t₁, T₁, t₂, T₂, t₃, T₃, e₁, e₂, e₃, e⟩ := h
    linarith [(Ψ_le_iff h₁.parent T₁).mpr e₁, (Ψ_le_iff h₂.parent T₂).mpr e₂,
      (Ψ_le_iff h₃.parent T₃).mpr e₃]
  rcases le_or_gt r (1 / 2) with hr2 | hr2
  · obtain ⟨t₁, T₁, e₁, f₁⟩ := slot_step_small m₁ hr0 hr2 s₁
    obtain ⟨t₂, T₂, e₂, f₂⟩ := slot_step_small m₂ hr0 hr2 s₂
    obtain ⟨t₃, T₃, e₃, f₃⟩ := slot_step_small m₃ hr0 hr2 s₃
    refine ⟨t₁, T₁, t₂, T₂, t₃, T₃, e₁, e₂, e₃, (add_le_add (add_le_add f₁ f₂) f₃).trans ?_⟩
    rw [← mul_add, ← mul_add, show Ψ c₁ d₁ + r / 3 + (Ψ c₂ d₂ + r / 3) + (Ψ c₃ d₃ + r / 3) = 0 by
      linarith, mul_zero]
  · exact table_step m₁ m₂ m₃ hr hr2 s₁ s₂ s₃

/-- **Root.**  `Y ≤ 5/9` implies that the measure is at most `5/9`. -/
lemma root {a b : ℝ} (h : St a b) (hY : Y a b ≤ 5 / 9) : (a + 2 * b) / 3 ≤ 5 / 9 := by
  obtain ⟨h0, h1, h2⟩ := h
  rcases Y_cases a b with e | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hY
  · exact hY
  · unfold Y₁ at hY
    linarith
  · unfold Y₂ at hY
    linarith

/-! ### The state of a family -/

variable {m : ℕ}

/-- The first coordinate of the state: the measure of the link of the first point. -/
noncomputable def stA : {m : ℕ} → Finset (Finset (Fin m)) → ℝ
  | 0, L => muP (1 / 3) L
  | _ + 1, L => muP (1 / 3) (sec1 L)

/-- The second coordinate of the state: the measure of the deletion of the first point. -/
noncomputable def stB : {m : ℕ} → Finset (Finset (Fin m)) → ℝ
  | 0, L => muP (1 / 3) L
  | _ + 1, L => muP (1 / 3) (sec0 L)

/-- The potential of a family. -/
noncomputable def pot (L : Finset (Finset (Fin m))) : ℝ := Ψ (stA L) (stB L)

lemma third_nonneg : (0 : ℝ) ≤ 1 / 3 := by norm_num

lemma third_le_one : (1 / 3 : ℝ) ≤ 1 := by norm_num

/-- The measure in terms of the state. -/
lemma muP_eq_state (L : Finset (Finset (Fin m))) : muP (1 / 3) L = (stA L + 2 * stB L) / 3 := by
  cases m with
  | zero => simp only [stA, stB]; ring
  | succ m => rw [muP_succ]; simp only [stA, stB]; ring

lemma state_mem {L : Finset (Finset (Fin m))} (hL : IsUpperSet (L : Set (Finset (Fin m)))) : St
    (stA L) (stB L) := by
  cases m with
  | zero => exact ⟨muP_nonneg third_nonneg third_le_one L, le_rfl, muP_le_one third_nonneg
    third_le_one L⟩
  | succ m =>
    exact ⟨muP_nonneg third_nonneg third_le_one _, muP_mono third_nonneg third_le_one
      (sec0_subset_sec1 hL),
      muP_le_one third_nonneg third_le_one _⟩

/-- The states of link and deletion of a shifted up-set form a chain. -/
lemma state_chain {L : Finset (Finset (Fin (m + 1)))} (hL : IsUpperSet (L : Set (Finset (Fin (m +
    1))))) (hs : Shifted L) :
    Chain (stA (sec1 L)) (stB (sec1 L)) (stA (sec0 L)) (stB (sec0 L)) := by
  obtain ⟨a1, a2, a3⟩ := state_mem (isUpperSet_sec1 hL)
  obtain ⟨b1, b2, b3⟩ := state_mem (isUpperSet_sec0 hL)
  refine ⟨a3, a2, ?_, b2, b1⟩
  cases m with
  | zero => exact muP_mono third_nonneg third_le_one (sec0_subset_sec1 hL)
  | succ m => exact muP_mono third_nonneg third_le_one (shifted_chain hL hs).2.1

/-- The state of a family in terms of the states of its link and its deletion. -/
lemma pot_succ (L : Finset (Finset (Fin (m + 1)))) :
    pot L = Ψ ((stA (sec1 L) + 2 * stB (sec1 L)) / 3) ((stA (sec0 L) + 2 * stB (sec0 L)) / 3) := by
  rw [← muP_eq_state, ← muP_eq_state]
  rfl

/-- On no points the potential is `-2` for the empty family and `1` for the family `{∅}`. -/
lemma pot_empty_zero : pot (∅ : Finset (Finset (Fin 0))) = -2 := by
  simp only [pot, stA, stB, muP_empty, Ψ, Y_zero, H_zero]

lemma pot_le_one {L : Finset (Finset (Fin m))} (hL : IsUpperSet (L : Set (Finset (Fin m)))) : pot L
    ≤ 1 := (Ψ_mem (state_mem hL)).2

/-! ### The induction -/

/-- **Shifted-influence induction (Lemma 2.2).**  For cross-dependent shifted up-sets `L₁, L₂,
  L₃` of subsets of `[m]` the sum of the three potentials is at most 0. -/
theorem lemma1 : ∀ {m : ℕ} (L₁ L₂ L₃ : Finset (Finset (Fin m))), IsUpperSet (L₁ : Set (Finset (Fin
    m))) →
    IsUpperSet (L₂ : Set (Finset (Fin m))) → IsUpperSet (L₃ : Set (Finset (Fin m))) → Shifted L₁ →
      Shifted L₂ → Shifted L₃ →
    CrossDep L₁ L₂ L₃ → pot L₁ + pot L₂ + pot L₃ ≤ 0 := by
  intro m
  induction m with
  | zero =>
    intro L₁ L₂ L₃ u₁ u₂ u₃ _ _ _ h
    have b₁ := pot_le_one u₁
    have b₂ := pot_le_one u₂
    have b₃ := pot_le_one u₃
    -- one of the three families is empty
    have hex : L₁ = ∅ ∨ L₂ = ∅ ∨ L₃ = ∅ := by
      by_contra hne
      push Not at hne
      obtain ⟨⟨X₁, h₁⟩, ⟨X₂, h₂⟩, ⟨X₃, h₃⟩⟩ := hne
      refine h X₁ h₁ X₂ h₂ X₃ h₃ ?_
      rw [Subsingleton.elim X₁ ∅, Subsingleton.elim X₂ ∅, Subsingleton.elim X₃ ∅]
      simp
    rcases hex with rfl | rfl | rfl <;> rw [pot_empty_zero] at * <;> linarith
  | succ m ih =>
    intro L₁ L₂ L₃ u₁ u₂ u₃ s₁ s₂ s₃ h
    rw [pot_succ, pot_succ, pot_succ]
    refine closure (state_chain u₁ s₁) (state_chain u₂ s₂) (state_chain u₃ s₃) ?_ ?_ ?_ ?_
    · exact ih _ _ _ (isUpperSet_sec0 u₁) (isUpperSet_sec0 u₂) (isUpperSet_sec0 u₃) s₁.sec0 s₂.sec0
        s₃.sec0 h.del
    · exact ih _ _ _ (isUpperSet_sec1 u₁) (isUpperSet_sec0 u₂) (isUpperSet_sec0 u₃) s₁.sec1 s₂.sec0
        s₃.sec0 h.sec
    · exact ih _ _ _ (isUpperSet_sec1 u₂) (isUpperSet_sec0 u₃) (isUpperSet_sec0 u₁) s₂.sec1 s₃.sec0
        s₁.sec0 h.rotate.sec
    · exact ih _ _ _ (isUpperSet_sec1 u₃) (isUpperSet_sec0 u₁) (isUpperSet_sec0 u₂) s₃.sec1 s₁.sec0
        s₂.sec0 h.rotate.rotate.sec

/-- **The bound `5/9` for shifted up-sets.** -/
theorem shifted_third {A : Finset (Finset (Fin m))} (hA : IsUpperSet (A : Set (Finset (Fin m))))
    (hs : Shifted A) (h : CrossDep A A A) :
    muP (1 / 3) A ≤ 5 / 9 := by
  have h1 := lemma1 A A A hA hA hA hs hs hs h
  have h2 : pot A ≤ 0 := by linarith
  rw [pot, Ψ_le_iff (state_mem hA) ⟨by norm_num, by norm_num⟩, G_zero] at h2
  rw [muP_eq_state]
  exact root (state_mem hA) h2

end FullEMC
