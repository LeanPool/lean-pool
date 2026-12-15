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

public import LeanPool.ErdosMatchingThree.Uniform.TableStep
public import LeanPool.ErdosMatchingThree.Uniform.Cube

/-!
Functions.lean — Functional shifted-influence induction (Proposition 3.1(a)): the induction on the
    number of points.

  g : 2^[m] → [0, 1] shifted increasing.  Its state is (a, b) = (E lk g, E dl g),
    for m = 0 both numbers are g(∅).  Its potential is
  pot g = Ψ(a, b) (`Potential.lean`).  Three functions are H-dependent (`HDep`) if H(g₁(S₁)) +
    H(g₂(S₂)) + H(g₃(S₃)) ≤ 0 for all pairwise
  disjoint S₁, S₂, S₃.  Indicator functions of cross-dependent families are H-dependent,
    because H(1) = 1 and H(0) = -2.

  * `closure`       inequality (K), for arbitrary numbers: `SmallStep.lean` for r ≤ 1/2,
    `TableStep.lean` for r > 1/2
  * `lemma1_fun`    pot g₁ + pot g₂ + pot g₃ ≤ 0 for H-dependent shifted increasing functions on
    every [m]
-/

@[expose] public section

open Set

namespace UniformEMC

/-! ### One step, for numbers -/

/-- The states of the two halves of a shifted increasing function: `1 ≥ a₁ ≥ b₁ ≥ a₀ ≥ b₀ ≥ 0`. -/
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

/-- If the potential of the first half is at most `s + r`, where `s` is the potential of the second
  half, then the value `Y` of the
function satisfies the bounds of `Potential.lean`. -/
lemma slot_of_chain {a₁ b₁ a₀ b₀ r : ℝ} (h : Chain a₁ b₁ a₀ b₀) (hr : 0 ≤ r) (hl : Ψ a₁ b₁ ≤ Ψ a₀
    b₀ + r) :
    Slot (min 1 (Ψ a₀ b₀ + r)) (Ψ a₀ b₀) (Y ((a₁ + 2 * b₁) / 3) ((a₀ + 2 * b₀) / 3)) := by
  have m₁ := Ψ_mem h.link
  have m₀ := Ψ_mem h.del
  refine slot_of_children h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 ?_ (G_Ψ h.del).ge
  exact (Ψ_le_iff h.link ⟨le_min (by norm_num) (by linarith [m₀.1]), min_le_left _ _⟩).mp (le_min
    m₁.2 hl)

/-- **(K) Closure.**  Let `s_j = Ψ(c_j, d_j)` be the potentials of the second halves,
  `s₁ + s₂ + s₃ ≤ 0`.  If each first half together
with the other two second halves has total potential `≤ 0`, then the three functions have total
potential `≤ 0`. -/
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

/-! ### The state of a function -/

variable {m : ℕ}

/-- The first coordinate of the state. -/
noncomputable def stA : {m : ℕ} → (Finset (Fin m) → ℝ) → ℝ
  | 0, g => g ∅
  | _ + 1, g => Ex (lk g)

/-- The second coordinate of the state. -/
noncomputable def stB : {m : ℕ} → (Finset (Fin m) → ℝ) → ℝ
  | 0, g => g ∅
  | _ + 1, g => Ex (dl g)

/-- The potential of a function. -/
noncomputable def pot (g : Finset (Fin m) → ℝ) : ℝ := Ψ (stA g) (stB g)

/-- The mean in terms of the state. -/
lemma Ex_eq_state (g : Finset (Fin m) → ℝ) : Ex g = (stA g + 2 * stB g) / 3 := by
  cases m with
  | zero =>
    rw [Ex_zero]
    simp only [stA, stB]
    ring
  | succ m => rw [Ex_succ]; rfl

lemma state_mem {g : Finset (Fin m) → ℝ} (h01 : Unit01 g) (hs : SI g) : St (stA g) (stB g) := by
  cases m with
  | zero => exact ⟨(h01 ∅).1, le_rfl, (h01 ∅).2⟩
  | succ m => exact ⟨h01.dl.Ex_nonneg, Ex_mono hs.dl_le_lk, h01.lk.Ex_le_one⟩

/-- The states of the two halves form a chain. -/
lemma state_chain {g : Finset (Fin (m + 1)) → ℝ} (h01 : Unit01 g) (hs : SI g) :
    Chain (stA (lk g)) (stB (lk g)) (stA (dl g)) (stB (dl g)) := by
  obtain ⟨a1, a2, a3⟩ := state_mem h01.lk hs.lk
  obtain ⟨b1, b2, b3⟩ := state_mem h01.dl hs.dl
  refine ⟨a3, a2, ?_, b2, b1⟩
  cases m with
  | zero => exact hs.dl_le_lk ∅
  | succ m => exact Ex_mono hs.middle

/-- The state of a function in terms of the states of its halves. -/
lemma pot_succ (g : Finset (Fin (m + 1)) → ℝ) :
    pot g = Ψ ((stA (lk g) + 2 * stB (lk g)) / 3) ((stA (dl g) + 2 * stB (dl g)) / 3) := by
  rw [← Ex_eq_state, ← Ex_eq_state]
  rfl

/-! ### H-dependent functions -/

/-- **`(g₁, g₂, g₃)` is H-dependent**: `H(g₁(S₁)) + H(g₂(S₂)) + H(g₃(S₃)) ≤ 0` for all pairwise
  disjoint `S₁, S₂, S₃`. -/
def HDep (g₁ g₂ g₃ : Finset (Fin m) → ℝ) : Prop :=
  ∀ S₁ S₂ S₃ : Finset (Fin m), Disjoint S₁ S₂ → Disjoint S₁ S₃ → Disjoint S₂ S₃ → H (g₁ S₁) + H (g₂
    S₂) + H (g₃ S₃) ≤ 0

lemma HDep.rotate {g₁ g₂ g₃ : Finset (Fin m) → ℝ} (h : HDep g₁ g₂ g₃) : HDep g₂ g₃ g₁ :=
    fun S₂ S₃ S₁ d₁ d₂ d₃ => by
  linarith [h S₁ S₂ S₃ d₂.symm d₃.symm d₁]

/-- The first half in one slot and the second halves in the other two slots. -/
lemma HDep.sec {g₁ g₂ g₃ : Finset (Fin (m + 1)) → ℝ} (h : HDep g₁ g₂ g₃) : HDep (lk g₁) (dl g₂) (dl
    g₃) :=
  fun _ _ _ d₁ d₂ d₃ => h _ _ _ (disjoint_insert_map_succ d₁) (disjoint_insert_map_succ d₂)
    (disjoint_map_succ d₃)

lemma HDep.del {g₁ g₂ g₃ : Finset (Fin (m + 1)) → ℝ} (h : HDep g₁ g₂ g₃) : HDep (dl g₁) (dl g₂) (dl
    g₃) :=
  fun _ _ _ d₁ d₂ d₃ => h _ _ _ (disjoint_map_succ d₁) (disjoint_map_succ d₂) (disjoint_map_succ d₃)

/-- **Functional shifted-influence induction (Proposition 3.1(a)).**  For H-dependent shifted
  increasing functions `g₁, g₂, g₃ : 2^[m] → [0, 1]` the sum of the three potentials
is at most 0. -/
theorem lemma1_fun : ∀ {m : ℕ} (g₁ g₂ g₃ : Finset (Fin m) → ℝ), Unit01 g₁ → Unit01 g₂ → Unit01 g₃ →
    SI g₁ → SI g₂ → SI g₃ →
    HDep g₁ g₂ g₃ → pot g₁ + pot g₂ + pot g₃ ≤ 0 := by
  intro m
  induction m with
  | zero =>
    intro g₁ g₂ g₃ u₁ u₂ u₃ _ _ _ h
    have e : ∀ g : Finset (Fin 0) → ℝ, Unit01 g → pot g = H (g ∅) := fun g hg => Ψ_diag (hg ∅).1
    rw [e g₁ u₁, e g₂ u₂, e g₃ u₃]
    exact h ∅ ∅ ∅ (by simp) (by simp) (by simp)
  | succ m ih =>
    intro g₁ g₂ g₃ u₁ u₂ u₃ s₁ s₂ s₃ h
    rw [pot_succ, pot_succ, pot_succ]
    refine closure (state_chain u₁ s₁) (state_chain u₂ s₂) (state_chain u₃ s₃) ?_ ?_ ?_ ?_
    · exact ih _ _ _ u₁.dl u₂.dl u₃.dl s₁.dl s₂.dl s₃.dl h.del
    · exact ih _ _ _ u₁.lk u₂.dl u₃.dl s₁.lk s₂.dl s₃.dl h.sec
    · exact ih _ _ _ u₂.lk u₃.dl u₁.dl s₂.lk s₃.dl s₁.dl h.rotate.sec
    · exact ih _ _ _ u₃.lk u₁.dl u₂.dl s₃.lk s₁.dl s₂.dl h.rotate.rotate.sec

end UniformEMC
