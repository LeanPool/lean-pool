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

public import LeanPool.ErdosMatchingThree.Uniform.EndPotential
public import LeanPool.ErdosMatchingThree.Uniform.Stability

/-!
EndLemma.lean — the End Lemma and its application in the proof of Theorem U2.

  * `end_lemma`             f₁, f₂, f₃ : 2^[m] → [0, 1] decreasing, ∑ h_end(f_j(T_j)) ≤ 0 for all
    pairwise disjoint T₁, T₂, T₃ that omit at most
                            one point of [m]  ⟹  ∑ h_end(E f_j) ≤ 0
  * `hdep_of_end`           f(S, T) increasing in S ⊆ front, decreasing in T ⊆ end,
    with the same hypothesis for all partitions of the front:
                            then g(S) = E_T f(S, T) is H-dependent
  * `two_sided_stability`   such a g with E g ≥ 5/9 - θ, θ < 1/1250, has E[g(S) | S ∩ {1,2} = ∅] ≤
    (3/2) θ
-/

@[expose] public section

open Finset

namespace UniformEMC

variable {m : ℕ}

/-- **The hypothesis of the End Lemma**: `∑ h_end(f_j(T_j)) ≤ 0` for all pairwise disjoint `T₁, T₂,
  T₃ ⊆ [m]` that omit at most one
point of `[m]`. -/
def EndDep (f₁ f₂ f₃ : Finset (Fin m) → ℝ) : Prop :=
  ∀ T₁ T₂ T₃ : Finset (Fin m), Disjoint T₁ T₂ → Disjoint T₁ T₃ → Disjoint T₂ T₃ → #(T₁ ∪ T₂ ∪ T₃)ᶜ
    ≤ 1 →
    endInverse (f₁ T₁) + endInverse (f₂ T₂) + endInverse (f₃ T₃) ≤ 0

lemma EndDep.rotate {f₁ f₂ f₃ : Finset (Fin m) → ℝ} (h : EndDep f₁ f₂ f₃) : EndDep f₂ f₃ f₁ :=
    fun T₂ T₃ T₁ d₁ d₂ d₃ hc => by
  have := h T₁ T₂ T₃ d₂.symm d₃.symm d₁ (by rwa [union_assoc, union_comm])
  linarith

/-- The first half in one slot and the second halves in the other two slots: the first point is
  covered. -/
lemma EndDep.sec {f₁ f₂ f₃ : Finset (Fin (m + 1)) → ℝ} (h : EndDep f₁ f₂ f₃) : EndDep (lk f₁) (dl
    f₂) (dl f₃) := by
  intro T₁ T₂ T₃ d₁ d₂ d₃ hc
  refine h _ _ _ (disjoint_insert_map_succ d₁) (disjoint_insert_map_succ d₂) (disjoint_map_succ d₃)
    ?_
  rw [union_lift, card_compl, card_insert_of_notMem (zero_notMem_map_succ _), card_map,
    Fintype.card_fin]
  rw [card_compl, Fintype.card_fin] at hc
  omega

/-- Second halves in all three slots, for a partition of the other points: exactly the first point
  is omitted. -/
lemma EndDep.part {f₁ f₂ f₃ : Finset (Fin (m + 1)) → ℝ} (h : EndDep f₁ f₂ f₃) {T₁ T₂ T₃ : Finset
    (Fin m)} (d₁ : Disjoint T₁ T₂)
    (d₂ : Disjoint T₁ T₃) (d₃ : Disjoint T₂ T₃) (hu : T₁ ∪ T₂ ∪ T₃ = univ) :
    endInverse (dl f₁ T₁) + endInverse (dl f₂ T₂) + endInverse (dl f₃ T₃) ≤ 0 := by
  refine h _ _ _ (disjoint_map_succ d₁) (disjoint_map_succ d₂) (disjoint_map_succ d₃) ?_
  rw [← map_union, ← map_union, hu, card_compl, card_map, card_univ, Fintype.card_fin,
    Fintype.card_fin]
  omega

lemma Antitone.lk {f : Finset (Fin (m + 1)) → ℝ} (h : Antitone f) : Antitone (lk f) :=
  fun _ _ hST => h (insert_subset_insert _ (map_subset_map.mpr hST))

lemma Antitone.dl {f : Finset (Fin (m + 1)) → ℝ} (h : Antitone f) : Antitone (dl f) :=
    fun _ _ hST => h (map_subset_map.mpr hST)

/-- **The End Lemma.**  Let `f₁, f₂, f₃ : 2^[m] → [0, 1]` be decreasing,
  with `∑ h_end(f_j(T_j)) ≤ 0` for all pairwise disjoint
`T₁, T₂, T₃ ⊆ [m]` that omit at most one point of `[m]`.  Then `∑ h_end(E f_j) ≤ 0`. -/
theorem end_lemma : ∀ {m : ℕ} (f₁ f₂ f₃ : Finset (Fin m) → ℝ), (∀ T, 0 ≤ f₁ T ∧ f₁ T ≤ 1) → (∀ T,
    0 ≤ f₂ T ∧ f₂ T ≤ 1) →
    (∀ T, 0 ≤ f₃ T ∧ f₃ T ≤ 1) → Antitone f₁ → Antitone f₂ → Antitone f₃ → EndDep f₁ f₂ f₃ →
    endInverse (Ex f₁) + endInverse (Ex f₂) + endInverse (Ex f₃) ≤ 0 := by
  intro m
  induction m with
  | zero =>
    intro f₁ f₂ f₃ _ _ _ _ _ _ h
    rw [Ex_zero, Ex_zero, Ex_zero]
    exact h ∅ ∅ ∅ (by simp) (by simp) (by simp) (by simp)
  | succ m ih =>
    intro f₁ f₂ f₃ u₁ u₂ u₃ a₁ a₂ a₃ h
    have k₁ := ih _ _ _ (Unit01.lk u₁) (Unit01.dl u₂) (Unit01.dl u₃) (Antitone.lk a₁) (Antitone.dl
      a₂) (Antitone.dl a₃) h.sec
    have k₂ := ih _ _ _ (Unit01.lk u₂) (Unit01.dl u₃) (Unit01.dl u₁) (Antitone.lk a₂) (Antitone.dl
      a₃) (Antitone.dl a₁) h.rotate.sec
    have k₃ := ih _ _ _ (Unit01.lk u₃) (Unit01.dl u₁) (Unit01.dl u₂) (Antitone.lk a₃) (Antitone.dl
      a₁) (Antitone.dl a₂) h.rotate.rotate.sec
    -- a random partition of the other points omits exactly the first point
    have h2 : Ex (dl f₁) + Ex (dl f₂) + Ex (dl f₃) ≤ 2 := part_le fun T₁ T₂ T₃ d₁ d₂ d₃ hu => by
      have := E0 (h_end_mem (Unit01.dl u₁ T₁)) (h_end_mem (Unit01.dl u₂ T₂)) (h_end_mem (Unit01.dl
        u₃ T₃)) (h.part d₁ d₂ d₃ hu)
      rwa [G_h_h_end (Unit01.dl u₁ T₁), G_h_h_end (Unit01.dl u₂ T₂), G_h_h_end (Unit01.dl u₃ T₃)]
        at this
    have mem : ∀ {n : ℕ} {f : Finset (Fin n) → ℝ}, Unit01 f → Ex f ∈ Set.Icc (0 : ℝ) 1 := fun hf =>
      ⟨hf.Ex_nonneg, hf.Ex_le_one⟩
    have x₁ := mem (Unit01.lk u₁)
    have x₂ := mem (Unit01.lk u₂)
    have x₃ := mem (Unit01.lk u₃)
    have y₁ := mem (Unit01.dl u₁)
    have y₂ := mem (Unit01.dl u₂)
    have y₃ := mem (Unit01.dl u₃)
    rcases le_or_gt
      (endInverse (Ex (dl f₁)) + endInverse (Ex (dl f₂)) + endInverse (Ex (dl f₃))) 0 with hρ | hρ
    · -- E f_j ≤ E dl f_j
      have le : ∀ {f : Finset (Fin (m + 1)) → ℝ}, (∀ T, 0 ≤ f T ∧ f T ≤ 1) → Antitone f →
          endInverse (Ex f) ≤ endInverse (Ex (dl f)) := by
        intro f hf ha
        have h1 : Ex (lk f) ≤ Ex (dl f) := Ex_mono fun T => ha (subset_insert _ _)
        refine h_end_mono (mem hf).1 ?_ (mem (Unit01.dl hf)).2
        rw [Ex_succ]
        linarith
      linarith [le u₁ a₁, le u₂ a₂, le u₃ a₃]
    · have t₁ := h_end_mem y₁
      have t₂ := h_end_mem y₂
      have t₃ := h_end_mem y₃
      have q := E2 t₁ t₂ t₃ rfl hρ (by rw [G_h_h_end y₁, G_h_h_end y₂, G_h_h_end y₃]; exact h2)
      set ρ := endInverse (Ex (dl f₁)) + endInverse (Ex (dl f₂)) + endInverse (Ex (dl f₃)) with hρ'
      -- the mean of the first half is at most endPotential(t - ρ)
      have le : ∀ {f : Finset (Fin (m + 1)) → ℝ}, (∀ T, 0 ≤ f T ∧ f T ≤ 1) →
          endInverse (Ex (lk f)) ≤
        endInverse (Ex (dl f)) - ρ →
          endInverse (Ex f) ≤ endInverse
            ((endPotential (endInverse (Ex (dl f)) - ρ) +
              2 * endPotential (endInverse (Ex (dl f)))) / 3)
            := by
        intro f hf hl
        have p0 := h_end_mem (mem (Unit01.lk hf))
        have p1 := h_end_mem (mem (Unit01.dl hf))
        have p2 : endInverse (Ex (dl f)) - ρ ∈ Set.Icc (-2 : ℝ) 1 :=
          ⟨p0.1.trans hl, by linarith [p1.2]⟩
        have p3 := (h_end_le_iff (mem (Unit01.lk hf)) p2).mp hl
        have p4 := (G_h_mem p2).2
        have p5 := (mem (Unit01.dl hf)).2
        rw [G_h_h_end (mem (Unit01.dl hf))]
        refine h_end_mono (mem hf).1 ?_ (by linarith)
        rw [Ex_succ]
        linarith
      linarith [le u₁ (by linarith), le u₂ (by linarith), le u₃ (by linarith)]

/-! ### Functions on front × end -/

variable {a b : ℕ}

/-- **The hypothesis that the proof of U2 provides for `f(S, T)`, `S ⊆ front`,
  `T ⊆ end`**: `∑ h_end(f(S_j, T_j)) ≤ 0` whenever
`S₁, S₂, S₃` is a partition of the front and `T₁, T₂, T₃` are pairwise disjoint and omit at most
one point of the end. -/
def TwoSided (f : Finset (Fin a) → Finset (Fin b) → ℝ) : Prop :=
  ∀ S₁ S₂ S₃ : Finset (Fin a), Disjoint S₁ S₂ → Disjoint S₁ S₃ → Disjoint S₂ S₃ → S₁ ∪ S₂ ∪ S₃ =
    univ → EndDep (f S₁) (f S₂) (f S₃)

/-- Averaging over the end gives an H-dependent function on the subsets of the front. -/
theorem hdep_of_end {f : Finset (Fin a) → Finset (Fin b) → ℝ} (h01 : ∀ S T,
    0 ≤ f S T ∧ f S T ≤ 1) (hm : ∀ T, Monotone fun S => f S T)
    (ha : ∀ S, Antitone (f S)) (h : TwoSided f) : HDep (fun S => Ex (f S)) (fun S =>
      Ex (f S)) fun S => Ex (f S) := by
  intro S₁ S₂ S₃ d₁ d₂ d₃
  have mem : ∀ S, Ex (f S) ∈ Set.Icc (0 : ℝ) 1 := fun S => ⟨Unit01.Ex_nonneg (h01 S),
    Unit01.Ex_le_one (h01 S)⟩
  -- enlarge S₁ to get a partition
  have hsub : S₁ ⊆ (S₂ ∪ S₃)ᶜ := by
    rw [subset_compl_iff_disjoint_right, disjoint_union_right]
    exact ⟨d₁, d₂⟩
  have e1 : Disjoint (S₂ ∪ S₃)ᶜ S₂ := (disjoint_compl_left).mono_right subset_union_left
  have e2 : Disjoint (S₂ ∪ S₃)ᶜ S₃ := (disjoint_compl_left).mono_right subset_union_right
  have e3 : (S₂ ∪ S₃)ᶜ ∪ S₂ ∪ S₃ = univ := by rw [union_assoc, union_comm, union_compl]
  have k1 := end_lemma _ _ _ (h01 _) (h01 _) (h01 _) (ha _) (ha _) (ha _) (h _ _ _ e1 e2 d₃ e3)
  have k2 := E3' (mem _) (mem _) (mem _) k1
  have k3 : H (Ex (f S₁)) ≤ H (Ex (f (S₂ ∪ S₃)ᶜ)) := H_mono (mem _).1 (Ex_mono fun T =>
    hm T hsub) (mem _).2
  change H (Ex (f S₁)) + H (Ex (f S₂)) + H (Ex (f S₃)) ≤ 0
  linarith

/-- **Two-sided stability.**  Let `f(S, T) ∈ [0, 1]` be shifted increasing in `S ⊆ front` and
  decreasing in `T ⊆ end`, and `TwoSided`.  Put
`g(S) = E_T f(S, T)`.  If `E g ≥ 5/9 - θ` with `θ < 1/1250`, then `E[g(S) | S ∩ {1,
2} = ∅] ≤ (3/2) θ`. -/
theorem two_sided_stability {f : Finset (Fin (a + 2)) → Finset (Fin b) → ℝ} (h01 : ∀ S T,
    0 ≤ f S T ∧ f S T ≤ 1) (hs : ∀ T, SI fun S => f S T)
    (ha : ∀ S, Antitone (f S)) (h : TwoSided f) {θ : ℝ} (hθ : θ < 1 / 1250) (hE : 5 / 9 - θ ≤ Ex
      fun S => Ex (f S)) :
    Ex (dl (dl fun S => Ex (f S))) ≤ 3 / 2 * θ := by
  refine stability_cor (fun S => ⟨Unit01.Ex_nonneg (h01 S), Unit01.Ex_le_one (h01 S)⟩) ⟨fun S S' hS
    => ?_, fun S i j hij hj hi => ?_⟩
    (hdep_of_end h01 (fun T S S' hS => (hs T).mono S S' hS) ha h) hθ hE
  · exact Ex_mono fun T => (hs T).mono S S' hS
  · exact Ex_mono fun T => (hs T).shift S i j hij hj hi

end UniformEMC
