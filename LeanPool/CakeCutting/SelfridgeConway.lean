/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/
module

public import LeanPool.CakeCutting.CutAndChoose
import Mathlib.Tactic.FinCases

/-
Upstream: https://github.com/lollococce/lean-envy-free-cake-cutting
Commit: fa71822dfe0b6d3df6096e31ae36388138dd1975
Originally released under MIT.

MIT License

Copyright (c) 2026 Lorenzo Coacci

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

/-!
# Theorem 2: Selfridge–Conway (three agents, envy-free)

Coacci, *Three Agents Need Six Queries*, Theorem 6 states existence. The construction below
follows [the pinned Lean stages](https://github.com/lollococce/lean-envy-free-cake-cutting/blob/fa71822dfe0b6d3df6096e31ae36388138dd1975/LeanCake/SelfridgeConway.lean#L33-L65).

**Stage 1.**
* Agent 0 cuts the cake into three pieces she values equally.
* Agent 1 trims her favourite piece so that it is worth exactly as much (to her) as her
  second favourite. The trimmings L are set aside.
* Agent 2 picks her favourite among the three (one possibly trimmed) pieces.
* Agent 1 picks next, and must take the trimmed piece if it is still there.
* Agent 0 gets the remaining (untrimmed) piece.
  Call T the agent (1 or 2) who got the trimmed piece.

**Stage 2 (the trimmings L).**
* The agent N ∉ {0, T} cuts L into three pieces she values equally.
* T picks first, then agent 0, then N gets the last piece.

Agent 0 never envies T, even though T picked before her in stage 2. Agent 0 values T's
stage-one piece together with all the trimmings at most as much as her own stage-one piece.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cake

/-- **Stage 2.** Any measurable part L of the cake can be divided among three agents so that
the first chooser a and the cutter c envy nobody, and the second chooser b envies nobody
except possibly a. -/
lemma stage_two (v : Fin 3 → Valuation) {L : Set ℝ} (hL : MeasurableSet L) (hLc : L ⊆ cake)
    {a b c : Fin 3} (hab : a ≠ b) :
    ∃ C : Fin 3 → Set ℝ, IsPartition L C ∧
      (∀ j, (v a).μ (C j) ≤ (v a).μ (C a)) ∧
      (∀ j, j ≠ a → (v b).μ (C j) ≤ (v b).μ (C b)) ∧
      (∀ j, (v c).μ (C j) ≤ (v c).μ (C c)) := by
  -- the cutter c divides L into three pieces of equal value to her
  obtain ⟨X, hX, hXeq⟩ := exists_thirds (v c).μ hL hLc
  -- a picks her favourite p, then b picks her favourite q among the other two
  obtain ⟨p, hp⟩ := exists_max_fin3 (fun k => (v a).μ (X k))
  obtain ⟨q, hqp, hq⟩ := exists_max_ne_fin3 (fun k => (v b).μ (X k)) p
  obtain ⟨σ, hσa, hσb⟩ := exists_perm_fin3 a b p q hab hqp.symm
  refine ⟨X ∘ σ, hX.comp_perm σ, ?_, ?_, ?_⟩
  · intro j; simp only [Function.comp_apply, hσa]; exact hp _
  · intro j hj
    simp only [Function.comp_apply, hσb]
    exact hq _ (fun h => hj (σ.injective (h.trans hσa.symm)))
  · intro j; simp only [Function.comp_apply, hXeq, le_refl]

lemma exists_perm_for_choices (p q r : Fin 3) (hqp : q ≠ p) :
    ∃ σ : Equiv.Perm (Fin 3), ∃ T : Fin 3, T ≠ 0 ∧ σ T = p ∧ σ 2 = r ∧ (σ 1 = p ∨ σ 1 = q) := by
  by_cases hrp : r = p
  · obtain ⟨σ, h2, h1⟩ := exists_perm_fin3 2 1 p q (by decide) hqp.symm
    exact ⟨σ, 2, by decide, h2, hrp ▸ h2, Or.inr h1⟩
  · obtain ⟨σ, h2, h1⟩ := exists_perm_fin3 2 1 r p (by decide) hrp
    exact ⟨σ, 1, by decide, h1, h2, Or.inl h1⟩

/-- **Stage 1.** A partial envy-free allocation of a part S of the cake, with leftover L,
such that agent 0 would not envy agent T ≠ 0 even if T received all of L. -/
lemma stage_one (v : Fin 3 → Valuation) :
    ∃ (B : Fin 3 → Set ℝ) (S L : Set ℝ) (T : Fin 3), T ≠ 0 ∧ IsPartition S B ∧
      MeasurableSet L ∧ L ⊆ cake ∧ Disjoint S L ∧ S ∪ L = cake ∧
      (∀ i j, (v i).μ (B j) ≤ (v i).μ (B i)) ∧ (v 0).μ (B T ∪ L) ≤ (v 0).μ (B 0) := by
  -- agent 0 cuts the cake into three equal pieces (for her)
  obtain ⟨X, hX, hXeq⟩ := exists_thirds (v 0).μ measurableSet_cake subset_rfl
  -- agent 1's favourite p and second favourite q
  obtain ⟨p, hp⟩ := exists_max_fin3 (fun k => (v 1).μ (X k))
  obtain ⟨q, hqp, hq⟩ := exists_max_ne_fin3 (fun k => (v 1).μ (X k)) p
  -- agent 1 trims p down to the value of q
  obtain ⟨t, -, ht⟩ := exists_cut (v 1).μ (S := X p) ((hX.subset p).trans subset_rfl)
    (c := (v 1).μ (X q)) (hp q)
  set P' := X p ∩ Iic t with hP'
  set L := X p \ Iic t with hLdef
  set Y := Function.update X p P' with hYdef
  have hYp : Y p = P' := by simp [Y]
  have hYne : ∀ k, k ≠ p → Y k = X k := fun k hk => by simp [Y, hk]
  have hYX : ∀ k, Y k ⊆ X k := by
    intro k
    by_cases hk : k = p
    · subst hk; rw [hYp]; exact inter_subset_left
    · rw [hYne k hk]
  have hLm : MeasurableSet L := (hX.1 p).diff measurableSet_Iic
  have hLc : L ⊆ cake := sdiff_subset.trans (hX.subset p)
  -- Y partitions S := cake \ L
  have hY : IsPartition (cake \ L) Y := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = p
      · subst hk; rw [hYp]; exact (hX.1 _).inter measurableSet_Iic
      · rw [hYne k hk]; exact hX.1 k
    · intro i j hij
      exact (hX.2.1 hij).mono (hYX i) (hYX j)
    · apply Subset.antisymm
      · refine iUnion_subset fun k => ?_
        intro z hz
        refine ⟨hX.subset k (hYX k hz), ?_⟩
        intro hzL
        by_cases hk : k = p
        · subst hk; rw [hYp] at hz; exact hzL.2 hz.2
        · exact Set.disjoint_left.1 (hX.2.1 hk) (hYX k hz) hzL.1
      · rintro z ⟨hzc, hzL⟩
        rw [← hX.2.2] at hzc
        obtain ⟨k, hk⟩ := mem_iUnion.1 hzc
        refine mem_iUnion.2 ⟨k, ?_⟩
        by_cases hkp : k = p
        · subst hkp
          rw [hYp]
          exact ⟨hk, by_contra fun h => hzL ⟨hk, h⟩⟩
        · rw [hYne k hkp]; exact hk
  -- agent 2 picks her favourite r among the Y's
  obtain ⟨r, hr⟩ := exists_max_fin3 (fun k => (v 2).μ (Y k))
  obtain ⟨σ, T, hT0, hσT, hσ2, hσ1⟩ := exists_perm_for_choices p q r hqp
  have hσ0 : σ 0 ≠ p := fun h => hT0 (σ.injective (hσT.trans h.symm))
  refine ⟨Y ∘ σ, cake \ L, L, T, hT0, hY.comp_perm σ, hLm, hLc, disjoint_sdiff_left,
    sdiff_union_of_subset hLc, ?_, ?_⟩
  · -- facts about agent 1's values
    have h1q : ∀ k, (v 1).μ (Y k) ≤ (v 1).μ (X q) := by
      intro k
      by_cases hk : k = p
      · subst hk; rw [hYp, ht]
      · rw [hYne k hk]; exact hq k hk
    have h1σ : (v 1).μ (Y (σ 1)) = (v 1).μ (X q) := by
      rcases hσ1 with h | h
      · rw [h, hYp, ht]
      · rw [h, hYne q hqp]
    intro i j
    simp only [Function.comp_apply]
    fin_cases i
    · -- agent 0: every Y-piece is worth at most a third, and she holds an untrimmed one
      simp only [Fin.zero_eta]
      rw [hYne _ hσ0]
      calc (v 0).μ (Y (σ j)) ≤ (v 0).μ (X (σ j)) := measure_mono (hYX _)
        _ = (v 0).μ (X (σ 0)) := by rw [hXeq, hXeq]
    · -- agent 1 holds a piece worth her second-best value, which bounds all Y-pieces
      simp only [Fin.mk_one]
      rw [h1σ]; exact h1q _
    · -- agent 2 picked her favourite
      change (v 2).μ (Y (σ j)) ≤ (v 2).μ (Y (σ 2))
      rw [hσ2]; exact hr _
  · -- irrevocable advantage: B T ∪ L is the whole original piece X p
    simp only [Function.comp_apply]
    rw [hσT, hYp, hP', hLdef, inter_union_sdiff, hYne _ hσ0, hXeq, hXeq]

lemma exists_third_agent (T : Fin 3) (hT : T ≠ 0) : ∃ N : Fin 3, N ≠ T ∧ N ≠ 0 := by
  revert T; decide

/-- **Theorem 2 (Selfridge–Conway).** For any three valuations there is an envy-free
allocation of the cake. -/
theorem selfridge_conway (v : Fin 3 → Valuation) : ∃ A : Allocation 3, EnvyFree v A := by
  obtain ⟨B, S, L, T, hT0, hB, hLm, hLc, hSL, hcover, hBef, hTL⟩ := stage_one v
  obtain ⟨N, hNT, hN0⟩ := exists_third_agent T hT0
  obtain ⟨C, hC, hCa, hCb, hCc⟩ :=
    stage_two v hLm hLc (a := T) (b := 0) (c := N) hT0
  have hP := hB.union hC hSL
  rw [hcover] at hP
  refine ⟨⟨fun i => B i ∪ C i, hP⟩, ?_⟩
  have hadd : ∀ i k, (v i).μ (B k ∪ C k) = (v i).μ (B k) + (v i).μ (C k) := fun i k =>
    measure_union (hSL.mono (hB.subset k) (hC.subset k)) (hC.1 k)
  intro i j
  simp only
  by_cases hij : i = 0 ∧ j = T
  · obtain ⟨rfl, rfl⟩ := hij
    calc (v 0).μ (B j ∪ C j) ≤ (v 0).μ (B j ∪ L) := measure_mono (union_subset_union_right _
          (hC.subset j))
      _ ≤ (v 0).μ (B 0) := hTL
      _ ≤ (v 0).μ (B 0 ∪ C 0) := measure_mono subset_union_left
  · rw [hadd, hadd]
    apply add_le_add (hBef i j)
    rcases fin3_cases_of_ne hT0 hNT.symm (Ne.symm hN0) i with rfl | rfl | rfl
    · exact hCa j
    · exact hCb j (fun h => hij ⟨rfl, h⟩)
    · exact hCc j

/-- Three agents: the envy-free allocation is in particular proportional
(everyone gets at least 1/3 by her own measure). -/
theorem exists_proportional_three (v : Fin 3 → Valuation) :
    ∃ A : Allocation 3, EnvyFree v A ∧ Proportional v A := by
  obtain ⟨A, hA⟩ := selfridge_conway v
  exact ⟨A, hA, hA.proportional⟩

end Cake
