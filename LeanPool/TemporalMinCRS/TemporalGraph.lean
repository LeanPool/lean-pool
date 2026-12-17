/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.TemporalMinCRS.CallSequence
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Card

/-! # Passing between temporal graphs and ordered lists of calls -/

@[expose] public section

namespace TemporalMinCRS

private theorem journey_single {n : ℕ} (G : Finset (TemporalEdge n)) (u v : Fin n) (t : ℕ)
    (h : (s(u, v), t) ∈ G) : Journey G u v t :=
  ⟨v, t, h, Relation.ReflTransGen.refl⟩

private theorem journey_snoc {n : ℕ} (G : Finset (TemporalEdge n)) (u v w : Fin n) (t t' : ℕ)
    (j : Journey G u v t) (hlt : t < t') (h : (s(v, w), t') ∈ G) : Journey G u w t' := by
  obtain ⟨x, t₀, h₀, hc⟩ := j
  exact ⟨x, t₀, h₀, hc.tail ⟨hlt, h⟩⟩

private theorem journey_induction {n : ℕ} (G : Finset (TemporalEdge n)) (u : Fin n)
    (motive : Fin n → ℕ → Prop)
    (single : ∀ (v : Fin n) (t : ℕ), (s(u, v), t) ∈ G → motive v t)
    (snoc : ∀ (v w : Fin n) (t t' : ℕ), Journey G u v t → motive v t → t < t' →
      (s(v, w), t') ∈ G → motive w t')
    (v : Fin n) (t : ℕ) (j : Journey G u v t) : motive v t := by
  obtain ⟨x, t₀, h₀, hc⟩ := j
  suffices H : ∀ b : Fin n × ℕ, Relation.ReflTransGen (JourneyStep G) (x, t₀) b →
      Journey G u b.1 b.2 ∧ motive b.1 b.2 from (H (v, t) hc).2
  intro b hb
  induction hb with
  | refl => exact ⟨journey_single G u x t₀ h₀, single x t₀ h₀⟩
  | tail _ hbc ih =>
    exact ⟨journey_snoc G u _ _ _ _ ih.1 hbc.1 hbc.2,
      snoc _ _ _ _ ih.1 ih.2 hbc.1 hbc.2⟩

/-- Lemma 1 (`PROOF.md`, Section 2): Sorting `G` in non-decreasing order of appearance time yields
a valid call list `L` of length `G.card` whose knowledge map captures all strict journeys in `G`. -/
theorem temporalGraph_to_calls {n : ℕ} (G : Finset (TemporalEdge n)) (hG : IsTemporalGraph G) :
    ∃ L : List (Sym2 (Fin n)),
      ValidCalls L ∧ L.length = G.card ∧ ∀ u v : Fin n, Reaches G u v → u ∈ foldCalls L v := by
  classical
  let r : TemporalEdge n → TemporalEdge n → Prop := fun e₁ e₂ => e₁.2 ≤ e₂.2
  have instTotal : Std.Total r := ⟨fun e₁ e₂ => Nat.le_total e₁.2 e₂.2⟩
  have instTrans : IsTrans (TemporalEdge n) r := ⟨fun _ _ _ h₁ h₂ => Nat.le_trans h₁ h₂⟩
  let E : List (TemporalEdge n) := G.toList.insertionSort r
  let L : List (Sym2 (Fin n)) := E.map Prod.fst
  have hperm : E.Perm G.toList := List.perm_insertionSort r G.toList
  have hmemE : ∀ e : TemporalEdge n, e ∈ E ↔ e ∈ G := fun e =>
    hperm.mem_iff.trans Finset.mem_toList
  have hpairE : E.Pairwise r := List.pairwise_insertionSort r G.toList
  have hlenE : E.length = G.card := by
    dsimp only [E]
    rw [List.length_insertionSort, Finset.length_toList]
  have hlenL : L.length = E.length := List.length_map _
  refine ⟨L, ?_, hlenL.trans hlenE, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨e, heE, rfl⟩
    exact (hG e ((hmemE e).mp heE)).1
  · intro u v ⟨t, hj⟩
    suffices hstep : ∀ (x : Fin n) (tx : ℕ), Journey G u x tx →
        ∃ (i : ℕ) (hi : i < E.length),
          (E[i]'hi).2 = tx ∧ u ∈ foldCalls (L.take (i + 1)) x by
      obtain ⟨i, hi, _, hu⟩ := hstep v t hj
      have hmono := foldCalls_take_mono L (show i + 1 ≤ L.length by omega) v hu
      rwa [List.take_of_length_le (le_rfl : L.length ≤ L.length)] at hmono
    refine journey_induction G u _ ?_ ?_
    · intro x tx hxG
      have hxE : (s(u, x), tx) ∈ E := (hmemE _).mpr hxG
      obtain ⟨i, hi, hEi⟩ := List.mem_iff_getElem.mp hxE
      refine ⟨i, hi, by rw [hEi], ?_⟩
      have hiL : i < L.length := by omega
      have hLi : L[i]'hiL = s(u, x) := by
        dsimp only [L]
        rw [List.getElem_map, hEi]
      rw [List.take_succ_eq_append_getElem hiL, hLi, foldCalls_snoc, callStep_mk,
        ite_eq_left (Or.inr rfl)]
      exact Finset.mem_union_left _ (self_mem_foldCalls _ u)
    · intro x y tx ty _ ih hlt hxyG
      obtain ⟨i, hi, hti, hu⟩ := ih
      have hxyE : (s(x, y), ty) ∈ E := (hmemE _).mpr hxyG
      obtain ⟨j, hj, hEj⟩ := List.mem_iff_getElem.mp hxyE
      have hij : i + 1 ≤ j := by
        by_contra hnot
        have hji : j ≤ i := by omega
        rcases Nat.eq_or_lt_of_le hji with rfl | hjlt
        · have : tx = ty := by rw [← hti, hEj]
          omega
        · have hrel : r (E[j]'hj) (E[i]'hi) :=
            List.pairwise_iff_getElem.mp hpairE j i hj hi hjlt
          dsimp only [r] at hrel
          rw [hEj, hti] at hrel
          omega
      have hux : u ∈ foldCalls (L.take j) x := foldCalls_take_mono L hij x hu
      refine ⟨j, hj, by rw [hEj], ?_⟩
      have hjL : j < L.length := by omega
      have hLj : L[j]'hjL = s(x, y) := by
        dsimp only [L]
        rw [List.getElem_map, hEj]
      rw [List.take_succ_eq_append_getElem hjL, hLj, foldCalls_snoc, callStep_mk,
        ite_eq_left (Or.inr rfl)]
      exact Finset.mem_union_left _ hux

/-- Lemma 2 (`PROOF.md`, Section 2): Assigning times `1, …, m` to a `Nodup` valid call list `L'`
produces a simple temporal graph `G'` of size `≤ L'.length` realizing all distinct-vertex
knowledge pairs of `L'`. -/
theorem simple_calls_to_temporalGraph {n : ℕ} (L' : List (Sym2 (Fin n)))
    (hValid : ValidCalls L') (hNodup : L'.Nodup) :
    ∃ G' : Finset (TemporalEdge n),
      IsTemporalGraph G' ∧ IsSimple G' ∧ G'.card ≤ L'.length ∧
      ∀ u v : Fin n, u ≠ v → u ∈ foldCalls L' v → Reaches G' u v := by
  classical
  let G' : Finset (TemporalEdge n) :=
    (Finset.univ : Finset (Fin L'.length)).image (fun i => (L'[i.val], i.val + 1))
  have hmemG' : ∀ (k : ℕ) (hk : k < L'.length), (L'[k]'hk, k + 1) ∈ G' := fun k hk =>
    Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
  refine ⟨G', ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact ⟨hValid _ (List.getElem_mem i.isLt), by omega⟩
  · intro e₁ he₁ e₂ he₂ heq
    rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩
    dsimp only at heq
    have hij : i.val = j.val := (hNodup.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp heq
    simp only [hij]
  · calc
      G'.card ≤ (Finset.univ : Finset (Fin L'.length)).card := Finset.card_image_le
      _ = L'.length := by simp
  · suffices h : ∀ r : ℕ, r ≤ L'.length → ∀ u v : Fin n, u ≠ v →
        u ∈ foldCalls (L'.take r) v → ∃ t ≤ r, Journey G' u v t by
      intro u v hne hu
      rw [← List.take_of_length_le (le_rfl : L'.length ≤ L'.length)] at hu
      obtain ⟨t, _, hj⟩ := h L'.length le_rfl u v hne hu
      exact ⟨t, hj⟩
    intro r
    induction r with
    | zero =>
      intro _ u v hne hu
      simp only [List.take_zero, foldCalls_nil, Finset.mem_singleton] at hu
      exact absurd hu hne
    | succ k ih =>
      intro hkr u v hne hu
      have hk : k < L'.length := by omega
      rw [List.take_succ_eq_append_getElem hk, foldCalls_snoc] at hu
      have hp_mem : (L'[k]'hk, k + 1) ∈ G' := hmemG' k hk
      generalize hp_eq : L'[k]'hk = p at hu hp_mem
      induction p using Sym2.ind with
      | _ a b =>
        rw [callStep_mk] at hu
        by_cases hv : v = a ∨ v = b
        · rw [ite_eq_left hv] at hu
          rcases hv with rfl | rfl
          · rcases Finset.mem_union.mp hu with hua | hub
            · obtain ⟨t, htle, hj⟩ := ih (by omega) u v hne hua
              exact ⟨t, by omega, hj⟩
            · have hba_mem : (s(b, v), k + 1) ∈ G' := by
                rwa [Sym2.eq_swap]
              by_cases hub_eq : u = b
              · subst hub_eq
                exact ⟨k + 1, le_rfl, journey_single G' u v (k + 1) hba_mem⟩
              · obtain ⟨t, htle, hj⟩ := ih (by omega) u b hub_eq hub
                exact ⟨k + 1, le_rfl, journey_snoc G' u b v t (k + 1) hj (by omega) hba_mem⟩
          · rcases Finset.mem_union.mp hu with hua | hub
            · by_cases hua_eq : u = a
              · subst hua_eq
                exact ⟨k + 1, le_rfl, journey_single G' u v (k + 1) hp_mem⟩
              · obtain ⟨t, htle, hj⟩ := ih (by omega) u a hua_eq hua
                exact ⟨k + 1, le_rfl, journey_snoc G' u a v t (k + 1) hj (by omega) hp_mem⟩
            · obtain ⟨t, htle, hj⟩ := ih (by omega) u v hne hub
              exact ⟨t, by omega, hj⟩
        · rw [ite_eq_right hv] at hu
          obtain ⟨t, htle, hj⟩ := ih (by omega) u v hne hu
          exact ⟨t, by omega, hj⟩

private def allAtOne (n : ℕ) : Finset (TemporalEdge n) :=
  let pairs : Finset (Sym2 (Fin n)) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).image fun p ↦ s(p.1, p.2)
  (pairs.filter fun p ↦ ¬ p.IsDiag) ×ˢ ({1} : Finset ℕ)

private theorem allAtOne_solution {n : ℕ} (R : Fin n → Fin n → Prop) :
    IsSolution (allAtOne n) R := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [allAtOne, Finset.mem_product, Finset.mem_filter, Finset.mem_singleton] at he
    exact ⟨he.1.2, by simpa only [he.2] using Nat.one_pos⟩
  · intro u v hne _
    refine ⟨1, journey_single _ u v 1 ?_⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.mem_singleton_self _⟩
    · exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    · exact Sym2.mk_isDiag_iff.not.mpr hne

/-- Repeat-free call lists yield simple temporal graphs with at most the original
edge count and all original strict journeys between distinct vertices. -/
theorem reach_domination_of_call_list_simplify
    (hSimp : ∀ (n : ℕ) (L : List (Sym2 (Fin n))), ValidCalls L →
      ∃ L' : List (Sym2 (Fin n)),
        ValidCalls L' ∧ L'.Nodup ∧ L'.length ≤ L.length ∧
        ∀ v : Fin n, foldCalls L v ⊆ foldCalls L' v) :
    ReachDominationForm := by
  intro n G hG
  obtain ⟨L, hValidL, hlenL, hReachL⟩ := temporalGraph_to_calls G hG
  obtain ⟨L', hValidL', hNodupL', hlenL', hSub⟩ := hSimp n L hValidL
  obtain ⟨G', hTempG', hSimpG', hcardG', hReachG'⟩ :=
    simple_calls_to_temporalGraph L' hValidL' hNodupL'
  refine ⟨G', hTempG', hSimpG', by omega, ?_⟩
  intro u v hne hR
  exact hReachG' u v hne (hSub v (hReachL u v hR))

/-- A minimum-edge solution can be made simple by preserving its reachability. -/
theorem simple_optimal_solution_of_reach_domination (hDom : ReachDominationForm) :
    SimpleOptimalSolutionConjecture := by
  intro n R
  classical
  have hex : ∃ k : ℕ, ∃ G : Finset (TemporalEdge n), IsSolution G R ∧ G.card = k :=
    ⟨_, allAtOne n, allAtOne_solution R, rfl⟩
  obtain ⟨G₀, hsol₀, hcard₀⟩ := @Nat.find_spec _ (Classical.decPred _) hex
  obtain ⟨G', hTempG', hSimpG', hleG', hReachG'⟩ := hDom n G₀ hsol₀.1
  have hsol' : IsSolution G' R :=
    ⟨hTempG', fun u v hne hR => hReachG' u v hne (hsol₀.2 u v hne hR)⟩
  refine ⟨G', ⟨hsol', fun H hH => ?_⟩, hSimpG'⟩
  have hmin := @Nat.find_min' _ (Classical.decPred _) hex _ ⟨H, hH, rfl⟩
  omega

end TemporalMinCRS

end
