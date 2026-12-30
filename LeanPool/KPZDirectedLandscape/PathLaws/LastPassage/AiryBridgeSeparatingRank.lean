/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeComponents
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeRepresentationLaw
import Mathlib.Tactic

/-! The separating cut selected in Dauvergne–Virág Lemma 7.3, Step 1.

Ranks here are zero-based `Fin` indices. Thus the paper's condition `J > k`
becomes `k ≤ J.val` for the selected row. The finite-valued selector is
proved measurable via its singleton preimages; individual preimages can be
infinite. The missing-cut component-size argument is a separate Lean derivation. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryBridgeSeparatingRank

noncomputable section


open Classical in
/-- A candidate lower-row cut has the prescribed rank and endpoint gaps
in Dauvergne–Virág Lemma 7.3, Step 1. -/
def eligibleCut {k : ℕ} (Δ : ℝ) (x : Fin (2 * k) → Fin 2 → ℝ)
    (i : Fin (2 * k)) : Prop :=
  0 < i.val ∧ i.val + 1 ≤ 3 * k / 2 ∧
    4 * Δ ≤ x ⟨i.val - 1, by omega⟩ 0 - x i 0 ∧
    4 * Δ ≤ x ⟨i.val - 1, by omega⟩ 1 - x i 1

open Classical in
/-- The greatest eligible cut, with row zero when the candidate set is empty
(Dauvergne–Virág Lemma 7.3, Step 1). -/
noncomputable def maximalCut {k : ℕ} (Δ : ℝ) (x : Fin (2 * k) → Fin 2 → ℝ)
    (hk : 0 < k) : Fin (2 * k) := by
  classical
  let s := Finset.univ.filter (eligibleCut Δ x)
  exact if hs : s.Nonempty then s.max' hs else ⟨0, by omega⟩

open Classical in
/-- The selected row is eligible whenever there is a candidate, by the
finite maximum in Dauvergne–Virág Lemma 7.3, Step 1. -/
theorem maximalCut_eligible {k : ℕ} (Δ : ℝ) (x : Fin (2 * k) → Fin 2 → ℝ)
    (hk : 0 < k) (hs : (Finset.univ.filter (eligibleCut Δ x)).Nonempty) :
    eligibleCut Δ x (maximalCut Δ x hk) := by
  classical
  -- The maximum of the nonempty filtered set belongs to that set.
  simp only [maximalCut, dite_eq_left (by assumption)]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2

open Classical in
/-- No eligible cut lies above the selected row, by the finite maximum in
Dauvergne–Virág Lemma 7.3, Step 1. -/
theorem maximalCut_maximal {k : ℕ} (Δ : ℝ) (x : Fin (2 * k) → Fin 2 → ℝ)
    (hk : 0 < k) (hs : (Finset.univ.filter (eligibleCut Δ x)).Nonempty)
    (i : Fin (2 * k)) (hi : eligibleCut Δ x i) :
    i ≤ maximalCut Δ x hk := by
  classical
  -- Every member of the filtered set is bounded by its maximum.
  simp only [maximalCut, hs, dite_true]
  apply Finset.le_max' _ i
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

open Classical in
/-- The greatest eligible cut is a finite-valued selector, proved measurable in
the endpoint grid via its singleton preimages, which can be infinite
(Dauvergne–Virág, Lemma 7.3, Step 1). This measurability argument is distinct
from the missing-cut component argument. -/
theorem measurable_maximalCut {k : ℕ} (Δ : ℝ) (hk : 0 < k) :
    Measurable (fun x : Fin (2 * k) → Fin 2 → ℝ => maximalCut Δ x hk) := by
  -- Each eligibility event uses two coordinate differences and fixed rank tests.
  have he (i : Fin (2 * k)) : MeasurableSet {x : Fin (2 * k) → Fin 2 → ℝ |
      eligibleCut Δ x i} := by
    unfold eligibleCut
    measurability
  -- A singleton fiber consists of a maximal candidate or the empty fallback.
  apply measurable_to_countable'
  intro i
  have hfiber : (fun x : Fin (2 * k) → Fin 2 → ℝ => maximalCut Δ x hk) ⁻¹' {i} =
      ({x | eligibleCut Δ x i} ∩ ⋂ j : Fin (2 * k),
        if i < j then {x | ¬ eligibleCut Δ x j} else Set.univ) ∪
      (if i.val = 0 then ⋂ j : Fin (2 * k), {x | ¬ eligibleCut Δ x j}
        else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_ite_univ_right, Set.mem_ite_empty_right]
    by_cases hs : (Finset.univ.filter (eligibleCut Δ x)).Nonempty
    · have hel := maximalCut_eligible Δ x hk hs
      have hmax := maximalCut_maximal Δ x hk hs
      constructor
      · intro h
        left
        subst i
        exact ⟨hel, fun j hij hj => (not_lt_of_ge (hmax j hj)) hij⟩
      · rintro (⟨hi, hlarge⟩ | ⟨_, hempty⟩)
        · apply le_antisymm
          · exact le_of_not_gt (fun h => hlarge _ h hel)
          · exact hmax i hi
        · exact False.elim (hempty _ hel)
    · have hn : ∀ j, ¬ eligibleCut Δ x j := by
        intro j hj
        exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      have hz : (maximalCut Δ x hk).val = 0 := by
        simp [maximalCut, hs]
      constructor
      · intro h
        right
        exact ⟨h ▸ hz, hn⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩)
        · exact False.elim (hn i hi)
        · exact Fin.ext (hz.trans hi.symm)
  rw [hfiber]
  refine ((he i).inter (MeasurableSet.iInter fun j => ?_)).union ?_
  · split_ifs
    · exact (he j).compl
    · exact MeasurableSet.univ
  · split_ifs
    · exact MeasurableSet.iInter fun j => (he j).compl
    · exact MeasurableSet.empty

open Classical in
/-- A component smaller than a rank interval must miss an adjacent edge in
that interval, by `walk_iff_all_cuts` and `mem_componentRows_iff_walk`
(Dauvergne–Virág Lemma 7.3, Step 1). This is the missing-cut derivation. -/
theorem exists_missing_cut {n : ℕ} {δ : ℝ}
    (a : PathLaws.LastPassage.AiryBridgeGraph.Vertex n 1 →
      PathLaws.LastPassage.AiryBridgeGraph.Vertex n 1 → Bool)
    (x : PathLaws.LastPassage.AiryBridgeRepresentationLaw.LegalFiber δ a)
    (i j : Fin n) (m : ℕ)
    (hcap : (PathLaws.LastPassage.AiryBridgeRepresentationLaw.componentRows a (i, 0)).card ≤ m)
    (hsize : m < j.val + 1 - i.val) :
    ∃ (r : ℕ) (_hir : i.val ≤ r) (hrj : r < j.val),
      PathLaws.LastPassage.AiryBridgeGraph.adjacency δ x.val
        (⟨r, by omega⟩, 0) (⟨r + 1, by omega⟩, 0) ≠ true := by
  classical
  -- If every cut is present, every rank in the interval lies in the component.
  by_contra hmissing
  push Not at hmissing
  have hsubset : Finset.Icc i j ⊆
      PathLaws.LastPassage.AiryBridgeRepresentationLaw.componentRows a (i, 0) := by
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    apply (PathLaws.LastPassage.AiryBridgeRepresentationLaw.mem_componentRows_iff_walk
      a (i, 0) x q).2
    apply (PathLaws.LastPassage.AiryBridgeComponents.walk_iff_all_cuts δ x.val 0 hq'.1).2
    intro r hir hrq
    exact hmissing r hir (by have := hq'.2; omega)
  -- The finite interval has too many rows for the component cap.
  have hc := Finset.card_le_card hsubset
  rw [Fin.card_Icc] at hc
  omega

open Classical in
/-- A small component in the first cell forces an eligible cut at or above
zero-based rank `k` (paper's `J > k`), by `exists_missing_cut`
(Dauvergne–Virág Lemma 7.3, Step 1). -/
theorem exists_eligibleCut_of_component_cap {k m : ℕ} (Δ : ℝ) (hΔ : 0 < Δ)
    (hk : 0 < k) (hm : 4 * m < k)
    (a : PathLaws.LastPassage.AiryBridgeGraph.Vertex (2 * k) 1 →
      PathLaws.LastPassage.AiryBridgeGraph.Vertex (2 * k) 1 → Bool)
    (x : PathLaws.LastPassage.AiryBridgeRepresentationLaw.LegalFiber (5 * Δ) a)
    (hcap : (PathLaws.LastPassage.AiryBridgeRepresentationLaw.componentRows a
      (⟨k - 1, by omega⟩, 0)).card ≤ m) :
    ∃ i : Fin (2 * k), k ≤ i.val ∧ eligibleCut Δ x.val i := by
  -- The prescribed interval contains more rows than the component cap.
  let p : Fin (2 * k) := ⟨k - 1, by omega⟩
  let q : Fin (2 * k) := ⟨3 * k / 2 - 1, by omega⟩
  have hsize : m < q.val + 1 - p.val := by dsimp [p, q]; omega
  obtain ⟨r, hpr, hrq, hedge⟩ := exists_missing_cut a x p q m hcap hsize
  dsimp [p, q] at hpr hrq
  let i : Fin (2 * k) := ⟨r + 1, by have := q.isLt; omega⟩
  let u : Fin (2 * k) := ⟨r, by have := q.isLt; omega⟩
  -- A missing edge excludes both endpoint gap tests.
  have hgaps : ¬ (|x.val u 0 - x.val i 0| ≤ 5 * Δ ∨
      |x.val u 1 - x.val i 1| ≤ 5 * Δ) := by
    intro h
    apply hedge
    simp only [PathLaws.LastPassage.AiryBridgeGraph.adjacency, decide_eq_true_eq]
    exact ⟨trivial, Or.inl ⟨trivial, h⟩⟩
  have hgap0 : 5 * Δ < x.val u 0 - x.val i 0 := by
    have ho : x.val i 0 < x.val u 0 := x.property.2 0 (by change r < r + 1; omega)
    have hh := not_or.mp hgaps
    rw [abs_of_pos (sub_pos.mpr ho)] at hh
    linarith [hh.1]
  have hgap1 : 5 * Δ < x.val u 1 - x.val i 1 := by
    have ho : x.val i 1 < x.val u 1 := x.property.2 1 (by change r < r + 1; omega)
    have hh := not_or.mp hgaps
    rw [abs_of_pos (sub_pos.mpr ho)] at hh
    linarith [hh.2]
  -- Strict ordering converts the absolute gaps to signed eligible gaps.
  refine ⟨i, ?_, ?_⟩
  · dsimp [i, p] at *; omega
  · refine ⟨by dsimp [i]; omega, by dsimp [i, q] at *; omega, ?_, ?_⟩
    · have hu : (⟨i.val - 1, by omega⟩ : Fin (2 * k)) = u := by
        apply Fin.ext; dsimp [i, u]
      rw [hu]; linarith
    · have hu : (⟨i.val - 1, by omega⟩ : Fin (2 * k)) = u := by
        apply Fin.ext; dsimp [i, u]
      rw [hu]; linarith

open Classical in
/-- The measurable maximal cut is eligible and lies at or above zero-based rank
`k` (paper's `J > k`) under the component cap, by
`exists_eligibleCut_of_component_cap` and `maximalCut_maximal`
(Dauvergne–Virág Lemma 7.3, Step 1). -/
theorem maximalCut_good_grid {k m : ℕ} (Δ : ℝ) (hΔ : 0 < Δ)
    (hk : 0 < k) (hm : 4 * m < k)
    (a : PathLaws.LastPassage.AiryBridgeGraph.Vertex (2 * k) 1 →
      PathLaws.LastPassage.AiryBridgeGraph.Vertex (2 * k) 1 → Bool)
    (x : PathLaws.LastPassage.AiryBridgeRepresentationLaw.LegalFiber (5 * Δ) a)
    (hcap : (PathLaws.LastPassage.AiryBridgeRepresentationLaw.componentRows a
      (⟨k - 1, by omega⟩, 0)).card ≤ m) :
    k ≤ (maximalCut Δ x.val hk).val ∧ eligibleCut Δ x.val (maximalCut Δ x.val hk) := by
  -- The missing-cut argument supplies a candidate in the upper part of the window.
  obtain ⟨i, hi, hel⟩ := exists_eligibleCut_of_component_cap Δ hΔ hk hm a x hcap
  have hs : (Finset.univ.filter (eligibleCut Δ x.val)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hel⟩⟩
  -- Maximality transfers the lower rank bound to the selected candidate.
  exact ⟨le_trans hi (maximalCut_maximal Δ x.val hk hs i hel),
    maximalCut_eligible Δ x.val hk hs⟩

open Classical in
/-- Dauvergne–Virág's good-grid specialization with the source's lower bound
`3 ≤ k` and a component cap at every vertex. The physical row `k` in the
first cell is represented by zero-based vertex `(k - 1, 0)`; its cap feeds the
local missing-cut argument above. The selected row satisfies the paper's
`J > k`, represented here by `k ≤ J.val` (Dauvergne–Virág, Lemma 7.3,
Step 1, condition (iii)). -/
theorem maximalCut_good_grid_of_all_component_caps {k m : ℕ} (Δ : ℝ)
    (hΔ : 0 < Δ) (hk : 3 ≤ k) (hm : 4 * m < k)
    (a : PathLaws.LastPassage.AiryBridgeGraph.Vertex (2 * k) 1 →
      PathLaws.LastPassage.AiryBridgeGraph.Vertex (2 * k) 1 → Bool)
    (x : PathLaws.LastPassage.AiryBridgeRepresentationLaw.LegalFiber (5 * Δ) a)
    (hcaps : ∀ v : PathLaws.LastPassage.AiryBridgeGraph.Vertex (2 * k) 1,
      (PathLaws.LastPassage.AiryBridgeRepresentationLaw.componentRows a v).card ≤ m) :
    k ≤ (maximalCut Δ x.val (by omega)).val ∧
      eligibleCut Δ x.val (maximalCut Δ x.val (by omega)) := by
  -- The physical row k is zero-based index k - 1 in the first cell.
  have hcap := hcaps (⟨k - 1, by omega⟩, 0)
  -- Apply the established local missing-cut and maximality argument.
  exact maximalCut_good_grid Δ hΔ (by omega) hm a x hcap

end
end PathLaws.LastPassage.AiryBridgeSeparatingRank
