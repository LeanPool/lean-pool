/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualGridGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeSeparatingRank
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeChannelOrder
import Mathlib.Tactic

/-! The finite cut used in the splice of DV Theorem 7.2. -/

@[expose] public section

namespace PathLaws.LastPassage.DVBridgeSpliceEvents

open MeasureTheory
open PathLaws.LastPassage.AiryBridgeSeparatingRank

noncomputable section

/-- The two endpoint columns of a physical cell, as in DV (62). -/
def endpointColumns {k ℓ : ℕ} (r : Fin ℓ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) : Fin (2 * k) → Fin 2 → ℝ :=
  fun i j => if j = 0 then x i r.castSucc else x i r.succ

/-- The maximal eligible cut from DV Lemma 7.3, Step 1; the sentinel `2*k`
selects the original component law when the maximal cut is below `k`. -/
def spliceCut {k ℓ : ℕ} (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) : ℕ :=
  let j := maximalCut δ (endpointColumns r x) hk
  if k ≤ j.val then j.val else 2 * k

/-- The finite selector is measurable, by `measurable_maximalCut` and coordinate evaluation. -/
theorem measurable_spliceCut {k ℓ : ℕ} (δ : ℝ) (hk : 0 < k) (r : Fin ℓ) :
    Measurable (spliceCut δ hk r) := by
  have he : Measurable (endpointColumns (k := k) r) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j = 0 <;> simp only [endpointColumns, hj, ite_true, ite_false]
    all_goals exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hm := (measurable_maximalCut δ hk).comp he
  have hv : Measurable (fun x => (maximalCut δ (endpointColumns r x) hk).val) :=
    (measurable_of_countable (fun i : Fin (2 * k) => i.val)).comp hm
  unfold spliceCut
  exact Measurable.ite (measurableSet_le measurable_const hv) hv measurable_const

/-- The sentinel fallback and every selected cut retain all top `k` rows, as required
by the splice construction preceding DV (64). -/
theorem le_spliceCut {k ℓ : ℕ} (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) : k ≤ spliceCut δ hk r x := by
  simp only [spliceCut]
  split <;> omega

/-- A non-sentinel cut is eligible, by `maximalCut_eligible` in DV Lemma 7.3. -/
theorem spliceCut_eligible {k ℓ : ℕ} (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (h : spliceCut δ hk r x < 2 * k) :
    eligibleCut δ (endpointColumns r x) (maximalCut δ (endpointColumns r x) hk) := by
  classical
  let j := maximalCut δ (endpointColumns r x) hk
  have hj : k ≤ j.val := by
    by_contra hn
    have : spliceCut δ hk r x = 2 * k := by simp [spliceCut, j, hn]
    omega
  have hs : (Finset.univ.filter (eligibleCut δ (endpointColumns r x))).Nonempty := by
    by_contra hn
    have hz : j.val = 0 := by simp [j, maximalCut, hn]
    omega
  exact maximalCut_eligible δ (endpointColumns r x) hk hs

/-- An eligible positive-width cut carries no original graph edge, by the
endpoint gap in DV Lemma 7.3, Step 1. -/
theorem spliceCut_no_edge {k ℓ : ℕ} (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (r : Fin ℓ) (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (h : spliceCut δ hk r x < 2 * k) :
    AiryBridgeGraph.adjacency δ x
      (⟨spliceCut δ hk r x - 1, by have := le_spliceCut δ hk r x; omega⟩, r)
      (⟨spliceCut δ hk r x, h⟩, r) ≠ true := by
  let j := maximalCut δ (endpointColumns r x) hk
  have hj : spliceCut δ hk r x = j.val := by
    by_cases hh : k ≤ j.val
    · simp [spliceCut, j, hh]
    · have hz : spliceCut δ hk r x = 2 * k := by simp [spliceCut, j, hh]
      omega
  have he := spliceCut_eligible δ hk r x h
  change eligibleCut δ (endpointColumns r x) j at he
  rcases he with ⟨hjpos, _, h0, h1⟩
  simp only [endpointColumns, ite_true] at h0
  simp only [endpointColumns, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h1
  intro hedge
  simp only [AiryBridgeGraph.adjacency, decide_eq_true_eq, true_and] at hedge
  rcases hedge with ⟨_, hg⟩ | ⟨hr, _⟩
  · rcases hg with hg | hg
    · have hg' : |x ⟨j.val - 1, by omega⟩ r.castSucc - x j r.castSucc| ≤ δ := by
        simpa only [hj, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.eta] using hg
      have hv := le_abs_self (x ⟨j.val - 1, by omega⟩ r.castSucc - x j r.castSucc)
      linarith
    · have hg' : |x ⟨j.val - 1, by omega⟩ r.succ - x j r.succ| ≤ δ := by
        simpa only [hj, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.eta] using hg
      have hv := le_abs_self (x ⟨j.val - 1, by omega⟩ r.succ - x j r.succ)
      linarith
  · omega
/-- No original graph component crosses the actual cut, by
`walk_iff_all_cuts` and the missing edge at the cut. -/
theorem spliceCut_no_crossing {k ℓ : ℕ} (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (r : Fin ℓ) (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) (i j : Fin (2 * k))
    (hi : i.val < spliceCut δ hk r x) (hj : spliceCut δ hk r x ≤ j.val) :
    ¬ AiryBridgeComponents.Walk δ x (i, r) (j, r) := by
  have hc : spliceCut δ hk r x < 2 * k := lt_of_le_of_lt hj j.isLt
  have hp : 0 < spliceCut δ hk r x := lt_of_lt_of_le hk (le_spliceCut δ hk r x)
  intro hw
  have hcuts := (AiryBridgeComponents.walk_iff_all_cuts δ x r (show i ≤ j by
    change i.val ≤ j.val
    omega)).1 hw
  have hedge := hcuts (spliceCut δ hk r x - 1) (by omega) (by omega)
  apply spliceCut_no_edge δ hδ hk r x hc
  simpa only [Nat.sub_add_cancel hp] using hedge

open Set
open AiryBridgeGraph AiryBridgeCellGluing DVAiryActualGridGibbs

/-- The full observed grid and wall in DV (62), restricted to strictly ordered
pins and a bottom pin above the wall at every node. -/
def legalObservations (k ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (hk : 0 < k) :
    Set ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :=
  {h | h.1 ∈ AiryBridgeGridMixture.legalGrids k ℓ ∧ ∀ r,
    h.2 ⟨meshTime t ℓ r, meshTime_mem t ht ℓ hℓ r⟩ < h.1 ⟨2 * k - 1, by omega⟩ r}

/-- The legal observation subtype used in DV (62) is Borel: it is a finite
intersection of coordinate inequalities and `measurableSet_legalGrids`. -/
theorem measurableSet_legalObservations (k ℓ : ℕ) (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (hk : 0 < k) : MeasurableSet (legalObservations k ℓ t ht hℓ hk) := by
  have hw : MeasurableSet {h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ) |
      ∀ r : Fin (ℓ + 1), h.2 ⟨meshTime t ℓ r, meshTime_mem t ht ℓ hℓ r⟩ <
        h.1 ⟨2 * k - 1, by omega⟩ r} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro r
    measurability
  exact ((AiryBridgeGridMixture.measurableSet_legalGrids k ℓ).preimage measurable_fst).inter hw

/-- The joint physical acceptance event before DV (64), on the literal dependent
closed cells and the entire observed lower wall. -/
def physicalAcceptance {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Set (((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
      ((r : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))) :=
  {p | ∀ r, (p.1, p.2 r) ∈ gridCellEvent t ht hℓ r}

/-- Joint physical acceptance is measurable by the finite intersection of
`measurableSet_gridCellEvent` (the conditioning paragraph before DV (64)). -/
theorem measurableSet_physicalAcceptance {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    MeasurableSet (physicalAcceptance (k := k) t ht hℓ) := by
  unfold physicalAcceptance
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro r
  exact (measurableSet_gridCellEvent (k := k) t ht hℓ r).preimage
    (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))

/-- The chord through the observed endpoint values of one row on one physical
cell, as used for the channels in DV (65). -/
def cellChord {k ℓ : ℕ} (t : ℝ) (r : Fin ℓ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) (i : Fin (2 * k))
    (u : Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)) : ℝ :=
  let v := (u.val - meshTime t ℓ r.castSucc) /
    (meshTime t ℓ r.succ - meshTime t ℓ r.castSucc)
  (1 - v) * x i r.castSucc + v * x i r.succ

/-- The intermediate conditioning event before DV (64): retain each original
component above the cut, and condition the suffix on mutual order and wall
avoidance. At the sentinel every original component is retained. -/
def spliceAcceptance {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) :
    Set (((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
      ((r : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))) :=
  {p | ∀ r u,
    (∀ i j, i < j → j.val < spliceCut δ hk r p.1.1 →
      AiryBridgeComponents.Walk δ p.1.1 (i, r) (j, r) → p.2 r j u < p.2 r i u) ∧
    (∀ i j, i < j → spliceCut δ hk r p.1.1 ≤ i.val → p.2 r j u < p.2 r i u) ∧
    (∀ i, spliceCut δ hk r p.1.1 ≤ i.val →
      p.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < p.2 r i u)}

/-- The union of upper-row channel exits in DV (65), using a non-strict
exit threshold so that the complementary channel hypothesis is strict. -/
def channelExit {k ℓ : ℕ} (t : ℝ) (δ : ℝ) (hk : 0 < k) :
    Set (((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
      ((r : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))) :=
  {p | ∃ r i u, i.val < spliceCut δ hk r p.1.1 ∧
    δ / 2 ≤ |p.2 r i u - cellChord t r p.1.1 i u|}

/-- The strict failure of cut clearance, contained in the bad event `R` of
DV (63). The strict threshold suffices for the rejection inclusion. -/
def badClearance {k ℓ : ℕ} (t : ℝ) (δ : ℝ) (hk : 0 < k) :
    Set (((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
      ((r : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))) :=
  {p | ∃ r, ∃ j : Fin (2 * k), ∃ u, j.val = spliceCut δ hk r p.1.1 ∧
    ∃ (i : Fin (2 * k)), i.val + 1 = j.val ∧
      cellChord t r p.1.1 i u - p.2 r j u < δ}

/-- Full physical acceptance implies splice acceptance, as used in the
conditioning comparison preceding DV (64). -/
theorem physicalAcceptance_subset_spliceAcceptance {k ℓ : ℕ} (t : ℝ)
    (ht : 0 < t) (hℓ : 0 < ℓ) (δ : ℝ) (hk : 0 < k) :
    physicalAcceptance (k := k) t ht hℓ ⊆ spliceAcceptance t ht hℓ δ hk := by
  intro p hp r u
  have hfull := hp r u
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij _ _
    exact hfull.1 hij
  · intro i j hij _
    exact hfull.1 hij
  · intro i _
    exact hfull.2 i

/-- The channel exit in DV (65) is Borel: for each cell and row the time
witness is projected from a closed set over the compact physical cell. -/
theorem measurableSet_channelExit {k ℓ : ℕ} (t : ℝ) (δ : ℝ) (hk : 0 < k) :
    MeasurableSet (channelExit (k := k) (ℓ := ℓ) t δ hk) := by
  let A := ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
    ((r : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
  -- Project each closed channel-exit set along the compact cell.
  have hrow (r : Fin ℓ) (i : Fin (2 * k)) :
      MeasurableSet {p : A | ∃ u, δ / 2 ≤ |p.2 r i u - cellChord t r p.1.1 i u|} := by
    let U := Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
    have hc : IsClosed {q : A × U |
        δ / 2 ≤ |q.1.2 r i q.2 - cellChord t r q.1.1.1 i q.2|} := by
      apply isClosed_le continuous_const
      unfold cellChord
      dsimp only [A]
      fun_prop
    have hp := (isClosedMap_fst_of_compactSpace _ hc).measurableSet
    convert hp using 1
    ext p
    simp only [mem_ofPred_eq, mem_image, Prod.exists]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨p, u, hu, rfl⟩
    · rintro ⟨a, u, hu, rfl⟩
      exact ⟨u, hu⟩
  have hc (r : Fin ℓ) (i : Fin (2 * k)) :
      MeasurableSet {p : A | i.val < spliceCut δ hk r p.1.1} :=
    measurableSet_lt measurable_const ((measurable_spliceCut δ hk r).comp
      (measurable_fst.comp measurable_fst))
  have he : channelExit (k := k) (ℓ := ℓ) t δ hk = ⋃ r, ⋃ i : Fin (2 * k),
      ({p : A | i.val < spliceCut δ hk r p.1.1} ∩
        {p : A | ∃ u, δ / 2 ≤ |p.2 r i u - cellChord t r p.1.1 i u|}) := by
    ext p
    simp only [channelExit, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨r, i, u, hi, hu⟩
      exact ⟨r, i, hi, u, hu⟩
    · rintro ⟨r, i, hi, u, hu⟩
      exact ⟨r, i, u, hi, hu⟩
  rw [he]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun i => (hc r i).inter (hrow r i)

/-- The strict subevent of the non-strict clearance failure `R` in
Dauvergne–Virág (63) is Borel. Its time witness is projected from an open
set, and the cut and row cases are finite. -/
theorem measurableSet_badClearance {k ℓ : ℕ} (t : ℝ) (δ : ℝ) (hk : 0 < k) :
    MeasurableSet (badClearance (k := k) (ℓ := ℓ) t δ hk) := by
  let A := ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
    ((r : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
  -- Strict clearance failure is an open projection in each fixed row case.
  have hrow (r : Fin ℓ) (i j : Fin (2 * k)) :
      MeasurableSet {p : A | ∃ u, cellChord t r p.1.1 i u - p.2 r j u < δ} := by
    let U := Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
    have ho : IsOpen {q : A × U | cellChord t r q.1.1.1 i q.2 - q.1.2 r j q.2 < δ} := by
      apply isOpen_lt _ continuous_const
      unfold cellChord
      dsimp only [A]
      fun_prop
    have hp := (isOpenMap_fst _ ho).measurableSet
    convert hp using 1
    ext p
    simp only [mem_ofPred_eq, mem_image, Prod.exists]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨p, u, hu, rfl⟩
    · rintro ⟨a, u, hu, rfl⟩
      exact ⟨u, hu⟩
  have hc (r : Fin ℓ) (j : Fin (2 * k)) :
      MeasurableSet {p : A | j.val = spliceCut δ hk r p.1.1} := by
    have hm := ((measurable_spliceCut δ hk r).comp
      (measurable_fst.comp measurable_fst : Measurable (fun p : A => p.1.1)))
    simpa only [Set.preimage, Set.mem_singleton_iff, Function.comp_apply, eq_comm] using hm
      (measurableSet_singleton j.val)
  have he : badClearance (k := k) (ℓ := ℓ) t δ hk = ⋃ r, ⋃ j : Fin (2 * k),
      ⋃ i : Fin (2 * k), ⋃ (_ : i.val + 1 = j.val),
        ({p : A | j.val = spliceCut δ hk r p.1.1} ∩
          {p : A | ∃ u, cellChord t r p.1.1 i u - p.2 r j u < δ}) := by
    ext p
    simp only [badClearance, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨r, j, u, hj, i, hi, hu⟩
      exact ⟨r, j, i, hi, hj, u, hu⟩
    · rintro ⟨r, j, i, hi, hj, u, hu⟩
      exact ⟨r, j, u, hj, i, hi, hu⟩
  rw [he]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (hc r j).inter (hrow r i j)

/-- The splice conditioning event before DV (64) is Borel. Its graph and
cut tests are finite, and each strict path inequality is checked by compact
projection of its closed failure set. -/
theorem measurableSet_spliceAcceptance {k ℓ : ℕ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (δ : ℝ) (hk : 0 < k) :
    MeasurableSet (spliceAcceptance (k := k) t ht hℓ δ hk) := by
  let A := ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
    ((r : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
  -- Strict row and wall inequalities are complements of compact projections.
  have hpair (r : Fin ℓ) (i j : Fin (2 * k)) :
      MeasurableSet {p : A | ∀ u, p.2 r j u < p.2 r i u} := by
    let U := Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
    have hc : IsClosed {q : A × U | q.1.2 r i q.2 ≤ q.1.2 r j q.2} := by
      apply isClosed_le <;> dsimp only [A] <;> fun_prop
    have hp := (isClosedMap_fst_of_compactSpace _ hc).measurableSet.compl
    convert hp using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, not_exists, not_and]
    constructor
    · intro h a u hu ha
      subst a
      exact (h u).not_ge hu
    · intro h u
      exact lt_of_not_ge (fun hu => h p u hu rfl)
  have hwall (r : Fin ℓ) (i : Fin (2 * k)) :
      MeasurableSet {p : A | ∀ u, p.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < p.2 r i u} := by
    let U := Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
    have hc : IsClosed {q : A × U | q.1.2 r i q.2 ≤
        q.1.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm q.2).val} := by
      apply isClosed_le <;> dsimp only [A] <;> fun_prop
    have hp := (isClosedMap_fst_of_compactSpace _ hc).measurableSet.compl
    convert hp using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, not_exists, not_and]
    constructor
    · intro h a u hu ha
      subst a
      exact (h u).not_ge hu
    · intro h u
      exact lt_of_not_ge (fun hu => h p u hu rfl)
  -- The whole finite adjacency matrix determines each component walk.
  have hwalk (r : Fin ℓ) (i j : Fin (2 * k)) :
      MeasurableSet {p : A | AiryBridgeComponents.Walk δ p.1.1 (i, r) (j, r)} := by
    let B := AiryBridgeGraph.Vertex (2 * k) ℓ → AiryBridgeGraph.Vertex (2 * k) ℓ → Bool
    have hf : Measurable (fun p : A => AiryBridgeGraph.adjacency δ p.1.1) :=
      (AiryBridgeGraph.measurable_adjacency δ).comp (measurable_fst.comp measurable_fst)
    let s : Set B := {a | Relation.ReflTransGen (fun p q => a p q = true) (i, r) (j, r)}
    exact hf (s.to_countable.measurableSet)
  -- Combine the measurable cut and walk tests with the path events.
  have hupper (r : Fin ℓ) (j : Fin (2 * k)) :
      MeasurableSet {p : A | j.val < spliceCut δ hk r p.1.1} :=
    measurableSet_lt measurable_const ((measurable_spliceCut δ hk r).comp
      (measurable_fst.comp measurable_fst))
  have hlower (r : Fin ℓ) (i : Fin (2 * k)) :
      MeasurableSet {p : A | spliceCut δ hk r p.1.1 ≤ i.val} :=
    measurableSet_le ((measurable_spliceCut δ hk r).comp
      (measurable_fst.comp measurable_fst)) measurable_const
  have h1 (r : Fin ℓ) (i j : Fin (2 * k)) :
      MeasurableSet {p : A | i < j → j.val < spliceCut δ hk r p.1.1 →
        AiryBridgeComponents.Walk δ p.1.1 (i, r) (j, r) → ∀ u, p.2 r j u < p.2 r i u} := by
    by_cases hij : i < j
    · simp only [hij, true_implies]
      exact ((hupper r j).inter (hwalk r i j)).compl.union (hpair r i j) |>.congr (by
        ext p; simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and_or,
          imp_iff_not_or, or_assoc])
    · simp [hij]
  have h2 (r : Fin ℓ) (i j : Fin (2 * k)) :
      MeasurableSet {p : A | i < j → spliceCut δ hk r p.1.1 ≤ i.val →
        ∀ u, p.2 r j u < p.2 r i u} := by
    by_cases hij : i < j
    · simp only [hij, true_implies]
      exact (hlower r i).compl.union (hpair r i j) |>.congr (by
        ext p; simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or])
    · simp [hij]
  have h3 (r : Fin ℓ) (i : Fin (2 * k)) :
      MeasurableSet {p : A | spliceCut δ hk r p.1.1 ≤ i.val →
        ∀ u, p.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < p.2 r i u} := by
    exact (hlower r i).compl.union (hwall r i) |>.congr (by
      ext p; simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or])
  have he : spliceAcceptance (k := k) t ht hℓ δ hk =
      (⋂ r, ⋂ i, ⋂ j, {p : A | i < j → j.val < spliceCut δ hk r p.1.1 →
        AiryBridgeComponents.Walk δ p.1.1 (i, r) (j, r) → ∀ u, p.2 r j u < p.2 r i u}) ∩
      (⋂ r, ⋂ i, ⋂ j, {p : A | i < j → spliceCut δ hk r p.1.1 ≤ i.val →
        ∀ u, p.2 r j u < p.2 r i u}) ∩
      (⋂ r, ⋂ i, {p : A | spliceCut δ hk r p.1.1 ≤ i.val →
        ∀ u, p.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < p.2 r i u}) := by
    ext p
    simp only [spliceAcceptance, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      exact ⟨⟨fun r i j hij hj hw u => (h r u).1 i j hij hj hw,
        fun r i j hij hi u => (h r u).2.1 i j hij hi⟩,
        fun r i hi u => (h r u).2.2 i hi⟩
    · rintro ⟨⟨ha, hb⟩, hc⟩ r u
      exact ⟨fun i j hij hj hw => ha r i j hij hj hw u,
        fun i j hij hi => hb r i j hij hi u, fun i hi => hc r i hi u⟩
  rw [he]
  exact ((MeasurableSet.iInter fun r => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => h1 r i j).inter
    (MeasurableSet.iInter fun r => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => h2 r i j)).inter
    (MeasurableSet.iInter fun r => MeasurableSet.iInter fun i => h3 r i)

/-- On legal observations with a genuine cut in every cell, rejection implies
strict clearance failure or a channel exit. Dauvergne–Virág (65) prints
`Rᶜ`, where (63) defines `R` by non-strict clearance failure. The proved
union uses the strict subevent of `R` because clearance equal to `δ` suffices. -/
theorem splice_rejection_subset {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (p : ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
      ((r : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)))
    (hlegal : p.1 ∈ legalObservations k ℓ t ht hℓ hk)
    (hgood : ∀ r, spliceCut δ hk r p.1.1 < 2 * k)
    (hsplice : p ∈ spliceAcceptance t ht hℓ δ hk)
    (hreject : p ∉ physicalAcceptance t ht hℓ) :
    p ∈ badClearance t δ hk ∪ channelExit t δ hk := by
  classical
  by_contra hbad
  -- Outside both bad events, every channel and every cut clearance is good.
  have hnclear : p ∉ badClearance t δ hk := fun h => hbad (Or.inl h)
  have hnchannel : p ∉ channelExit t δ hk := fun h => hbad (Or.inr h)
  apply hreject
  intro r u
  -- Normalize the physical cell time to the unit interval.
  let v : ℝ := (u.val - meshTime t ℓ r.castSucc) /
    (meshTime t ℓ r.succ - meshTime t ℓ r.castSucc)
  have hd : 0 < meshTime t ℓ r.succ - meshTime t ℓ r.castSucc :=
    sub_pos.mpr (meshTime_lt t ht ℓ hℓ r)
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr u.property.1) hd.le
  have hv1 : v ≤ 1 := (div_le_one hd).2 (sub_le_sub_right u.property.2 _)
  have hn : 2 * k - 1 + 1 = 2 * k := by omega
  -- Express the positive row count in the successor-indexed channel interface.
  let e : Fin (2 * k - 1 + 1) ≃o Fin (2 * k) := Fin.castOrderIso hn
  let x : Fin (2 * k - 1 + 1) → Fin (ℓ + 1) → ℝ := fun i => p.1.1 (e i)
  let B : Fin (2 * k - 1 + 1) → ℝ := fun i => p.2 r (e i) u
  have hx : ∀ s, StrictAnti (fun i => x i s) := by
    intro s i j hij
    exact hlegal.1 s (e.strictMono hij)
  have hchannel : ∀ i : Fin (2 * k - 1 + 1), i.val < spliceCut δ hk r p.1.1 →
      |B i - ((1 - v) * x i r.castSucc + v * x i r.succ)| < δ / 2 := by
    intro i hi
    apply lt_of_not_ge
    intro hc
    apply hnchannel
    exact ⟨r, e i, u, by simpa [e] using hi, by simpa [B, x, cellChord, v] using hc⟩
  -- The splice retains the order of every connected upper pair.
  have hconnected : ∀ i : Fin (2 * k - 1), i.succ.val < spliceCut δ hk r p.1.1 →
      adjacency δ x (i.castSucc, r) (i.succ, r) = true → B i.succ < B i.castSucc := by
    intro i hi hed
    have ha : adjacency δ p.1.1 (e i.castSucc, r) (e i.succ, r) = true := by
      simpa [adjacency, x, e, Fin.castOrderIso, Fin.cast] using hed
    have hw : AiryBridgeComponents.Walk δ p.1.1 (e i.castSucc, r) (e i.succ, r) :=
      Relation.ReflTransGen.single ha
    exact (hsplice r u).1 _ _ (e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
      (by simpa [e] using hi) hw
  -- Absence of strict clearance failure supplies the cut inequality.
  have hcut : ∀ i : Fin (2 * k - 1), i.succ.val = spliceCut δ hk r p.1.1 →
      δ ≤ (1 - v) * x i.castSucc r.castSucc + v * x i.castSucc r.succ - B i.succ := by
    intro i hi
    apply le_of_not_gt
    intro hc
    apply hnclear
    exact ⟨r, e i.succ, u, by simpa [e] using hi, e i.castSucc,
      by simp [e], by simpa [B, x, cellChord, v] using hc⟩
  have hlower : ∀ i : Fin (2 * k - 1), spliceCut δ hk r p.1.1 ≤ i.castSucc.val →
      B i.succ < B i.castSucc := by
    intro i hi
    exact (hsplice r u).2.1 _ _ (e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
      (by simpa [e] using hi)
  -- Apply the accepted channel ordering result at this physical time.
  have hord : StrictAnti B := strictAnti_of_bridge_channels r _ δ v hδ.le hv0 hv1 x hx B
    hchannel hconnected hcut hlower
  have hord' : StrictAnti (fun i : Fin (2 * k) => p.2 r i u) := by
    intro i j hij
    have h := hord (e.symm.strictMono hij)
    simpa [B] using h
  refine ⟨hord', ?_⟩
  intro i
  let j : Fin (2 * k) := ⟨spliceCut δ hk r p.1.1, hgood r⟩
  -- The suffix avoids the wall; full order places all upper rows above it.
  have hwall : p.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < p.2 r j u :=
    (hsplice r u).2.2 j (le_refl _)
  by_cases hij : i ≤ j
  · by_cases heq : i = j
    · simpa [heq] using hwall
    · exact lt_trans hwall (hord' (lt_of_le_of_ne hij heq))
  · exact (hsplice r u).2.2 i (by change j.val ≤ i.val; exact le_of_lt (lt_of_not_ge hij))

/-- Every component containing a top-`k` row lies above the splice cut, by
`le_spliceCut` and `spliceCut_no_crossing` (DV Theorem 7.2). -/
theorem top_component_below_cut {k ℓ : ℕ} (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (r : Fin ℓ) (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) (i j : Fin (2 * k))
    (hi : i.val < k) (hw : AiryBridgeComponents.Walk δ x (i, r) (j, r)) :
    j.val < spliceCut δ hk r x := by
  by_contra hj
  exact spliceCut_no_crossing δ hδ hk r x i j
    (lt_of_lt_of_le hi (le_spliceCut δ hk r x)) (le_of_not_gt hj) hw

end
end PathLaws.LastPassage.DVBridgeSpliceEvents
