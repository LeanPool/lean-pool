/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeComparisonRejectionRows
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeComparisonBudget
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryWallConfinement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryComponentTail

/-! Good observations and lower clearance in Dauvergne–Virág Lemma 7.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set PathLaws.DL PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.DVAiryActualGridGibbs
open PathLaws.LastPassage.DVRaisedGridChannels
open scoped NNReal ENNReal Topology

namespace PathLaws.LastPassage

noncomputable section

/-- The good exterior conditions of DV Lemma 7.3, Step 1, on the legal
observations in (62). The midpoint is tested at every mesh node, and the
component cap uses spacing `5 * δ`. -/
def dvBridgeGood {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hk : 0 < k) (γ : ℝ) :
    Set {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk} :=
  let U := (k : ℝ) ^ (γ / 12)
  let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
  let κ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  {h | (∀ u : Icc (0 : ℝ) t, h.val.2 u ≤
      -κ * ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - u.val ^ 2 +
        U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3)) ∧
    (∀ r : Fin (ℓ + 1),
      -κ * ((3 * k / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - meshTime t ℓ r ^ 2 -
        U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ h.val.1 ⟨3 * k / 2 - 1, by omega⟩ r) ∧
    ∀ v : Vertex (2 * k) ℓ,
      (AiryBridgeRepresentationLaw.componentRows (adjacency (5 * δ) h.val.1) v).card ≤
        Nat.floor U}

/-- The good exterior from DV Lemma 7.3, Step 1, is measurable on the
observations in (62). Wall and midpoint constraints are closed, and the
graph has finitely many values. -/
theorem measurableSet_dvBridgeGood {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hk : 0 < k) (γ : ℝ) : MeasurableSet (dvBridgeGood t ht hℓ hk γ) := by
  let U := (k : ℝ) ^ (γ / 12)
  let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
  let κ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  let Obs := (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)
  have hw : IsClosed {h : Obs | ∀ u : Icc (0 : ℝ) t, h.2 u ≤
      -κ * ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - u.val ^ 2 +
        U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le
      ((show Continuous (fun p : C(Icc (0 : ℝ) t, ℝ) => p u) by fun_prop).comp continuous_snd)
        continuous_const
  have hm : IsClosed {h : Obs | ∀ r : Fin (ℓ + 1),
      -κ * ((3 * k / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - meshTime t ℓ r ^ 2 -
        U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ h.1 ⟨3 * k / 2 - 1, by omega⟩ r} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le continuous_const
      ((continuous_apply r).comp ((continuous_apply _).comp continuous_fst))
  have hc : MeasurableSet {h : Obs | ∀ v : Vertex (2 * k) ℓ,
      (AiryBridgeRepresentationLaw.componentRows (adjacency (5 * δ) h.1) v).card ≤
        Nat.floor U} :=
    (MeasurableSet.of_discrete (s := {a : Vertex (2 * k) ℓ → Vertex (2 * k) ℓ → Bool |
      ∀ v, (AiryBridgeRepresentationLaw.componentRows a v).card ≤ Nat.floor U})).preimage
        ((measurable_adjacency _).comp measurable_fst)
  exact (hw.measurableSet.inter (hm.measurableSet.inter hc)).preimage measurable_subtype_coe

/-- A cell of the observation graph inherits its component caps from the full
mesh. This Lean derivation supplies the transfer needed for DV (63). -/
theorem componentRows_endpointColumns_subset {k ℓ : ℕ} (d : ℝ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) (r : Fin ℓ) (i : Fin (2 * k)) :
    AiryBridgeRepresentationLaw.componentRows
      (adjacency (ℓ := 1) d (DVBridgeSpliceEvents.endpointColumns r x)) (i, 0) ⊆
    AiryBridgeRepresentationLaw.componentRows (adjacency d x) (i, r) := by
  classical
  intro j hj
  simp only [AiryBridgeRepresentationLaw.componentRows, Finset.mem_filter, Finset.mem_univ,
    true_and] at hj ⊢
  -- Every edge of the two-column graph is the same edge in the full mesh.
  let f : Vertex (2 * k) 1 → Vertex (2 * k) ℓ := fun v => (v.1, r)
  exact Relation.ReflTransGen.lift f (fun a b hab => by
    obtain ⟨a, a'⟩ := a
    obtain ⟨b, b'⟩ := b
    have ha : a' = 0 := Subsingleton.elim _ _
    have hb : b' = 0 := Subsingleton.elim _ _
    subst a'
    subst b'
    simpa [adjacency, Function.onFun, f, DVBridgeSpliceEvents.endpointColumns, Fin.castSucc,
      Fin.castAdd, Fin.castLE, Fin.succ] using hab) _ _ hj

/-- On the good exterior the actual splice cut is the eligible maximal cut of
DV Lemma 7.3, Step 1. The cap from `componentRows_endpointColumns_subset`
gives the cellwise application in (63). -/
theorem dvBridgeGood_spliceCut {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hk : 3 ≤ k) (γ : ℝ)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ (by omega : 0 < k)})
    (hg : h ∈ dvBridgeGood t ht hℓ (by omega) γ)
    (hm : 4 * Nat.floor ((k : ℝ) ^ (γ / 12)) < k) (r : Fin ℓ) :
    let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let x := DVBridgeSpliceEvents.endpointColumns r h.val.1
    let J := AiryBridgeSeparatingRank.maximalCut δ x (by omega)
    DVBridgeSpliceEvents.spliceCut δ (by omega) r h.val.1 = J.val ∧
      AiryBridgeSeparatingRank.eligibleCut δ x J := by
  intro δ x J
  let a := adjacency (ℓ := 1) (5 * δ) x
  let z : AiryBridgeRepresentationLaw.LegalFiber (5 * δ) a := ⟨x, rfl, by
    intro j
    by_cases hj : j = 0
    · simpa only [x, DVBridgeSpliceEvents.endpointColumns, ite_eq_left hj] using
        h.property.1 r.castSucc
    · simpa only [x, DVBridgeSpliceEvents.endpointColumns, ite_eq_right hj] using
        h.property.1 r.succ⟩
  have hcaps (v : Vertex (2 * k) 1) :
      (AiryBridgeRepresentationLaw.componentRows a v).card ≤
        Nat.floor ((k : ℝ) ^ (γ / 12)) := by
    obtain ⟨i, j⟩ := v
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hsub := componentRows_endpointColumns_subset (5 * δ) h.val.1 r i
    exact (Finset.card_le_card hsub).trans (hg.2.2 (i, r))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _
  obtain ⟨hle, he⟩ :=
    AiryBridgeSeparatingRank.maximalCut_good_grid_of_all_component_caps δ hδ hk hm a z hcaps
  exact ⟨ite_eq_left hle, he⟩

/-- The common endpoint lift preserves the legal adjacency fiber, its
component caps, and the maximal cut. This Lean derivation supplies the
shifted grid for the intervalwise application in DV (63). -/
theorem dv_suffix_shifted_grid {k : ℕ} (δ : ℝ) (hk : 0 < k)
    {a : Vertex (2 * k) 1 → Vertex (2 * k) 1 → Bool}
    (x : AiryBridgeRepresentationLaw.LegalFiber (5 * δ) a) (s : Fin 2 → ℝ) :
    let y := fun i j => x.val i j + s j
    (y ∈ {z | adjacency (5 * δ) z = a ∧ ∀ j, StrictAnti (fun i => z i j)}) ∧
      AiryBridgeSeparatingRank.maximalCut δ y hk =
        AiryBridgeSeparatingRank.maximalCut δ x.val hk := by
  intro y
  -- Within each column the common shift cancels from all differences.
  have hgraph : adjacency (5 * δ) y = adjacency (5 * δ) x.val := by
    funext u v
    simp only [adjacency, y, add_sub_add_right_eq_sub]
  refine ⟨⟨hgraph.trans x.property.1, fun j _ _ hij => add_lt_add_left (x.property.2 j hij) _⟩, ?_⟩
  have helig : AiryBridgeSeparatingRank.eligibleCut δ y =
      AiryBridgeSeparatingRank.eligibleCut δ x.val := by
    funext i
    simp only [AiryBridgeSeparatingRank.eligibleCut, y, add_sub_add_right_eq_sub]
  classical
  exact congrArg (fun p : Fin (2 * k) → Prop =>
    let S := Finset.univ.filter p
    if hS : S.Nonempty then S.max' hS else ⟨0, by omega⟩) helig

/-- Apply `good_exterior_conditioned_clearance`, the conditional estimate in
Dauvergne–Virág Lemma 7.3 (56) and (61), to each physical cell in (63). -/
theorem dv_bridge_clearance_cell_failure {k ℓ : ℕ} (hk : 3 ≤ k) (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (γ : ℝ) (hγupper : γ ≤ 2)
    (htime : t / ℓ ≤ (k : ℝ) ^ (-(2 : ℝ) / 3 - γ))
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ (by omega : 0 < k)})
    (hg : h ∈ dvBridgeGood t ht hℓ (by omega) γ)
    (hs : let U := (k : ℝ) ^ (γ / 12)
      let m := Nat.floor U
      0 ≤ γ ∧ 1 ≤ m ∧ 4 * m < k ∧ 1 ≤ U ^ 2 ∧
      U ^ 2 ≤ (k : ℝ) ^ (γ / 4) / (m : ℝ) ∧
      4 * Real.log (1 + 3 / ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)))) ≤
        γ * Real.log k) (r : Fin ℓ) :
    let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let U := (k : ℝ) ^ (γ / 12)
    let J := AiryBridgeSeparatingRank.maximalCut δ
      (DVBridgeSpliceEvents.endpointColumns r h.val.1) (by omega)
    let i : Fin (2 * k) := ⟨J.val - 1, by have := J.isLt; omega⟩
    DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
      {z | ∃ u, DVBridgeSpliceEvents.cellChord t r h.val.1 i u - z r J u < δ} ≤
      (2 * k - J.val : ℕ) * ENNReal.ofReal (4 * Real.exp (-(U ^ 4) / 64)) := by
  intro δ U J i
  obtain ⟨hγ, hm, hmcap, hb, hbudget, hlog⟩ := hs
  have hk0 : 0 < k := by omega
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by exact_mod_cast hk0) _
  let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
  have hT : (0 : ℝ) < T := div_pos ht (Nat.cast_pos.mpr hℓ)
  let a := meshTime t ℓ r.castSucc
  let c := meshTime t ℓ r.succ
  have hc : c = a + (T : ℝ) := by
    have hd := meshTime_succ_sub_castSucc t ℓ r
    change c - a = (T : ℝ) at hd
    linarith only [hd]
  let s : Fin 2 → ℝ := fun j => if j = 0 then a ^ 2 else c ^ 2 - (T : ℝ) ^ 2
  let x := DVBridgeSpliceEvents.endpointColumns r h.val.1
  let g := adjacency (ℓ := 1) (5 * δ) x
  let z : AiryBridgeRepresentationLaw.LegalFiber (5 * δ) g := ⟨x, rfl, by
    intro j
    by_cases hj : j = 0
    · simpa only [x, DVBridgeSpliceEvents.endpointColumns, ite_eq_left hj] using
        (h.property.1 r.castSucc)
    · simpa only [x, DVBridgeSpliceEvents.endpointColumns, ite_eq_right hj] using
        (h.property.1 r.succ)⟩
  have hcaps (v : Vertex (2 * k) 1) :
      (AiryBridgeRepresentationLaw.componentRows g v).card ≤ Nat.floor U := by
    obtain ⟨i, j⟩ := v
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (Finset.card_le_card (componentRows_endpointColumns_subset (5 * δ)
      h.val.1 r i)).trans (hg.2.2 (i, r))
  -- The common shift preserves the graph and the selected cut.
  obtain ⟨hz, hcut⟩ := dv_suffix_shifted_grid δ hk0 z s
  let y : AiryBridgeRepresentationLaw.LegalFiber (5 * δ) g := ⟨_, hz⟩
  have hJ : AiryBridgeSeparatingRank.maximalCut δ y.val hk0 = J := hcut
  have hsplice : DVBridgeSpliceEvents.spliceCut δ hk0 r h.val.1 = J.val :=
    (dvBridgeGood_spliceCut t ht hℓ hk γ h hg hmcap r).1
  let e := (AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm
  let w : BridgePath T :=
    ⟨fun u => h.val.2 (e (dvSuffixCellTime t ℓ r u)).val,
      h.val.2.continuous.comp (continuous_subtype_val.comp
        (e.continuous.comp (dvSuffixCellTime t ℓ r).continuous))⟩
  let W := w + pinChord T (s 0) (s 1)
  let L : ℝ → ℝ := fun u => W (Set.projIcc 0 (T : ℝ) hT.le u)
  have hL : ContinuousOn L (Icc 0 (T : ℝ)) :=
    (W.continuous.comp continuous_projIcc).continuousOn
  have hLval (u : Icc (0 : ℝ) (T : ℝ)) : L u.val = W u := by
    apply congrArg W
    apply Subtype.ext
    exact congrArg Subtype.val (Set.projIcc_of_mem _ u.property)
  -- The affine correction changes the wall bound from physical to elapsed time.
  have hshift (u : Icc (0 : ℝ) (T : ℝ)) :
      pinChord T (s 0) (s 1) u = a ^ 2 + 2 * a * u.val := by
    change a ^ 2 + u.val / (T : ℝ) * (c ^ 2 - (T : ℝ) ^ 2 - a ^ 2) = _
    rw [hc]
    field_simp [hT.ne']
    ring
  have hwall (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) :
      L u ≤ -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - u ^ 2 +
          U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) := by
    let v : Icc (0 : ℝ) (T : ℝ) := ⟨u, hu⟩
    have hw := hg.1 (e (dvSuffixCellTime t ℓ r v)).val
    change w v ≤ -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (a + u) ^ 2 +
          U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) at hw
    change L v.val ≤ _
    rw [hLval]
    change w v + pinChord T (s 0) (s 1) v ≤ _
    rw [hshift]
    change w v + (a ^ 2 + 2 * a * u) ≤ _
    nlinarith only [hw]
  -- The same correction at the two pins gives the midpoint bounds.
  have hmid (j : Fin 2) :
      -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((3 * k / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) -
          (if j = 0 then 0 else (T : ℝ)) ^ 2 -
          U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ y.val ⟨3 * k / 2 - 1, by omega⟩ j := by
    by_cases hj : j = 0
    · have hh := hg.2.1 r.castSucc
      change _ - a ^ 2 - U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ _ at hh
      simp only [ite_eq_left hj, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      have hy : y.val ⟨3 * k / 2 - 1, by omega⟩ j =
          h.val.1 ⟨3 * k / 2 - 1, by omega⟩ r.castSucc + a ^ 2 := by
        simp only [y, z, x, s, DVBridgeSpliceEvents.endpointColumns, ite_eq_left hj]
      rw [hy]
      linarith only [hh]
    · have hh := hg.2.1 r.succ
      change _ - c ^ 2 - U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ _ at hh
      simp only [ite_eq_right hj]
      have hy : y.val ⟨3 * k / 2 - 1, by omega⟩ j =
          h.val.1 ⟨3 * k / 2 - 1, by omega⟩ r.succ + (c ^ 2 - (T : ℝ) ^ 2) := by
        simp only [y, z, x, s, DVBridgeSpliceEvents.endpointColumns, ite_eq_right hj]
      rw [hy]
      linarith only [hh]
  have horder (j : Fin 2) : StrictMono (fun l => y.val (suffixRow J l) j) := by
    intro p q hpq
    apply y.property.2 j
    change 2 * k - 1 - q.val < 2 * k - 1 - p.val
    have hq := q.isLt
    change p.val < q.val at hpq
    omega
  -- Legal observations put every suffix pin strictly above the wall.
  have hpin (j : Fin 2) (l : Fin (2 * k - J.val - 1 + 1)) :
      L (if j = 0 then 0 else (T : ℝ)) < y.val (suffixRow J l) j := by
    let f : Fin 2 → Fin (ℓ + 1) := fun j => if j = 0 then r.castSucc else r.succ
    let v : Icc (0 : ℝ) (T : ℝ) := ⟨if j = 0 then 0 else T, by
      split <;> exact ⟨by positivity, by linarith only [hT]⟩⟩
    have hv : (e (dvSuffixCellTime t ℓ r v)).val =
        ⟨meshTime t ℓ (f j), AiryBridgeCellGluing.meshTime_mem t ht ℓ hℓ (f j)⟩ := by
      apply Subtype.ext
      change a + v.val = meshTime t ℓ (f j)
      by_cases hj : j = 0
      · simp [v, f, hj, a]
      · simpa only [v, f, ite_eq_right hj] using hc.symm
    have hch : pinChord T (s 0) (s 1) v = s j := by
      fin_cases j
      · simp [pinChord, v, s]
      · change s 0 + (T : ℝ) / T * (s 1 - s 0) = s 1
        rw [div_self hT.ne', one_mul]
        ring
    have hlow := h.property.2 (f j)
    have hr : h.val.1 ⟨2 * k - 1, by omega⟩ (f j) ≤
        h.val.1 (suffixRow J l) (f j) :=
      (h.property.1 (f j)).antitone (by change 2 * k - 1 - l.val ≤ 2 * k - 1; omega)
    have hwlt : w v < h.val.1 (suffixRow J l) (f j) := by
      change h.val.2 (e (dvSuffixCellTime t ℓ r v)).val < _
      rw [hv]
      exact hlow.trans_le hr
    change L v.val < _
    rw [hLval]
    have hy : y.val (suffixRow J l) j = h.val.1 (suffixRow J l) (f j) + s j := by
      by_cases hj : j = 0
      · simp only [y, z, x, f, DVBridgeSpliceEvents.endpointColumns, ite_eq_left hj]
      · simp only [y, z, x, f, DVBridgeSpliceEvents.endpointColumns, ite_eq_right hj]
    rw [hy]
    change w v + pinChord T (s 0) (s 1) v < _
    rw [hch]
    exact add_lt_add_left hwlt _
  have hclear := good_exterior_conditioned_clearance hk hm hmcap hγ hγupper hT htime
    hb hbudget hlog g y hcaps L hL hwall hmid
    (by dsimp only; rw [hJ]; exact ⟨horder 0, horder 1⟩)
    (by
      dsimp only
      rw [hJ]
      exact ⟨hpin 0, hpin 1⟩)
  -- Evaluate the shifted law on clearance and use its probability complement.
  have hfail := dv_splice_suffix_failure_law t ht hℓ δ hδ hk0 r h J hsplice (s 0) (s 1)
  let Q := cond (dvBridgeProduct hT (fun l => h.val.1 (suffixRow J l) r.castSucc + s 0)
    (fun l => h.val.1 (suffixRow J l) r.succ + s 1) standardWienerPathLaw)
    {p | (∀ l u, W u < p l u) ∧ ∀ u, StrictMono (fun l => p l u)}
  let E : Set (Fin (2 * k - J.val - 1 + 1) → BridgePath T) :=
    dvBridgeClearance δ (h.val.1 i r.castSucc + s 0) (h.val.1 i r.succ + s 1)
  let F := fun z : (j : Fin ℓ) → Fin (2 * k) →
    C(Icc (meshTime t ℓ j.castSucc) (meshTime t ℓ j.succ), ℝ) =>
      fun l => ((z r (suffixRow J l)).comp (dvSuffixCellTime t ℓ r) : BridgePath T) +
        pinChord T (s 0) (s 1)
  have hmap : (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk0 h).map F = Q :=
    dv_splice_suffix_shifted t ht hℓ δ hδ hk0 r h J hsplice (s 0) (s 1)
  have hF : Measurable F := Measurable.of_eval fun l =>
    ((ContinuousMap.continuous_precomp (dvSuffixCellTime t ℓ r)).measurable.comp
      ((measurable_pi_apply (suffixRow J l)).comp (measurable_pi_apply r))).add measurable_const
  have hprob : IsProbabilityMeasure Q := by
    rw [← hmap, Measure.isProbabilityMeasure_map_iff hF.aemeasurable]
    infer_instance
  let B (j : Fin (2 * k)) : Prop :=
    let p : Fin (2 * k) := ⟨j.val - 1, by have := j.isLt; omega⟩
    1 - (2 * k - j.val : ℕ) * ENNReal.ofReal (4 * Real.exp (-((U ^ 2) ^ 2) / 64)) ≤
      cond (dvBridgeProduct hT (fun l => y.val (suffixRow j l) 0)
        (fun l => y.val (suffixRow j l) 1) standardWienerPathLaw)
        {p | (∀ l u, L u.val < p l u) ∧ ∀ u, StrictMono (fun l => p l u)}
        (dvBridgeClearance δ (y.val p 0) (y.val p 1))
  have hc1 : B (AiryBridgeSeparatingRank.maximalCut δ y.val hk0) := hclear.2
  have hc2 : B J := hJ ▸ hc1
  have hlo : 1 - (2 * k - J.val : ℕ) * ENNReal.ofReal (4 * Real.exp (-((U ^ 2) ^ 2) / 64)) ≤ Q E
    := by
    simpa [B, hLval, y, z, x, DVBridgeSpliceEvents.endpointColumns, Q, E, i] using hc2
  change _ = Q Eᶜ at hfail
  have hpow : (U ^ 2) ^ 2 = U ^ 4 := by ring
  rw [hpow] at hlo
  rw [hfail, prob_compl_eq_one_sub measurableSet_dvBridgeClearance, tsub_le_iff_tsub_le]
  exact hlo

local macro "AiryRectangularLimit(" P:term ")" : term =>
  `(∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
    ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw y rank hN) atTop
        (𝓝 (($P : ProbabilityMeasure LineEnsemble).map (fun f (i : Fin (k * r)) =>
          f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
            (y (finProdFinEquiv.symm i).1)))))

/-- The exterior probability estimate and scale choice of DV Lemma 7.3,
Step 4, yield the error bound for (63) on the same padded Airy limit. -/
theorem dv_bridge_good_exterior_probability :
    ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧
    ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
      (_ : ∀ n, (Q n : Measure LineEnsemble) =
        (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
          (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
      (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto Q atTop (𝓝 P))
      (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ s : ℝ, StrictAnti (fun i : ℕ => L i s))
      (_ : AiryRectangularLimit(P))
      (k : ℕ) (hk : 3 ≤ k) (t : ℝ) (ht : 0 < t) (γ : ℝ),
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ → γ ≤ 2 →
      ∀ (ℓ : ℕ) (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ),
      let hℓ := (dv_bridge_mesh_scale hk ht hmesh).1
      let S := DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ (by omega)
      let ν := ((P : Measure LineEnsemble).map (gridObservation k ℓ t)).comap (Subtype.val : S → _)
      ν (dvBridgeGood t ht hℓ (by omega) γ)ᶜ ≤
        ENNReal.ofReal ((ℓ : ℝ) * Real.exp (-d₀ * γ * (k : ℝ) ^ (γ / 12))) := by
  obtain ⟨βw, Cw, hβw, hCw, hw⟩ := dv_airy_wall_confinement
  obtain ⟨βp, Cp, hβp, hCp, hp⟩ := dv_airy_actual_path_rank_tail
  obtain ⟨Cg, hCg, hg⟩ := airy_component_tail
  let B := max βw βp
  let C := max 1 (max Cg (2 * Cw + 2 * Cp))
  have hC : 1 ≤ C := le_max_left _ _
  have hCgC : Cg ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCpC : 2 * Cw + 2 * Cp ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨c₁, d, hc₁, hd, hn⟩ := dv_bridge_exact_probability_budget C 0 1 (3 * B)
    hC le_rfl zero_lt_one
  obtain ⟨c₂, _, hs⟩ := dv_bridge_component_spacings
  let c := max c₁ c₂
  refine ⟨c, d, hc₁.trans_le (le_max_left _ _), hd, ?_⟩
  intro Q hQ P hP hstrict hrect k hk t ht γ hcut hγ ℓ hmesh hℓ S ν
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hklog : 1 < Real.log (k : ℝ) := by
    have h3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2
      Real.exp_one_lt_three
    exact h3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have htransfer {a : ℝ} (ha : a ≤ c) :
      a * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.log_pos hklog).le)
      (Real.log_pos hk1).le).trans_lt hcut
  have hγ0 : 0 < γ := (div_pos (mul_pos hc₁ (Real.log_pos hklog)) (Real.log_pos hk1)).trans
    (htransfer (le_max_left _ _))
  let U := (k : ℝ) ^ (γ / 12)
  let m := Nat.floor U
  let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
  let ε := 5 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
  have hε := (hs k γ hk hγ (htransfer (le_max_right _ _))).2
  have hμβ := hn k ℓ γ hk hγ (htransfer (le_max_left _ _))
  have hb : 3 * B * Real.log k < U ^ 2 := hμβ.1
  let κ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  let w : ℕ+ := ⟨2 * k + 1, by omega⟩
  let p : ℕ+ := ⟨3 * k / 2, by omega⟩
  let μ : Measure LineEnsemble := P
  let H := gridObservation k ℓ t
  let W : Set LineEnsemble := {L | ∃ q ∈ Icc 0 t,
    U ^ 2 * (w.val : ℝ) ^ (-(1 : ℝ) / 3) < |L (w.val - 1) q + q ^ 2 + κ * (w.val : ℝ) ^ ((2 : ℝ) /
      3)|}
  let M (r : Fin (ℓ + 1)) : Set LineEnsemble := {L |
    U ^ 2 * (p.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
      |L (p.val - 1) (meshTime t ℓ r) + meshTime t ℓ r ^ 2 + κ * (p.val : ℝ) ^ ((2 : ℝ) / 3)|}
  let G : Set LineEnsemble := {L | ∃ v : Vertex (2 * k) ℓ,
    m ≤ (componentRows (adjacency (5 * δ) (observations (2 * k) ℓ t L)) v).card}
  have hrank (j : ℕ+) (hj : k ≤ j.val) (hj' : j.val + 1 ≤ 4 * k) :
      (j.val : ℝ) ^ (-(1 : ℝ) / 3) ≤ (k : ℝ) ^ (-(1 : ℝ) / 3) ∧
      Real.log ((j.val : ℝ) + 1) ≤ 3 * Real.log (k : ℝ) := by
    have hj0 : (0 : ℝ) < j.val := by exact_mod_cast j.pos
    have hlog : Real.log ((j.val : ℝ) + 1) ≤ Real.log (4 * (k : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hj')
    rw [Real.log_mul (by norm_num) hk0.ne'] at hlog
    have hlog4 : Real.log 4 ≤ 2 * Real.log (k : ℝ) := by
      calc
        _ = Real.log ((2 : ℝ) ^ 2) := congrArg Real.log (by norm_num)
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k))) (by norm_num)
    exact ⟨Real.rpow_le_rpow_of_nonpos hk0 (by exact_mod_cast hj) (by norm_num), by linarith only
      [hlog, hlog4]⟩
  have hw' := hrank w (by dsimp [w]; omega) (by dsimp [w]; omega)
  have hp' := hrank p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have hthreshold {b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) (j : ℕ+)
      (hj : Real.log ((j.val : ℝ) + 1) ≤ 3 * Real.log (k : ℝ)) :
      b * Real.log ((j.val : ℝ) + 1) < U ^ 2 :=
    (calc
      _ ≤ b * (3 * Real.log (k : ℝ)) := mul_le_mul_of_nonneg_left hj hb0
      _ ≤ B * (3 * Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hbB (by positivity)
      _ = _ := by ring).trans_lt hb
  -- Apply the actual Airy estimates to the wall, midpoint and component events.
  have hW : μ.real W ≤ (t + 1) * Cw * Real.exp (-(U ^ 2) / 10) := by
    have hwt := hw Q hQ P hP hstrict hrect w 0 t ht (U ^ 2)
      (hthreshold hβw.le (le_max_left _ _) w hw'.2)
    rw [zero_add] at hwt
    exact hwt
  have hM (r : Fin (ℓ + 1)) : μ.real (M r) ≤ Cp * Real.exp (-(U ^ 2) / 5) := by
    exact hp P hrect (meshTime t ℓ r) p (U ^ 2)
      (hthreshold hβp.le (le_max_right _ _) p hp'.2)
  have hG : μ.real G ≤ (ℓ : ℝ) * (2 * (k : ℝ) *
      (C * m * Real.log (2 * (k : ℝ) / ε)) ^ m * ε ^ (3 * (m / 6 : ℕ))) := by
    have hεphys : ε * ((2 * k : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) = 5 * δ := by
      exact dv_bridge_dimensionless_spacing hk γ 5
    have htail := hg P hrect (2 * k) ℓ (by omega) (by omega) t ht ε hε.1 hε.2 m
    dsimp only at htail
    rw [hεphys] at htail
    refine htail.trans ?_
    push_cast
    have hlog : 0 ≤ Real.log (2 * (k : ℝ) / ε) :=
      Real.log_nonneg ((le_div_iff₀ hε.1).2 (by linarith only [hε.2, hk1]))
    have hbase : Cg * m * Real.log (2 * (k : ℝ) / ε) ≤ C * m * Real.log (2 * (k : ℝ) / ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgC (by positivity)) hlog
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ Cg * m * Real.log (2 * (k : ℝ) / ε)) hbase m
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ ε ^ (3 * (m / 6 : ℕ)) by positivity))
      (show 0 ≤ (ℓ : ℝ) * (2 * (k : ℝ)) by positivity)
    simpa only [mul_assoc] using hmul
  -- Failure of any of the literal good observation conditions lies in this union.
  have hcover : H ⁻¹' (Subtype.val '' (dvBridgeGood t ht hℓ (by omega) γ)ᶜ) ⊆
      W ∪ (⋃ r, M r) ∪ G := by
    rintro L ⟨z, hz, he⟩
    by_contra hn
    apply hz
    have hwL : L ∉ W := fun h => hn (Or.inl (Or.inl h))
    have hmL (r : Fin (ℓ + 1)) : L ∉ M r := fun h => hn (Or.inl (Or.inr (mem_iUnion.mpr ⟨r, h⟩)))
    have hgL : L ∉ G := fun h => hn (Or.inr h)
    refine ⟨?_, ?_, ?_⟩
    · intro u
      by_contra! hbad
      apply hwL
      refine ⟨u.val, u.property, ?_⟩
      rw [he] at hbad
      change (-κ) * (w.val : ℝ) ^ ((2 : ℝ) / 3) - u.val ^ 2 +
        U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) < L (w.val - 1) u.val at hbad
      have hf : U ^ 2 * (w.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
          U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hw'.1 (sq_nonneg U)
      exact hf.trans_lt ((by linarith only [hbad] : _ < L (w.val - 1) u.val + _ + _).trans_le
        (le_abs_self _))
    · intro r
      by_contra! hbad
      apply hmL r
      rw [he] at hbad
      change L (p.val - 1) (meshTime t ℓ r) < (-κ) * (p.val : ℝ) ^ ((2 : ℝ) / 3) -
        meshTime t ℓ r ^ 2 - U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) at hbad
      have hf : U ^ 2 * (p.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
          U ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hp'.1 (sq_nonneg U)
      exact hf.trans ((by linarith only [hbad] : _ ≤ -(L (p.val - 1) (meshTime t ℓ r) + _ +
        _)).trans (neg_le_abs _))
    · intro v
      by_contra! hbad
      apply hgL
      refine ⟨v, ?_⟩
      rw [he] at hbad
      exact hbad.le
  have hT1 : t / (ℓ : ℝ) ≤ 1 :=
    (dv_bridge_cell_time hk ht hmesh).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hk1.le (by linarith only [hγ0]))
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have htℓ : t ≤ (ℓ : ℝ) := (div_le_one hℓpos).1 hT1
  have hmrate : Real.exp (-(U ^ 2) / 5) ≤ Real.exp (-(U ^ 2) / 10) :=
    Real.exp_le_exp.mpr (by linarith only [sq_nonneg U])
  have hMU : μ.real (⋃ r, M r) ≤ (2 * (ℓ : ℝ)) * Cp * Real.exp (-(U ^ 2) / 10) := by
    refine (measureReal_iUnion_fintype_le M).trans ?_
    have hf (r : Fin (ℓ + 1)) : μ.real (M r) ≤ Cp * Real.exp (-(U ^ 2) / 10) :=
      (hM r).trans (mul_le_mul_of_nonneg_left hmrate hCp.le)
    refine (Finset.sum_le_sum fun r _ => hf r).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hℓ1]) hCp.le)
      (Real.exp_pos _).le
  have hWM : μ.real W + μ.real (⋃ r, M r) ≤ (ℓ : ℝ) * (C * Real.exp (-(U ^ 2) / 10)) := by
    have hW' : μ.real W ≤ (2 * (ℓ : ℝ)) * Cw * Real.exp (-(U ^ 2) / 10) :=
      hW.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show t + 1 ≤ 2 * (ℓ : ℝ) by linarith only [htℓ, hℓ1]) hCw.le) (Real.exp_pos _).le)
    calc
      _ ≤ _ := add_le_add hW' hMU
      _ = (ℓ : ℝ) * ((2 * Cw + 2 * Cp) * Real.exp (-(U ^ 2) / 10)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCpC (Real.exp_pos _).le)
        hℓpos.le
  have hmass := (measureReal_mono hcover).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans hWM) hG))
  -- Absorb the component and confinement prefactors into the exterior rate.
  have hnum : (ℓ : ℝ) * (C * Real.exp (-(U ^ 2) / 10)) +
      (ℓ : ℝ) * (2 * (k : ℝ) * (C * m * Real.log (2 * (k : ℝ) / ε)) ^ m * ε ^ (3 * (m / 6 : ℕ)))
      ≤ (ℓ : ℝ) * Real.exp (-d * γ * U) := by
    let ε₁ := (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
    have hlog : 0 ≤ Real.log (2 * (k : ℝ) / ε₁) :=
      Real.log_nonneg ((le_div_iff₀ (hs k γ hk hγ (htransfer (le_max_right _ _))).1.1).2
        (by have hh := (hs k γ hk hγ (htransfer (le_max_right _ _))).1.2; linarith only [hh, hk1]))
    have hnon : 0 ≤ 2 * (k : ℝ) * (C * m * Real.log (2 * (k : ℝ) / ε₁)) ^ m *
        ε₁ ^ (3 * (m / 6 : ℕ)) := by positivity
    have hcl : 0 ≤ 8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64) := by positivity
    have hch : 0 ≤ 2 * (k : ℝ) * ℓ * Real.exp (0 * U - 1 * U ^ 6) := by positivity
    have hbnd := hμβ.2
    change (ℓ : ℝ) * (2 * (k : ℝ) * (C * m * Real.log (2 * (k : ℝ) / ε₁)) ^ m *
        ε₁ ^ (3 * (m / 6 : ℕ)) +
        2 * (k : ℝ) * (C * m * Real.log (2 * (k : ℝ) / ε)) ^ m * ε ^ (3 * (m / 6 : ℕ)) +
        C * Real.exp (-(U ^ 2) / 10)) + _ + _ ≤ _ at hbnd
    rw [mul_add, mul_add] at hbnd
    linarith only [hbnd, mul_nonneg hℓpos.le hnon, hcl, hch]
  have hsmeas := DVBridgeSpliceEvents.measurableSet_legalObservations k ℓ t ht hℓ (by omega)
  have he := MeasurableEmbedding.subtype_coe hsmeas
  have hbad := (measurableSet_dvBridgeGood t ht hℓ (by omega : 0 < k) γ).compl
  change (μ.map H).comap Subtype.val _ ≤ _
  rw [he.comap_apply, Measure.map_apply (measurable_gridObservation k ℓ t)
    (he.measurableSet_image.mpr hbad), ← ofReal_measureReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (hmass.trans hnum)

end
end PathLaws.LastPassage
