/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChainAuxOffer
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadOfferAgree
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingMinimizerSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadExcessAgreeAux

/-!
# Helpers for `blockWalk_chain`: assembly

The deterministic block walks of `BlockWalkChainAuxPrimary` and `BlockWalkChainAuxOffer`, and the
almost sure events
(`primaryNode_spec`, `crossingMinimizer_spec`, the tracking of the prepared copies,
`longRoad_offer_agree`), transferred to
the master world through the law of the completions (`completionWorld_law`) for the countably many
completions, columns
and rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockWalkChainAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem mixConfig_of_mem' {E : Set Edge} {ω ω' : Config} {e : Edge} (h : e ∈ E) : mixConfig E ω ω'
  e = ω e := by
  simp [mixConfig, h]

/-- The walk of retained edges pays the physical weights in the completion. -/
theorem physical_of_dartsIn (π : RoadPair P g n) (L : ℕ) (κ : Completion) (x : World π.U
  BlockLabel) {w : AnyWalk}
    (h : DartsIn (retainedEdges g n L κ) w) :
    ∀ d ∈ w.2.2.darts, (completionWorld π L κ x).1 ⟨d.edge, d.edge_mem⟩ = x.1 ⟨d.edge,
      d.edge_mem⟩ := by
  intro d hd
  exact mixConfig_of_mem' (h d hd)

section

variable {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {x : World π.U BlockLabel}

/-- The deterministic conclusion of `blockWalk_chain` in a world whose primary completion and every
alternative
completion are good. -/
theorem blockWalk_chain_det (hg : PrimaryGood π L φ x) (hL : 10 ≤ L) (hoff : ∀ (m : ℤ) (c : Fin 4),
OfferCtx π L φ m c x) :
    (∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L φ m x = some w ∧ 1 ≤ w.length ∧
      (∀ gm wm : ℤ, primaryNode π L φ (selectedEnd π L φ m x) x = some (gm, wm) →
        w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm) ∧
      (∀ gm wm : ℤ, primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some (gm, wm) →
        w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm)) ∧
    (∀ (m : ℤ) (w : AnyWalk), primaryBlockWalk π L φ m x = some w →
      ∀ d ∈ w.2.2.darts, (completionWorld π L .primary x).1 ⟨d.edge, d.edge_mem⟩ = x.1 ⟨d.edge,
      d.edge_mem⟩) ∧
    (∀ (m : ℤ) (c : Fin 4) (w : AnyWalk), offerBlockWalk π L φ m c x = some w →
      ∀ d ∈ w.2.2.darts, (completionWorld π L (.offer m c) x).1 ⟨d.edge, d.edge_mem⟩ = x.1 ⟨d.edge,
      d.edge_mem⟩) := by
  have hL0 : 0 < L := by omega
  refine ⟨fun m => ?_, fun m w hw => ?_, fun m c w hw => ?_⟩
  · obtain ⟨wP, hwP, hsP, hfP, -, hlP⟩ := primaryBlockWalk_spec hg hL0 m
    obtain ⟨wO, hwO, hsO, hfO, -, hlO⟩ := offerBlockWalk_spec (hoff m (selectedPair π L φ m x))
    rw [pairEnds_selectedPair] at hsO hfO
    unfold blockWalk
    split_ifs
    · refine ⟨wP, hwP, hlP, fun gm wm h => ?_, fun gm wm h => ?_⟩
      · rw [hsP, nodeG_eq h]
      · rw [hfP, nodeG_eq h]
    · refine ⟨wO, hwO, hlO, fun gm wm h => ?_, fun gm wm h => ?_⟩
      · rw [hsO, nodeG_eq h]
      · rw [hfO, nodeG_eq h]
  · obtain ⟨wP, hwP, -, -, hdP, -⟩ := primaryBlockWalk_spec hg hL0 m
    rw [hwP] at hw
    cases hw
    exact physical_of_dartsIn π L .primary x hdP
  · obtain ⟨wO, hwO, -, -, hdO, -⟩ := offerBlockWalk_spec (hoff m c)
    rw [hwO] at hw
    cases hw
    exact physical_of_dartsIn π L (.offer m c) x hdO

end

end AhlbergHoffman.Strict.Improvement.BlockWalkChainAux

namespace AhlbergHoffman.Strict.Improvement.BlockWalkChainAux

/-- The block walks exist, join at the primary vertices of the selected intersections and travel
physical bonds
(Part V, Sections 9.1, 9.3 and 9.4): the statement of `blockWalk_chain`. -/
theorem blockWalk_chain_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
            (∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m x = some w ∧ 1 ≤
            w.length ∧
              (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) *
              rowSpacing g) m x) x =
                  some (gm, wm) →
                w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm) ∧
              (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) *
              rowSpacing g) (m + 1) x) x =
                  some (gm, wm) →
                w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm)) ∧
            (∀ (m : ℤ) (w : AnyWalk), primaryBlockWalk π L ((a : ℝ) * rowSpacing g) m x = some w →
              ∀ d ∈ w.2.2.darts, (completionWorld π L .primary x).1 ⟨d.edge, d.edge_mem⟩ = x.1
              ⟨d.edge, d.edge_mem⟩) ∧
            (∀ (m : ℤ) (c : Fin 4) (w : AnyWalk), offerBlockWalk π L ((a : ℝ) * rowSpacing g) m c x
            = some w →
              ∀ d ∈ w.2.2.darts,
                (completionWorld π L (.offer m c) x).1 ⟨d.edge, d.edge_mem⟩ = x.1 ⟨d.edge,
                d.edge_mem⟩) := by
  obtain ⟨δ₀, hδ₀, L₁, hL₁⟩ := longRoad_offer_agree P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, max L₁ 10, le_max_right _ _, ?_⟩
  intro L hL q_s hq hq2 g hg hnear
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL10 : 10 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨N₁, hN₁⟩ := hL₁ L hL1 g hnear
  obtain ⟨N₂, q, hN₂⟩ := primaryNode_spec P F hPF p hp hMoment hAtom μ hμ f g q_s hq hg
  obtain ⟨N₃, hN₃⟩ := crossingMinimizer_spec P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨M, hM⟩ := exists_nat_ge
    (4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ((g.s : ℝ) / 1000))
  refine ⟨max (max N₁ N₂) (max N₃ ⟨M + 1, Nat.succ_pos M⟩), q, ?_⟩
  intro n hn hqn π a ha
  have hn₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn₃ : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnM : M + 1 ≤ (n : ℕ) := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    exact this
  have hnbig : 4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ((g.s : ℝ) / 1000) ≤ (n : ℝ) := by
    refine hM.trans ?_
    exact_mod_cast (Nat.le_succ M).trans hnM
  have hsmall : (g.s : ℝ) < 1 / 10 := by rw [hg]; exact hq2
  set φ : ℝ := (a : ℝ) * rowSpacing g with hφ
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hmp : ∀ κ : Completion, MeasurePreserving (completionWorld π L κ) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ)) := fun κ =>
    completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L κ
  -- the first minimizing crossings
  have hmin : ∀ κ : Completion, ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ j r : ℤ,
      ∃ tr : CrossingTriple π φ j (completionWorld π L κ x),
        crossingMinimizer π φ j r (completionWorld π L κ x) = some tr := by
    intro κ
    refine QuasiMeasurePreserving.ae
      (p := fun y => ∀ j r : ℤ, ∃ tr : CrossingTriple π φ j y, crossingMinimizer π φ j r y = some
      tr)
      (hmp κ).quasiMeasurePreserving ?_
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun r => ?_
    filter_upwards [hN₃ n hn₃ π φ j r] with y hy
    obtain ⟨t, ht, -⟩ := hy
    exact ⟨t, ht⟩
  -- the tracking of `G` and of the walls
  have htr : ∀ κ : Completion, ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      LongOK π (completionWorld π L κ x) ∧
        ∀ j : ℤ, WallOK π φ j (completionWorld π L κ x) := by
    intro κ
    have h1 := LongRoadExcessAgreeAux.copyWalk_tracking_ae F hPF p hp hMoment hAtom hμ g n π L κ
      (longRoad g n)
    have h2 : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ j : ℤ, ∀ u : ℝ,
        ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) (completionWorld π L κ x)) u
        -
          (1 / (n : ℝ)) • toPlane (wall g n φ j).shift -
          (copyWalk π (wall g n φ j) (completionWorld π L κ x)).val.2 u • copyDirection g
              (wall g n φ
          j))‖ ≤
          (g.s : ℝ) / 1000 :=
      ae_all_iff.2 fun j =>
        LongRoadExcessAgreeAux.copyWalk_tracking_ae F hPF p hp hMoment hAtom hμ g n π L κ (wall g n
        φ j)
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨longOK_of_tracking π _ hx1,
      fun j => wallOK_of_tracking π φ j _ hnbig (hx2 j)⟩
  have hminO : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (c : Fin 4) (j r : ℤ),
      ∃ tr : CrossingTriple π φ j (completionWorld π L (.offer m c) x),
        crossingMinimizer π φ j r (completionWorld π L (.offer m c) x) = some tr :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun c => hmin (.offer m c)
  have htrO : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (c : Fin 4),
      LongOK π (completionWorld π L (.offer m c) x) ∧
        ∀ j : ℤ, WallOK π φ j (completionWorld π L (.offer m c) x) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun c => htr (.offer m c)
  have hagree : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (c : Fin 4),
      ∀ e ∈ ({(pairEnds L m c).1, (pairEnds L m c).2} : Set ℤ), ∀ u : ℝ,
        (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u →
        (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ≤ (e : ℝ) + 2 →
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
            (u + longShift π L (.offer m c) e x) =
          (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ∧
        walkPoint (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
            (u + longShift π L (.offer m c) e x) =
          walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun c => ?_
    filter_upwards [hN₁ n hn₁ π m c] with x hx e he u h1 h2
    exact ⟨(hx e he u h1 h2).1, (hx e he u h1 h2).2.1⟩
  filter_upwards [hN₂ n hn₂ hqn π L a ha, hmin .primary, htr .primary, hminO, htrO, hagree] with
    x hx1 hminP htrP hminO' htrO' hagree'
  obtain ⟨hnodes, hoffnodes⟩ := hx1
  have hgood : PrimaryGood π L φ x :=
    ⟨hsmall, fun j => by
      obtain ⟨gj, wj, -, -, hj, -, -⟩ := hnodes j
      exact ⟨gj, wj, hj⟩, hminP, htrP.1, htrP.2⟩
  have hoff : ∀ (m : ℤ) (c : Fin 4), OfferCtx π L φ m c x := fun m c =>
    ⟨hsmall, hL10, hgood,
      by obtain ⟨k, hk⟩ := hoffnodes m c ((pairEnds L m c).1 + 1); exact ⟨k.1, k.2, hk⟩,
      by obtain ⟨k, hk⟩ := hoffnodes m c ((pairEnds L m c).2 - 1); exact ⟨k.1, k.2, hk⟩,
      hminO' m c, (htrO' m c).1, (htrO' m c).2, hagree' m c⟩
  exact blockWalk_chain_det hgood hL10 hoff

end AhlbergHoffman.Strict.Improvement.BlockWalkChainAux
