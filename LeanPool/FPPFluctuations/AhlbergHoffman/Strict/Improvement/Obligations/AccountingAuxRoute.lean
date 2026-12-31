/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxRouteSides

/-!
# The pathwise route inequality `route_bound`

Source: Part V, Lemma 7.2. This module proves `AccountingAux.route_bound : RouteBound`. Helpers live
in `AccountingAux.RouteProof`.

For almost every world every grid road tracks its nominal line (`copyWalk_tracking`, countably many
roads) and every
grid crossing exists with its occurrence parameters within `6r` of the nominal ones
(`crossingVertex_spec`, countably many
crossings). For such a world and every path `γ` in `z + [-3K, 3K]²` between occurrences `a`, `a'` of
two grid roads, the
walk (entry side) + `γ` + (exit side) joins `p_z` to `q_z` inside the box (`route_det`). Its excess
is
`H(π) + C_W(e, x₀) + C_{W'}(y₀, e') + (entry term) + (exit term)` by additivity of the signed
excess, and the corrected
costs are bounded by the wall sums (`wall_bound`, from Part V, (4.8)).

* `route_det`: the deterministic inequality, in a world with tracking and crossings.
* `route_bound`: the almost sure statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux (boxVertices CrossingData exists_den
  toPlane_shift_A toPlane_shift_B exists_nominal_A exists_nominal_B)

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

namespace RouteProof

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- A walk all of whose darts have both ends in the box has all its bonds in the box. -/
theorem dart_mem_boxEdges (S : ℕ) (z : ℤ × ℤ) {u v : ℤ × ℤ} (γ : grid.Walk u v)
    (h : ∀ d ∈ γ.darts, d.fst ∈ boxVertices g n S z ∧ d.snd ∈ boxVertices g n S z) :
    ∀ d ∈ γ.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ boxEdges g n S z := by
  intro d hd v hv i
  have hv' : v = d.fst ∨ v = d.snd := Sym2.mem_iff.mp hv
  rcases hv' with rfl | rfl
  · exact (h d hd).1 i
  · exact (h d hd).2 i

/-- The pathwise route inequality in a world with tracking and crossings. -/
theorem route_det (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (hex : ExactShifts g n)
    (hT : ∀ ℓ : Bool × ℤ, Tracks π w ℓ) (hX : ∀ i j : ℤ, ∃ a b : ℤ, CrossingData π i j w a b)
    (S K : ℕ) (hKS : 3 * K + 10 ≤ S / 2) (z : ℤ × ℤ) (ℓ ℓ' : Bool × ℤ) (a a' : ℤ) (x₀ y₀ : ℝ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) w).val.1 a) ((copyWalk π (gridRoad g n 0 ℓ')
      w).val.1 a'))
    (hγ : ∀ v ∈ γ.support, ∀ i : Fin 2,
      |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (K : ℝ))
    (hx₀ : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 x₀ - (copyWalk π (gridRoad g n 0 ℓ) w).val.2 a|
        ≤ 3)
    (hy₀ : |(copyWalk π (gridRoad g n 0 ℓ') w).val.2 y₀ - (copyWalk π (gridRoad g n 0 ℓ') w).val.2
        a'|
      ≤ 3) :
    (|(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1 ∧
        |(ℓ'.2 : ℝ) - (transverse ℓ'.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1) ∧
      boxExcess π S z w ≤ centerCost π ℓ ℓ' w a a' x₀ y₀ γ + wallSum π S z ℓ w +
        wallSum π S z ℓ' w + (entryTerm π S z ℓ w + exitTerm π S z ℓ' w) := by
  have hγs := hγ _ γ.start_mem_support
  have hγe := hγ _ γ.end_mem_support
  obtain ⟨hca, hτ⟩ := clock_near π w ℓ hex (hT ℓ) z K a hγs
  obtain ⟨hca', hτ'⟩ := clock_near π w ℓ' hex (hT ℓ') z K a' hγe
  refine ⟨⟨hτ, hτ'⟩, ?_⟩
  obtain ⟨a₀, b₀, h0⟩ := hX (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ))
  obtain ⟨a₃, b₃, h3⟩ := hX (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ))
  have hpv := southWestCorner_eq h0
  have hqv := northEastCorner_eq h3
  obtain ⟨e, γin, hin_box, hin_exc, hin_bd⟩ := entry_side π w hex hT hX S K hKS z ℓ a x₀ hτ hca hx₀
    hpv
  obtain ⟨e', γout, hout_box, hout_exc, hout_bd⟩ :=
    exit_side π w hex hT hX S K hKS z ℓ' a' y₀ hτ' hca' hy₀ hqv
  have hK : (3 * K : ℝ) ≤ ((S / 2 : ℕ) : ℝ) + 2 := by
    have : (3 * K : ℝ) + 10 ≤ ((S / 2 : ℕ) : ℝ) := by exact_mod_cast hKS
    linarith
  have hγbox : ∀ d ∈ γ.darts, d.fst ∈ boxVertices g n S z ∧ d.snd ∈ boxVertices g n S z := by
    intro d hd
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact (hγ _ (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts γ hd) i).trans hK
    · exact (hγ _ (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts γ hd) i).trans hK
  have hΓ : ∀ d ∈ (γin.append (γ.append γout)).darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ boxEdges g n
    S z := by
    refine dart_mem_boxEdges S z _ fun d hd => ?_
    rw [SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_append, List.mem_append,
      List.mem_append] at hd
    rcases hd with hd | hd | hd
    · exact hin_box d hd
    · exact hγbox d hd
    · exact hout_box d hd
  have hbox := restrictedPassage_excess_le f.h n w.1 (boxEdges g n S z) _ hΓ
  have hbe : boxExcess π S z w =
      (restrictedPassage w.1 (boxEdges g n S z)
        ((copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) w).val.1 a₀)
        ((copyWalk π (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) w).val.1 a₃)).toReal -
        tilt n * f.h (toPlane ((copyWalk π (gridRoad g n 0 (false, z.2 +
            ((S / 2 : ℕ) : ℤ))) w).val.1
          a₃) -
          toPlane ((copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) w).val.1 a₀)) := by
    simp only [boxExcess, hpv, hqv]
  rw [hbe]
  refine hbox.trans ?_
  rw [walkExcess_append, walkExcess_append, hin_exc, hout_exc]
  have i1 := signedExcess_add f.h n w.1 (copyWalk π (gridRoad g n 0 ℓ) w) (e : ℝ) x₀ (a : ℝ)
  have i2 := signedExcess_add f.h n w.1 (copyWalk π (gridRoad g n 0 ℓ') w) y₀ (a' : ℝ) (e' : ℝ)
  have i3 := signedExcess_swap f.h n w.1 (copyWalk π (gridRoad g n 0 ℓ') w) y₀ (a' : ℝ)
  have b1 := le_abs_self (correctedCost π (gridRoad g n 0 ℓ) w (e : ℝ) x₀)
  have b2 := le_abs_self (correctedCost π (gridRoad g n 0 ℓ') w y₀ (e' : ℝ))
  unfold centerCost
  unfold correctedCost at b1 b2 hin_bd hout_bd ⊢
  linarith [hin_bd, hout_bd]

end RouteProof

open RouteProof in
/-- **(a) The pathwise route inequality** (`access:accounting`, Part V, Section 7.2): almost surely,
simultaneously for
all vertex paths in `z + [-3K, 3K]²` with the stated endpoint data, the labels are within `3K + 1`
  of the cell and the box
excess is at most the center cost plus the two wall sums plus the entry and exit terms. -/
theorem route_bound : RouteBound := by
  intro P _ F _ hPF p hp hMoment hAtom μ hμ f g r₀ ap hap
  obtain ⟨N, hN⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q, hq⟩ := exists_den g
  refine ⟨q, N, fun n hqn hNn π z => ?_⟩
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have hexA : ∀ j : ℤ, toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB
  g) :=
    fun j => toPlane_shift_A g n j fun k => (hq n hqn j k).2
  have hexB : ∀ i : ℤ, toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g)
  :=
    fun i => toPlane_shift_B g n i fun k => (hq n hqn i k).1
  have hex : ExactShifts g n := ⟨hexA, hexB⟩
  have hcross : ∀ i j : ℤ, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∃ a b : ℤ, CrossingData π i j x a b :=
  by
    intro i j
    exact hN n hNn π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i)) _ (by simp [gridRoad])
      (by simp [gridRoad]) (exists_nominal_A g n i j (hexA j)) (exists_nominal_B g n i j (hexB i))
  have hX : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ i j : ℤ, ∃ a b : ℤ, CrossingData π i j x a b :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => hcross i j
  have hT : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ ℓ : Bool × ℤ, Tracks π x ℓ :=
    ae_all_iff.2 fun ℓ => copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0
    ℓ)
  have hKS : 3 * ap.K + 10 ≤ ap.S / 2 := by
    obtain ⟨-, -, hK, hobs, ⟨r, hr⟩, hS⟩ := hap
    omega
  filter_upwards [hT, hX] with w hTw hXw
  intro ℓ ℓ' a a' x₀ y₀ γ hγ hx₀ hy₀
  exact route_det π w hex hTw hXw ap.S ap.K hKS z ℓ ℓ' a a' x₀ y₀ γ hγ hx₀ hy₀

end AhlbergHoffman.Strict.Improvement.AccountingAux
