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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleSubwalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleSubwalkAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MeanPassageLipschitzAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceCostTelescope
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceCostTelescopeAux

/-!
# Helpers for `regularPiece`

The comparison of a regular piece with its links (Part V, Section 8.3), after the wall split of
`wallSplitIndices`:

* `value_pos`: `β ≥ 1` (the means of the periods are nonnegative, `periodMean_nonneg`), so `β` can
be cancelled.
* `segmentExcess_self`, `segmentExcess_chain`: the excess of a piece is the sum of the excesses of
its slices.
* `sum_links_le`: the sum of the links of the slices is at most `β` times the normalized piece cost.
The slices are admissible
  crossings (`admissibleSubwalk`), their link costs telescope to the corrected cost of the piece
  (`pieceCost_telescope`), and the
  corrected costs of the two end walls are the effective gauges of the cuts.
* `center_mem_window`: a row center within `3` of a cut in the clock of its wall lies in the
occurrence window of the mark cell of
  a mark within `H + 1` of the cut.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.RegularPieceAux

open AhlbergHoffman.Strict.Improvement

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- `β = 1 + β_act ≥ 1` (Part V, Section 3.2): the actual mean period excesses of the two roads are
nonnegative.
-/
theorem value_pos
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ)
    {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) : 0 < π.value := by
  have hA := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
  unfold RoadPair.value
  have := le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB)
  linarith

/-- The excess of the empty slice vanishes. -/
theorem segmentExcess_self (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {s₁ : ℤ × ℤ} (γ : grid.Walk 0
  s₁)
    (i : ℕ) : segmentExcess h n ω γ i i = 0 := by
  simp [segmentExcess, segmentCost]

/-- The excess of a chain of consecutive slices `j 0 ≤ j 1 ≤ ⋯ ≤ j q` is the sum of the excesses of
the slices.
-/
theorem segmentExcess_chain (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {s₁ : ℤ × ℤ} (γ : grid.Walk 0
  s₁)
    (j : ℕ → ℕ) (q : ℕ) (hj : ∀ ν, ν < q → j ν ≤ j (ν + 1)) :
    segmentExcess h n ω γ (j 0) (j q) = ∑ ν ∈ Finset.range q, segmentExcess h n ω γ (j ν) (j (ν +
      1)) := by
  induction q with
  | zero => simp [segmentExcess_self]
  | succ q ih =>
    have ih' := ih fun ν hν => hj ν (by omega)
    have hmono : ∀ m, m ≤ q → j 0 ≤ j m := by
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ihm => intro hm; exact (ihm (by omega)).trans (hj m (by omega))
    rw [Finset.sum_range_succ, ← ih',
      AdmissibleSubwalkAux.segmentExcess_add h n ω γ (j 0) (j q) (j (q + 1)) (hmono q le_rfl) (hj q
        (by omega))]

/-- The vertex indices of a chain of strictly increasing slices ending below the length of the
support stay below it.
-/
theorem chain_lt_length (j : ℕ → ℕ) (q L : ℕ) (hj : ∀ ν, ν < q → j ν < j (ν + 1)) (hq : j q < L) :
    ∀ ν, ν ≤ q → j ν < L := by
  have key : ∀ d m, m + d = q → j m < L := by
    intro d
    induction d with
    | zero => intro m hm; rw [add_zero] at hm; rw [hm]; exact hq
    | succ d ih =>
      intro m hm
      exact (hj m (by omega)).trans (ih (m + 1) (by omega))
  intro ν hν
  exact key (q - ν) ν (by omega)

/-- **The sum of the links of the slices is at most `β` times the normalized cost of the piece**
(Part V, Section 8.3): given a chain of slices
`γ[j ν, j (ν+1)]` of the walk `γ` from the occurrence `a ν` of `W_{v+ν}` to the occurrence `a' ν`
  of `W_{v+ν+1}`, sharing one
occurrence of every intermediate wall, each satisfying the conditions of an admissible crossing at
  the row `kk`. -/
theorem sum_links_le
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ)
    (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n)
    (x : World π.U (Bool × ℤ)) (kk v : ℤ) (q' : ℕ) (hq1 : 1 ≤ q')
    {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (c c' : ℕ) (hc' : c' < γ.support.length) (u u' : ℤ)
    (j : ℕ → ℕ) (a a' : ℕ → ℤ) (hj0 : j 0 = c) (hjq : j q' = c') (ha0 : a 0 = u) (ha'q : a' (q' - 1)
    = u')
    (hjoin : ∀ ν, ν + 1 < q' → a (ν + 1) = a' ν)
    (hsl : ∀ ν, ν < q' → j ν < j (ν + 1) ∧
      (copyWalk π (gridRoad g n 0 (true, v + (ν : ℤ))) x).val.1 (a ν) = γ.support.getD (j ν) 0 ∧
      (copyWalk π (gridRoad g n 0 (true, v + (ν : ℤ) + 1)) x).val.1 (a' ν) = γ.support.getD (j (ν +
      1)) 0 ∧
      (∀ k, j ν ≤ k → k ≤ j (ν + 1) →
        |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤ bandWidth g
        ∧
        ((v + (ν : ℤ) : ℤ) : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤
          uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ∧
        uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ≤
          (((v + (ν : ℤ) : ℤ) : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g) ∧
      (∀ k k', j ν ≤ k → k ≤ k' → k' ≤ j (ν + 1) →
        uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 - backAllowance g ≤
          uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k' 0)) 0)) :
    (∑ ν ∈ Finset.range q', link π 0 (v + (ν : ℤ)) kk x) ≤
      ((π.value * pieceCost π γ c c' (true, v) (true, v + (q' : ℤ)) x (u : ℝ) (u' : ℝ)
        (wallCenter π 0 v kk x) (wallCenter π 0 (v + (q' : ℤ)) kk x) : ℝ) : EReal) := by
  classical
  have hlen := chain_lt_length j q' γ.support.length (fun ν hν => (hsl ν hν).1) (by rw [hjq]; exact
  hc')
  -- the slices as admissible crossings with their excess
  have hex : ∀ ν : ℕ, ∃ γ' : grid.Walk ((copyWalk π (gridRoad g n 0 (true, v + (ν : ℤ))) x).val.1 (a
  ν))
      ((copyWalk π (gridRoad g n 0 (true, v + (ν : ℤ) + 1)) x).val.1 (a' ν)),
      ν < q' → IsAdmissibleCrossing g n 0 (v + (ν : ℤ)) kk γ' ∧
        walkExcess f.h n x.1 γ' = segmentExcess f.h n x.1 γ (j ν) (j (ν + 1)) := by
    intro ν
    by_cases hν : ν < q'
    · obtain ⟨hlt, h1, h2, hb, hd⟩ := hsl ν hν
      obtain ⟨⟨γ', _, hadm, hexc⟩, _⟩ := admissibleSubwalk P μ f g n π x kk (v + (ν : ℤ)) (a ν) (a'
      ν) γ
        (j ν) (j (ν + 1)) hlt.le (hlen (ν + 1) hν) h1 h2 hb hd
      exact ⟨γ', fun _ => ⟨hadm, hexc⟩⟩
    · exact ⟨(MeanPassageLipschitz.grid_reachable _ _).some, fun h => absurd h hν⟩
  choose γs hγs using hex
  obtain ⟨_, hle⟩ :=
    pieceCost_telescope P F hPF p hp hMoment hAtom μ hμ f g n π 0 kk v q' hq1 x a a' γs hjoin
  refine (hle fun ν hν => (hγs ν hν).1).trans (le_of_eq ?_)
  refine congrArg (fun r : ℝ => (r : EReal)) ?_
  have hβ := value_pos P F hPF p hp hMoment hAtom hμ π
  have hsum : ∑ ν ∈ Finset.range q', walkExcess f.h n x.1 (γs ν) = segmentExcess f.h n x.1 γ c c' :=
  by
    rw [Finset.sum_congr rfl fun ν hν => (hγs ν (Finset.mem_range.1 hν)).2, ← segmentExcess_chain
    f.h n x.1 γ j q'
      fun ν hν => (hsl ν hν).1.le, hj0, hjq]
  rw [hsum, ha0, ha'q]
  have hswap := PieceCostTelescopeAux.signedExcess_add_swap f.h n x.1
    (copyWalk π (gridRoad g n 0 (true, v + (q' : ℤ))) x) (u' : ℝ) (wallCenter π 0 (v + (q' : ℤ)) kk
    x)
  unfold pieceCost effectiveGauge correctedCost
  rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  linarith only [hswap]

/-- The row center, whose nominal level (clock) is within `3` of that of a cut whose second `(A,B)`
coordinate is within `1` of the
clock, lies in the occurrence window of the cell of a mark within `H + 1` of the cut (Part V,
  Section 7.3: nominal levels within `H + 6` of the
corner). -/
theorem center_mem_window {g : RoadGeometry f} {n : ℕ+} {P : Measure Config} [IsProbabilityMeasure
P]
    (π : RoadPair P g n) (H : ℕ) (x : World π.U (Bool × ℤ)) (v kk : ℤ) (cut tp : ℤ × ℤ) (u : ℤ)
    (hstrip : |abPos g n cut 1 - (copyWalk π (gridRoad g n 0 (true, v)) x).val.2 (u : ℝ)| ≤ 1)
    (hcen : |(copyWalk π (gridRoad g n 0 (true, v)) x).val.2 (wallCenter π 0 v kk x) -
      (copyWalk π (gridRoad g n 0 (true, v)) x).val.2 (u : ℝ)| ≤ 3)
    (hd : abDist g n cut tp < (H : ℝ) + 1) :
    wallCenter π 0 v kk x ∈ occurrenceWindow π H (cellOf g n tp) (true, v) x := by
  have hnorm := norm_le_pi_norm (abPos g n tp - abPos g n cut) 1
  rw [Real.norm_eq_abs] at hnorm
  have hd' : |abPos g n tp 1 - abPos g n cut 1| < (H : ℝ) + 1 := by
    have : ‖abPos g n tp - abPos g n cut‖ = abDist g n cut tp := rfl
    simpa using lt_of_le_of_lt (this ▸ hnorm) hd
  have hfl := cellOf_spec g n tp 1
  have hlong : (longitudinal true (cellOf g n tp) : ℝ) = (⌊abPos g n tp 1⌋ : ℝ) := rfl
  have hcell : cellCoord (cellOf g n tp) 1 = (⌊abPos g n tp 1⌋ : ℝ) := rfl
  rw [hcell] at hfl
  simp only [occurrenceWindow, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [hlong]
  rw [abs_le] at hstrip hcen
  rw [abs_lt] at hd'
  constructor <;> linarith [hfl.1, hfl.2, hstrip.1, hstrip.2, hcen.1, hcen.2, hd'.1, hd'.2]

end AhlbergHoffman.Strict.Improvement.RegularPieceAux
