/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxCenterBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking

/-!
# `centerCost_local`: the center cost is local

Source: Part V, Lemma 7.2.

For a world `x` in which every grid road tracks its nominal line (almost sure, `copyWalk_tracking`)
and every
completion `w = mergeWorld I x y` along the observation region `I = observationRegion g n rObs z`,
the data of the
center cost `H(π)` in `x` are carried to `w`:

* `copy_transport`: for a copy and an occurrence `a` of it whose vertex lies within `3K` of the cell
`z`, the
  window of levels `[⌊τ⌋ - 3, ⌊τ⌋ + 4]` about the level `τ` of `a` has its tube and gauge windows in
  `I`
  (`nominal_near`), so the two walks are reindexed by an integer shift `κ` on it
  (`copyWalk_windowAgree`); the vertex at
  `a`, the clocks, the gauges and the signed excesses at the occurrences within `3` of `a` in level
  are carried by `κ`.
* `centerCost_local`: apply `copy_transport` to the two roads `ℓ`, `ℓ'`; the walk `γ` is transported
by the vertex
  equalities, and it pays the same physical weights in `x` and in `w` because its edge midpoints lie
  in `I`.

The two shifts are integers (not the real shifts of `windowQuantities_local`), as the center cost
takes occurrence
indices; this is why `WindowAgree` is used directly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- A walk point at an integer occurrence is the lattice vertex. -/
theorem walkPoint_intCast' (p : ParametrizedWalk) (a : ℤ) : walkPoint p (a : ℝ) =
    toPlane (p.val.1 a)
  := by
  simp [walkPoint]

/-- Transport of the data of a copy near the occurrence `a` through the merge along the observation
region.
-/
theorem copy_transport (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (c : RoadCopy (Bool × ℤ))
    (z : ℤ × ℤ) {K rObs : ℕ} (hobs : 3 * (K : ℝ) + 48 ≤ rObs) (x y : World π.U (Bool × ℤ))
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u -
      (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤
        (g.s : ℝ) / 1000)
    (a : ℤ)
    (hv : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π c x).val.1 a)) i - cellCoord
      z i| ≤
      3 * (K : ℝ)) :
    ∃ κ : ℤ,
      (copyWalk π c (mergeWorld (observationRegion g n rObs z) x y)).val.1 (a + κ) = (copyWalk π c
        x).val.1 a ∧
      ∀ u : ℝ, |(copyWalk π c x).val.2 u - (copyWalk π c x).val.2 a| ≤ 3 →
        (copyWalk π c (mergeWorld (observationRegion g n rObs z) x y)).val.2 (u + κ) = (copyWalk π c
          x).val.2 u ∧
        gaugeAt π c (mergeWorld (observationRegion g n rObs z) x y) (u + κ) = gaugeAt π c x u ∧
        ∀ u' : ℝ, |(copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 a| ≤ 3 →
          signedExcess f.h n (mergeWorld (observationRegion g n rObs z) x y).1
              (copyWalk π c (mergeWorld (observationRegion g n rObs z) x y)) (u + κ) (u' + κ) =
            signedExcess f.h n x.1 (copyWalk π c x) u u' := by
  set I := observationRegion g n rObs z with hI
  set τ := (copyWalk π c x).val.2 a with hτ
  set k : ℤ := ⌊τ⌋ with hk
  have hk1 : (k : ℝ) ≤ τ := Int.floor_le τ
  have hk2 : τ < (k : ℝ) + 1 := Int.lt_floor_add_one τ
  set lo : ℝ := ((k - 3 : ℤ) : ℝ) with hlo
  set hi : ℝ := ((k + 4 : ℤ) : ℝ) with hhi
  have hlo' : lo = (k : ℝ) - 3 := by rw [hlo]; push_cast; ring
  have hhi' : hi = (k : ℝ) + 4 := by rw [hhi]; push_cast; ring
  -- the nominal points of the window are near the cell
  have hnear : ∀ t : ℝ, |t - τ| ≤ 7 → ∀ i : Fin 2,
      |abCoord g (copyNominal g n c t) i - cellCoord z i| ≤ (rObs : ℝ) - 40 := by
    intro t ht i
    have h := nominal_near (g := g) (n := n) c ((1 / (n : ℝ)) • toPlane ((copyWalk π c x).val.1 a))
        τ
      t (cellCoord z)
      (3 * (K : ℝ)) (by simpa [walkPoint_intCast'] using htrack (a : ℝ)) hv i
    linarith
  have hT : copyTube g n c (lo - 1) (hi + 1 + 1) ⊆ I := by
    refine tube_subset_obs c fun t ht => hnear t ?_
    rw [abs_le]
    obtain ⟨ht1, ht2⟩ := ht
    constructor <;> linarith
  have hG : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n c i ⊆ I := by
    intro i hi1 hi2
    have e1 : ⌊lo⌋ = k - 3 := by rw [hlo, Int.floor_intCast]
    have e2 : ⌊hi⌋ = k + 4 := by rw [hhi, Int.floor_intCast]
    rw [e1] at hi1
    rw [e2] at hi2
    have h1 : (k : ℝ) - 3 ≤ i := by exact_mod_cast hi1
    have hi2' : i ≤ k + 5 := by omega
    have h2 : (i : ℝ) ≤ (k : ℝ) + 5 := by exact_mod_cast hi2'
    refine gauge_subset_obs c i fun j => hnear _ ?_ j
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨κ, hκ⟩ := copyWalk_windowAgree hn π c (A := lo - 1) (B := hi + 1 + 1) (by linarith) x
    (mergeWorld I x y) htrack
  rw [mergeWorld_mergeWorld_of_subset hT] at hκ
  -- the occurrences of level in the window
  have hmem : ∀ u : ℝ, |(copyWalk π c x).val.2 u - τ| ≤ 3 →
      cutParameter (copyWalk π c x) (lo - 1) ≤ u ∧ u < lastParameter (copyWalk π c x) (hi + 1 + 1)
        := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := abs_le.mp hu
    exact occurrence_mem_window (copyWalk π c x) (by linarith) (by linarith)
  have hlev : ∀ u : ℝ, |(copyWalk π c x).val.2 u - τ| ≤ 3 →
      lo ≤ (copyWalk π c x).val.2 u ∧ (copyWalk π c x).val.2 u ≤ hi := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := abs_le.mp hu
    constructor <;> linarith
  refine ⟨κ, ?_, fun u hu => ⟨?_, ?_, fun u' hu' => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hmem (a : ℝ) (by simp [hτ])
    have hfl : ⌊cutParameter (copyWalk π c x) (lo - 1)⌋ ≤ a := by
      have := Int.floor_mono h1
      rwa [Int.floor_intCast] at this
    have hce : a ≤ ⌈lastParameter (copyWalk π c x) (hi + 1 + 1)⌉ :=
      Int.cast_le.mp (h2.le.trans (Int.le_ceil _))
    exact hκ.vertex a (Finset.mem_Icc.mpr ⟨hfl, hce⟩)
  · obtain ⟨h1, h2⟩ := hmem u hu
    exact hκ.clock u ⟨h1, h2.le⟩
  · obtain ⟨hl, hh⟩ := hlev u hu
    exact gaugeAt_eq π c hG x y hκ hl hh
  · obtain ⟨h1, h2⟩ := hmem u hu
    obtain ⟨h1', h2'⟩ := hmem u' hu'
    exact windowAgree_signedExcess_eq hκ f.h n h1 h2 h1' h2'

/-- The center cost is determined by the central inputs. -/
theorem centerCost_local : CenterCostLocal := by
  intro P _ F _ hPF p hp hMoment hAtom μ hμ f g r₀ ap hap
  obtain ⟨hm, hH, hK, hobs, hS, hSr⟩ := hap
  have hobs' : 3 * ap.K + 48 ≤ ap.rObs := by omega
  have hobsR : 3 * (ap.K : ℝ) + 48 ≤ ap.rObs := by exact_mod_cast hobs'
  refine ⟨⟨⌈latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, fun n hn π z => ?_⟩
  have hK' : latticeConstant g ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g)
    push_cast at h1
    linarith
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [ae_all_iff.2 fun ℓ : Bool × ℤ =>
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 ℓ)] with x hx
  refine Filter.Eventually.of_forall fun y => ?_
  intro ℓ ℓ' a a' x₀ y₀ γ hγ h1 h2
  have hva := hγ _ γ.start_mem_support
  have hvb := hγ _ γ.end_mem_support
  obtain ⟨κ, hκv, hκ⟩ := copy_transport hK' π (gridRoad g n 0 ℓ) z hobsR x y (hx ℓ) a hva
  obtain ⟨κ', hκv', hκ'⟩ := copy_transport hK' π (gridRoad g n 0 ℓ') z hobsR x y (hx ℓ') a' hvb
  have hw := weight_eq_of_support (rObs := ap.rObs) π γ (by linarith) hγ x y
  obtain ⟨c1, g1, -⟩ := hκ (a : ℝ) (by simp)
  obtain ⟨c2, g2, s2⟩ := hκ x₀ h1
  obtain ⟨c4, g4, s4⟩ := hκ' (a' : ℝ) (by simp)
  obtain ⟨c5, g5, -⟩ := hκ' y₀ h2
  refine ⟨a + κ, a' + κ', x₀ + κ, y₀ + κ', γ.copy hκv.symm hκv'.symm, ?_, ?_, ?_, ?_⟩
  · intro v hv i
    rw [SimpleGraph.Walk.support_copy] at hv
    exact hγ v hv i
  · simp only [Int.cast_add]
    rw [c2, c1]
    exact h1
  · simp only [Int.cast_add]
    rw [c5, c4]
    exact h2
  · unfold centerCost correctedCost
    rw [walkExcess_copy_eq f.h n γ hκv.symm hκv'.symm hw]
    simp only [Int.cast_add]
    rw [s2 (a : ℝ) (by simp), g2, g1, s4 y₀ h2, g5, g4]

end AhlbergHoffman.Strict.Improvement.AccountingAux
