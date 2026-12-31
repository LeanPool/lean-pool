/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStrip
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStep
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallFinalSlice
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallSplitIndicesAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallSplitIndicesAux

/-!
# The split of a regular piece at successive first meetings with the `B`-walls

Source: Part V, Section 8.3: "Its two successful terminal tests supply `B`-wall vertex occurrences.
[...] Since `ρ = 2r` is the wall tracking width in these coordinates, the
terminal wall index exceeds the initial one by at least `K - 2H_m - 2ρ > 0`. Split the piece at
successive first meetings of the next `B`-wall. At each intermediate meeting,
use one occurrence of that wall for both adjoining subpaths. Planarity forces a meeting before
passage beyond that wall's far padded side, and the drawdown bound for every
submotion supplies the backward allowance. End the final subpath at the original terminal cut, even
if it met that wall earlier. Its overshoot is at most `2r + 4 d ϱ < b_back`,
so the entire trailing portion is retained. These are admissible links in Part V, (8.2). The wall
indices of the two endpoints bound their number by `q = ⌈2K⌉ + 3`."
Almost sure in the world (the tracking of the prepared walls is a.s.); for every lattice walk `γ`
and every piece `γ[c, c']` of it with (all hypotheses are consequences of `pieceBand`,
`marks_cuts_geometry` and `markCut_spec`): its cuts at `c, c'` are vertex occurrences `u, u'` of the
walls `W_v, W_{v'}` (phase `0`, `W_j = gridRoad g n 0 (true, j)`);
the piece stays within `b_band/2` of the row `y_{kk}` (`y = ξ₂ + s ξ₁`, `uyCoord`); the first
`(A,B)` coordinate never falls by more than `4ϱ` (so `u` by `≤ 4 d ϱ`); it increases by at least
`K - 2H`; its `(A,B)` displacement is at most `2K`. `ϱ, K, H` satisfy `12ϱ < H`, `20 H < K`, `ϱ <
σ/100`, `2(1+s)ϱ < b_band/10`, `2r + 4 d ϱ < b_back`, `r = s/1000` (Part V, Section 8.3, Part V,
(8.15)).
Conclusion: `v' = v + q'` with `1 ≤ q' ≤ ⌈2K⌉ + 3`, and indices `c = j 0 < j 1 < … < j q' = c'`,
wall occurrences `a ν` of `γ(j ν)` on `W_{v+ν}` and `a' ν` of `γ(j (ν+1))` on `W_{v+ν+1}` with
`a 0 = u`, `a'(q'-1) = u'`, `a (ν+1) = a' ν` (one occurrence of the intermediate wall for both
adjoining subpaths), such that every slice `γ[j ν, j (ν+1)]` satisfies the conditions
of an admissible crossing at row `kk` (band `≤ b_band`, range `(v+ν) d - b_back ≤ u ≤ (v+ν+1) d +
b_back`, drawdown `≤ b_back`; Part V, Section 8.1), and the row centers `c_{v,kk}`, `c_{v',kk}`
(`wallCenter`) have nominal level within `3` of the cuts (so they are permitted data, Part V,
Section 7.2, Part V, Lemma 7.2). `N` is the threshold of the rounding of the wall origins
(`latticeFloor`, error
`O(K_lat/n)`), `q` the divisibility; neither is a constant used before `g` (the conclusion holds for
every `g`).
Proof: `wallStrip` gives the strips; the number `q' = v' - v` is `≥ 1` by the progress `K - 2H >
2ρ'`
and `≤ ⌈2K⌉ + 3` by `abDist ≤ 2K`; induction on `ν < q' - 1`: `wallStep` with `w = v + ν`, `w' = v'`
(`w + 2 ≤ v'`) gives the next index `j (ν+1)` and the occurrence `a' ν`, set `a (ν+1) = a' ν`
(one occurrence of the intermediate wall for both adjoining subpaths); the last slice `ν = q' - 1`
is `wallFinalSlice` with `a' (q'-1) = u'`; the nominal levels of the two row centers are within `3`
of the
cuts: `copyCut` of a continuous nondecreasing proper clock has `clock (copyCut t) = t`,
`clock(center) = y_{kk} - v s`, and `|ξ₂ - clock| ≤ 2r + ε` (`wallStrip`), `|y - y_{kk}| ≤
b_band/2`. Uses `wallStep`, `wallFinalSlice`, `wallStrip`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A regular piece splits at successive first meetings with the next `B`-wall into at most `⌈2K⌉ +
3` slices satisfying the admissible-crossing conditions
(Part V, Section 8.3). -/
theorem wallSplitIndices
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (ϱ : ℝ) (K H : ℕ)
    (hϱ : 0 < ϱ) (hH : 12 * ϱ < (H : ℝ)) (hK : 20 * H < K)
    (hϱσ : ϱ < rowSpacing g / 100) (hϱb : 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10)
    (hϱback : 2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (c c' : ℕ) (v v' u u' kk : ℤ), c < c' → c' <
        γ.support.length →
          (copyWalk π (gridRoad g n 0 (true, v)) x).val.1 u = γ.support.getD c 0 →
          (copyWalk π (gridRoad g n 0 (true, v')) x).val.1 u' = γ.support.getD c' 0 →
          (∀ k, c ≤ k → k ≤ c' →
            |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
            bandWidth g / 2) →
          (∀ k k', c ≤ k → k ≤ k' → k' ≤ c' →
            abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) →
          (K : ℝ) - 2 * (H : ℝ) ≤ abPos g n (γ.support.getD c' 0) 0 - abPos g n (γ.support.getD c 0)
          0 →
          abDist g n (γ.support.getD c 0) (γ.support.getD c' 0) ≤ 2 * (K : ℝ) →
          ∃ q' : ℕ, v' = v + (q' : ℤ) ∧ 1 ≤ q' ∧ q' ≤ ⌈2 * (K : ℝ)⌉₊ + 3 ∧
            |(copyWalk π (gridRoad g n 0 (true, v)) x).val.2 (wallCenter π 0 v kk x) -
                (copyWalk π (gridRoad g n 0 (true, v)) x).val.2 (u : ℝ)| ≤ 3 ∧
            |(copyWalk π (gridRoad g n 0 (true, v')) x).val.2 (wallCenter π 0 v' kk x) -
                (copyWalk π (gridRoad g n 0 (true, v')) x).val.2 (u' : ℝ)| ≤ 3 ∧
            ∃ (j : ℕ → ℕ) (a a' : ℕ → ℤ), j 0 = c ∧ j q' = c' ∧ a 0 = u ∧ a' (q' - 1) = u' ∧
              (∀ ν, ν + 1 < q' → a (ν + 1) = a' ν) ∧
              ∀ ν, ν < q' → j ν < j (ν + 1) ∧
                (copyWalk π (gridRoad g n 0 (true, v + (ν : ℤ))) x).val.1 (a ν) =
                    γ.support.getD (j ν)
                0 ∧
                (copyWalk π (gridRoad g n 0 (true, v + (ν : ℤ) + 1)) x).val.1 (a' ν) =
                  γ.support.getD (j (ν + 1)) 0 ∧
                (∀ k, j ν ≤ k → k ≤ j (ν + 1) →
                  |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
                  bandWidth g ∧
                  ((v + (ν : ℤ) : ℤ) : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤
                    uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ∧
                  uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ≤
                    (((v + (ν : ℤ) : ℤ) : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g) ∧
                (∀ k k', j ν ≤ k → k ≤ k' → k' ≤ j (ν + 1) →
                  uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 - backAllowance g ≤
                    uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k' 0)) 0) := by
  obtain ⟨q₁, N₁, h₁⟩ := wallStrip P F hPF p hp hMoment hAtom μ hμ f g 1 one_pos
  obtain ⟨q₂, N₂, h₂⟩ :=
    wallStep P F hPF p hp hMoment hAtom μ hμ f g ϱ K H hϱ hH hK hϱσ hϱb hϱback
  obtain ⟨q₃, N₃, h₃⟩ :=
    wallFinalSlice P F hPF p hp hMoment hAtom μ hμ f g ϱ K H hϱ hH hK hϱσ hϱb hϱback
  refine ⟨q₁ * q₂ * q₃, max (max N₁ N₂) N₃, fun n hq hN π => ?_⟩
  rw [PNat.mul_coe, PNat.mul_coe] at hq
  have hq₁ : (q₁ : ℕ) ∣ (n : ℕ) := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans hq
  have hq₂ : (q₂ : ℕ) ∣ (n : ℕ) := (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hq
  have hq₃ : (q₃ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hq
  have hN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ n := le_trans (le_max_right _ _) hN
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [h₁ n hq₁ hN₁ π, h₂ n hq₂ hN₂ π, h₃ n hq₃ hN₃ π] with x hx₁ hx₂ hx₃
  intro s₁ γ c c' v v' u u' kk hcc hc' hu hu' hband hdraw hprog hdist
  have hs0 := WallSplitIndicesAux.s_pos_real g
  have hs1 := WallSplitIndicesAux.s_lt_real g
  -- the nominal level of the center of the row is within `3` of a cut of the wall `w` in the band
  have hcenter : ∀ (w : ℤ) (i : ℕ) (a : ℤ), c ≤ i → i ≤ c' →
      (copyWalk π (gridRoad g n 0 (true, w)) x).val.1 a = γ.support.getD i 0 →
      |(copyWalk π (gridRoad g n 0 (true, w)) x).val.2 (wallCenter π 0 w kk x) -
        (copyWalk π (gridRoad g n 0 (true, w)) x).val.2 (a : ℝ)| ≤ 3 := by
    intro w i a hci hic ha
    have h1 := (hx₁ w a).1
    have h2 := (hx₁ w a).2
    rw [ha] at h1 h2
    have hy := hband i hci hic
    rw [WallSplitIndicesAux.uyCoord_one] at hy
    refine WallSplitIndicesAux.center_bound (g.s : ℝ) _ _ _ _ _ _ w (bandWidth g) hs0 hs1 ?_ h1 h2
      hy ?_
      (WallSplitIndicesAux.clock_wallCenter π w kk x)
    · linarith
    · unfold bandWidth
      linarith
  have hA := (hx₁ v u).1
  have hB := (hx₁ v' u').1
  rw [hu] at hA
  rw [hu'] at hB
  obtain ⟨q', hv', hq1, hq2⟩ := WallSplitIndicesAux.index_bounds g K H ϱ hϱ hH hK v v' _ _ hA hB
    hprog ((WallSplitIndicesAux.abPos_sub_le_abDist g n _ _).trans hdist)
  refine ⟨q', hv', hq1, hq2, hcenter v c u le_rfl hcc.le hu, hcenter v' c' u' hcc.le le_rfl hu', ?_⟩
  have hu'' : (copyWalk π (gridRoad g n 0 (true, v + ((q' - 1 : ℕ) : ℤ) + 1)) x).val.1 u' =
      γ.support.getD c' 0 := by
    have h : v + ((q' - 1 : ℕ) : ℤ) + 1 = v' := by omega
    rw [h]
    exact hu'
  refine WallSplitIndicesAux.chain
    (fun w a => (copyWalk π (gridRoad g n 0 (true, w)) x).val.1 a) (fun k => γ.support.getD k 0)
    (fun i j w =>
      (∀ k, i ≤ k → k ≤ j →
        |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
            bandWidth g ∧
          ((w : ℤ) : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤
            uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ∧
          uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ≤
            (((w : ℤ) : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g) ∧
      ∀ k k', i ≤ k → k ≤ k' → k' ≤ j →
        uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 - backAllowance g ≤
          uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k' 0)) 0)
    c c' q' v u u' hq1 hcc hu hu'' ?_ ?_
  · intro i₀ ν a₀ hci hic hν ha₀
    have hw : v + (ν : ℤ) + 2 ≤ v' := by omega
    exact hx₂ γ i₀ c' (v + (ν : ℤ)) v' a₀ u' kk hic hc' ha₀ hu' hw
      (fun k hk hk' => hband k (le_trans hci hk) hk')
      (fun k k' hk hkk' hk' => hdraw k k' (le_trans hci hk) hkk' hk')
  · intro i₀ a₀ hci hic ha₀
    exact hx₃ γ i₀ c' (v + ((q' - 1 : ℕ) : ℤ)) a₀ u' kk hic hc' ha₀ hu''
      (fun k hk hk' => hband k (le_trans hci hk) hk')
      (fun k k' hk hkk' hk' => hdraw k k' (le_trans hci hk) hkk' hk')

end AhlbergHoffman.Strict.Improvement
