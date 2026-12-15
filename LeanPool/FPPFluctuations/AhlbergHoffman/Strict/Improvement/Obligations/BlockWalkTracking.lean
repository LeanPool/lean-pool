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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkClockTracking

/-!
# The nominal clock of every block walk tracks the nominal line

Source: Part V, Section 9.5. Ingredient of the fields `tracking` of the output road (`blockRoadA`).
For `L ≥ L₀` there are `C_tr` and `s₁` (uniform before `s`: `C_tr = 6 C_b + 2` with the `C_b` of
`primaryBlockWalk_geometry`, `offerBlockWalk_geometry`, and `C_b s₁ ≤ 1`) such that for `s < s₁`,
`n` large, at a phase `a σ`, almost surely for every block `m` with `blockWalk π L φ m x = some w`:
its nominal clock
`walkClock g n t_m t_{m+1} w` is continuous and strictly increasing on `[0, len]` from `t_m` to
`t_{m+1}`, and the scaled position tracks `clock • A` within `C_tr s` in the prescribed norm:
`‖frame(w(y)/n - clock(y) A)‖ ≤ C_tr s`.
Proof: the selected walk is the primary chain or the alternative (`blockWalk_eq_primary_or_offer`);
apply `walkClock_tracking` with `B = C_b s` to `primaryBlockWalk_geometry` resp.
`offerBlockWalk_geometry`,
the length `≥ 1` and `t_{m+1} - t_m ≥ b - a₁ = 12 L` from `blockWalk_chain` and the definition of
the selected ends; `4 C_b s + s ≤ 12 L` for `C_b s ≤ 1`, `L ≥ 10`.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Every block walk has a strictly increasing nominal clock from `t_m` to `t_{m+1}` tracking `A`
within `C_tr s` (Part V, Section 9.5).
-/
theorem blockWalk_tracking
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ C_tr s₁ : ℝ, 0 ≤ C_tr ∧ 0 < s₁ ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < s₁ →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (w : AnyWalk), blockWalk π L ((a : ℝ) *
            rowSpacing g) m x = some w →
            ContinuousOn (walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
              (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w)
                (Icc (0 : ℝ) (w.length : ℝ)) ∧
            StrictMonoOn (walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
              (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w)
                (Icc (0 : ℝ) (w.length : ℝ)) ∧
            walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ) (selectedEnd π L ((a :
              ℝ) * rowSpacing g) (m + 1) x : ℝ) w 0 =
                (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ) ∧
            walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ) (selectedEnd π L ((a :
              ℝ) * rowSpacing g) (m + 1) x : ℝ) w (w.length : ℝ) =
                (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) ∧
            ∀ y ∈ Icc (0 : ℝ) (w.length : ℝ),
              ‖g.frame ((1 / (n : ℝ)) • w.pos y -
                  walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ) (selectedEnd π L
                    ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w y •
                    directionA g)‖ ≤ C_tr * (g.s : ℝ) := by
  obtain ⟨δc, hδc, Lc, hLc, hc⟩ := blockWalk_chain P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δp, hδp, Lp, hLp, hprim⟩ := primaryBlockWalk_geometry P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δo, hδo, Lo, hLo, hoff⟩ := offerBlockWalk_geometry P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δc (min δp δo), lt_min hδc (lt_min hδp hδo),
    max Lc (max Lp Lo), hLc.trans (le_max_left _ _), ?_⟩
  intro L hL
  have hLc' : Lc ≤ L := (le_max_left _ _).trans hL
  have hLp' : Lp ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLo' : Lo ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨Cp, hCp, hpgeom⟩ := hprim L hLp'
  obtain ⟨Co, hCo, hogeom⟩ := hoff L hLo'
  let C := max Cp Co
  have hC : 1 ≤ C := hCp.trans (le_max_left _ _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨6 * C + 2, min (1 / 10) (1 / C), by positivity,
    lt_min (by norm_num) (one_div_pos.mpr hCpos), ?_⟩
  intro qs hqs hs g hgs hnear
  have hs10 : 8000 / (qs : ℝ) < 1 / 10 := hs.trans_le (min_le_left _ _)
  have hsC : C * (g.s : ℝ) ≤ 1 := by
    have h := hs.trans_le (min_le_right (1 / 10) (1 / C))
    rw [← hgs] at h
    simpa only [mul_comm] using (le_div_iff₀ hCpos).mp h.le
  obtain ⟨Nc, qc, hchain⟩ := hc L hLc' qs hqs hs10 g hgs
    (hnear.mono (min_le_left _ _))
  obtain ⟨Np, qp, hpg⟩ := hpgeom qs hqs hs10 g hgs
    (hnear.mono ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨No, qo, hog⟩ := hogeom qs hqs hs10 g hgs
    (hnear.mono ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max Nc (max Np No), qc * (qp * qo), ?_⟩
  intro n hn hqn π a ha
  have hnc : Nc ≤ n := (le_max_left _ _).trans hn
  have hnp : Np ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hno : No ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hqc : (qc : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hqn
  have hqpo : ((qp * qo : ℕ+) : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn
  have hqp : (qp : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hqpo
  have hqo : (qo : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqpo
  let := worldMeasurableSpace π.U BlockLabel
  filter_upwards [hchain n hnc hqc π a ha, hpg n hnp hqp π a ha,
    hog n hno hqo π a ha] with x hx hpx hox
  intro m w hw
  obtain ⟨w', hw', hlen, _⟩ := hx.1 m
  have heq : w' = w := Option.some.inj (hw'.symm.trans hw)
  subst w'
  have hgeom :
      (∀ y ∈ Icc (0 : ℝ) (w.length : ℝ), |abCoord g ((1 / (n : ℝ)) • w.pos y) 1| ≤ C * (g.s : ℝ)) ∧
      (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ (w.length : ℝ) →
        abCoord g ((1 / (n : ℝ)) • w.pos y₁) 0 ≤ abCoord g ((1 / (n : ℝ)) • w.pos y₂) 0 + C * (g.s
          : ℝ)) ∧
      |abCoord g ((1 / (n : ℝ)) • w.pos 0) 0 - (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)|
        ≤ C * (g.s : ℝ) ∧
      |abCoord g ((1 / (n : ℝ)) • w.pos (w.length : ℝ)) 0 - (selectedEnd π L ((a : ℝ) * rowSpacing
        g) (m + 1) x : ℝ)| ≤ C * (g.s : ℝ) := by
    have hsp : 0 ≤ (g.s : ℝ) := by exact_mod_cast g.s_pos.le
    rcases blockWalk_eq_primary_or_offer π L ((a : ℝ) * rowSpacing g) m x with he | he
    · obtain ⟨hy, hb, h0, h1⟩ := hpx m w (he.symm.trans hw)
      have hle := mul_le_mul_of_nonneg_right (le_max_left Cp Co) hsp
      exact ⟨fun y hy' => (hy y hy').trans hle,
        fun y z h0 hz h1 => (hb y z h0 hz h1).trans (add_le_add_right hle _),
        h0.trans hle, h1.trans hle⟩
    · obtain ⟨hy, hb, h0, h1⟩ :=
        hox m (selectedPair π L ((a : ℝ) * rowSpacing g) m x) w (he.symm.trans hw)
      rw [pairEnds_selectedPair] at h0 h1
      have hle := mul_le_mul_of_nonneg_right (le_max_right Cp Co) hsp
      exact ⟨fun y hy' => (hy y hy').trans hle,
        fun y z h0 hz h1 => (hb y z h0 hz h1).trans (add_le_add_right hle _),
        h0.trans hle, h1.trans hle⟩
  have hgap : 12 * (L : ℝ) ≤
      (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) -
      (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ) := by
    have hz : 12 * (L : ℤ) ≤ selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x -
        selectedEnd π L ((a : ℝ) * rowSpacing g) m x := by
      rcases selectedEnd_mem π L ((a : ℝ) * rowSpacing g) m x with ht | ht <;>
        rcases selectedEnd_mem π L ((a : ℝ) * rowSpacing g) (m + 1) x with hu | hu <;>
        rw [ht, hu] <;> simp only [blockLength, blockShift] <;> nlinarith
    exact_mod_cast hz
  have hs1 : (g.s : ℝ) ≤ 1 := by linarith only [hgs, hs10]
  have hL10 : (10 : ℝ) ≤ L := by exact_mod_cast hLc.trans hLc'
  have hΔ : 4 * (C * (g.s : ℝ)) + (g.s : ℝ) ≤
      (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) -
      (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ) := by
    linarith only [hsC, hs1, hL10, hgap]
  have ht := walkClock_tracking g n _ _ (C * (g.s : ℝ)) w
    (mul_nonneg hCpos.le (by exact_mod_cast g.s_pos.le)) hΔ hlen
    hgeom.1 hgeom.2.1 hgeom.2.2.1 hgeom.2.2.2
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_⟩
  intro y hy
  convert ht.2.2.2.2 y hy using 1; ring

end AhlbergHoffman.Strict.Improvement
