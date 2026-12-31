/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ComparisonPathLongAux

/-!
# The long comparison path

Source: Part V, Section 8.3: "For fixed `n`, let `z` be the nearest microscopic vertex to `n N a`.
As `N → ∞`, `g(z)/N → n μ(a) = n`,
by the floor-mean limit and Lipschitz rounding. The cost of the repaired simple path `γ = π_z` from
Proposition 2.3, divided by `N`, has
the same limit in `L¹`. Since `n λ_n h(z/n)/N → n λ_n`, the tilted excess divided by `N` tends in
`L¹` to `n (1 - λ_n) = 1/(2n)`. Hence we
may fix a deterministic `N ≥ n²` such that, with probability at least `1 - 1/n`, `|Q_n(γ)| ≤ N/n`,
`|γ| ≤ C n N`."
The comparison path is the proxy path of Proposition 2.3 as realized here: the first raw-cost
minimizer `boundedMinimizer ω 0 z (K₁ |z|₁)` among simple paths of at most `K₁ |z|₁` steps, with
`K₁` at least the constant `K₀` of
`proxy_path` (the minimum over more paths is smaller, and at least `T(0, z)`, so the `L¹` estimates
of `proxy_path` persist).
`Q_n(γ) = walkExcess f.h n ω γ = cost(γ) - λ_n h(z)` (`h(0) = 0`). The endpoint `e` is `f.a` or
`f.b` (both satisfy `μ e = 1 = h e`, so
`μ(e) = h(e) = 1`); "nearest vertex" is read as "any lattice point within distance `1` of `n N e`"
(so the statement covers every choice
of the deterministic nearest vertex). `C` depends on `K₁` and `e` only. The constant `K₀` is not a
hypothesis:
it is existentially quantified here and the statement holds for all `K₁ ≥ K₀`.
Uses `proxy_path`, `floorMean_tendsto`, `meanPassage_lipschitz`, `shapeNorm_le_meanPassage`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- With probability at least `1 - 1/n` the comparison path toward an endpoint of the flat has
tilted excess at most `N/n` and
length at most `C n N` (Part V, Section 8.3, (8.14)). -/
theorem comparisonPath_long
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (e : Plane) (he : e = f.a ∨ e = f.b) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K₁ : ℕ, K₀ ≤ K₁ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+, ∃ N : ℕ, (n : ℕ) ^ 2 ≤ N ∧
      ∀ z : ℤ × ℤ, ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1 →
        P {ω | ¬ ∃ γ : grid.Walk 0 z,
            boundedMinimizer ω 0 z (K₁ * (z.1.natAbs + z.2.natAbs)) = some γ ∧
              |walkExcess f.h n ω γ| ≤ (N : ℝ) / (n : ℝ) ∧
              (γ.length : ℝ) ≤ C * (n : ℝ) * (N : ℝ)} ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
  classical
  obtain ⟨K₀, hK₀, C₀, c₀, -, -, hbase, hsmall⟩ :=
    proxy_path P F hPF p hp hMoment hAtom μ hμ
  obtain ⟨w, hw, -, hlip⟩ := meanPassage_lipschitz P F hPF p hp hMoment hAtom μ hμ
  have heh := ComparisonPathLongAux.endpoint_contact f he
  have heμ : μ.val e = 1 := by
    rcases he with rfl | rfl
    · exact f.norm_a
    · exact f.norm_b
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr (by
    intro h
    rw [h, map_zero] at heh
    norm_num at heh)
  let D : ℝ := 2 * ‖e‖ + 2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨K₀, hK₀, fun K₁ hK₁ => ⟨(K₁ : ℝ) * D, ?_, ?_⟩⟩
  · exact mul_pos (by exact_mod_cast (hK₀.trans hK₁)) hD
  intro n
  have hn : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  let ε : ℝ := 1 / (8 * D * (n : ℝ) ^ 3)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R₀, hR₀⟩ := hsmall ε hε
  have hlim := floorMean_tendsto P F hPF p hp hMoment hAtom μ hμ ((n : ℝ) • e)
  have hμe : μ.val ((n : ℝ) • e) = (n : ℝ) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hn, heμ, mul_one]
  rw [hμe] at hlim
  obtain ⟨N₀, hN₀⟩ := ComparisonPathLongAux.mean_approx hw
    (by positivity : 0 < 1 / (8 * (n : ℝ))) (fun z z' => (hlip z z').2) hlim
  obtain ⟨M, hM⟩ := exists_nat_gt ((N₀ : ℝ) + (n : ℝ) ^ 2 +
    8 * w / (1 / (8 * (n : ℝ))) + 8 * (n : ℝ) * ‖f.h‖ + ((R₀ : ℝ) + 2) / ‖e‖)
  have hwN : 0 ≤ 8 * w / (1 / (8 * (n : ℝ))) := by positivity
  have hhN : 0 ≤ 8 * (n : ℝ) * ‖f.h‖ := by positivity
  have hRN : 0 ≤ ((R₀ : ℝ) + 2) / ‖e‖ := by positivity
  have hN₀p : 0 ≤ (N₀ : ℝ) := by positivity
  have hnsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hMN : (N₀ : ℝ) ≤ M := by linarith only [hM, hwN, hhN, hRN, hnsq]
  have hMn : (n : ℝ) ^ 2 ≤ M := by linarith only [hM, hwN, hhN, hRN, hN₀p]
  have hMw : 8 * w / (1 / (8 * (n : ℝ))) ≤ M := by
    linarith only [hM, hhN, hRN, hN₀p, hnsq]
  have hMh : 8 * (n : ℝ) * ‖f.h‖ ≤ M := by
    linarith only [hM, hwN, hRN, hN₀p, hnsq]
  have hMR : ((R₀ : ℝ) + 2) / ‖e‖ ≤ M := by
    linarith only [hM, hwN, hhN, hN₀p, hnsq]
  have hMp : 0 < M := by
    have hM1 : (1 : ℝ) ≤ M := (by nlinarith only [hn1] : (1 : ℝ) ≤ (n : ℝ) ^ 2).trans hMn
    exact_mod_cast hM1
  let N : ℕ+ := ⟨M, hMp⟩
  have hNp : (0 : ℝ) < N := by positivity
  have ht1 : 1 ≤ (n : ℝ) * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ (N : ℕ) from N.pos)
    nlinarith only [hn1, hN1]
  refine ⟨M, by exact_mod_cast hMn, fun z hz => ?_⟩
  have hlen := ComparisonPathLongAux.length_bound ht1 hz
  change ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) ≤ D * ((n : ℝ) * (N : ℝ)) at hlen
  have hRlarge : (R₀ : ℝ) + 1 ≤ ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := by
    have hb : (n : ℝ) * (N : ℝ) * ‖e‖ ≤ 1 + ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := by
      calc (n : ℝ) * (N : ℝ) * ‖e‖ = ‖((n : ℝ) * (N : ℝ)) • e‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hn hNp)]
        _ ≤ ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ + ‖toPlane z‖ := by
          simpa only [norm_sub_rev] using (norm_le_norm_sub_add (((n : ℝ) * (N : ℝ)) • e) (toPlane
          z))
        _ ≤ 1 + ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) :=
          add_le_add hz (ComparisonPathLongAux.norm_toPlane_le_l1 z)
    have hc : (R₀ : ℝ) + 2 ≤ (N : ℝ) * ‖e‖ := (div_le_iff₀ hen).mp hMR
    have hd : (N : ℝ) * ‖e‖ ≤ (n : ℝ) * ((N : ℝ) * ‖e‖) :=
      le_mul_of_one_le_left (by positivity) hn1
    nlinarith only [hb, hc, hd]
  have hRnat : R₀ ≤ z.1.natAbs + z.2.natAbs := by exact_mod_cast (by linarith only [hRlarge] :
    (R₀ : ℝ) ≤ ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ))
  have hRpos : 1 ≤ z.1.natAbs + z.2.natAbs := by
    have hR0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    exact_mod_cast (by linarith only [hRlarge, hR0] :
      (1 : ℝ) ≤ ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ))
  have hmean := hN₀ N (by exact_mod_cast hMN) hMw z hz
  have hmean' : |(meanPassage P z).toReal - (n : ℝ) * (N : ℝ)| ≤ (N : ℝ) / (8 * (n : ℝ)) := by
    simpa only [one_div_mul_eq_div] using hmean
  have htilt := ComparisonPathLongAux.tilt_error heh n N hz hmean' hMh
  obtain ⟨hi, -, -, -⟩ := hbase _ hRpos z rfl
  have hT := MI.integrable_passageTime hPF (MI.integrable_weight_of_moment hp hMoment) 0 z
  obtain ⟨hi₁, hL₁⟩ := ComparisonPathLongAux.integral_abs_mono hK₀ hK₁ hi hT
  have hL₀ := (hR₀ _ hRnat hRpos z rfl).2
  have hL : (∫ ω, |(boundedMinimum ω 0 z (K₁ * (z.1.natAbs + z.2.natAbs))).toReal -
      (meanPassage P z).toReal| ∂P) ≤ (N : ℝ) / (4 * (n : ℝ) ^ 2) := by
    calc _ ≤ 2 * (ε * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) :=
            hL₁.trans (mul_le_mul_of_nonneg_left hL₀ (by norm_num))
      _ ≤ 2 * (ε * (D * ((n : ℝ) * (N : ℝ)))) := by gcongr
      _ = (N : ℝ) / (4 * (n : ℝ) ^ 2) := by dsimp [ε]; field_simp; ring
  have hpbound := ComparisonPathLongAux.probability_abs_le hNp hn hi₁ hL htilt
  refine (measure_mono (show {ω | ¬ ∃ γ : grid.Walk 0 z,
      boundedMinimizer ω 0 z (K₁ * (z.1.natAbs + z.2.natAbs)) = some γ ∧
        |walkExcess f.h n ω γ| ≤ (M : ℝ) / (n : ℝ) ∧
        (γ.length : ℝ) ≤ ((K₁ : ℝ) * D) * (n : ℝ) * (M : ℝ)} ⊆
      {ω | (N : ℝ) / (n : ℝ) <
        |(boundedMinimum ω 0 z (K₁ * (z.1.natAbs + z.2.natAbs))).toReal - tilt n * f.h (toPlane z)|}
        from ?_)).trans hpbound
  intro ω hω
  by_contra hbad
  change ¬ (N : ℝ) / (n : ℝ) <
    |(boundedMinimum ω 0 z (K₁ * (z.1.natAbs + z.2.natAbs))).toReal - tilt n * f.h (toPlane z)|
    at hbad
  have hgood := le_of_not_gt hbad
  apply hω
  have hne : (boundedPaths 0 z (K₁ * (z.1.natAbs + z.2.natAbs))).Nonempty :=
    boundedPaths_nonempty (by
      simpa using (Nat.le_mul_of_pos_left (z.1.natAbs + z.2.natAbs) (by omega : 0 < K₁)))
  obtain ⟨γ, hγ, hγmem, hγcost⟩ := exists_boundedMinimizer (ω := ω) hne
  refine ⟨γ, hγ, ?_, ?_⟩
  · rw [hγcost] at hgood
    simpa only [walkExcess, show toPlane (0 : ℤ × ℤ) = 0 by ext i; fin_cases i <;> simp [toPlane],
      sub_zero, ENNReal.coe_toReal, N, PNat.mk_coe] using hgood
  · have hγlen : (γ.length : ℝ) ≤ (K₁ : ℝ) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := by
      exact_mod_cast hγmem.2
    calc (γ.length : ℝ) ≤ (K₁ : ℝ) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := hγlen
      _ ≤ (K₁ : ℝ) * (D * ((n : ℝ) * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg _)
      _ = ((K₁ : ℝ) * D) * (n : ℝ) * (M : ℝ) := by dsimp [N]; ring

end AhlbergHoffman.Strict.Improvement
