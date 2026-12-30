/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Geometry
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Lower
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Moments
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Properties of the layered profile for the response window (h:layer, pl:3006–3013). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem abs_respTilt_le_of_window (μ : PtNorm 1) {k : ℕ} (hk : 1 ≤ k)
    {t x : ℝ} (hx : |x| ≤ 1) {a : ℝ}
    (ha : |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ a) :
    |respTilt μ k t x| ≤ a := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hQ : 0 < scaleR μ ((k : ℝ) ^ 20) t :=
    (FPPLattice.Provider.scaleR_spec μ (pow_pos hk' _) t).1
  unfold respTilt
  refine (abs_add_le ..).trans ?_
  rw [abs_div, abs_of_pos hQ]
  exact (add_le_add_right (div_le_div_of_nonneg_right hx hQ.le) _).trans ha

private theorem ae_exists_layered_exit_lower {P : Measure (Config 1)} {L m : ℕ}
    (q : ℝ) (y : ℤ) {c A ε : ℝ} (hc : 0 < c) (hA : 0 < A)
    (htail : ∀ v : ℝ, 0 ≤ v →
      P {ω | ∃ w : ℤ,
        (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal) <
          ((ε * |(w : ℝ) - y| - (A * ((m : ℝ) * (L : ℝ)) + v) : ℝ) : EReal)} ≤
        ENNReal.ofReal (A * Real.exp (-(c * ((m : ℝ) * (L : ℝ) + v))))) :
    ∀ᵐ ω ∂P, ∃ D : ℝ, ∀ w : ℤ,
      ((ε * |(w : ℝ) - y| - D : ℝ) : EReal) ≤
        (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal) := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_id (α := ℝ)))
  have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (A * Real.exp (-(c * v)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds (x := A)).mul hexp)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  refine (measure_mono ?_).trans ((htail v hv).trans ?_)
  · intro ω hω
    by_contra hn
    exact hω ⟨A * ((m : ℝ) * (L : ℝ)) + v, fun w => le_of_not_gt fun hw => hn ⟨w, hw⟩⟩
  · apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hA.le)
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hc.le)

/-- Lower tail of the layered profile (remote exits, pl:3010–3013), uniform in the start. -/
theorem layeredProfile_lower_tail_of_useful_of_inputs
    (h_resp_units_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      UsefulLaw F → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        1 ≤ respShift μ k t ∧
        (respShift μ k t : ℝ) ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) * scaleW μ ((k : ℝ) ^ 20) t ∧
        c * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ scaleW μ ((k : ℝ) ^ 20) t ∧
        scaleR μ ((k : ℝ) ^ 19) t ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((k : ℝ) ^ 20)
          t ∧
        |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ μ.val (pt2 0 1) - c)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∀ y : ℤ, ∀ v : ℝ, 0 ≤ v →
        P {ω | (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal <
            -(C * ((m : ℝ) * (k : ℝ) ^ 19) + v)} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((m : ℝ) * (k : ℝ) ^ 19 + v)))) := by
  obtain ⟨a, _, ha, _, k₀, hunits⟩ := h_resp_units_of_useful F hU P hP μ hμ
  let ε := a / 2
  have hε : 0 < ε := div_pos ha (by norm_num)
  obtain ⟨c, A, hc, hA, htail⟩ := measure_exists_layered_exit_lt_of_useful F hU P hP μ hμ ε hε
  refine ⟨c, A, hc, hA, max 1 k₀, ?_⟩
  intro k hk t ht x hx m hm y v hv
  have hk₁ := (le_max_left 1 k₀).trans hk
  have hL : 1 ≤ k ^ 19 := one_le_pow₀ hk₁
  have hq := abs_respTilt_le_of_window μ hk₁ hx (hunits k ((le_max_right 1 k₀).trans hk) t
    ht).2.2.2.2
  have hgap : |respTilt μ k t x| ≤ μ.val (pt2 0 1) - 2 * ε := by
    rwa [show 2 * ε = a by dsimp only [ε]; ring]
  simpa only [Nat.cast_pow] using
    (measure_mono (layeredProfile_lower_event_subset hL hm _ y hε.le)).trans
      (htail (k ^ 19) m hL hm _ hgap y v hv)

/-- h:layer (pl:3006–3013): attainment, finiteness, moments and stationarity of the layered
profile, for tilts of the window. -/
theorem layeredProfile_attain_moments_of_useful_of_inputs
    (h_resp_units_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      UsefulLaw F → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        1 ≤ respShift μ k t ∧
        (respShift μ k t : ℝ) ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) * scaleW μ ((k : ℝ) ^ 20) t ∧
        c * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ scaleW μ ((k : ℝ) ^ 20) t ∧
        scaleR μ ((k : ℝ) ^ 19) t ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((k : ℝ) ^ 20)
        t ∧
        |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ μ.val (pt2 0 1) - c)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r := by
  obtain ⟨a, _, ha, _, k₀, hunits⟩ := h_resp_units_of_useful F hU P hP μ hμ
  let ε := a / 2
  have hε : 0 < ε := div_pos ha (by norm_num)
  obtain ⟨c, A, hc, hA, htail⟩ := measure_exists_layered_exit_lt_of_useful F hU P hP μ hμ ε hε
  refine ⟨max 1 k₀, ?_⟩
  intro k hk t ht x hx m hm
  let L := k ^ 19
  let q := respTilt μ k t x
  have hk₁ := (le_max_left 1 k₀).trans hk
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hq := abs_respTilt_le_of_window μ hk₁ hx (hunits k ((le_max_right 1 k₀).trans hk) t
  ht).2.2.2.2
  have hgap : |q| ≤ μ.val (pt2 0 1) - 2 * ε := by
    rwa [show 2 * ε = a by dsimp only [ε]; ring]
  have hlower := htail L m hL hm q hgap
  refine ⟨?_, measurable_layeredProfile L m q, layeredProfile_map_translate hP hL q, ?_⟩
  · intro y
    filter_upwards [ae_exists_layered_exit_lower q y hc hA (hlower y)] with ω hω
    obtain ⟨D, hD⟩ := hω
    exact exists_layeredProfile_eq_of_exit_lower hL hm q ω y hε hD
  · have hmom := layeredProfile_moments_of_lower_tail F hU P hP hL hm q hc hA
        (fun y v hv => (measure_mono (layeredProfile_lower_event_subset hL hm q y hε.le)).trans
          (hlower y v hv))
    simpa only [L, Nat.cast_pow] using hmom

/-- The real response objects are the source's (h:layer pl:3010–3013, h:U): almost surely every
value of the layered profile is finite, and for every nonempty group the real group value is the
extended group minimum of the source. -/
theorem layeredProfile_finite_groupValue_eq_of_useful_of_inputs
    (h_resp_units_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      UsefulLaw F → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        1 ≤ respShift μ k t ∧
        (respShift μ k t : ℝ) ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) * scaleW μ ((k : ℝ) ^ 20) t ∧
        c * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ scaleW μ ((k : ℝ) ^ 20) t ∧
        scaleR μ ((k : ℝ) ^ 19) t ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((k : ℝ) ^ 20)
        t ∧
        |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ μ.val (pt2 0 1) - c)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      ∀ᵐ ω ∂P,
        (∀ y : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊥ ∧
          layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊤) ∧
        ∀ I : Finset ℤ, I.Nonempty → ∀ (f : ℤ → ℝ) (s : ℤ),
          ((groupValue (k ^ 19) m (respTilt μ k t x) I f s ω : ℝ) : EReal) =
            ⨅ y ∈ I, (((f y : ℝ) : EReal) +
              layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y - s)) := by
  obtain ⟨k₀, h⟩ :=
    layeredProfile_attain_moments_of_useful_of_inputs h_resp_units_of_useful F hU P hP μ hμ
  refine ⟨k₀, fun k hk t ht x hx m hm => ?_⟩
  filter_upwards [ae_all_iff.mpr (h k hk t ht x hx m hm).1] with ω hω
  have hfinite (y : ℤ) :
      layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊥ ∧
      layeredProfile (k ^ 19) m (respTilt μ k t x) ω y ≠ ⊤ := by
    obtain ⟨w, he, hw⟩ := hω y
    rw [he, ← EReal.coe_ennreal_toReal hw, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  refine ⟨hfinite, fun I hI f s => ?_⟩
  let G := fun y : ℤ => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y - s)).toReal
  have hG (y : ℤ) : (G y : EReal) = layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y - s) :=
    EReal.coe_toReal (hfinite (y - s)).2 (hfinite (y - s)).1
  change (groupMin I f G : EReal) = _
  obtain ⟨y, hy, he⟩ := exists_eq_groupMin hI f G
  refine le_antisymm (le_iInf₂ fun z hz => ?_) ?_
  · rw [← hG z, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (groupMin_le f G hz)
  · rw [he, EReal.coe_add, hG y]
    exact iInf₂_le y hy

end FPPCurvature
