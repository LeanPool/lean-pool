/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Comparison
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.GaussianGrid
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Minimum
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Positive
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.ProfileData
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Window
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import LeanPool.FPPFluctuations.Lattice.Strip.Fields

/-! The common Brownian comparison (pl:3220–3241). -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem bm_cost_measurable (μ : PtNorm 1) (n : ℕ) (t : ℝ) (i : ℤ) :
    Measurable fun ω => costField μ n t ω i := by
  unfold costField
  exact (((measurable_stripTime _ _ _ _).ennreal_toReal.sub_const _).sub_const _).div_const _

private theorem bm_jGauss_unfold (μ : PtNorm 1) (P : Measure (Config 1)) (n : ℕ)
    (t κ R x W : ℝ) (hκ : 0 ≤ κ) (hW : scaleW μ n t = W) :
    jGauss μ P n t (Real.sqrt (2 * κ)) R x =
      jValue P (Measure.pi fun _ : GridEdge ⌈R * W⌉₊ => gaussianReal 0 (Real.toNNReal (2 * κ / W)))
        (costField μ n t) (fun ξ i => gridWalk ξ i) W R x := by
  subst W
  have hσ := Real.sq_sqrt (show 0 ≤ 2 * κ by positivity)
  exact congrArg (fun v : ℝ =>
    jValue P (Measure.pi fun _ : GridEdge ⌈R * scaleW μ n t⌉₊ =>
      gaussianReal 0 (Real.toNNReal (v / scaleW μ n t)))
        (costField μ n t) (fun ξ i => gridWalk ξ i) (scaleW μ n t) R x) hσ

private theorem bm_large_window_for_error (V : ℝ) {v τ c₁ : ℝ}
    (hv : 0 < v) (hτ : 0 < τ) (hc₁ : 0 < c₁) :
    ∃ S : ℝ, 1 ≤ S ∧ V * Real.exp (-(v * S ^ τ)) ≤ c₁ / 4 := by
  have hex := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 v hv).comp (tendsto_rpow_atTop hτ)
  have hex' : Tendsto (fun S : ℝ => V * Real.exp (-(v * S ^ τ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_mul, mul_zero] using
      hex.const_mul V
  have he := (hex'.eventually (gt_mem_nhds (show (0 : ℝ) < c₁ / 4 by positivity))).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨S, hS, hS₁⟩ := he.exists
  exact ⟨S, hS₁, hS.le⟩

private theorem bm_integrable_joined_minimum (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (n : ℕ) (hn : 2 ≤ n) (t : ℝ) {R W : ℝ} (hR : 1 ≤ R) (hW : 0 < W)
    (v : ℝ≥0) {K : ℕ} (hK : R * W ≤ K) :
    Integrable (fun z : Config 1 × (GridEdge K → ℝ) =>
      ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W}, costField μ n t z.1 i + gridWalk z.2 i)
      (P.prod (gaussIncrLaw (GridEdge K) v)) := by
  let I := {i : ℤ // |(i : ℝ)| ≤ R * W}
  let : Finite I := bm_finite_height_window _
  let : Nonempty I := ⟨⟨0, by simp only [Int.cast_zero, abs_zero]; positivity⟩⟩
  exact bm_integrable_minimum (f := fun i : I => fun z : Config 1 × (GridEdge K → ℝ) =>
    costField μ n t z.1 i + gridWalk z.2 i) fun i =>
      ((bm_integrable_costField F hU P hP μ _ hn t i).comp_fst _).add
        ((bm_integrable_gridWalk v i.val (by exact_mod_cast i.property.trans hK)).comp_snd P)

private theorem bm_variance_lower_of_values {c₁ B₁ R₀ κ small large err : ℝ}
    (hc₁ : 0 < c₁) (hB₁ : 0 < B₁) (hR₀ : 1 ≤ R₀) (hκ : 0 ≤ κ)
    (hpos : c₁ - B₁ * (R₀ * κ) ^ (1 / 2 : ℝ) ≤ small)
    (hlarge : large ≤ c₁ / 4) (htruncate : small - large ≤ err) (herr : err ≤ c₁ / 4) :
    (c₁ / (2 * B₁)) ^ 2 / R₀ ≤ κ := by
  have hsqrt : c₁ / (2 * B₁) ≤ (R₀ * κ) ^ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hlarge, htruncate, herr, hpos]
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ c₁ / (2 * B₁)) hsqrt
  rw [← pow_two, ← pow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)] at hs
  exact (div_le_iff₀ (by positivity : 0 < R₀)).mpr (by simpa only [mul_comm] using hs)

private theorem bm_abs_sub_four {a b c d A B C : ℝ}
    (h₁ : |a - b| ≤ A) (h₂ : |b - c| ≤ B) (h₃ : |d - c| ≤ C) :
    |a - d| ≤ A + B + C := by
  have hab := abs_sub_le a b d
  have hbc := abs_sub_le b c d
  rw [abs_sub_comm c d] at hbc
  linarith only [hab, hbc, h₁, h₂, h₃]

private theorem bm_window_power_bounds {n β : ℝ} (hn : 1 ≤ n) (hβ : 0 < β) (hβ₁ : β ≤ 1 / 200) :
    let R := n ^ (β / 8)
    1 ≤ R ∧ (∀ a : ℕ, R ^ a = n ^ ((β / 8) * (a : ℝ))) ∧ R ^ 8 = n ^ β ∧ R ^ 8 ≤ n ∧ R ≤ n := by
  intro R
  have hR₁ : 1 ≤ R := Real.one_le_rpow hn (by positivity)
  have hRn (a : ℕ) : R ^ a = n ^ ((β / 8) * (a : ℝ)) := by
    change (n ^ (β / 8)) ^ a = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hn)]
  have hR₈ : R ^ 8 = n ^ β := by
    rw [hRn]
    norm_num
  have hR₈n : R ^ 8 ≤ n := by
    rw [hR₈]
    exact (Real.rpow_le_rpow_of_exponent_le hn (show β ≤ 1 by linarith)).trans_eq (Real.rpow_one n)
  have hh := pow_le_pow_right₀ hR₁ (by norm_num : 1 ≤ 8)
  rw [pow_one] at hh
  exact ⟨hR₁, hRn, hR₈, hR₈n, hh.trans hR₈n⟩

private theorem bm_positive_value_at_width (μ : PtNorm 1) (P : Measure (Config 1))
    (n K : ℕ) (t R κ W : ℝ) (hW : scaleW μ n t = W) {c B : ℝ}
    (hpos : 1 ≤ scaleW μ n t → ∀ K : ℕ, ⌈R * scaleW μ n t⌉₊ ≤ K →
      let ρ := gaussIncrLaw (GridEdge K) (Real.toNNReal (2 * κ / scaleW μ n t))
      let V := fun z : Config 1 × (GridEdge K → ℝ) =>
        ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * scaleW μ n t}, costField μ n t z.1 i + gridWalk z.2 i
      Integrable V (P.prod ρ) → c - B * (R * κ) ^ (1 / 2 : ℝ) ≤ ∫ z, V z ∂(P.prod ρ))
    (hW₁ : 1 ≤ W) (hK : ⌈R * W⌉₊ ≤ K) :
    let ρ := gaussIncrLaw (GridEdge K) (Real.toNNReal (2 * κ / W))
    let V := fun z : Config 1 × (GridEdge K → ℝ) =>
      ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W}, costField μ n t z.1 i + gridWalk z.2 i
    Integrable V (P.prod ρ) → c - B * (R * κ) ^ (1 / 2 : ℝ) ≤ ∫ z, V z ∂(P.prod ρ) := by
  subst W
  exact hpos hW₁ K hK

private theorem bm_eventual_parameters {n R : ℕ → ℝ} {β χ c₁ u θ v τ : ℝ}
    (hRtop : Tendsto R atTop atTop) (hntop : Tendsto n atTop atTop)
    (hWtop : Tendsto (fun k => n k ^ (1 / 2 - β / 2)) atTop atTop)
    (hneg : Tendsto (fun k => n k ^ (-χ)) atTop (𝓝 0))
    (hc₁ : 0 < c₁) (hu : 0 < u) (hθ : 0 < θ) (hv : 0 < v) (hτ : 0 < τ)
    (E : ℝ) (minimum : ℕ) (R₀ : ℝ) (N₁ : ℕ) (cw : ℝ) :
    ∀ᶠ k : ℕ in atTop, minimum ≤ k ∧ 4 ≤ R k ∧ R₀ ≤ n k ∧ (N₁ : ℝ) ≤ n k ∧
      1 / cw ≤ n k ^ (1 / 2 - β / 2) ∧ E * n k ^ (-χ) ≤ c₁ / 4 ∧
      Real.exp (-(u * R k ^ θ)) ≤ R k ^ (-(1 / 2 : ℝ)) ∧
      Real.exp (-(v * R k ^ τ)) ≤ R k ^ (-(1 / 2 : ℝ)) := by
  have herr : E * 0 < c₁ / 4 := by rw [mul_zero]; positivity
  filter_upwards [eventually_ge_atTop minimum, hRtop.eventually_ge_atTop 4,
    hntop.eventually_ge_atTop R₀, hntop.eventually_ge_atTop (N₁ : ℝ),
    hWtop.eventually_ge_atTop (1 / cw), (hneg.const_mul E).eventually (gt_mem_nhds herr),
    hRtop.eventually (bm_small_exp_atTop hu hθ), hRtop.eventually (bm_small_exp_atTop hv hτ)]
    with k h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆.le, h₇, h₈⟩

private theorem bm_width_power_lower {n cw β W : ℝ} (hn : 1 ≤ n) (hcw : 0 < cw)
    (hWlim : 1 / cw ≤ n ^ (1 / 2 - β / 2)) (hW : cw * n ^ (1 / 2 : ℝ) ≤ W) :
    n ^ (β / 2) ≤ W := by
  have hh := (div_le_iff₀ hcw).mp hWlim
  have hmul := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (zero_le_one.trans hn) (β / 2))
  rw [one_mul, mul_right_comm, ← Real.rpow_add (zero_lt_one.trans_le hn), sub_add_cancel] at hmul
  exact hmul.trans (by simpa only [mul_comm] using hW)

/-- The statement assumed as `h_minima_gauss_compare_of_useful` in
`dualProfileH_sub_jGauss_of_useful_of_inputs`. -/
private abbrev MinimaGaussCompareOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ,
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ l l' : Fin j, l < l' →
        ((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y l' : ℝ) - y l) →
      ∀ u : Fin j → ℝ, ∀ G : Config 1 → ℤ → ℝ,
      (G = fun ω y' => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal) ∨
        (G = fun ω y' => (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y' ω).toReal) →
      Integrable (fun ω => ⨅ l : Fin j, (u l + G ω (y l) - G ω 0)) P ∧
      |(∫ ω, ⨅ l : Fin j, (u l + G ω (y l) - G ω 0) ∂P) -
        ∫ ξ, ⨅ l : Fin j, (u l + gridWalk ξ (y l))
          ∂gaussIncrLaw (GridEdge ⌈((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t⌉₊)
            (Real.toNNReal (2 * κ))| ≤
        C * ((k : ℝ) ^ 20) ^ (-(a₀ / 20)) * scaleR μ ((k : ℝ) ^ 20) t

/-- The statement assumed as `h_dualProfileH_sub_jProfileAvg_of_useful` in
`dualProfileH_sub_jGauss_of_useful_of_inputs`. -/
private abbrev DualProfileHSubJProfileAvgOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      |dualProfileH μ (k ^ 20) t x - jProfileAvg μ P ζ k t ((k : ℝ) ^ 20) x| ≤
        C * (((k : ℝ) ^ 20) ^ (-(ζ / 2)) + ((k : ℝ) ^ 20) ^ (-(1 / 8 : ℝ)))

private theorem dualProfileH_sub_jGauss_of_useful_of_inputs_core_h (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config (1 : ℕ)))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ)) (ζ a₀ G : ℝ)
    (_ha₀ : (0 : ℝ) < a₀) (_ha₀' : a₀ ≤ (1 / 200 : ℝ)) (_hG : (0 : ℝ) < G) (kG : ℕ) (J : ℝ)
    (_hJ : (0 : ℝ) < J) (kJ : ℕ)
    (_hmatch : ∀ (k : ℕ), kJ ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (x : ℝ), |x| ≤ (1 : ℝ) →
        |dualProfileH μ (k ^ (20 : ℕ)) t x - jProfileAvg μ P ζ k t ((↑k : ℝ) ^ (20 : ℕ)) x| ≤ J *
        (((↑k : ℝ) ^ (20 : ℕ)) ^ (-(ζ / (2 : ℝ))) + ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(1 / 8 : ℝ))))
    (b B η H : ℝ) (_hH : (0 : ℝ) < H) (kB : ℕ)
    (_hprofile : ∀ (k : ℕ), kB ≤ k → (1 : ℕ) ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (x : ℝ), |x| ≤ (1 :
        ℝ) → ∀ (m : ℕ), (2 : ℕ) ≤ m * k ^ (19 : ℕ) →
        have Q := scaleR μ ((↑k : ℝ) ^ (20 : ℕ)) t;
        have W := scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t;
        have B_1 := profileProcess μ k m t x;
        (∀ (i : ℤ), Integrable (fun (ω : Config (1 : ℕ)) ↦ B_1 ω i) P) ∧ (∀ (w v : ℝ), (1 : ℝ) ≤ w
        → (1 : ℝ) ≤ v → (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (i : ℤ), |(↑i :
        ℝ)| ≤ w * W ∧ v * √w < |B_1 ω i|} ≤ ENNReal.ofReal (B * Real.exp (-(b * v ^ η)))) ∧ ∀ (I :
        Type) [Finite I] [Nonempty I] (u y : I → ℤ) (T d : ℝ), (0 : ℝ) < T → (0 : ℝ) < d → (∀ (i :
        I), |(↑(u i) : ℝ)| ≤ T) → (∀ (i : I), |(↑(y i) : ℝ)| ≤ T) → (∀ (i : I), |(↑(u i) : ℝ) -
        (↑(y i) : ℝ)| ≤ d) → ∃ (D : Config (1 : ℕ) → ℝ), Integrable D P ∧ (∀ (ω : Config (1 : ℕ))
        (i : I), |B_1 ω (u i) - B_1 ω (y i)| ≤ D ω) ∧ ∫ (ω : Config (1 : ℕ)), D ω ∂P ≤ H * ((2 :
        ℝ) * T) ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) / Q) (cw aux3 : ℝ) (_hcw : (0 : ℝ) < cw) (kW : ℕ)
    (_hwidth : ∀ (k : ℕ), kW ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → (1 : ℕ) ≤ respShift μ k t ∧
        (↑(respShift μ k t) : ℝ) ≤ aux3 * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(1 / 100 : ℝ)) * scaleW μ ((↑k
        : ℝ) ^ (20 : ℕ)) t ∧ cw * ((↑k : ℝ) ^ (20 : ℕ)) ^ (1 / 2 : ℝ) ≤ scaleW μ ((↑k : ℝ) ^ (20 :
        ℕ)) t ∧ scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t ≤ aux3 * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(1 / 200 : ℝ))
        * scaleR μ ((↑k : ℝ) ^ (20 : ℕ)) t ∧ |deriv (slopeCost μ) t| + (1 : ℝ) / scaleR μ ((↑k :
        ℝ) ^ (20 : ℕ)) t ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
        - cw) (U u θ : ℝ) (_hU₀ : (0 : ℝ) < U) (kU : ℕ)
    (_hlocP : ∀ (k : ℕ), kU ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ {Ω : Type} [_inst : MeasurableSpace
        Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (B_1 : Ω → ℤ → ℝ), (∀ (i : ℤ), Measurable fun
        (z : Ω) ↦ B_1 z i) → (∀ (z : Ω), B_1 z (0 : ℤ) = (0 : ℝ)) → (∀ (w : ℝ), (1 : ℝ) ≤ w → ∀ (v
        : ℝ), (1 : ℝ) ≤ v → (ρ : Set Ω → ℝ≥0∞) {z : Ω | ∃ (i : ℤ), |(↑i : ℝ)| ≤ w * scaleW μ ((↑k
        : ℝ) ^ (20 : ℕ)) t ∧ v * √w < |B_1 z i|} ≤ ENNReal.ofReal (B * Real.exp (-(b * v ^ η)))) →
        ∀ (x : ℝ), |x| ≤ (2 : ℝ) →
        let W := scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t;
        have V := fun (R : ℝ) (z : Config (1 : ℕ) × Ω) ↦ ⨅ (i : { i : ℤ // |(↑i : ℝ)| ≤ R * W }),
            costField μ (k ^ (20 : ℕ)) t z.1 (↑i : ℤ) - x * ((↑(↑i : ℤ) : ℝ) / W) + B_1 z.2 (↑i :
            ℤ);
        Integrable (fun (ω : Config (1 : ℕ)) ↦ |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ))
        P ∧ ∫ (ω : Config (1 : ℕ)), |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ) ∂P ≤ U ∧ ∀
        (R : ℝ), (1 : ℝ) ≤ R → Integrable (fun (z : Config (1 : ℕ) × Ω) ↦ |V R z| ^ (1 : ℝ))
        (P.prod ρ) ∧ ∫ (z : Config (1 : ℕ) × Ω), |V R z| ^ (1 : ℝ) ∂P.prod ρ ≤ U ∧ ∀ (R' : ℝ), R ≤
        R' → ∫ (z : Config (1 : ℕ) × Ω), |V R' z - V R z| ^ (1 : ℝ) ∂P.prod ρ ≤ U * Real.exp (-(u
        * R ^ θ)) ∧ (P.prod ρ : Set (Config (1 : ℕ) × Ω) → ℝ≥0∞) {z : Config (1 : ℕ) × Ω | V R' z
        < V R z} ≤ ENNReal.ofReal (U * Real.exp (-(u * R ^ θ)))) (V v τ : ℝ) (_hV : (0 : ℝ) < V)
    (kV : ℕ)
    (_hlocG : ∀ (k : ℕ), kV ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ {Ω : Type} [_inst : MeasurableSpace
        Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (B : Ω → ℤ → ℝ), (∀ (i : ℤ), Measurable fun (z
        : Ω) ↦ B z i) → (∀ (z : Ω), B z (0 : ℤ) = (0 : ℝ)) → (∀ (w : ℝ), (1 : ℝ) ≤ w → ∀ (v : ℝ),
        (1 : ℝ) ≤ v → (ρ : Set Ω → ℝ≥0∞) {z : Ω | ∃ (i : ℤ), |(↑i : ℝ)| ≤ w * scaleW μ ((↑k : ℝ) ^
        (20 : ℕ)) t ∧ v * √w < |B z i|} ≤ ENNReal.ofReal ((4 : ℝ) * Real.exp (-((1 : ℝ) / ((8 : ℝ)
        * G) * v ^ (2 : ℝ))))) → ∀ (x : ℝ), |x| ≤ (2 : ℝ) →
        let W := scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t;
        have V_1 := fun (R : ℝ) (z : Config (1 : ℕ) × Ω) ↦ ⨅ (i : { i : ℤ // |(↑i : ℝ)| ≤ R * W
            }), costField μ (k ^ (20 : ℕ)) t z.1 (↑i : ℤ) - x * ((↑(↑i : ℤ) : ℝ) / W) + B z.2 (↑i
            : ℤ);
        Integrable (fun (ω : Config (1 : ℕ)) ↦ |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ))
        P ∧ ∫ (ω : Config (1 : ℕ)), |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ) ∂P ≤ V ∧ ∀
        (R : ℝ), (1 : ℝ) ≤ R → Integrable (fun (z : Config (1 : ℕ) × Ω) ↦ |V_1 R z| ^ (1 : ℝ))
        (P.prod ρ) ∧ ∫ (z : Config (1 : ℕ) × Ω), |V_1 R z| ^ (1 : ℝ) ∂P.prod ρ ≤ V ∧ ∀ (R' : ℝ), R
        ≤ R' → ∫ (z : Config (1 : ℕ) × Ω), |V_1 R' z - V_1 R z| ^ (1 : ℝ) ∂P.prod ρ ≤ V * Real.exp
        (-(v * R ^ τ)) ∧ (P.prod ρ : Set (Config (1 : ℕ) × Ω) → ℝ≥0∞) {z : Config (1 : ℕ) × Ω |
        V_1 R' z < V_1 R z} ≤ ENNReal.ofReal (V * Real.exp (-(v * R ^ τ)))) (A : ℝ)
    (_hA : (0 : ℝ) < A)
    (_hroundG : ∀ {K d j : ℕ} (v : ℝ≥0) (y : Fin j → ℤ), (∀ (l : Fin j), |y l| + (↑d : ℤ) ≤ (↑K :
        ℤ)) → ∃ (D : (GridEdge K → ℝ) → ℝ), Integrable D (gaussIncrLaw (GridEdge K) v) ∧ (∀ (ξ :
        GridEdge K → ℝ) (l : Fin j) (i : ℤ), |i - y l| ≤ (↑d : ℤ) → |gridWalk ξ i - gridWalk ξ (y
        l)| ≤ D ξ) ∧ ∫ (ξ : GridEdge K → ℝ), D ξ ∂gaussIncrLaw (GridEdge K) v ≤ A * (↑j : ℝ) ^ (1
        / 8 : ℝ) * ((↑d : ℝ) * (↑v : ℝ)) ^ (1 / 2 : ℝ)) (c₁ B₁ : ℝ) (hc₁ : (0 : ℝ) < c₁)
    (hB₁ : (0 : ℝ) < B₁) (N₁ : ℕ)
    (hpositive : ∀ (n : ℕ), N₁ ≤ n → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (R κ : ℝ), (1 : ℝ) ≤ R → (0 : ℝ)
        ≤ κ → (1 : ℝ) ≤ scaleW μ (↑n : ℝ) t → ∀ (K : ℕ), ⌈R * scaleW μ (↑n : ℝ) t⌉₊ ≤ K →
        have v := ((2 : ℝ) * κ / scaleW μ (↑n : ℝ) t).toNNReal;
        have ρ := gaussIncrLaw (GridEdge K) v;
        have V := fun (z : Config (1 : ℕ) × (GridEdge K → ℝ)) ↦ ⨅ (i : { i : ℤ // |(↑i : ℝ)| ≤ R *
            scaleW μ (↑n : ℝ) t }), costField μ n t z.1 (↑i : ℤ) + gridWalk z.2 (↑i : ℤ);
        Integrable V (P.prod ρ) → c₁ - B₁ * (R * κ) ^ (1 / 2 : ℝ) ≤ ∫ (z : Config (1 : ℕ) ×
        (GridEdge K → ℝ)), V z ∂P.prod ρ) :
    let β : ℝ := a₀ / (20 : ℝ)
    ∀ (_hβ : (0 : ℝ) < β) (_hβ₁ : β ≤ (1 / 200 : ℝ)),
    let χ : ℝ := min (β / (16 : ℝ)) (ζ / (2 : ℝ))
    ∀ (_hχβ : χ ≤ β / (16 : ℝ)) (_hχζ : χ ≤ ζ / (2 : ℝ)),
    let n : ℕ → ℝ := fun (k : ℕ) ↦ (↑k : ℝ) ^ (20 : ℕ)
    let R : ℕ → ℝ := fun (k : ℕ) ↦ n k ^ (β / (8 : ℝ))
    let E : ℝ := (2 : ℝ) * J + U + V + H * (8 : ℝ) ^ (1 / 4 : ℝ) + G + A * ((4 : ℝ) * G) ^ (1 / 2
        : ℝ)
    ∀ (R₀ : ℝ) (_hR₀ : (1 : ℝ) ≤ R₀) (_hR₀err : V * Real.exp (-(v * R₀ ^ τ)) ≤ c₁ / (4 : ℝ)),
    let c : ℝ := (c₁ / ((2 : ℝ) * B₁)) ^ (2 : ℕ) / R₀
    ∀ (k₀ : ℕ) (k : ℕ) (_hk : k₀ ≤ k) (t : ℝ) (_ht : |t| ≤ (1 : ℝ))
      (_hkall : max (2 : ℕ) (max kG (max kJ (max kB (max kW (max kU kV))))) ≤ k)
      (_hR₄ : (4 : ℝ) ≤ R k) (_hnR₀ : R₀ ≤ n k) (_hn₁ : (↑N₁ : ℝ) ≤ n k)
      (_hWlim : (1 : ℝ) / cw ≤ n k ^ ((1 / 2 : ℝ) - β / (2 : ℝ)))
      (_herr₀ : E * n k ^ (-χ) ≤ c₁ / (4 : ℝ))
      (_htailP : Real.exp (-(u * R k ^ θ)) ≤ R k ^ (-(1 / 2 : ℝ)))
      (_htailG : Real.exp (-(v * R k ^ τ)) ≤ R k ^ (-(1 / 2 : ℝ))) (_hk₂ : (2 : ℕ) ≤ k)
      (_hkR : (2 : ℝ) ≤ (↑k : ℝ)) (_hn : (1 : ℝ) ≤ n k) (_hnNat : (2 : ℕ) ≤ k ^ (20 : ℕ))
      (_hN₁ : N₁ ≤ k ^ (20 : ℕ)),
    let Q : ℝ := scaleR μ (n k) t
    let W : ℝ := scaleW μ (n k) t
    ∀ (_hW : W = Q ^ (2 : ℕ)) (_hQ : (0 : ℝ) < Q) (_hW₀ : (0 : ℝ) < W)
      (_hR₁ : (1 : ℝ) ≤ n k ^ (β / (8 : ℝ)))
      (_hRn : ∀ (a : ℕ), (n k ^ (β / (8 : ℝ))) ^ a = n k ^ (β / (8 : ℝ) * (↑a : ℝ)))
      (_hR₈ : (n k ^ (β / (8 : ℝ))) ^ (8 : ℕ) = n k ^ β)
      (_hR₈n : (n k ^ (β / (8 : ℝ))) ^ (8 : ℕ) ≤ n k) (_hRₙ : n k ^ (β / (8 : ℝ)) ≤ n k)
      (_hR₄W : R k ^ (4 : ℕ) ≤ W) (_hW₁ : (1 : ℝ) ≤ W) (κ : ℝ) (_hκ : (0 : ℝ) ≤ κ) (_hκG : κ ≤ G)
      (_hcomp : ∀ (m : ℕ), respLayers ζ k ≤ m → m < (2 : ℕ) * respLayers ζ k → ∀ (x : ℝ), |x| ≤ (1
          : ℝ) → ∀ (j : ℕ) [NeZero j], (↑j : ℝ) ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (a₀ / (20 : ℝ)) → ∀ (y :
          Fin j → ℤ), (∀ (l : Fin j), |(↑(y l) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (a₀ / (20 : ℝ)) *
          scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t) → (∀ (l l' : Fin j), l < l' → ((↑k : ℝ) ^ (20 : ℕ)) ^
          (-a₀) * scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t ≤ (↑(y l') : ℝ) - (↑(y l) : ℝ)) → ∀ (u : Fin j
          → ℝ) (G_1 : Config (1 : ℕ) → ℤ → ℝ), ((G_1 = fun (ω : Config (1 : ℕ)) (y' : ℤ) ↦
          (layeredProfile (k ^ (19 : ℕ)) m (respTilt μ k t x) ω y').toReal) ∨ G_1 = fun (ω :
          Config (1 : ℕ)) (y' : ℤ) ↦ (corLinearExit (0 : ℤ) (↑(m * k ^ (19 : ℕ)) : ℤ) (respTilt μ
          k t x) y' ω).toReal) → Integrable (fun (ω : Config (1 : ℕ)) ↦ ⨅ (l : Fin j), u l + G_1 ω
          (y l) - G_1 ω (0 : ℤ)) P ∧ |∫ (ω : Config (1 : ℕ)), ⨅ (l : Fin j), u l + G_1 ω (y l) -
          G_1 ω (0 : ℤ) ∂P - ∫ (ξ : GridEdge ⌈((↑k : ℝ) ^ (20 : ℕ)) ^ (a₀ / (20 : ℝ)) * scaleW μ
          ((↑k : ℝ) ^ (20 : ℕ)) t⌉₊ → ℝ), ⨅ (l : Fin j), u l + gridWalk ξ (y l) ∂gaussIncrLaw
          (GridEdge ⌈((↑k : ℝ) ^ (20 : ℕ)) ^ (a₀ / (20 : ℝ)) * scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t⌉₊)
          ((2 : ℝ) * κ).toNNReal| ≤ G * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(a₀ / (20 : ℝ))) * scaleR μ ((↑k
          : ℝ) ^ (20 : ℕ)) t),
    let K : ℕ := ⌈n k * W⌉₊
    let K' : ℕ := ⌈n k ^ β * W⌉₊
    ∀ (_hK₁ : (1 : ℕ) ≤ K) (_hK' : K' ≤ K),
    let σ : ℝ := √((2 : ℝ) * κ)
    let v₀ : ℝ≥0 := ((2 : ℝ) * κ / W).toNNReal
    let ν : Measure (GridEdge K → ℝ) := Measure.pi fun (_x : GridEdge K) ↦ gaussianReal (0 : ℝ) v₀
    ∀ (_hv₀ : (↑v₀ : ℝ) ≤ (2 : ℝ) * G / W)
      (_hGauss : ∀ (x : ℝ), jGauss μ P (k ^ (20 : ℕ)) t σ (n k) x = jValue P ν (costField μ (k ^
          (20 : ℕ)) t) (fun (ξ : GridEdge K → ℝ) (i : ℤ) ↦ gridWalk ξ i) W (n k) x)
      (_hlg : ∀ (x : ℝ), |x| ≤ (1 : ℝ) →
          let W := scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t;
          have V_1 := fun (R : ℝ) (z : Config (1 : ℕ) × (GridEdge K → ℝ)) ↦ ⨅ (i : { i : ℤ // |(↑i
              : ℝ)| ≤ R * W }), costField μ (k ^ (20 : ℕ)) t z.1 (↑i : ℤ) - x * ((↑(↑i : ℤ) : ℝ) /
              W) + gridWalk z.2 (↑i : ℤ);
          Integrable (fun (ω : Config (1 : ℕ)) ↦ |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 :
          ℝ)) P ∧ ∫ (ω : Config (1 : ℕ)), |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ) ∂P ≤
          V ∧ ∀ (R : ℝ), (1 : ℝ) ≤ R → Integrable (fun (z : Config (1 : ℕ) × (GridEdge K → ℝ)) ↦
          |V_1 R z| ^ (1 : ℝ)) (P.prod ν) ∧ ∫ (z : Config (1 : ℕ) × (GridEdge K → ℝ)), |V_1 R z| ^
          (1 : ℝ) ∂P.prod ν ≤ V ∧ ∀ (R' : ℝ), R ≤ R' → ∫ (z : Config (1 : ℕ) × (GridEdge K → ℝ)),
          |V_1 R' z - V_1 R z| ^ (1 : ℝ) ∂P.prod ν ≤ V * Real.exp (-(v * R ^ τ)) ∧ (P.prod ν : Set
          (Config (1 : ℕ) × (GridEdge K → ℝ)) → ℝ≥0∞) {z : Config (1 : ℕ) × (GridEdge K → ℝ) | V_1
          R' z < V_1 R z} ≤ ENNReal.ofReal (V * Real.exp (-(v * R ^ τ))))
      (_hrate : R k ^ (-(1 / 2 : ℝ)) ≤ n k ^ (-χ))
      (_hcmpAll : ∀ (x : ℝ), |x| ≤ (1 : ℝ) → |dualProfileH μ (k ^ (20 : ℕ)) t x - jGauss μ P (k ^
          (20 : ℕ)) t σ (n k) x| ≤ E * n k ^ (-χ)),
    c ≤ κ := by
  intro β hβ hβ₁ χ hχβ hχζ n R E R₀ hR₀ hR₀err c k₀ k hk t ht hkall hR₄ hnR₀ hn₁ hWlim herr₀
    htailP htailG hk₂ hkR hn hnNat hN₁ Q W hW hQ hW₀ hR₁ hRn hR₈ hR₈n hRₙ hR₄W hW₁ κ hκ hκG hcomp
      K K' hK₁ hK' σ v₀ ν hv₀ hGauss hlg hrate hcmpAll
  have hVtr := (hlg 0 (by norm_num)).2.2
  have hGtr := bm_jValue_truncate P ν (costField μ (k ^ 20) t) (fun ξ i => gridWalk ξ i)
    W R₀ (n k) 0 ⟨(hVtr _ hR₀).1, (hVtr _ hn).1, ((hVtr _ hR₀).2.2 _ hnR₀).1⟩
    (bm_cost_measurable μ _ t) measurable_gridWalk
  have hInt := bm_integrable_joined_minimum F hU P hP μ _ hnNat t hR₀ hW₀ v₀
    (mul_le_mul_of_nonneg_right hnR₀ hW₀.le |>.trans (Nat.le_ceil _))
  let val (S : ℝ) := ∫ z : Config 1 × (GridEdge K → ℝ),
    ⨅ i : {i : ℤ // |(i : ℝ)| ≤ S * W}, costField μ (k ^ 20) t z.1 i + gridWalk z.2 i ∂(P.prod ν)
  have hpos' : c₁ - B₁ * (R₀ * κ) ^ (1 / 2 : ℝ) ≤ val R₀ :=
    bm_positive_value_at_width μ P (k ^ 20) K t R₀ κ W (by rw [Nat.cast_pow])
      (hpositive (k ^ 20) hN₁ t ht R₀ κ hR₀ hκ) hW₁
      (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hnR₀ hW₀.le)) hInt
  have hh := (hcmpAll 0 (by norm_num)).trans herr₀
  rw [hGauss 0, show dualProfileH μ (k ^ 20) t 0 = 0 by simp [dualProfileH]] at hh
  unfold jValue at hh hGtr
  simp only [zero_mul, sub_zero, zero_sub, abs_neg, neg_sub_neg] at hh hGtr
  exact bm_variance_lower_of_values hc₁ hB₁ hR₀ hκ hpos' (abs_le.mp hh).2
    (abs_le.mp hGtr).2 hR₀err

private theorem dualProfileH_sub_jGauss_of_useful_of_inputs_core_part2 (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config (1 : ℕ)))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ)) (ζ a₀ G : ℝ)
    (ha₀ : (0 : ℝ) < a₀) (ha₀' : a₀ ≤ (1 / 200 : ℝ)) (hG : (0 : ℝ) < G) (kG : ℕ) (J : ℝ)
    (hJ : (0 : ℝ) < J) (kJ : ℕ)
    (hmatch : ∀ (k : ℕ), kJ ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (x : ℝ), |x| ≤ (1 : ℝ) →
        |dualProfileH μ (k ^ (20 : ℕ)) t x - jProfileAvg μ P ζ k t ((↑k : ℝ) ^ (20 : ℕ)) x| ≤ J *
        (((↑k : ℝ) ^ (20 : ℕ)) ^ (-(ζ / (2 : ℝ))) + ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(1 / 8 : ℝ))))
    (b B η H : ℝ) (hH : (0 : ℝ) < H) (kB : ℕ)
    (hprofile : ∀ (k : ℕ), kB ≤ k → (1 : ℕ) ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (x : ℝ), |x| ≤ (1 :
        ℝ) → ∀ (m : ℕ), (2 : ℕ) ≤ m * k ^ (19 : ℕ) →
        have Q := scaleR μ ((↑k : ℝ) ^ (20 : ℕ)) t;
        have W := scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t;
        have B_1 := profileProcess μ k m t x;
        (∀ (i : ℤ), Integrable (fun (ω : Config (1 : ℕ)) ↦ B_1 ω i) P) ∧ (∀ (w v : ℝ), (1 : ℝ) ≤ w
        → (1 : ℝ) ≤ v → (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (i : ℤ), |(↑i :
        ℝ)| ≤ w * W ∧ v * √w < |B_1 ω i|} ≤ ENNReal.ofReal (B * Real.exp (-(b * v ^ η)))) ∧ ∀ (I :
        Type) [Finite I] [Nonempty I] (u y : I → ℤ) (T d : ℝ), (0 : ℝ) < T → (0 : ℝ) < d → (∀ (i :
        I), |(↑(u i) : ℝ)| ≤ T) → (∀ (i : I), |(↑(y i) : ℝ)| ≤ T) → (∀ (i : I), |(↑(u i) : ℝ) -
        (↑(y i) : ℝ)| ≤ d) → ∃ (D : Config (1 : ℕ) → ℝ), Integrable D P ∧ (∀ (ω : Config (1 : ℕ))
        (i : I), |B_1 ω (u i) - B_1 ω (y i)| ≤ D ω) ∧ ∫ (ω : Config (1 : ℕ)), D ω ∂P ≤ H * ((2 :
        ℝ) * T) ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) / Q) (cw aux3 : ℝ) (hcw : (0 : ℝ) < cw) (kW : ℕ)
    (hwidth : ∀ (k : ℕ), kW ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → (1 : ℕ) ≤ respShift μ k t ∧
        (↑(respShift μ k t) : ℝ) ≤ aux3 * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(1 / 100 : ℝ)) * scaleW μ ((↑k
        : ℝ) ^ (20 : ℕ)) t ∧ cw * ((↑k : ℝ) ^ (20 : ℕ)) ^ (1 / 2 : ℝ) ≤ scaleW μ ((↑k : ℝ) ^ (20 :
        ℕ)) t ∧ scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t ≤ aux3 * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(1 / 200 : ℝ))
        * scaleR μ ((↑k : ℝ) ^ (20 : ℕ)) t ∧ |deriv (slopeCost μ) t| + (1 : ℝ) / scaleR μ ((↑k :
        ℝ) ^ (20 : ℕ)) t ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
        - cw) (U u θ : ℝ) (hU₀ : (0 : ℝ) < U) (kU : ℕ)
    (hlocP : ∀ (k : ℕ), kU ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ {Ω : Type} [_inst : MeasurableSpace
        Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (B_1 : Ω → ℤ → ℝ), (∀ (i : ℤ), Measurable fun
        (z : Ω) ↦ B_1 z i) → (∀ (z : Ω), B_1 z (0 : ℤ) = (0 : ℝ)) → (∀ (w : ℝ), (1 : ℝ) ≤ w → ∀ (v
        : ℝ), (1 : ℝ) ≤ v → (ρ : Set Ω → ℝ≥0∞) {z : Ω | ∃ (i : ℤ), |(↑i : ℝ)| ≤ w * scaleW μ ((↑k
        : ℝ) ^ (20 : ℕ)) t ∧ v * √w < |B_1 z i|} ≤ ENNReal.ofReal (B * Real.exp (-(b * v ^ η)))) →
        ∀ (x : ℝ), |x| ≤ (2 : ℝ) →
        let W := scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t;
        have V := fun (R : ℝ) (z : Config (1 : ℕ) × Ω) ↦ ⨅ (i : { i : ℤ // |(↑i : ℝ)| ≤ R * W }),
            costField μ (k ^ (20 : ℕ)) t z.1 (↑i : ℤ) - x * ((↑(↑i : ℤ) : ℝ) / W) + B_1 z.2 (↑i :
            ℤ);
        Integrable (fun (ω : Config (1 : ℕ)) ↦ |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ))
        P ∧ ∫ (ω : Config (1 : ℕ)), |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ) ∂P ≤ U ∧ ∀
        (R : ℝ), (1 : ℝ) ≤ R → Integrable (fun (z : Config (1 : ℕ) × Ω) ↦ |V R z| ^ (1 : ℝ))
        (P.prod ρ) ∧ ∫ (z : Config (1 : ℕ) × Ω), |V R z| ^ (1 : ℝ) ∂P.prod ρ ≤ U ∧ ∀ (R' : ℝ), R ≤
        R' → ∫ (z : Config (1 : ℕ) × Ω), |V R' z - V R z| ^ (1 : ℝ) ∂P.prod ρ ≤ U * Real.exp (-(u
        * R ^ θ)) ∧ (P.prod ρ : Set (Config (1 : ℕ) × Ω) → ℝ≥0∞) {z : Config (1 : ℕ) × Ω | V R' z
        < V R z} ≤ ENNReal.ofReal (U * Real.exp (-(u * R ^ θ)))) (V v τ : ℝ) (hV : (0 : ℝ) < V)
    (kV : ℕ)
    (hlocG : ∀ (k : ℕ), kV ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ {Ω : Type} [_inst : MeasurableSpace
        Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (B : Ω → ℤ → ℝ), (∀ (i : ℤ), Measurable fun (z
        : Ω) ↦ B z i) → (∀ (z : Ω), B z (0 : ℤ) = (0 : ℝ)) → (∀ (w : ℝ), (1 : ℝ) ≤ w → ∀ (v : ℝ),
        (1 : ℝ) ≤ v → (ρ : Set Ω → ℝ≥0∞) {z : Ω | ∃ (i : ℤ), |(↑i : ℝ)| ≤ w * scaleW μ ((↑k : ℝ) ^
        (20 : ℕ)) t ∧ v * √w < |B z i|} ≤ ENNReal.ofReal ((4 : ℝ) * Real.exp (-((1 : ℝ) / ((8 : ℝ)
        * G) * v ^ (2 : ℝ))))) → ∀ (x : ℝ), |x| ≤ (2 : ℝ) →
        let W := scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t;
        have V_1 := fun (R : ℝ) (z : Config (1 : ℕ) × Ω) ↦ ⨅ (i : { i : ℤ // |(↑i : ℝ)| ≤ R * W
            }), costField μ (k ^ (20 : ℕ)) t z.1 (↑i : ℤ) - x * ((↑(↑i : ℤ) : ℝ) / W) + B z.2 (↑i
            : ℤ);
        Integrable (fun (ω : Config (1 : ℕ)) ↦ |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ))
        P ∧ ∫ (ω : Config (1 : ℕ)), |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ) ∂P ≤ V ∧ ∀
        (R : ℝ), (1 : ℝ) ≤ R → Integrable (fun (z : Config (1 : ℕ) × Ω) ↦ |V_1 R z| ^ (1 : ℝ))
        (P.prod ρ) ∧ ∫ (z : Config (1 : ℕ) × Ω), |V_1 R z| ^ (1 : ℝ) ∂P.prod ρ ≤ V ∧ ∀ (R' : ℝ), R
        ≤ R' → ∫ (z : Config (1 : ℕ) × Ω), |V_1 R' z - V_1 R z| ^ (1 : ℝ) ∂P.prod ρ ≤ V * Real.exp
        (-(v * R ^ τ)) ∧ (P.prod ρ : Set (Config (1 : ℕ) × Ω) → ℝ≥0∞) {z : Config (1 : ℕ) × Ω |
        V_1 R' z < V_1 R z} ≤ ENNReal.ofReal (V * Real.exp (-(v * R ^ τ)))) (A : ℝ)
    (hA : (0 : ℝ) < A)
    (hroundG : ∀ {K d j : ℕ} (v : ℝ≥0) (y : Fin j → ℤ), (∀ (l : Fin j), |y l| + (↑d : ℤ) ≤ (↑K :
        ℤ)) → ∃ (D : (GridEdge K → ℝ) → ℝ), Integrable D (gaussIncrLaw (GridEdge K) v) ∧ (∀ (ξ :
        GridEdge K → ℝ) (l : Fin j) (i : ℤ), |i - y l| ≤ (↑d : ℤ) → |gridWalk ξ i - gridWalk ξ (y
        l)| ≤ D ξ) ∧ ∫ (ξ : GridEdge K → ℝ), D ξ ∂gaussIncrLaw (GridEdge K) v ≤ A * (↑j : ℝ) ^ (1
        / 8 : ℝ) * ((↑d : ℝ) * (↑v : ℝ)) ^ (1 / 2 : ℝ)) (c₁ B₁ : ℝ) (hc₁ : (0 : ℝ) < c₁)
    (hB₁ : (0 : ℝ) < B₁) (N₁ : ℕ)
    (hpositive : ∀ (n : ℕ), N₁ ≤ n → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (R κ : ℝ), (1 : ℝ) ≤ R → (0 : ℝ)
        ≤ κ → (1 : ℝ) ≤ scaleW μ (↑n : ℝ) t → ∀ (K : ℕ), ⌈R * scaleW μ (↑n : ℝ) t⌉₊ ≤ K →
        have v := ((2 : ℝ) * κ / scaleW μ (↑n : ℝ) t).toNNReal;
        have ρ := gaussIncrLaw (GridEdge K) v;
        have V := fun (z : Config (1 : ℕ) × (GridEdge K → ℝ)) ↦ ⨅ (i : { i : ℤ // |(↑i : ℝ)| ≤ R *
            scaleW μ (↑n : ℝ) t }), costField μ n t z.1 (↑i : ℤ) + gridWalk z.2 (↑i : ℤ);
        Integrable V (P.prod ρ) → c₁ - B₁ * (R * κ) ^ (1 / 2 : ℝ) ≤ ∫ (z : Config (1 : ℕ) ×
        (GridEdge K → ℝ)), V z ∂P.prod ρ) :
    let β : ℝ := a₀ / (20 : ℝ)
    ∀ (_hβ : (0 : ℝ) < β) (_hβ₁ : β ≤ (1 / 200 : ℝ)),
    let χ : ℝ := min (β / (16 : ℝ)) (ζ / (2 : ℝ))
    ∀ (_hχβ : χ ≤ β / (16 : ℝ)) (_hχζ : χ ≤ ζ / (2 : ℝ)),
    let n : ℕ → ℝ := fun (k : ℕ) ↦ (↑k : ℝ) ^ (20 : ℕ)
    let R : ℕ → ℝ := fun (k : ℕ) ↦ n k ^ (β / (8 : ℝ))
    let E : ℝ := (2 : ℝ) * J + U + V + H * (8 : ℝ) ^ (1 / 4 : ℝ) + G + A * ((4 : ℝ) * G) ^ (1 / 2
        : ℝ)
    ∀ (_hE : (0 : ℝ) < E) (R₀ : ℝ) (_hR₀ : (1 : ℝ) ≤ R₀)
      (_hR₀err : V * Real.exp (-(v * R₀ ^ τ)) ≤ c₁ / (4 : ℝ)),
    let c : ℝ := (c₁ / ((2 : ℝ) * B₁)) ^ (2 : ℕ) / R₀
    let C : ℝ := E + G
    ∀ (k₀ : ℕ) (k : ℕ) (_hk : k₀ ≤ k) (t : ℝ) (_ht : |t| ≤ (1 : ℝ))
      (_hkall : max (2 : ℕ) (max kG (max kJ (max kB (max kW (max kU kV))))) ≤ k)
      (_hR₄ : (4 : ℝ) ≤ R k) (_hnR₀ : R₀ ≤ n k) (_hn₁ : (↑N₁ : ℝ) ≤ n k)
      (_hWlim : (1 : ℝ) / cw ≤ n k ^ ((1 / 2 : ℝ) - β / (2 : ℝ)))
      (_herr₀ : E * n k ^ (-χ) ≤ c₁ / (4 : ℝ))
      (_htailP : Real.exp (-(u * R k ^ θ)) ≤ R k ^ (-(1 / 2 : ℝ)))
      (_htailG : Real.exp (-(v * R k ^ τ)) ≤ R k ^ (-(1 / 2 : ℝ))) (_hk₂ : (2 : ℕ) ≤ k)
      (_hkR : (2 : ℝ) ≤ (↑k : ℝ)) (_hn : (1 : ℝ) ≤ n k) (_hnNat : (2 : ℕ) ≤ k ^ (20 : ℕ))
      (_hN₁ : N₁ ≤ k ^ (20 : ℕ)),
    let Q : ℝ := scaleR μ (n k) t
    let W : ℝ := scaleW μ (n k) t
    ∀ (_hW : W = Q ^ (2 : ℕ)) (_hQ : (0 : ℝ) < Q) (_hW₀ : (0 : ℝ) < W)
      (_hR₁ : (1 : ℝ) ≤ n k ^ (β / (8 : ℝ)))
      (_hRn : ∀ (a : ℕ), (n k ^ (β / (8 : ℝ))) ^ a = n k ^ (β / (8 : ℝ) * (↑a : ℝ)))
      (_hR₈ : (n k ^ (β / (8 : ℝ))) ^ (8 : ℕ) = n k ^ β)
      (_hR₈n : (n k ^ (β / (8 : ℝ))) ^ (8 : ℕ) ≤ n k) (_hRₙ : n k ^ (β / (8 : ℝ)) ≤ n k)
      (_hR₄W : R k ^ (4 : ℕ) ≤ W) (_hW₁ : (1 : ℝ) ≤ W) (κ : ℝ) (_hκ : (0 : ℝ) ≤ κ) (_hκG : κ ≤ G)
      (_hcomp : ∀ (m : ℕ), respLayers ζ k ≤ m → m < (2 : ℕ) * respLayers ζ k → ∀ (x : ℝ), |x| ≤ (1
          : ℝ) → ∀ (j : ℕ) [NeZero j], (↑j : ℝ) ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (a₀ / (20 : ℝ)) → ∀ (y :
          Fin j → ℤ), (∀ (l : Fin j), |(↑(y l) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (a₀ / (20 : ℝ)) *
          scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t) → (∀ (l l' : Fin j), l < l' → ((↑k : ℝ) ^ (20 : ℕ)) ^
          (-a₀) * scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t ≤ (↑(y l') : ℝ) - (↑(y l) : ℝ)) → ∀ (u : Fin j
          → ℝ) (G_1 : Config (1 : ℕ) → ℤ → ℝ), ((G_1 = fun (ω : Config (1 : ℕ)) (y' : ℤ) ↦
          (layeredProfile (k ^ (19 : ℕ)) m (respTilt μ k t x) ω y').toReal) ∨ G_1 = fun (ω :
          Config (1 : ℕ)) (y' : ℤ) ↦ (corLinearExit (0 : ℤ) (↑(m * k ^ (19 : ℕ)) : ℤ) (respTilt μ
          k t x) y' ω).toReal) → Integrable (fun (ω : Config (1 : ℕ)) ↦ ⨅ (l : Fin j), u l + G_1 ω
          (y l) - G_1 ω (0 : ℤ)) P ∧ |∫ (ω : Config (1 : ℕ)), ⨅ (l : Fin j), u l + G_1 ω (y l) -
          G_1 ω (0 : ℤ) ∂P - ∫ (ξ : GridEdge ⌈((↑k : ℝ) ^ (20 : ℕ)) ^ (a₀ / (20 : ℝ)) * scaleW μ
          ((↑k : ℝ) ^ (20 : ℕ)) t⌉₊ → ℝ), ⨅ (l : Fin j), u l + gridWalk ξ (y l) ∂gaussIncrLaw
          (GridEdge ⌈((↑k : ℝ) ^ (20 : ℕ)) ^ (a₀ / (20 : ℝ)) * scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t⌉₊)
          ((2 : ℝ) * κ).toNNReal| ≤ G * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(a₀ / (20 : ℝ))) * scaleR μ ((↑k
          : ℝ) ^ (20 : ℕ)) t),
    let K : ℕ := ⌈n k * W⌉₊
    let K' : ℕ := ⌈n k ^ β * W⌉₊
    ∀ (_hK₁ : (1 : ℕ) ≤ K) (_hK' : K' ≤ K),
    let σ : ℝ := √((2 : ℝ) * κ)
    let v₀ : ℝ≥0 := ((2 : ℝ) * κ / W).toNNReal
    let ν : Measure (GridEdge K → ℝ) := Measure.pi fun (_x : GridEdge K) ↦ gaussianReal (0 : ℝ) v₀
    ∀ (_hv₀ : (↑v₀ : ℝ) ≤ (2 : ℝ) * G / W)
      (_hGauss : ∀ (x : ℝ), jGauss μ P (k ^ (20 : ℕ)) t σ (n k) x = jValue P ν (costField μ (k ^
          (20 : ℕ)) t) (fun (ξ : GridEdge K → ℝ) (i : ℤ) ↦ gridWalk ξ i) W (n k) x)
      (_hlg : ∀ (x : ℝ), |x| ≤ (1 : ℝ) →
          let W := scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t;
          have V_1 := fun (R : ℝ) (z : Config (1 : ℕ) × (GridEdge K → ℝ)) ↦ ⨅ (i : { i : ℤ // |(↑i
              : ℝ)| ≤ R * W }), costField μ (k ^ (20 : ℕ)) t z.1 (↑i : ℤ) - x * ((↑(↑i : ℤ) : ℝ) /
              W) + gridWalk z.2 (↑i : ℤ);
          Integrable (fun (ω : Config (1 : ℕ)) ↦ |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 :
          ℝ)) P ∧ ∫ (ω : Config (1 : ℕ)), |costField μ (k ^ (20 : ℕ)) t ω (0 : ℤ)| ^ (1 : ℝ) ∂P ≤
          V ∧ ∀ (R : ℝ), (1 : ℝ) ≤ R → Integrable (fun (z : Config (1 : ℕ) × (GridEdge K → ℝ)) ↦
          |V_1 R z| ^ (1 : ℝ)) (P.prod ν) ∧ ∫ (z : Config (1 : ℕ) × (GridEdge K → ℝ)), |V_1 R z| ^
          (1 : ℝ) ∂P.prod ν ≤ V ∧ ∀ (R' : ℝ), R ≤ R' → ∫ (z : Config (1 : ℕ) × (GridEdge K → ℝ)),
          |V_1 R' z - V_1 R z| ^ (1 : ℝ) ∂P.prod ν ≤ V * Real.exp (-(v * R ^ τ)) ∧ (P.prod ν : Set
          (Config (1 : ℕ) × (GridEdge K → ℝ)) → ℝ≥0∞) {z : Config (1 : ℕ) × (GridEdge K → ℝ) | V_1
          R' z < V_1 R z} ≤ ENNReal.ofReal (V * Real.exp (-(v * R ^ τ))))
      (_hrate : R k ^ (-(1 / 2 : ℝ)) ≤ n k ^ (-χ))
      (_hcmpAll : ∀ (x : ℝ), |x| ≤ (1 : ℝ) → |dualProfileH μ (k ^ (20 : ℕ)) t x - jGauss μ P (k ^
          (20 : ℕ)) t σ (n k) x| ≤ E * n k ^ (-χ)),
    ∃ (κ : ℝ), c ≤ κ ∧ κ ≤ C ∧ ∀ (x : ℝ), |x| ≤ (1 : ℝ) → |dualProfileH μ (k ^ (20 : ℕ)) t x -
        jGauss μ P (k ^ (20 : ℕ)) t (√((2 : ℝ) * κ)) ((↑k : ℝ) ^ (20 : ℕ)) x| ≤ C * ((↑k : ℝ) ^
        (20 : ℕ)) ^ (-χ) := by
  intro β hβ hβ₁ χ hχβ hχζ n R E hE R₀ hR₀ hR₀err c C k₀ k hk t ht hkall hR₄ hnR₀ hn₁ hWlim herr₀
    htailP htailG hk₂ hkR hn hnNat hN₁ Q W hW hQ hW₀ hR₁ hRn hR₈ hR₈n hRₙ hR₄W hW₁ κ hκ hκG hcomp
      K K' hK₁ hK' σ v₀ ν hv₀ hGauss hlg hrate hcmpAll
  have hκlo : c ≤ κ := by
    exact dualProfileH_sub_jGauss_of_useful_of_inputs_core_h F hU P hP μ ζ a₀ G ha₀ ha₀' hG kG J
      hJ kJ hmatch b B η H hH kB hprofile cw _ hcw kW hwidth U u θ hU₀ kU hlocP V v τ hV kV hlocG
      A hA hroundG c₁ B₁ hc₁ hB₁ N₁ hpositive hβ hβ₁ hχβ hχζ R₀ hR₀ hR₀err k₀ k hk t ht hkall hR₄
      hnR₀ hn₁ hWlim herr₀ htailP htailG hk₂ hkR hn hnNat hN₁ hW hQ hW₀ hR₁ hRn hR₈ hR₈n hRₙ hR₄W
      hW₁ κ hκ hκG hcomp hK₁ hK' hv₀ hGauss hlg hrate hcmpAll
  refine ⟨κ, hκlo, hκG.trans (le_add_of_nonneg_left hE.le), fun x hx => (hcmpAll x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG.le)
    (Real.rpow_nonneg (zero_le_one.trans hn) _)

/-- The proof of `dualProfileH_sub_jGauss_of_useful_of_inputs`, stated with names for its long
hypotheses. -/
private theorem dualProfileH_sub_jGauss_of_useful_of_inputs_core
    (h_minima_gauss_compare_of_useful : MinimaGaussCompareOfUsefulInput)
    (h_dualProfileH_sub_jProfileAvg_of_useful : DualProfileHSubJProfileAvgOfUsefulInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ χ c C : ℝ, 0 < χ ∧ 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∃ κ : ℝ, c ≤ κ ∧ κ ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 →
        |dualProfileH μ (k ^ 20) t x -
            jGauss μ P (k ^ 20) t (Real.sqrt (2 * κ)) ((k : ℝ) ^ 20) x| ≤
          C * ((k : ℝ) ^ 20) ^ (-χ) := by
  obtain ⟨ζ, a₀, G, hζ, hζ', ha₀, ha₀', hG, kG, hgauss⟩ :=
    h_minima_gauss_compare_of_useful F hU P hP μ hμ
  obtain ⟨J, hJ, kJ, hmatch⟩ := h_dualProfileH_sub_jProfileAvg_of_useful F hU P hP μ hμ ζ hζ hζ'
  obtain ⟨b, B, η, H, hb, hB, hη, hH, kB, hprofile⟩ := bm_profile_data_of_useful F hU P hP μ hμ
  obtain ⟨cw, _, hcw, _, kW, hwidth⟩ := resp_units_of_useful F hU P hP μ hμ
  obtain ⟨U, u, θ, hU₀, hu, hθ, kU, hlocP⟩ :=
    costField_localize_of_useful F hU P hP μ hμ B b η hB hb hη 1 le_rfl
  obtain ⟨V, v, τ, hV, hv, hτ, kV, hlocG⟩ :=
    costField_localize_of_useful F hU P hP μ hμ 4 (1 / (8 * G)) 2
      (by norm_num) (by positivity) (by norm_num) 1 le_rfl
  obtain ⟨A, hA, hroundG⟩ := bm_gaussian_rounded_moment
  obtain ⟨c₁, B₁, hc₁, hB₁, N₁, hpositive⟩ := bm_positive_comparison F hU P hP μ hμ
  let β := a₀ / 20
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ₁ : β ≤ 1 / 200 := by dsimp only [β]; linarith only [ha₀']
  let χ := min (β / 16) (ζ / 2)
  have hχ : 0 < χ := lt_min (by positivity) (by positivity)
  have hχβ : χ ≤ β / 16 := min_le_left _ _
  have hχζ : χ ≤ ζ / 2 := min_le_right _ _
  let n (k : ℕ) := (k : ℝ) ^ 20
  let R (k : ℕ) := n k ^ (β / 8)
  have hRtop : Tendsto R atTop atTop := bm_rpow_twentieth_atTop (by positivity)
  have hntop : Tendsto n atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 20 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hWtop := bm_rpow_twentieth_atTop (show 0 < 1 / 2 - β / 2 by linarith only [hβ₁])
  have hneg : Tendsto (fun k : ℕ => n k ^ (-χ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hχ).comp hntop
  let E := 2 * J + U + V + H * (8 : ℝ) ^ (1 / 4 : ℝ) + G + A * (4 * G) ^ (1 / 2 : ℝ)
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨R₀, hR₀, hR₀err⟩ := bm_large_window_for_error V hv hτ hc₁
  let c := (c₁ / (2 * B₁)) ^ 2 / R₀
  let C := E + G
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hlarge := bm_eventual_parameters hRtop hntop hWtop hneg hc₁ hu hθ hv hτ E
    (max 2 (max kG (max kJ (max kB (max kW (max kU kV)))))) R₀ N₁ cw
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hlarge
  refine ⟨χ, c, C, hχ, hc, hC, k₀, fun k hk t ht => ?_⟩
  obtain ⟨hkall, hR₄, hnR₀, hn₁, hWlim, herr₀, htailP, htailG⟩ := hk₀ k hk
  have hk₂ : 2 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
  have hn : 1 ≤ n k := one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hkR)
  have hnNat : 2 ≤ k ^ 20 := by
    exact hk₂.trans (Nat.le_self_pow (by norm_num : 20 ≠ 0) k)
  have hN₁ : N₁ ≤ k ^ 20 := by
    change (N₁ : ℝ) ≤ (k : ℝ) ^ 20 at hn₁
    exact_mod_cast hn₁
  let Q := scaleR μ (n k) t
  let W := scaleW μ (n k) t
  have hW : W = Q ^ 2 := rfl
  have hQ : 0 < Q := by
    exact (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hn) t).1
  have hW₀ : 0 < W := by rw [hW]; positivity
  obtain ⟨hR₁, hRn, hR₈, hR₈n, hRₙ⟩ := bm_window_power_bounds hn hβ hβ₁
  have hR₄W : (R k) ^ 4 ≤ W := by
    rw [hRn, show β / 8 * (↑(4 : ℕ) : ℝ) = β / 2 by norm_num; ring]
    exact bm_width_power_lower hn hcw hWlim (hwidth k (by omega) t ht).2.2.1
  have hW₁ : 1 ≤ W := (one_le_pow₀ hR₁).trans hR₄W
  obtain ⟨κ, hκ, hκG, hcomp⟩ := hgauss k (by omega) t ht
  let K := ⌈n k * W⌉₊
  let K' := ⌈n k ^ β * W⌉₊
  have hK₁ : 1 ≤ K := Nat.one_le_ceil_iff.mpr (by positivity)
  have hK' : K' ≤ K := Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right (hR₈ ▸ hR₈n) hW₀.le)
  let σ := Real.sqrt (2 * κ)
  let v₀ := Real.toNNReal (2 * κ / W)
  let ν := Measure.pi fun _ : GridEdge K => gaussianReal 0 v₀
  have hv₀ : (v₀ : ℝ) ≤ 2 * G / W := by
    rw [show (v₀ : ℝ) = 2 * κ / W from Real.coe_toNNReal _ (by positivity)]
    gcongr
  have hGauss (x : ℝ) :
      jGauss μ P (k ^ 20) t σ (n k) x =
        jValue P ν (costField μ (k ^ 20) t) (fun ξ i => gridWalk ξ i) W (n k) x := by
    exact bm_jGauss_unfold μ P _ t κ (n k) x W hκ (by rw [Nat.cast_pow])
  have hlg (x : ℝ) (hx : |x| ≤ 1) :=
    hlocG k (by omega) t ht ν (fun ξ i => gridWalk ξ i) measurable_gridWalk bm_gridWalk_zero
      (fun w hw z hz => bm_gaussian_window_tail hK₁ hW₁ hG v₀ hv₀ w z hw hz)
      x (hx.trans (by norm_num))
  have hrate : (R k) ^ (-(1 / 2 : ℝ)) ≤ n k ^ (-χ) := by
    rw [show (R k) ^ (-(1 / 2 : ℝ)) = n k ^ (-(β / 16)) by
      dsimp [R]; rw [← Real.rpow_mul (zero_le_one.trans hn)]; congr 1; ring]
    exact Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hχβ)
  have hcmpAll (x : ℝ) (hx : |x| ≤ 1) :
      |dualProfileH μ (k ^ 20) t x - jGauss μ P (k ^ 20) t σ (n k) x| ≤ E * n k ^ (-χ) := by
    have hVtr := (hlg x hx).2.2
    have hGtr := bm_jValue_truncate P ν (costField μ (k ^ 20) t) (fun ξ i => gridWalk ξ i)
      W (R k) (n k) x ⟨(hVtr _ hR₁).1, (hVtr _ hn).1, ((hVtr _ hR₁).2.2 _ hRₙ).1⟩
      (bm_cost_measurable μ _ t) measurable_gridWalk
    obtain ⟨j, y, r, hd, hd₂, hd₁, hj, hjc, hr, hy, hy₂, hgap, hround⟩ :=
      bm_coarse_window hR₄ hR₄W
    let d := ⌈W / (R k) ^ 4⌉
    let I := {i : ℤ // |(i : ℝ)| ≤ R k * W}
    let : Finite I := bm_finite_height_window _
    let : Nonempty I := ⟨⟨0, by simp only [Int.cast_zero, abs_zero]; positivity⟩⟩
    let : NeZero j := ⟨hj.ne'⟩
    have hexp : -a₀ ≤ -(β / 2) := by dsimp only [β]; linarith only [ha₀]
    have hsep : n k ^ (-a₀) * W ≤ (d : ℝ) := by
      apply le_trans _ hd₁
      rw [hRn, show β / 8 * (↑(4 : ℕ) : ℝ) = β / 2 by norm_num; ring,
        ← mul_one_div, one_div, ← Real.rpow_neg (zero_le_one.trans hn)]
      rw [mul_comm W]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn hexp) hW₀.le
    have hy' (l : Fin j) : |(y l : ℝ)| ≤ n k ^ β * W := by
      rw [← hR₈]
      exact (le_add_of_nonneg_right (by exact_mod_cast hd.le)).trans (hy₂ l)
    have hyK (l : Fin j) : |y l| ≤ (K' : ℤ) := by exact_mod_cast (hy' l).trans (Nat.le_ceil _)
    have hyKd (l : Fin j) : |y l| + (d.toNat : ℤ) ≤ K := by
      rw [Int.toNat_of_nonneg hd.le]
      exact_mod_cast (hy₂ l).trans ((mul_le_mul_of_nonneg_right hR₈n hW₀.le).trans (Nat.le_ceil _))
    obtain ⟨D₂, hD₂, hD₂pt, hD₂I⟩ := hroundG v₀ y hyKd
    have hdR : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd.le
    have rates := bm_rounding_rates hR₄ hQ hW (by exact_mod_cast hd.le) hd₂
      (by positivity : 0 ≤ (j : ℝ)) hjc hG.le v₀.coe_nonneg hv₀
    rw [hdR] at hD₂I
    let M := respLayers ζ k
    have hM : 0 < M := Nat.ceil_pos.mpr (by positivity)
    have havg : |jProfileAvg μ P ζ k t (n k) x - jGauss μ P (k ^ 20) t σ (n k) x| ≤
        (U + V + H * (8 : ℝ) ^ (1 / 4 : ℝ) + G + A * (4 * G) ^ (1 / 2 : ℝ)) * n k ^ (-χ) := by
      unfold jProfileAvg
      apply bm_abs_layer_average_le hM
      intro m hm
      obtain ⟨hm₀, hm₁⟩ := Finset.mem_Ico.mp hm
      have hm₂ : 2 ≤ m * k ^ 19 := by
        exact (hk₂.trans (Nat.le_self_pow (by norm_num : 19 ≠ 0) k)).trans
          (Nat.le_mul_of_pos_left _ (hM.trans_le hm₀))
      let Fp := profileProcess μ k m t x
      obtain ⟨hFp, htFp, hrFp⟩ := hprofile k (by omega) (by omega) t ht x hx m hm₂
      have hVtp := (hlocP k (by omega) t ht P Fp
        (bm_measurable_profileProcess μ k m t x (by omega)) (fun ω => by simp [Fp, profileProcess])
        (fun w hw z hz => htFp w z hw hz) x (hx.trans (by norm_num))).2.2
      have hPtr := bm_jValue_truncate P P (costField μ (k ^ 20) t) Fp W (R k) (n k) x
        ⟨(hVtp _ hR₁).1, (hVtp _ hn).1, ((hVtp _ hR₁).2.2 _ hRₙ).1⟩
        (bm_cost_measurable μ _ t) (bm_measurable_profileProcess μ k m t x (by omega))
      obtain ⟨D₁, hD₁, hD₁pt, hD₁I⟩ := hrFp I Subtype.val (y ∘ r) (R k * W + d) d
        (by positivity) (by exact_mod_cast hd)
        (fun i => i.property.trans (le_add_of_nonneg_right (by exact_mod_cast hd.le)))
        (fun i => hy (r i)) hround
      have hh := bm_rounded_comparison F hU P hP μ k m hnNat t x hκ (zero_le_one.trans hR₁)
        hQ K K' j hK' hj y hyK r hr ((mul_le_mul_of_nonneg_right hRₙ hW₀.le).trans (Nat.le_ceil _))
        (ε := G * n k ^ (-β))
        (fun u' => (hcomp m hm₀ hm₁ x hx j (hR₈ ▸ hjc) y hy'
          (fun l l' h => hsep.trans (hgap l l' h)) u' _ (Or.inr rfl)).2)
        D₁ D₂ hD₁ hD₂ hFp hD₁pt
        (fun ξ i => hD₂pt ξ (r i) i (by rw [Int.toNat_of_nonneg hd.le]; exact_mod_cast hround i))
      rw [hGauss x]
      have hχβ' : χ ≤ β := by linarith only [hχβ, hβ]
      have hε := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hχβ')
      have hP' := hPtr.trans (mul_le_mul_of_nonneg_left (htailP.trans hrate) hU₀.le)
      have hG' := hGtr.trans (mul_le_mul_of_nonneg_left (htailG.trans hrate) hV.le)
      have hrP : (∫ ω, D₁ ω ∂P) ≤ H * (8 : ℝ) ^ (1 / 4 : ℝ) * n k ^ (-χ) :=
        hD₁I.trans (by
          rw [mul_assoc, mul_div_assoc]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (rates.1.trans
            (mul_le_mul_of_nonneg_left hrate (by positivity))) hH.le)
      have hrG : (∫ ξ, D₂ ξ ∂ν) ≤ A * (4 * G) ^ (1 / 2 : ℝ) * n k ^ (-χ) :=
        hD₂I.trans (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (rates.2.trans
            (mul_le_mul_of_nonneg_left hrate (by positivity))) hA.le)
      change |jValue P P (costField μ (k ^ 20) t) Fp W (R k) x -
          jValue P ν (costField μ (k ^ 20) t) (fun ξ i => gridWalk ξ i) W (R k) x| ≤
        (∫ ω, D₁ ω ∂P) + G * n k ^ (-β) + (∫ ξ, D₂ ξ ∂ν) at hh
      change |jValue P P (costField μ (k ^ 20) t) Fp W (n k) x -
          jValue P ν (costField μ (k ^ 20) t) (fun ξ i => gridWalk ξ i) W (n k) x| ≤ _
      have hε' := mul_le_mul_of_nonneg_left hε hG.le
      have hmid := hh.trans (add_le_add (add_le_add hrP hε') hrG)
      have hchain := bm_abs_sub_four hP' hmid hG'
      exact hchain.trans_eq (by ring)
    have hχ₈ : χ ≤ (1 / 8 : ℝ) := by linarith only [hχβ, hβ₁]
    have hJ' := (hmatch k (by omega) t ht x hx).trans (mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hχζ))
        (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hχ₈))) hJ.le)
    have htri := abs_sub_le (dualProfileH μ (k ^ 20) t x) (jProfileAvg μ P ζ k t (n k) x)
      (jGauss μ P (k ^ 20) t σ (n k) x)
    dsimp [E]
    linarith only [hJ', htri, havg]
  exact dualProfileH_sub_jGauss_of_useful_of_inputs_core_part2 F hU P hP μ ζ a₀ G ha₀ ha₀' hG kG J
    hJ kJ hmatch b B η H hH kB hprofile cw _ hcw kW hwidth U u θ hU₀ kU hlocP V v τ hV kV hlocG A
    hA hroundG c₁ B₁ hc₁ hB₁ N₁ hpositive hβ hβ₁ hχβ hχζ hE R₀ hR₀ hR₀err k₀ k hk t ht hkall hR₄
    hnR₀ hn₁ hWlim herr₀ htailP htailG hk₂ hkR hn hnNat hN₁ hW hQ hW₀ hR₁ hRn hR₈ hR₈n hRₙ hR₄W
    hW₁ κ hκ hκG hcomp hK₁ hK' hv₀ hGauss hlg hrate hcmpAll

/-- j:BM with the published h:gauss and j:match results as inputs. -/
theorem dualProfileH_sub_jGauss_of_useful_of_inputs
    (h_minima_gauss_compare_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ,
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ l l' : Fin j, l < l' →
        ((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y l' : ℝ) - y l) →
      ∀ u : Fin j → ℝ, ∀ G : Config 1 → ℤ → ℝ,
      (G = fun ω y' => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal) ∨
        (G = fun ω y' => (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y' ω).toReal) →
      Integrable (fun ω => ⨅ l : Fin j, (u l + G ω (y l) - G ω 0)) P ∧
      |(∫ ω, ⨅ l : Fin j, (u l + G ω (y l) - G ω 0) ∂P) -
        ∫ ξ, ⨅ l : Fin j, (u l + gridWalk ξ (y l))
          ∂gaussIncrLaw (GridEdge ⌈((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t⌉₊)
            (Real.toNNReal (2 * κ))| ≤
        C * ((k : ℝ) ^ 20) ^ (-(a₀ / 20)) * scaleR μ ((k : ℝ) ^ 20) t)
    (h_dualProfileH_sub_jProfileAvg_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      |dualProfileH μ (k ^ 20) t x - jProfileAvg μ P ζ k t ((k : ℝ) ^ 20) x| ≤
        C * (((k : ℝ) ^ 20) ^ (-(ζ / 2)) + ((k : ℝ) ^ 20) ^ (-(1 / 8 : ℝ))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ χ c C : ℝ, 0 < χ ∧ 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∃ κ : ℝ, c ≤ κ ∧ κ ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 →
        |dualProfileH μ (k ^ 20) t x -
            jGauss μ P (k ^ 20) t (Real.sqrt (2 * κ)) ((k : ℝ) ^ 20) x| ≤
          C * ((k : ℝ) ^ 20) ^ (-χ) :=
  dualProfileH_sub_jGauss_of_useful_of_inputs_core h_minima_gauss_compare_of_useful
    h_dualProfileH_sub_jProfileAvg_of_useful F hU P hP μ hμ

end FPPCurvature
