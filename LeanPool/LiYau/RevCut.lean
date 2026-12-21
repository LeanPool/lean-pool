/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SemigroupPI2

/-!
# Lemma `rev-cut`: cutoff functions with bounded Laplacian under (iii) (paper, Section 6.4,
  `sec:rev-iii`)

`CutKernel` adds the facts of the Γ-calculus and of the spectral theorem used in the paper:
* a fixed `C²` function `Θ : ℝ → [0,1]`, `Θ = 0` on `(-∞,1/4]`, `Θ = 1` on `[3/4,∞)`, with
  `|Θ'| ≤ a_Θ`, `|Θ''| ≤ b_Θ` (only these bounds enter, through `lap_comp`);
* `avg_dom`: `χ₀ = s⁻¹∫_s^{2s} P_vψ dv ∈ Dom(L)`, `Lχ₀ = (P_{2s}ψ - P_sψ)/s` (semigroup calculus);
  the theorem `lap_avg` gives `‖Lχ₀‖_∞ ≤ 2‖ψ‖_∞/s`;
* `grad_avg`: `Γ(χ₀) ≤ K` if `Γ(P_vψ) ≤ K` for `v ∈ [s,2s]` (convexity of `Γ`);
* `lap_comp`: chain rule, `L Θ(χ₀) = Θ'(χ₀)Lχ₀ + Θ''(χ₀)Γ(χ₀)`.

The paper's argument is proved: `ψ = (1 - 4 d(·,B(z,r/2))/r)₊`, the choice of `ε` with
`‖χ₀ - ψ‖_∞ ≤ 1/4` from Lemma `rev-SD`(c), and the support properties of `χ = Θ(χ₀)`.
`PIKernel`'s hypothesis `hcut` is then discharged: `CutKernel.semigroup_PI_iii` is
**Proposition `semigroup-PI`** under (iii).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal Interval

namespace LiYau


/-- `PIKernel` with the calculus for cutoff functions. -/
structure CutKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends PIKernel X where
  /-- The scalar function taking a smoothed indicator to a cutoff. -/
  Θ : ℝ → ℝ
  Θ_cont : Continuous Θ
  Θ_zero : ∀ u : ℝ, u ≤ 1 / 4 → Θ u = 0
  Θ_one : ∀ u : ℝ, 3 / 4 ≤ u → Θ u = 1
  Θ_range : ∀ u, 0 ≤ Θ u ∧ Θ u ≤ 1
  /-- The first-order coefficient in the Laplacian and energy chain-rule bounds. -/
  aΘ : ℝ
  /-- The second-order coefficient multiplying the energy in the Laplacian chain-rule bound. -/
  bΘ : ℝ
  aΘ_nonneg : 0 ≤ aΘ
  bΘ_nonneg : 0 ≤ bΘ
  /-- Semigroup calculus (spectral theorem): `χ₀ = s⁻¹∫_s^{2s} P_vψ dv ∈ Dom(L)` with
  `Lχ₀ = (P_{2s}ψ - P_sψ)/s`; hence `Lb χ₀ K` when `|(P_{2s}ψ - P_sψ)/s| ≤ K`. -/
  avg_dom : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ s > 0, ∀ K : ℝ,
    (∀ x, |(∫ y, p (2 * s) x y * ψ y ∂μ - ∫ y, p s x y * ψ y ∂μ) / s| ≤ K) →
    Lb (fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, p v x y * ψ y ∂μ) K
  /-- Γ-calculus: convexity of `Γ` along the average in time (Riemann sums in `𝓕`). -/
  grad_avg : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ M : ℝ, (∀ y, |ψ y| ≤ M) →
    ∀ s > 0, ∀ K : ℝ,
    (∀ v ∈ Icc s (2 * s), ∀ᵐ x ∂μ, Γ (fun x => ∫ y, p v x y * ψ y ∂μ) x ≤ K) →
    ∀ᵐ x ∂μ, Γ (fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, p v x y * ψ y ∂μ) x ≤ K
  /-- Chain rule for `Θ(χ₀)`. -/
  lap_comp : ∀ χ0 : X → ℝ, ∀ K1 K2 : ℝ, Lb χ0 K1 → (∀ᵐ x ∂μ, Γ χ0 x ≤ K2) →
    HasCompactSupport (fun x => Θ (χ0 x)) → Lb (fun x => Θ (χ0 x)) (aΘ * K1 + bΘ * K2)
  /-- Chain rule for `Γ`: `Γ(Θ(χ₀)) = Θ'(χ₀)²Γ(χ₀) ≤ a_Θ² Γ(χ₀)`. -/
  Γ_comp : ∀ χ0 : X → ℝ, ∀ K1 K2 : ℝ, Lb χ0 K1 → (∀ᵐ x ∂μ, Γ χ0 x ≤ K2) →
    ∀ᵐ x ∂μ, Γ (fun x => Θ (χ0 x)) x ≤ aΘ ^ 2 * K2

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X)

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- `(x,v) ↦ P_{max(s,v)} ψ(x)` is continuous for bounded Borel `ψ` with compact support. -/
theorem P_clamp_continuous {s : ℝ} (hs : 0 < s) {ψ : X → ℝ} (hψm : Measurable ψ) {M : ℝ}
    (hM : ∀ y, |ψ y| ≤ M) (hψc : HasCompactSupport ψ) :
    Continuous (uncurry fun (x : X) (v : ℝ) => ∫ y, G.p (max s v) x y * ψ y ∂G.μ) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hpos : ∀ v : ℝ, 0 < max s v := fun v => lt_of_lt_of_le hs (le_max_left _ _)
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  obtain ⟨x0, v0⟩ := q0
  set K := Icc s (max s (v0 + 1)) ×ˢ (closedBall x0 1 ×ˢ tsupport ψ) with hK
  have hKc : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).prod hψc)
  have hKsub : K ⊆ Ioi 0 ×ˢ univ := fun q hq => ⟨lt_of_lt_of_le hs hq.1.1, mem_univ _⟩
  obtain ⟨Cb, hCb⟩ := hKc.exists_bound_of_continuousOn (G.cont.mono hKsub)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x0)
  set F : X → ℝ := fun y => M * max Cb 0 * (tsupport ψ).indicator (fun _ => (1 : ℝ)) y with hF
  have hFi : Integrable F G.μ :=
    ((integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr
      (integrableOn_const hψc.measure_lt_top.ne)).const_mul _
  refine continuousAt_of_dominated (bound := F) ?_ ?_ hFi ?_
  · exact Eventually.of_forall fun q =>
      ((G.p_cont (hpos q.2) q.1).measurable.mul hψm).aestronglyMeasurable
  · have hn : closedBall x0 1 ×ˢ Ioo (v0 - 1) (v0 + 1) ∈ 𝓝 (x0, v0) :=
      prod_mem_nhds (closedBall_mem_nhds x0 one_pos) (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hn] with q hq
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ tsupport ψ
    · rw [hF]; simp only [indicator_of_mem hy, mul_one]
      have hmem : ((max s q.2, q.1, y) : ℝ × X × X) ∈ K :=
        ⟨⟨le_max_left _ _, max_le_max le_rfl hq.2.2.le⟩, hq.1, hy⟩
      have h1 : ‖G.p (max s q.2) q.1 y‖ ≤ max Cb 0 := (hCb _ hmem).trans (le_max_left _ _)
      rw [norm_mul, mul_comm M]
      exact mul_le_mul h1 (by rw [Real.norm_eq_abs]; exact hM y) (norm_nonneg _)
        (le_max_right _ _)
    · rw [hF]; simp only [indicator_of_notMem hy, mul_zero, image_eq_zero_of_notMem_tsupport hy,
        norm_zero, le_refl]
  · refine ae_of_all _ fun y => ?_
    have hc : Continuous fun q : X × ℝ => G.p (max s q.2) q.1 y :=
      G.cont.comp_continuous (by fun_prop : Continuous fun q : X × ℝ =>
        ((max s q.2, q.1, y) : ℝ × X × X)) fun q => ⟨hpos q.2, mem_univ _⟩
    exact (hc.continuousAt).mul continuousAt_const

end TKernel

/-- The constant `M₁ = 2 + Σ_j (j+3) b_{j+2}` of Lemma `rev-SD`(c), as a real number. -/
noncomputable def M1c (c Cw : ℝ) : ℝ :=
  (2 + ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2))).toReal

/-- `ε = 1/(512 (M₁² + 1))`. -/
noncomputable def epsCut (c Cw : ℝ) : ℝ := 1 / (512 * (M1c c Cw ^ 2 + 1))

/-- The Lipschitz plateau `ψ = (1 - 4 d(·,B(z,r/2))/r)₊`. -/
noncomputable def plateau {X : Type*} [MetricSpace X] (z : X) (r : ℝ) (x : X) : ℝ :=
  max 0 (1 - 4 * infDist x (ball z (r / 2)) / r)

section plateau

variable {X : Type*} [MetricSpace X] {z : X} {r : ℝ}

lemma plateau_range (hr : 0 < r) (x : X) : 0 ≤ plateau z r x ∧ plateau z r x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have : 0 ≤ 4 * infDist x (ball z (r / 2)) / r := by
    have := infDist_nonneg (x := x) (s := ball z (r / 2)); positivity
  linarith

lemma plateau_one (_hr : 0 < r) {x : X} (hx : x ∈ ball z (r / 2)) : plateau z r x = 1 := by
  rw [plateau, infDist_zero_of_mem hx]; simp

lemma plateau_zero (hr : 0 < r) {x : X} (hx : 3 * r / 4 ≤ dist x z) : plateau z r x = 0 := by
  have hne : (ball z (r / 2)).Nonempty := nonempty_ball.2 (by linarith)
  have h : r / 4 ≤ infDist x (ball z (r / 2)) := by
    refine (le_infDist hne).2 fun y hy => ?_
    have := dist_triangle x y z
    rw [mem_ball] at hy; linarith
  rw [plateau]
  refine max_eq_left ?_
  rw [sub_nonpos, le_div_iff₀ hr]; linarith

lemma plateau_lipschitz (hr : 0 < r) : LipschitzWith (4 / r).toNNReal (plateau z r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, plateau, plateau, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h1 := infDist_le_infDist_add_dist (x := x) (y := y) (s := ball z (r / 2))
  have h2 := infDist_le_infDist_add_dist (x := y) (y := x) (s := ball z (r / 2))
  rw [dist_comm y x] at h2
  rw [show 1 - 4 * infDist x (ball z (r / 2)) / r - (1 - 4 * infDist y (ball z (r / 2)) / r) =
    4 / r * (infDist y (ball z (r / 2)) - infDist x (ball z (r / 2))) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 / r)]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

lemma plateau_continuous (hr : 0 < r) : Continuous (plateau z r) :=
  (plateau_lipschitz hr).continuous

lemma plateau_hasCompactSupport [ProperSpace X] (hr : 0 < r) :
    HasCompactSupport (plateau z r) :=
  HasCompactSupport.intro (isCompact_closedBall z (3 * r / 4)) fun x hx => by
    rw [mem_closedBall, not_le] at hx; exact plateau_zero hr hx.le

end plateau

namespace CutKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : CutKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `‖Lχ₀‖_∞ ≤ 2‖ψ‖_∞/s` for `χ₀ = s⁻¹∫_s^{2s} P_vψ dv` (field `avg_dom` and `|P_vψ| ≤ ‖ψ‖_∞`). -/
theorem lap_avg (ψ : X → ℝ) (hc : Continuous ψ) (hcs : HasCompactSupport ψ) (M : ℝ)
    (hM : ∀ y, |ψ y| ≤ M) (s : ℝ) (hs : s > 0) :
    G.Lb (fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, G.p v x y * ψ y ∂G.μ) (2 * M / s) := by
  refine G.avg_dom ψ hc hcs s hs _ fun x => ?_
  have h1 := G.toTKernel.P_bound (by linarith : (0 : ℝ) < 2 * s) hM x
  have h2 := G.toTKernel.P_bound hs hM x
  rw [abs_div, abs_of_pos hs, div_le_div_iff_of_pos_right hs]
  calc |∫ y, G.p (2 * s) x y * ψ y ∂G.μ - ∫ y, G.p s x y * ψ y ∂G.μ|
      ≤ |∫ y, G.p (2 * s) x y * ψ y ∂G.μ| + |∫ y, G.p s x y * ψ y ∂G.μ| := abs_sub _ _
    _ ≤ 2 * M := by linarith

/-- The constant of Lemma `rev-cut`: `C_cut = (2 a_Θ + b_Θ C_w²)/ε`. -/
noncomputable def cutC (c Cw : ℝ) : ℝ := (2 * G.aΘ + G.bΘ * Cw ^ 2) / epsCut c Cw

/-- The gradient constant of Lemma `rev-cut`: `‖√Γ(χ)‖_∞² ≤ (a_Θ² C_w²/ε)/r²`. -/
noncomputable def cutΓ (c Cw : ℝ) : ℝ := G.aΘ ^ 2 * Cw ^ 2 / epsCut c Cw

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma cutC_nonneg (c Cw : ℝ) : 0 ≤ G.cutC c Cw := by
  have := G.aΘ_nonneg; have := G.bΘ_nonneg
  unfold cutC epsCut; positivity

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- A pointwise estimate on the time interval gives a continuous average of the plateau
and a cutoff supported in the ball of radius `3 * r / 4`. -/
theorem plateau_average_cutoff (z : X) {r s : ℝ} (hr : 0 < r) (hs0 : 0 < s)
    (hnear : ∀ x v, v ∈ Ioc s (2 * s) →
      |(∫ y, G.p v x y * plateau z r y ∂G.μ) - plateau z r x| ≤ 1 / 4) :
    let average := fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, G.p v x y * plateau z r y ∂G.μ
    let χ := fun x => G.Θ (average x)
    Continuous average ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall z (3 * r / 4) ∧
      (∀ x ∈ ball z (r / 2), χ x = 1) := by
  set ψ := plateau z r with hψ
  have hψc : Continuous ψ := plateau_continuous hr
  have hψm : Measurable ψ := hψc.measurable
  have hψcs : HasCompactSupport ψ := plateau_hasCompactSupport hr
  have hψb : ∀ y, |ψ y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (plateau_range hr y).1]; exact (plateau_range hr y).2
  -- the averaged function
  set χf : X → ℝ := fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, G.p v x y * ψ y ∂G.μ with hχf
  have hcl := G.toTKernel.P_clamp_continuous hs0 hψm hψb hψcs
  have hEq : ∀ x, χf x = 1 / s * ∫ v in s..(2 * s), ∫ y, G.p (max s v) x y * ψ y ∂G.μ := by
    intro x
    rw [hχf]; simp only
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith)] at hv
    simp only [max_eq_right hv.1]
  have hχc : Continuous χf := by
    have : χf = fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, G.p (max s v) x y * ψ y ∂G.μ :=
      funext hEq
    rw [this]
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcl s (2 * s))
  -- `‖χ₀ - ψ‖_∞ ≤ 1/4`
  have hclose : ∀ x, |χf x - ψ x| ≤ 1 / 4 := by
    intro x
    have hvc : Continuous fun v => ∫ y, G.p (max s v) x y * ψ y ∂G.μ :=
      hcl.comp (continuous_const.prodMk continuous_id)
    have e1 : χf x - ψ x =
        1 / s * ∫ v in s..(2 * s), (∫ y, G.p (max s v) x y * ψ y ∂G.μ - ψ x) := by
      rw [hEq, intervalIntegral.integral_sub (hvc.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring
    have hpt : ∀ v ∈ Ι s (2 * s), ‖∫ y, G.p (max s v) x y * ψ y ∂G.μ - ψ x‖ ≤ 1 / 4 := by
      intro v hv
      rw [uIoc_of_le (by linarith)] at hv
      rw [max_eq_right hv.1.le, Real.norm_eq_abs]
      exact hnear x v hv
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * s - s)] at hb
    calc 1 / s * |∫ v in s..(2 * s), (∫ y, G.p (max s v) x y * ψ y ∂G.μ - ψ x)|
        ≤ 1 / s * (1 / 4 * (2 * s - s)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 / 4 := by field_simp; ring
  -- the cutoff
  set χ : X → ℝ := fun x => G.Θ (χf x) with hχ
  have hzero : ∀ x, 3 * r / 4 ≤ dist x z → χ x = 0 := fun x hx => by
    have h1 := (abs_le.1 (hclose x)).2
    have h0 : ψ x = 0 := plateau_zero hr hx
    rw [h0] at h1
    exact G.Θ_zero _ (by linarith)
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall z (3 * r / 4)) fun x hx => by
      rw [mem_closedBall, not_le] at hx; exact hzero x hx.le
  have hsupp3 : tsupport χ ⊆ closedBall z (3 * r / 4) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra h
    rw [mem_closedBall, not_le] at h
    exact hx (hzero x h.le)
  have hone : ∀ x ∈ ball z (r / 2), χ x = 1 := fun x hx => by
    have h1 := (abs_le.1 (hclose x)).1
    have h0 : ψ x = 1 := plateau_one hr hx
    rw [h0] at h1
    exact G.Θ_one _ (by linarith)
  exact ⟨hχc, hcs, hsupp3, hone⟩

/-- **Lemma `rev-cut`**: under (iii), for `0 < r ≤ R₀` there is a continuous `χ` with
`0 ≤ χ ≤ 1`, `χ = 1` on `B(z,r/2)`, compact support in `B(z,r)` and `‖Lχ‖_∞ ≤ C_cut/r²`. -/
theorem rev_cut
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) (z : X) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R0) :
    ∃ χ : X → ℝ, Continuous χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ ball z (r / 2), χ x = 1) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ball z r ∧ G.Lb χ (G.cutC c Cw / r ^ 2) ∧
      tsupport χ ⊆ closedBall z (3 * r / 4) ∧ ∀ᵐ x ∂G.μ, G.Γ χ x ≤ G.cutΓ c Cw / r ^ 2 := by
  set ψ := plateau z r with hψ
  have hψc : Continuous ψ := plateau_continuous hr
  have hψm : Measurable ψ := hψc.measurable
  have hψcs : HasCompactSupport ψ := plateau_hasCompactSupport hr
  have hψb : ∀ y, |ψ y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (plateau_range hr y).1]; exact (plateau_range hr y).2
  set M1 := M1c c Cw with hM1
  have hM10 : 0 ≤ M1 := ENNReal.toReal_nonneg
  set ε := epsCut c Cw with hε
  have hεpos : 0 < ε := by rw [hε, epsCut]; positivity
  have hεM : ε * (512 * (M1 ^ 2 + 1)) = 1 := by
    rw [hε, epsCut, ← hM1, one_div, inv_mul_cancel₀ (by positivity)]
  have hε2 : ε ≤ 1 / 2 := by nlinarith [sq_nonneg M1]
  set s := ε * r ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have h2s : 2 * s ≤ R0 ^ 2 := by
    have : r ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ hr.le hrR 2
    nlinarith
  have hnear x v (hv : v ∈ Ioc s (2 * s)) :
      |(∫ y, G.p v x y * ψ y ∂G.μ) - ψ x| ≤ 1 / 4 := by
    have hv0 : 0 < v := hs0.trans hv.1
    have h := G.toCKernel.rev_lipschitz_iii hgeo hc hD hCw hwBE hR0 hv0
      (hv.2.trans h2s) x (plateau_lipschitz (z := z) hr) hψb
    rw [Real.coe_toNNReal _ (by positivity)] at h
    refine (show _ ≤ 4 / r * (Real.sqrt v * M1) from h).trans ?_
    have hx0 : 0 ≤ 4 / r * (Real.sqrt v * M1) := by positivity
    have hsq : (4 / r * (Real.sqrt v * M1)) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hv0.le, div_pow]
      have hv2 : v ≤ 2 * (ε * r ^ 2) := hv.2
      have : 4 ^ 2 / r ^ 2 * (v * M1 ^ 2) ≤ 4 ^ 2 / r ^ 2 * (2 * (ε * r ^ 2) * M1 ^ 2) := by
        gcongr
      calc 4 ^ 2 / r ^ 2 * (v * M1 ^ 2) ≤ 4 ^ 2 / r ^ 2 * (2 * (ε * r ^ 2) * M1 ^ 2) := this
        _ = 32 * (ε * M1 ^ 2) := by field_simp; ring
        _ ≤ (1 / 4) ^ 2 := by nlinarith
    nlinarith
  let χf : X → ℝ := fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, G.p v x y * ψ y ∂G.μ
  let χ : X → ℝ := fun x => G.Θ (χf x)
  obtain ⟨hχc, hcs, hsupp3, hone⟩ := G.plateau_average_cutoff z hr hs0 hnear
  have hsupp : tsupport χ ⊆ ball z r :=
    hsupp3.trans (closedBall_subset_ball (by linarith))
  -- the Laplacian bound
  have hL1 := G.lap_avg ψ hψc hψcs 1 hψb s hs0
  have hΓv : ∀ v ∈ Icc s (2 * s), ∀ᵐ x ∂G.μ,
      G.Γ (fun x => ∫ y, G.p v x y * ψ y ∂G.μ) x ≤ Cw ^ 2 / s := by
    intro v hv
    have hv0 : 0 < v := hs0.trans_le hv.1
    filter_upwards [hwBE v hv0 (hv.2.trans h2s) ψ hψm 1 hψb hψcs] with x hx
    rw [mul_one] at hx
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rw [Real.sq_sqrt (G.Γ_nonneg _ _), div_pow, Real.sq_sqrt hv0.le] at h2
    exact h2.trans (div_le_div_of_nonneg_left (sq_nonneg _) hs0 hv.1)
  have hG2 := G.grad_avg ψ hψc hψcs 1 hψb s hs0 _ hΓv
  have hcomp := G.lap_comp χf _ _ hL1 hG2 hcs
  have hconst : G.aΘ * (2 * 1 / s) + G.bΘ * (Cw ^ 2 / s) = G.cutC c Cw / r ^ 2 := by
    rw [cutC, ← hε, hs]; field_simp
  rw [hconst] at hcomp
  have hΓχ := G.Γ_comp χf _ _ hL1 hG2
  have hconstΓ : G.aΘ ^ 2 * (Cw ^ 2 / s) = G.cutΓ c Cw / r ^ 2 := by
    rw [cutΓ, ← hε, hs]; field_simp
  rw [hconstΓ] at hΓχ
  exact ⟨χ, G.Θ_cont.comp hχc, fun x => G.Θ_range _, hone, hcs, hsupp, hcomp, hsupp3, hΓχ⟩

variable [BorelSpace X]

/-- **Proposition `semigroup-PI`** under (iii): `(P_{R₀})`, with
`∫_B |f - f_B|² ≤ (32 √κ₀ r)² M D ∫_B Γ(f)` for `B = B(o,r)`, `r ≤ R₀`, `f ∈ 𝓕_loc(W)`,
`W ⊇ \bar B` open; `M`, `D` depend only on the doubling constant, `C_w` and `C_cut`. -/
theorem semigroup_PI_iii
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) (o : X) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R0)
    {W : Set X} (hW : IsOpen W) (hBW : closure (ball o r) ⊆ W)
    {f : X → ℝ} (hfF : G.Floc W f) (hfm : Measurable f) (hfi : IntegrableOn f (ball o r) G.μ) :
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂G.μ| ^ (2 : ℝ) ∂G.μ ≤
      ENNReal.ofReal (8 * (4 * Real.sqrt (PIKernel.κ0 Cw)) * r) ^ (2 : ℝ) *
        (ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * 3)) *
          ENNReal.ofReal (c * PIKernel.epsPI Cw (G.cutC c Cw) ^ (-Real.logb 2 c)) *
          ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * 4))) *
        ∫⁻ z in ball o r, ENNReal.ofReal (Real.sqrt (G.Γ f z)) ^ (2 : ℝ) ∂G.μ :=
  G.toPIKernel.semigroup_PI hgeo hc hD hCw hwBE hR0 (G.cutC_nonneg c Cw)
    (fun z ρ hρ hρR => by
      obtain ⟨χ, h1, h2, h3, h4, h5, h6, -, -⟩ := G.rev_cut hgeo hc hD hCw hwBE hR0 z ρ hρ hρR
      exact ⟨χ, h1, h2, h3, h4, h5, h6⟩) o hr hrR hW hBW hfF hfm hfi

end CutKernel

end LiYau
