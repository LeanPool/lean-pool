/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import LeanPool.LiYau.Interface

/-!
# The space-time Harnack inequality (paper, Lemma `Harnack-form`)

Let `I = (a, b)` with `0 ≤ a`, and let `f = log u` on `I × X` with `f` and `∂ₜ f = f'` jointly
continuous. Write `q(t,x) = δ f'(t,x) + Λ + A/t`. We prove that the slice Li–Yau inequality
  `Γ(f(t,·)) ≤ q(t,·)` a.e., for every `t ∈ I`,
is equivalent to the Harnack inequality, for `s < t` in `I`,
  `f(s,x) ≤ f(t,y) + (A/δ) log(t/s) + Λ(t-s)/δ + δ d(x,y)² / (4(t-s))`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The Harnack right-hand side, in logarithmic form. -/
noncomputable def harnackGap (A Λ δ s t D : ℝ) : ℝ :=
  A / δ * Real.log (t / s) + Λ * (t - s) / δ + δ * D ^ 2 / (4 * (t - s))

section Common

variable (f f' : ℝ → X → ℝ) {a b : ℝ}

omit [MeasurableSpace X] in
/-- Joint continuity of `f'` gives continuity in space of each slice. -/
lemma slice_continuous
    (hf' : ContinuousOn (fun p : ℝ × X => f' p.1 p.2) (Ioo a b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo a b) : Continuous (f' t) :=
  hf'.comp_continuous (Continuous.prodMk_right t) (fun _ => ⟨ht, mem_univ _⟩)

omit [MeasurableSpace X] in
lemma continuousAt_of_mem
    (hf' : ContinuousOn (fun p : ℝ × X => f' p.1 p.2) (Ioo a b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    ContinuousAt (fun p : ℝ × X => f' p.1 p.2) (t, x) :=
  hf'.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)

omit [MeasurableSpace X] in
/-- Uniform lower bound for time difference quotients: near `(r, w₀)`,
`f z w - f r w ≥ (f' r w₀ - ε)(z - r)` for `r < z`. -/
lemma time_increment_lower
    (hf' : ContinuousOn (fun p : ℝ × X => f' p.1 p.2) (Ioo a b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (f' t x) t)
    {r : ℝ} (hr : r ∈ Ioo a b) (w₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z, r < z → z < r + η → ∀ w, dist w w₀ < η →
      (f' r w₀ - ε) * (z - r) ≤ f z w - f r w := by
  obtain ⟨η₀, hη₀, hη⟩ := Metric.continuousAt_iff.mp (continuousAt_of_mem f' hf' hr w₀) ε hε
  refine ⟨min η₀ (b - r), lt_min hη₀ (by linarith [hr.2]), ?_⟩
  intro z hrz hz w hw
  have hzb : z < b := by linarith [min_le_right η₀ (b - r)]
  have hsub : Icc r z ⊆ Ioo a b := fun c hc => ⟨lt_of_lt_of_le hr.1 hc.1, lt_of_le_of_lt hc.2 hzb⟩
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => f s w) (fun s => f' s w) hrz
    (fun c hc => (hderiv c (hsub hc) w).continuousAt.continuousWithinAt)
    (fun c hc => hderiv c (hsub (Ioo_subset_Icc_self hc)) w)
  have hdist : dist (c, w) (r, w₀) < η₀ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ (lt_of_lt_of_le hw (min_le_left _ _))
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    linarith [hc.2, min_le_left η₀ (b - r)]
  have h1 := hη hdist
  rw [Real.dist_eq] at h1
  have h2 : f' r w₀ - ε < f' c w := by linarith [(abs_lt.mp h1).1]
  have hzr : 0 < z - r := by linarith
  rw [hcd] at h2
  rw [lt_div_iff₀ hzr] at h2
  linarith

end Common

/-! ## Li–Yau implies Harnack -/

section Forward

variable [SecondCountableTopology X] (E : EnergyStructure X)

omit [SecondCountableTopology X] in
theorem harnack_of_LY [GeodesicSpace X]
    {A Λ δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a)
    (f f' : ℝ → X → ℝ)
    (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo a b ×ˢ univ))
    (hf' : ContinuousOn (fun p : ℝ × X => f' p.1 p.2) (Ioo a b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hLY : ∀ t ∈ Ioo a b, E.Floc univ (f t) ∧
      ∀ᵐ y ∂E.μ, E.Γ (f t) y ≤ δ * f' t y + Λ + A / t)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t) (x y : X) :
    f s x ≤ f t y + harnackGap A Λ δ s t (dist x y) := by
  have := E.isOpenPosMeasure
  -- the function q
  set q : ℝ → X → ℝ := fun r w => δ * f' r w + Λ + A / r with hq
  have hpos : ∀ r ∈ Ioo a b, 0 < r := fun r hr => lt_of_le_of_lt ha hr.1
  have hqcont : ∀ r ∈ Ioo a b, Continuous (q r) := fun r hr =>
    ((continuous_const.mul (slice_continuous f' hf' hr)).add continuous_const).add continuous_const
  have hqnn : ∀ r ∈ Ioo a b, ∀ w, 0 ≤ q r w := by
    intro r hr w
    refine nonneg_of_ae_nonneg E.μ (hqcont r hr) ?_ w
    filter_upwards [(hLY r hr).2] with z hz
    exact le_trans (E.Γ_nonneg _ _) hz
  -- the curve
  obtain ⟨γ, hγ0, hγ1, hγL⟩ := GeodesicSpace.exists_curve x y
  set D := dist x y with hD
  set v := D / (t - s) with hv
  have hts : 0 < t - s := by linarith
  have hv0 : 0 ≤ v := div_nonneg dist_nonneg hts.le
  set c : ℝ → X := fun r => γ ((r - s) / (t - s)) with hc
  have hcL : ∀ r r', dist (c r) (c r') ≤ v * |r - r'| := by
    intro r r'
    calc dist (c r) (c r') ≤ D * |(r - s) / (t - s) - (r' - s) / (t - s)| := hγL _ _
      _ = v * |r - r'| := by
        have e : (r - s) / (t - s) - (r' - s) / (t - s) = (r - r') / (t - s) := by ring
        rw [e, abs_div, abs_of_pos hts, hv]; ring
  have hccont : Continuous c := by
    refine Metric.continuous_iff.mpr fun r ε hε => ⟨ε / (v + 1), by positivity, fun r' hr' => ?_⟩
    calc dist (c r') (c r) ≤ v * |r' - r| := hcL _ _
      _ ≤ v * (ε / (v + 1)) := by
          exact mul_le_mul_of_nonneg_left (le_of_lt (by rwa [← Real.dist_eq])) hv0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hcs : c s = x := by simp [hc, hγ0]
  have hct : c t = y := by
    simp only [hc]; rw [div_self (ne_of_gt hts)]; exact hγ1
  have hIcc : Icc s t ⊆ Ioo a b := fun r hr => ⟨lt_of_lt_of_le hs.1 hr.1, lt_of_le_of_lt hr.2 ht.2⟩
  -- φ and the barrier
  set φ : ℝ → ℝ := fun r => -f r (c r) with hφ
  set Bf : ℝ → ℝ := fun r =>
    -f s x + (Λ * (r - s) / δ + A / δ * (Real.log r - Real.log s) + δ * v ^ 2 * (r - s) / 4)
    with hBf
  set B' : ℝ → ℝ := fun r => Λ / δ + A / δ * r⁻¹ + δ * v ^ 2 / 4 with hB'
  have hφcont : ContinuousOn φ (Icc s t) := by
    have : ContinuousOn (fun r => f r (c r)) (Icc s t) :=
      hf.comp (continuous_id.prodMk hccont).continuousOn (fun r hr => ⟨hIcc hr, mem_univ _⟩)
    exact this.neg
  have hBderiv : ∀ r ∈ Ico s t, HasDerivAt Bf (B' r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (ne_of_gt (hpos r (hIcc (Ico_subset_Icc_self hr))))
    have h1 : HasDerivAt (fun r : ℝ => Λ * (r - s) / δ) (Λ / δ) r := by
      simpa using (((hasDerivAt_id r).sub_const s).const_mul Λ).div_const δ
    have h2 : HasDerivAt (fun r : ℝ => A / δ * (Real.log r - Real.log s)) (A / δ * r⁻¹) r := by
      simpa using ((Real.hasDerivAt_log hr0).sub_const (Real.log s)).const_mul (A / δ)
    have h3 : HasDerivAt (fun r : ℝ => δ * v ^ 2 * (r - s) / 4) (δ * v ^ 2 / 4) r := by
      simpa using (((hasDerivAt_id r).sub_const s).const_mul (δ * v ^ 2)).div_const 4
    exact ((h1.add h2).add h3).const_add (-f s x)
  have hBcont : ContinuousOn Bf (Icc s t) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt (hpos r (hIcc hr))
    have : ContinuousAt Bf r := by
      simp only [hBf]
      fun_prop (disch := exact hr0)
    exact this.continuousWithinAt
  -- the slope bound
  have hbound : ∀ r ∈ Ico s t, ∀ ρ, B' r < ρ → ∃ᶠ z in 𝓝[>] r, slope φ r z < ρ := by
    intro r hr ρ hρ
    have hrI : r ∈ Ioo a b := hIcc (Ico_subset_Icc_self hr)
    set ε := (ρ - B' r) / (2 * (v + 1)) with hε
    have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
    -- time increments
    obtain ⟨η, hη, hηb⟩ := time_increment_lower f f' hf' hderiv hrI (c r) hεpos
    -- space Lipschitz
    set Q := q r (c r)
    set k : NNReal := ⟨Real.sqrt Q + ε, by positivity⟩ with hk
    obtain ⟨V, hV, hVL⟩ := E.slope (U := univ) (f := f r) (q := q r) (x := c r) (k := k)
      isOpen_univ (hf.comp_continuous (Continuous.prodMk_right r)
        (fun _ => ⟨hrI, mem_univ _⟩)).continuousOn (hLY r hrI).1 (hqcont r hrI).continuousOn
      (by rw [Measure.restrict_univ]; exact (hLY r hrI).2) (mem_univ _)
      (by change Real.sqrt Q < Real.sqrt Q + ε; linarith)
    have hev : ∀ᶠ z in 𝓝[>] r, slope φ r z < ρ := by
      have hcV : ∀ᶠ z in 𝓝 r, c z ∈ V := hccont.continuousAt hV
      have hcB : ∀ᶠ z in 𝓝 r, dist (c z) (c r) < η :=
        hccont.continuousAt (Metric.ball_mem_nhds (c r) hη)
      have hIoo : ∀ᶠ z in 𝓝[>] r, z ∈ Ioo r (r + η) := Ioo_mem_nhdsGT (by linarith)
      filter_upwards [nhdsWithin_le_nhds hcV, nhdsWithin_le_nhds hcB, hIoo] with z hzV hzB hz
      have hzr : 0 < z - r := by linarith [hz.1]
      have hrV : c r ∈ V := mem_of_mem_nhds hV
      -- time part
      have ht1 := hηb z hz.1 hz.2 (c z) hzB
      -- space part
      have hs1 : |f r (c z) - f r (c r)| ≤ (Real.sqrt Q + ε) * dist (c z) (c r) := by
        have := hVL.dist_le_mul (c z) hzV (c r) hrV
        rwa [Real.dist_eq] at this
      have hs2 : dist (c z) (c r) ≤ v * (z - r) := by
        have := hcL z r; rwa [abs_of_pos hzr] at this
      have hs3 : f r (c r) - f r (c z) ≤ (Real.sqrt Q + ε) * (v * (z - r)) :=
        le_trans (le_trans (neg_le_abs _ |>.trans_eq' (by ring)) hs1)
          (mul_le_mul_of_nonneg_left hs2 (by positivity))
      -- the key algebraic inequality
      have hQnn : 0 ≤ Q := hqnn r hrI (c r)
      have hsq := Real.sq_sqrt hQnn
      have hf'eq : f' r (c r) = (Q - Λ - A / r) / δ := by
        simp only [Q, hq]; field_simp; ring
      have hkey : -f' r (c r) + v * Real.sqrt Q ≤ B' r := by
        have hsqid : (Real.sqrt Q - δ * v / 2) ^ 2 =
            Q - δ * v * Real.sqrt Q + δ ^ 2 * v ^ 2 / 4 := by
          linear_combination hsq
        have h1 : 0 ≤ (Real.sqrt Q - δ * v / 2) ^ 2 / δ := by positivity
        have h3 : B' r - (-f' r (c r) + v * Real.sqrt Q) =
            (Real.sqrt Q - δ * v / 2) ^ 2 / δ := by
          rw [hsqid, hf'eq]
          simp only [hB']
          have hr0 : r ≠ 0 := ne_of_gt (hpos r hrI)
          field_simp
          ring
        linarith
      -- conclude
      have hslope : slope φ r z =
          (-(f z (c z) - f r (c z)) - (f r (c z) - f r (c r))) / (z - r) := by
        simp only [slope_def_field, hφ]; ring_nf
      rw [hslope, div_lt_iff₀ hzr]
      have hρ' : ρ = B' r + 2 * (v + 1) * ε := by
        simp only [hε]; field_simp; ring
      nlinarith [hkey, ht1, hs3, hεpos, hv0, hzr]
    exact hev.frequently
  -- comparison
  have hcomp := image_le_of_liminf_slope_right_le_deriv_boundary hφcont
    (by simp [hφ, hBf, hcs]) hBcont (fun r hr => (hBderiv r hr).hasDerivWithinAt) hbound
    (right_mem_Icc.mpr hst.le)
  simp only [hφ, hBf, hct] at hcomp
  have hlog : Real.log (t / s) = Real.log t - Real.log s :=
    Real.log_div (ne_of_gt (hpos t ht)) (ne_of_gt (hpos s hs))
  have hvD : δ * v ^ 2 * (t - s) / 4 = δ * D ^ 2 / (4 * (t - s)) := by
    simp only [hv]; field_simp
  unfold harnackGap
  rw [hlog, ← hvD]
  linarith

end Forward

end LiYau
