/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.Abstract
public import LeanPool.LiYau.TheoremB
public import LeanPool.LiYau.TheoremBF
public import LeanPool.LiYau.PoincareA

/-!
# Proposition `compact-abstract`(b), Step 4 for large times

For `t ≥ 3t₀/4`, bounded Borel `f` with `√Γ(f) ∈ L¹` and an `L¹`-Poincaré inequality on `X`
(`∫|f - a| ≤ C_P ∫√Γ(f)`, Theorem `geometry`(d) with `p = 1` on a ball containing `X`):
`√Γ(P_t f) ≤ K C_P e^{-λ₁t} P_t√Γ(f)` a.e., `K = C/min p_{t₀/4}`.

Proof (paper, Step 4): Lemma `bounded-data`(b) (`TKernel.rep_const`, with `a`) gives
`√Γ(P_tf)(z) ≤ ∫|f - a| G_t(z,·)`; the decay `‖√Γ(p_t(y,·))‖_∞ ≤ Ce^{-λ₁t}`
(`KernelDecay`) bounds `G_t ≤ Ce^{-λ₁t}` a.e.; then the Poincaré inequality and
`p_t ≥ min p_{t₀/4}` (`GradientKernel.p_lower`, conservativeness from `moment`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X) [CompactSpace X]

/-- **Proposition `compact-abstract`(b)** for `t ≥ 3t₀/4` (Step 4). -/
theorem compact_abstract_b_large {A δ θ t0 lam C : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A 0 δ)
    (ht0 : 0 < t0) (hC : 0 ≤ C) (hdec : G.toGradientKernel.KernelDecay (3 * t0 / 4) lam C) :
    ∃ K, 0 ≤ K ∧ ∀ t, 3 * t0 / 4 ≤ t → ∀ f : X → ℝ, Measurable f → (∃ Mf, ∀ z, |f z| ≤ Mf) →
      Integrable (fun y => Real.sqrt (G.Γ f y)) G.μ → ∀ a CP : ℝ, 0 ≤ CP →
      ∫ y, |f y - a| ∂G.μ ≤ CP * ∫ y, Real.sqrt (G.Γ f y) ∂G.μ →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) z) ≤
        K * CP * Real.exp (-(lam * t)) * ∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have : IsFiniteMeasure G.μ := ⟨isCompact_univ.measure_lt_top⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, le_rfl, fun t _ f _ _ _ a CP _ _ => Eventually.of_forall fun z => isEmptyElim z⟩
  set s := t0 / 4 with hsdef
  have hs : 0 < s := by positivity
  have hcs : Continuous (fun q : X × X => G.p s q.1 q.2) :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((s, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨hs, mem_univ _⟩)
  obtain ⟨q1, -, hq1⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcs.continuousOn
  obtain ⟨q2, -, hq2⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcs.continuousOn
  set m := G.p s q1.1 q1.2 with hmdef
  have hm : 0 < m := G.pos s hs _ _
  have hmin : ∀ x y, m ≤ G.p s x y := fun x y => hq1 (mem_univ (x, y))
  have hmax : ∀ x y, G.p s x y ≤ G.p s q2.1 q2.2 := fun x y => hq2 (mem_univ (x, y))
  have hmass : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1 := fun t ht x =>
    (G.toGradientKernel.moment hA le_rfl hδ hLY ht x).1
  refine ⟨C / m, by positivity, ?_⟩
  intro t ht f hfm ⟨Mf, hMf⟩ hΓf a CP hCP hPI
  have htpos : 0 < t := by linarith
  set E := Real.exp (-(lam * t)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hCE : 0 ≤ C * E := mul_nonneg hC hE0
  have hrep := G.rep_const hA le_rfl hδ hθ hθ4 hθA hLY htpos (by simp) hfm hMf a
  -- `G_t ≤ C e^{-λ₁t}`
  have hGk : ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ, G.Gk t z y ≤ C * E := by
    have h1 : ∀ᵐ y ∂G.μ, ∀ᵐ z ∂G.μ, G.Gk t z y ≤ C * E := by
      filter_upwards [G.Gk_version t htpos] with y hy
      filter_upwards [hy, (hdec t ht y).2] with z e1 e2
      have hfun : (fun w => G.p t w y) = G.p t y := funext fun w => G.symm t w y
      rw [e1, hfun]; exact e2
    have hmeas : MeasurableSet {q : X × X | G.Gk t q.2 q.1 ≤ C * E} :=
      measurableSet_le ((G.Gk_meas t htpos).comp measurable_swap) measurable_const
    exact (Measure.ae_ae_comm hmeas).mp h1
  -- `p_t ≥ m` and `p_t ≤ M_t`
  have hlow : ∀ z y, m ≤ G.p t z y := fun z y =>
    G.toGradientKernel.p_lower hs (by linarith) hmin hmax hmass z y
  have hct : Continuous (fun q : X × X => G.p t q.1 q.2) :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((t, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨htpos, mem_univ _⟩)
  obtain ⟨q3, -, hq3⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hct.continuousOn
  have hpint : ∀ z, Integrable (fun y => G.p t z y * Real.sqrt (G.Γ f y)) G.μ := by
    intro z
    refine (hΓf.const_mul (G.p t q3.1 q3.2)).mono'
      ((G.toGradientKernel.p_cont htpos z).aestronglyMeasurable.mul hΓf.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.pos t htpos z y).le (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hq3 (mem_univ (z, y))) (Real.sqrt_nonneg _)
  have hfa : Integrable (fun y => |f y - a|) G.μ := by
    refine (integrable_const (Mf + |a|)).mono' (hfm.sub measurable_const).abs.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith [hMf y])
  filter_upwards [hrep, hGk] with z hz hzG
  have hstep1 : ∫ y, |f y - a| * G.Gk t z y ∂G.μ ≤ ∫ y, |f y - a| * (C * E) ∂G.μ := by
    by_cases hi : Integrable (fun y => |f y - a| * G.Gk t z y) G.μ
    · exact integral_mono_ae hi (hfa.mul_const _)
        (hzG.mono fun y hy => mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    · rw [integral_undef hi]
      exact integral_nonneg fun y => mul_nonneg (abs_nonneg _) hCE
  have hstep2 : ∫ y, Real.sqrt (G.Γ f y) ∂G.μ ≤
      (∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ) / m := by
    rw [le_div_iff₀ hm]
    have : ∫ y, m * Real.sqrt (G.Γ f y) ∂G.μ ≤ ∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ :=
      integral_mono (hΓf.const_mul m) (hpint z) fun y =>
        mul_le_mul_of_nonneg_right (hlow z y) (Real.sqrt_nonneg _)
    rw [integral_const_mul] at this
    linarith
  calc Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) z)
      ≤ ∫ y, |f y - a| * G.Gk t z y ∂G.μ := hz
    _ ≤ ∫ y, |f y - a| * (C * E) ∂G.μ := hstep1
    _ = C * E * ∫ y, |f y - a| ∂G.μ := by rw [integral_mul_const]; ring
    _ ≤ C * E * (CP * ∫ y, Real.sqrt (G.Γ f y) ∂G.μ) := mul_le_mul_of_nonneg_left hPI hCE
    _ ≤ C * E * (CP * ((∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ) / m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 hCP) hCE
    _ = C / m * CP * E * ∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ := by
        field_simp

end TKernel

namespace DKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : DKernel X) [CompactSpace X]
  [BorelSpace X]

/-- **Proposition `compact-abstract`(b)** for bounded `f ∈ 𝓕` with `√Γ(f) ∈ L¹` satisfying the
`L¹`-Poincaré inequality on `X` with constant `C_P`: for all `t > 0`,
`√Γ(P_tf) ≤ K e^{-λ₁t} P_t√Γ(f)` a.e. Small times `t < 3t₀/4`: Theorem B(b) with `Λ = 0`
(`theoremB_F`), and `e^{λ₁(3t₀/4 - t)} ≥ 1`; large times: `compact_abstract_b_large`. -/
theorem compact_abstract_b {A δ θ t0 lam C CP : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A 0 δ)
    (ht0 : 0 < t0) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hdec : G.toGradientKernel.KernelDecay (3 * t0 / 4) lam C) (hCP : 0 ≤ CP) :
    ∃ K, 0 ≤ K ∧ ∀ t > 0, ∀ f : X → ℝ, G.Fd f → (∃ Mf, ∀ z, |f z| ≤ Mf) →
      Integrable (fun y => Real.sqrt (G.Γ f y)) G.μ →
      (∃ a, ∫ y, |f y - a| ∂G.μ ≤ CP * ∫ y, Real.sqrt (G.Γ f y) ∂G.μ) →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) z) ≤
        K * Real.exp (-(lam * t)) * ∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ := by
  obtain ⟨K1, hK1, hlarge⟩ := G.toTKernel.compact_abstract_b_large hA hδ hθ hθ4 hθA hLY ht0 hC hdec
  set CB := TKernel.CB A δ θ with hCBdef
  have hCB : 0 ≤ CB := le_trans (by positivity) (le_max_left _ _)
  set K := max (CB * Real.exp (lam * (3 * t0 / 4))) (K1 * CP) with hKdef
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro t ht f hf hMf hΓf ⟨a, hPI⟩
  have hfm := (G.Fd_L2 f hf).1
  have hct : Continuous (fun q : X × X => G.p t q.1 q.2) :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((t, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨ht, mem_univ _⟩)
  have hI : ∀ z, 0 ≤ ∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ := fun z =>
    integral_nonneg fun y => mul_nonneg (G.pos t ht z y).le (Real.sqrt_nonneg _)
  have hE0 : 0 ≤ Real.exp (-(lam * t)) := (Real.exp_pos _).le
  rcases le_or_gt (3 * t0 / 4) t with htt | htt
  · filter_upwards [hlarge t htt f hfm hMf hΓf a CP hCP hPI] with z hz
    refine hz.trans ?_
    have : K1 * CP ≤ K := le_max_right _ _
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hE0 (hI z))
    nlinarith
  · rcases isEmpty_or_nonempty X with hX | hX
    · exact Eventually.of_forall fun z => isEmptyElim z
    obtain ⟨q3, -, hq3⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hct.continuousOn
    have hpint : ∀ z, Integrable (fun y => G.p t z y * Real.sqrt (G.Γ f y)) G.μ := by
      intro z
      refine (hΓf.const_mul (G.p t q3.1 q3.2)).mono'
        ((G.toGradientKernel.p_cont ht z).aestronglyMeasurable.mul hΓf.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.pos t ht z y).le (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hq3 (mem_univ (z, y))) (Real.sqrt_nonneg _)
    filter_upwards [G.theoremB_F hA le_rfl hδ hθ hθ4 hθA hLY ht hf] with z hz
    have e1 : ∫⁻ y, ENNReal.ofReal (G.p t z y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ =
        ENNReal.ofReal (∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hpint z)
        (Eventually.of_forall fun y => mul_nonneg (G.pos t ht z y).le (Real.sqrt_nonneg _))]
      exact lintegral_congr fun y => (ENNReal.ofReal_mul (G.pos t ht z y).le).symm
    rw [e1, show CB * Real.exp (CB * (0 * t)) = CB by simp, ← ENNReal.ofReal_mul hCB,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCB (hI z))] at hz
    refine hz.trans ?_
    have hexp : 1 ≤ Real.exp (lam * (3 * t0 / 4)) * Real.exp (-(lam * t)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have h1 : CB ≤ CB * Real.exp (lam * (3 * t0 / 4)) * Real.exp (-(lam * t)) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right hCB hexp
    have h2 : CB * Real.exp (lam * (3 * t0 / 4)) * Real.exp (-(lam * t)) ≤
        K * Real.exp (-(lam * t)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hE0
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (hI z)

/-- Theorem A(d) with `p = 1` on a ball containing the compact space `X`: a uniform
`L¹`-Poincaré inequality `∫|f - f_X| ≤ C_P ∫√Γ(f)` (under `LY(A, 0, δ)`). -/
lemma compact_poincare [Nonempty X] {A δ θ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A 0 δ) :
    ∃ CP, 0 ≤ CP ∧ ∀ f : X → ℝ, G.Fd f → (∃ Mf, ∀ z, |f z| ≤ Mf) →
      Integrable (fun y => Real.sqrt (G.Γ f y)) G.μ →
      ∃ a, ∫ y, |f y - a| ∂G.μ ≤ CP * ∫ y, Real.sqrt (G.Γ f y) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have : IsFiniteMeasure G.μ := ⟨isCompact_univ.measure_lt_top⟩
  set o : X := Classical.arbitrary X
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball o).1 (isCompact_univ (X := X)).isBounded
  have hr0 : 0 < r := by
    have := hr (mem_univ o)
    rw [mem_ball, dist_self] at this; exact this
  have hball : ball o r = univ := eq_univ_of_univ_subset hr
  have hm0 := m0_pos A δ
  have hc0 : 0 ≤ 8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * r := by positivity
  have hv1 := vg_pos (A := A) hδ hθ (12 * lam A δ) 3
  have hv2 := vg_pos (A := A) hδ hθ 2 4
  refine ⟨8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * r *
    (vg A δ θ (12 * lam A δ) 3 * vg A δ θ 2 4), by positivity, ?_⟩
  intro f hf ⟨Mf, hMf⟩ hΓf
  have hfm := (G.Fd_L2 f hf).1
  have hfi : Integrable f G.μ := (integrable_const Mf).mono' hfm.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hMf y)
  have h := G.toPoincareKernel.poincare_A hA le_rfl hδ hθ hθA hLY (o := o) hr0 (by simp) hfm
    (G.Floc_mono (subset_univ _) (G.Fd_Floc f hf)) hfi.integrableOn (le_refl (1 : ℝ))
  rw [hball, Measure.restrict_univ] at h
  simp only [ENNReal.rpow_one] at h
  refine ⟨⨍ y, f y ∂G.μ, ?_⟩
  set a := ⨍ y, f y ∂G.μ
  have hfa : Integrable (fun y => |f y - a|) G.μ := (hfi.sub (integrable_const a)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hfa (Eventually.of_forall fun y => abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hΓf
      (Eventually.of_forall fun y => Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul hv1.le, ← ENNReal.ofReal_mul hc0,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun y => Real.sqrt_nonneg _))] at h
  exact h

/-- **Proposition `compact-abstract`(b)** with the Poincaré constant from Theorem A(d): for all
`t > 0` and bounded `f ∈ 𝓕` with `√Γ(f) ∈ L¹`, `√Γ(P_tf) ≤ K e^{-λ₁t} P_t√Γ(f)` a.e. -/
theorem compact_abstract_b_all {A δ θ t0 lam C : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A 0 δ)
    (ht0 : 0 < t0) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hdec : G.toGradientKernel.KernelDecay (3 * t0 / 4) lam C) :
    ∃ K, 0 ≤ K ∧ ∀ t > 0, ∀ f : X → ℝ, G.Fd f → (∃ Mf, ∀ z, |f z| ≤ Mf) →
      Integrable (fun y => Real.sqrt (G.Γ f y)) G.μ →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) z) ≤
        K * Real.exp (-(lam * t)) * ∫ y, G.p t z y * Real.sqrt (G.Γ f y) ∂G.μ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, le_rfl, fun t _ f _ _ _ => Eventually.of_forall fun z => isEmptyElim z⟩
  obtain ⟨CP, hCP, hPI⟩ := G.compact_poincare hA hδ hθ hθA hLY
  obtain ⟨K, hK, hb⟩ := G.compact_abstract_b hA hδ hθ hθ4 hθA hLY ht0 hlam hC hdec hCP
  exact ⟨K, hK, fun t ht f hf hMf hΓf => hb t ht f hf hMf hΓf (hPI f hf hMf hΓf)⟩

end DKernel

end LiYau
