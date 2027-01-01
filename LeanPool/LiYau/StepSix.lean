/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ThmCUniform

/-!
# Proposition `local-poisson`, Step 6 (large radii); Theorem C on bounded spaces

* `IIKernel.ae_of_local`: an a.e. bound holding near every point of a set holds a.e. on it;
* `IIKernel.PE_extend`: (PE) up to `r₀` with constant `C` gives (PE) up to `k r₀` with constant
  `k C` (`k ≥ 2`; apply (PE) on the balls `B(z', r/k)`, `z' ∈ B(z, r)`); this is the case
  `D/16 < r ≤ D` of Step 6;
* `IICKernel` (field `poisson_dom`: bounded weak solutions on a compact `X` lie in `Dom(L)`);
  `IICKernel.poisson_sg`: on a compact space, `‖P_Tf - f‖_∞ ≤
    T‖Lf‖_∞` for weak solutions of `Lf = g` on
  `X` (paper: "the weak equation on `X` shows that `f ∈ Dom(L)`");
* `IICKernel.cons_of_compact`: `P_t1 = 1` everywhere on a compact space (from `sturm`,
  `Ph_continuous` and full support);
* `IICKernel.osc_bound`: the Doeblin argument of Step 6: if `p_T ≥ ν`, then
  `ess osc f ≤ 2T‖g‖_∞/(ν μ(X))`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace IIKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  {scope : PoissonScope} (G : IIKernel X scope)

omit [OpensMeasurableSpace X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] in
/-- Local-to-global for a.e. statements (second countability). -/
theorem ae_of_local {U : Set X} {P : X → Prop}
    (h : ∀ x ∈ U, ∃ ρ > 0, ∀ᵐ y ∂G.μ, y ∈ ball x ρ → P y) : ∀ᵐ y ∂G.μ, y ∈ U → P y := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxU : x ∈ U := by
    by_contra hn; exact hx fun h => absurd h hn
  obtain ⟨ρ, hρ, hρP⟩ := h x hxU
  refine ⟨_ ∩ ball x ρ, inter_mem_nhdsWithin _ (ball_mem_nhds x hρ), ?_⟩
  rw [ae_iff] at hρP
  refine measure_mono_null (fun z hz => ?_) hρP
  simp only [mem_inter_iff, mem_ofPred_eq] at hz ⊢
  exact fun hP => hz.1 fun _ => hP hz.2

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X]
  [GeodesicSpace X] [BorelSpace X] in
/-- (PE) with a larger constant. -/
theorem PE_mono_const {r0 C C' : ℝ} (hPE : G.S.PE r0 C) (hCC : C ≤ C') : G.S.PE r0 C' := by
  intro z r hr hrr f g M M' hP hM hM'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self (by linarith)))
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' z (mem_ball_self (by linarith)))
  filter_upwards [hPE z r hr hrr f g M M' hP hM hM'] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_right hCC (by positivity))

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X]
  [GeodesicSpace X] [BorelSpace X] in
/-- (PE) on a smaller range of radii. -/
theorem PE_mono_radius {r0 r1 C : ℝ} (hPE : G.S.PE r0 C) (h : r1 ≤ r0) : G.S.PE r1 C :=
  fun z r hr hrr => hPE z r hr (hrr.trans h)

omit [ProperSpace X] [GeodesicSpace X] [BorelSpace X] in
/-- **Step 6 of Proposition `local-poisson`, intermediate radii**: (PE) up to `r₀` with constant
`C` gives (PE) up to `k r₀` with constant `k C`, for `k ≥ 2`. -/
theorem PE_extend {r0 C k : ℝ} (hC : 0 ≤ C) (hk : 2 ≤ k) (hPE : G.S.PE r0 C) :
    G.S.PE (k * r0) (k * C) := by
  intro z r hr hrr f g M M' hP hM hM'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self (by linarith)))
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' z (mem_ball_self (by linarith)))
  have hk0 : 0 < k := by linarith
  set ρ := r / k with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr0 : ρ ≤ r0 := by rw [hρ, div_le_iff₀ hk0]; linarith [mul_comm k r0]
  have hρr : 2 * ρ ≤ r := by rw [hρ, ← mul_div_assoc, div_le_iff₀ hk0]; nlinarith
  have e2 : ρ * M' ≤ k * (r * M') := by
    rw [hρ, div_mul_eq_mul_div, div_le_iff₀ hk0]
    have hkk : 0 ≤ k * k - 1 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hr.le hM'0) hkk]
  have hb : C * (M / ρ + ρ * M') ≤ k * C * (M / r + r * M') := by
    have e1 : M / ρ = k * (M / r) := by rw [hρ]; field_simp
    rw [e1]
    calc C * (k * (M / r) + ρ * M') = k * C * (M / r) + C * (ρ * M') := by ring
      _ ≤ k * C * (M / r) + C * (k * (r * M')) := by
          linarith [mul_le_mul_of_nonneg_left e2 hC]
      _ = k * C * (M / r + r * M') := by ring
  rw [ae_restrict_iff' measurableSet_ball, G.S_μ]
  refine G.ae_of_local fun x hx => ⟨ρ, hρ0, ?_⟩
  have hsub : ball x (2 * ρ) ⊆ ball z (2 * r) := by
    intro y hy; rw [mem_ball] at hy hx ⊢; linarith [dist_triangle y x z]
  have h := hPE x ρ hρ0 hρr0 f g M M' (G.Poisson_mono _ _ _ _ hP isOpen_ball hsub)
    (fun y hy => hM y (hsub hy)) (fun y hy => hM' y (hsub hy))
  rw [ae_restrict_iff' measurableSet_ball, G.S_μ] at h
  filter_upwards [h] with y hy hyx
  exact (hy hyx).trans hb

end IIKernel

/-- `IIKernel` with the two facts of Step 6 of Proposition `local-poisson` on a compact space. -/
structure IICKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    (scope : PoissonScope := .borel) extends IIKernel X scope where
  /-- On a compact space, a bounded weak solution of `Lf = g` on `X` lies in `Dom(L)`
  (`1 ∈ 𝓕`, `𝓕_loc(X) = 𝓕`, and the weak equation holds against all of `𝓕`). -/
  poisson_dom : IsCompact (univ : Set X) → ∀ (f g : X → ℝ) (M M' : ℝ), S.Poisson univ f g →
    (∀ y, |f y| ≤ M) → (∀ y, |g y| ≤ M') → LDom f g

namespace IICKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  {scope : PoissonScope} (G : IICKernel X scope)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X]
  [GeodesicSpace X] [BorelSpace X] in
/-- On a compact space, `‖P_Tf - f‖_∞ ≤ T‖g‖_∞` for a bounded weak solution of `Lf = g` on `X`
(`poisson_dom`, `ftc`, and `|P_sg| ≤ ‖g‖_∞`). -/
theorem poisson_sg (hK : IsCompact (univ : Set X)) (f g : X → ℝ) (M M' : ℝ)
    (hP : G.S.Poisson univ f g) (hM : ∀ y, |f y| ≤ M) (hM' : ∀ y, |g y| ≤ M') (T : ℝ)
    (hT : 0 < T) :
    ∀ᵐ x ∂G.μ, |∫ y, G.p T x y * f y ∂G.μ - f x| ≤ T * M' := by
  filter_upwards [G.ftc f g (G.poisson_dom hK f g M M' hP hM hM') T hT] with x hx
  have e : ∫ y, G.p T x y * f y ∂G.μ - f x =
      ∫ s in (0 : ℝ)..T, ∫ y, G.p s x y * g y ∂G.μ := by
    linarith
  rw [e]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun s => ∫ y, G.p s x y * g y ∂G.μ) (C := M') fun s hs => by
      rw [Real.norm_eq_abs]
      have hs0 : 0 < s := by
        rw [Set.uIoc_of_le hT.le] at hs; exact hs.1
      exact G.toTKernel.P_bound hs0 hM' x
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hb
  linarith

omit [OpensMeasurableSpace X] [GeodesicSpace X] in
/-- On a compact space, `P_t1 = 1` everywhere: Sturm's criterion (`sturm`, the volume being
bounded), continuity of `x ↦ P_t1(x)` (`Ph_continuous` with `h = 1`, Lipschitz with compact
support) and full support of `μ`. -/
theorem cons_of_compact (hK : IsCompact (univ : Set X)) {t : ℝ} (ht : 0 < t) (x : X) :
    ∫ y, G.p t x y ∂G.μ = 1 := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  have hfin : G.μ univ < ⊤ := hK.measure_lt_top
  have hvol : ∀ x : X, ∃ a C : ℝ, ∀ R > 0,
      G.μ (ball x R) ≤ ENNReal.ofReal (C * Real.exp (a * R)) :=
    fun x => ⟨0, (G.μ univ).toReal, fun R _ => by
      rw [zero_mul, Real.exp_zero, mul_one, ENNReal.ofReal_toReal hfin.ne]
      exact measure_mono (subset_univ _)⟩
  have hae := G.sturm hvol t ht
  have hc : Continuous fun x => ∫ z, G.p t x z * (fun _ => (1 : ℝ)) z ∂G.μ :=
    G.Ph_continuous (fun _ => 1) ⟨0, LipschitzWith.const 1⟩
      (IsCompact.of_isClosed_subset hK (isClosed_tsupport _) (subset_univ _)) t ht
  simp only [mul_one] at hc
  have heq : (fun x => ∫ y, G.p t x y ∂G.μ) = fun _ => 1 :=
    (Continuous.ae_eq_iff_eq G.μ hc continuous_const).1 hae
  exact congrFun heq x

omit [GeodesicSpace X] in
/-- **Step 6 of Proposition `local-poisson`, the Doeblin argument**: if `p_T(w,y) ≥ ν` for all
`w, y`, then a bounded weak solution of `Lf = g` on the compact space `X` has essential
oscillation at most `2T‖g‖_∞/(ν μ(X))`. -/
theorem osc_bound [Nonempty X] (hK : IsCompact (univ : Set X)) {f g : X → ℝ} {M M' T ν : ℝ}
    (hP : G.S.Poisson univ f g) (hM : ∀ y, |f y| ≤ M) (hM' : ∀ y, |g y| ≤ M') (hT : 0 < T)
    (hν : 0 < ν) (hlow : ∀ w y, ν ≤ G.p T w y) :
    ∃ m : ℝ, ∀ᵐ y ∂G.μ, m ≤ f y ∧ f y ≤ m + 2 * T * M' / (ν * (G.μ univ).toReal) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hfin : G.μ univ < ⊤ := hK.measure_lt_top
  have : IsFiniteMeasure G.μ := ⟨hfin⟩
  have := G.isOpenPosMeasure
  have hμ0 : G.μ univ ≠ 0 := (isOpen_univ.measure_pos G.μ univ_nonempty).ne'
  have : (ae G.μ).NeBot := ae_neBot.2 (Measure.measure_univ_ne_zero.1 hμ0)
  set V := (G.μ univ).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos hμ0 hfin.ne
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' (Classical.arbitrary X))
  obtain ⟨hfm, -⟩ := G.Poisson_meas _ _ _ hP
  have hfle : ∀ y, f y ≤ M := fun y => (le_abs_self _).trans (hM y)
  have hfge : ∀ y, -M ≤ f y := fun y => by linarith [neg_abs_le (f y), hM y]
  set A := essSup f G.μ with hAdef
  set B := essInf f G.μ with hBdef
  have hA : ∀ᵐ y ∂G.μ, f y ≤ A := ae_le_essSup (isBoundedUnder_of ⟨M, hfle⟩)
  have hB : ∀ᵐ y ∂G.μ, B ≤ f y := ae_essInf_le (isBoundedUnder_of ⟨-M, hfge⟩)
  have hfi : Integrable f G.μ :=
    Integrable.of_bound hfm.aestronglyMeasurable M
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM y)
  have hf2 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂G.μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂G.μ ≤ ∫⁻ _, ENNReal.ofReal (M ^ 2) ∂G.μ :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
      _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  set I := ∫ y, f y ∂G.μ with hI
  have hconst : ∀ a : ℝ, ∫ _ : X, a ∂G.μ = V * a := fun a => by
    rw [integral_const, smul_eq_mul, measureReal_def]
  -- the two bounds for `P_Tf`, at every point
  have hPf : ∀ x, (∫ y, G.p T x y * f y ∂G.μ) ≤ A - ν * V * A + ν * I ∧
      B - ν * V * B + ν * I ≤ ∫ y, G.p T x y * f y ∂G.μ := by
    intro x
    have hpf := G.int_pF hT x hfm hf2
    have hp := G.integrable T hT x
    have h1 := G.cons_of_compact hK hT x
    have hint : ∀ a : ℝ, Integrable (fun y => G.p T x y * a - ν * a + ν * f y) G.μ := fun a =>
      ((hp.mul_const a).sub (integrable_const _)).add (hfi.const_mul ν)
    have hval : ∀ a : ℝ, ∫ y, (G.p T x y * a - ν * a + ν * f y) ∂G.μ =
        a - ν * V * a + ν * I := fun a => by
      calc ∫ y, (G.p T x y * a - ν * a + ν * f y) ∂G.μ
          = ∫ y, (G.p T x y * a - ν * a) ∂G.μ + ∫ y, ν * f y ∂G.μ :=
            integral_add ((hp.mul_const a).sub (integrable_const _)) (hfi.const_mul ν)
        _ = (∫ y, G.p T x y * a ∂G.μ - ∫ _ : X, ν * a ∂G.μ) + ν * I := by
            rw [integral_sub (hp.mul_const a) (integrable_const _), integral_const_mul ν f, ← hI]
        _ = a - ν * V * a + ν * I := by
            rw [integral_mul_const, h1, hconst]; ring
    constructor
    · rw [← hval A]
      refine integral_mono_ae hpf (hint A) ?_
      filter_upwards [hA] with y hy
      nlinarith [mul_nonneg (sub_nonneg.2 (hlow x y)) (sub_nonneg.2 hy)]
    · rw [← hval B]
      refine integral_mono_ae (hint B) hpf ?_
      filter_upwards [hB] with y hy
      nlinarith [mul_nonneg (sub_nonneg.2 (hlow x y)) (sub_nonneg.2 hy)]
  have hsg := G.poisson_sg hK f g M M' hP hM hM' T hT
  have hAle : A ≤ A - ν * V * A + ν * I + T * M' := by
    refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_le _ hfge)
    filter_upwards [hsg] with x hx
    have := (hPf x).1
    have := (abs_le.1 hx).1
    linarith
  have hBge : B - ν * V * B + ν * I - T * M' ≤ B := by
    refine le_essInf_of_ae_le _ ?_ (isCoboundedUnder_ge_of_le _ hfle)
    filter_upwards [hsg] with x hx
    have := (hPf x).2
    have := (abs_le.1 hx).2
    linarith
  have hνV : 0 < ν * V := mul_pos hν hV0
  have hosc : A ≤ B + 2 * T * M' / (ν * V) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hνV]; nlinarith
  refine ⟨B, ?_⟩
  filter_upwards [hA, hB] with y hyA hyB
  exact ⟨hyB, hyA.trans hosc⟩

end IICKernel

end LiYau
