/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.LpLow

/-!
# The Beurling transform — LpHighOpNorm

`Lᵖ` boundedness for `p > 2` by kernel-symmetry duality, the full Calderón–Zygmund
bound `beurling_lp_bound` (all `1 < p < ∞`), and the Riesz–Thorin operator-norm
continuity `beurling_opNorm_continuous`.

Part of the `Beurling` development (overview in `Beurling/Kernel.lean`). -/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Real ENNReal NNReal Convolution InnerProductSpace

namespace NoWanderingDomains

variable {μ : ℂ → ℂ} {z : ℂ} {p : ℝ≥0∞}

/-! ## `Lᵖ` boundedness for `p > 2` by duality

The Beurling kernel is symmetric (`beurlingKernel_symm`), so the truncated
operator is its own transpose w.r.t. the bilinear pairing `∫ f·g`. For
`BoundedFiniteSupport` `f` (hence `f ∈ L¹`) the double integral is absolutely
convergent, so Fubini gives the truncation symmetry against any `g ∈ Lᵖ'`. By
duality (`eLpNorm_le_iSup_integral_mul`) and the `Lᵖ'` truncation bound (`p' < 2`,
`eLpNorm_czOperator_beurling_Lp`), `‖czOp r f‖_p ≤ C_{p'} ‖f‖_p`. The maximal
operator + a.e.-convergence development then transfers (as for `p < 2`) to
`beurling`. -/

private lemma eLpNorm_truncatedKernel_eq_at_zero (y : ℂ) (r : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (Metric.ball y r)ᶜ.indicator (fun x => beurlingKernel y x) x) p volume =
      eLpNorm (fun x => (Metric.ball (0 : ℂ) r)ᶜ.indicator (fun x => beurlingKernel 0 x) x)
        p volume := by
  let a : ℂ → ℂ := (Metric.ball (0 : ℂ) r)ᶜ.indicator (fun x => beurlingKernel 0 x)
  have hey : (fun x => (Metric.ball y r)ᶜ.indicator (fun x => beurlingKernel y x) x) =
      a ∘ (fun x => x - y) := by
    funext x
    have hmem : x ∈ (Metric.ball y r)ᶜ ↔ x - y ∈ (Metric.ball (0 : ℂ) r)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_ball, Complex.dist_eq, sub_zero]
    change _ = a (x - y)
    dsimp only [a]
    by_cases hx : x ∈ (Metric.ball y r)ᶜ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.1 hx)]
      simp only [beurlingKernel, zero_sub, neg_sub]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hy => hx (hmem.2 hy))]
  rw [hey]
  refine eLpNorm_comp_measurePreserving
    ((aestronglyMeasurable_beurlingKernel_left 0 volume).indicator measurableSet_ball.compl) ?_
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℂ) (-y)

/-- **Truncation symmetry.** For `f` of bounded finite support (hence in `L¹`) and
`g ∈ Lᵖ'`, the symmetric Beurling kernel and Fubini give
`∫ (czOp r f)·g = ∫ f·(czOp r g)`. -/
lemma czOperator_beurling_pairing_symm {p p' : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    [ENNReal.HolderConjugate p p'] {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : BoundedFiniteSupport f volume) (hg : MemLp g p' volume) :
    ∫ x, czOperator beurlingKernel r f x * g x ∂volume
      = ∫ x, f x * czOperator beurlingKernel r g x ∂volume := by
  have : ENNReal.HolderConjugate p' p := ENNReal.HolderConjugate.symm
  have hp'_top : p' ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).mpr hp1).ne
  have hp'1 : 1 < p' :=
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').mp (lt_of_le_of_ne le_top hp_top)
  have hf' : MemLp f p volume := hf.memLp p
  have hfint : Integrable f volume := hf.integrable
  -- For every `y`, the symmetric set `{x | r ≤ dist x y}` equals `(ball y r)ᶜ`.
  have hsetEq : ∀ y : ℂ, {x : ℂ | r ≤ dist x y} = (Metric.ball y r)ᶜ := by
    intro y; ext x; simp [Metric.mem_ball, not_lt, dist_comm]
  let Kr := eLpNorm
    (fun x => (Metric.ball (0 : ℂ) r)ᶜ.indicator (fun x => beurlingKernel 0 x) x) p volume
  have hKr_ne_top : Kr ≠ ⊤ := (memLp_beurlingKernel_truncated hr 0 hp1 hp_top).eLpNorm_lt_top.ne
  have hkermem_p (y : ℂ) :
      eLpNorm (fun x => (Metric.ball y r)ᶜ.indicator (fun x => beurlingKernel y x) x) p volume
        ≤ Kr := by
    rw [eLpNorm_truncatedKernel_eq_at_zero]
  -- The Fubini integrand, oriented with the `L¹` variable `y` first.
  set F : ℂ → ℂ → ℂ := fun y x =>
    (Metric.ball y r)ᶜ.indicator (fun x => beurlingKernel y x * f y * g x) x with hF_def
  -- Pointwise: `∫ x, F y x = f y * czOperator beurlingKernel r g y` (kernel symmetry).
  have hFy : ∀ y, ∫ x, F y x = f y * czOperator beurlingKernel r g y := by
    intro y
    change ∫ x, (Metric.ball y r)ᶜ.indicator (fun x => beurlingKernel y x * f y * g x) x
      = f y * czOperator beurlingKernel r g y
    rw [integral_indicator measurableSet_ball.compl]
    change (∫ x in (Metric.ball y r)ᶜ, beurlingKernel y x * f y * g x)
      = f y * ∫ x in (Metric.ball y r)ᶜ, beurlingKernel y x * g x
    rw [show (f y * ∫ x in (Metric.ball y r)ᶜ, beurlingKernel y x * g x)
          = ∫ x in (Metric.ball y r)ᶜ, f y * (beurlingKernel y x * g x) from
        (integral_const_mul _ _).symm]
    refine setIntegral_congr_fun measurableSet_ball.compl (fun x _ => ?_)
    show beurlingKernel y x * f y * g x = f y * (beurlingKernel y x * g x)
    ring
  -- Pointwise: `∫ y, F y x = (czOperator beurlingKernel r f x) * g x`.
  have hFx : ∀ x, ∫ y, F y x = czOperator beurlingKernel r f x * g x := by
    intro x
    have hindEq : (fun y => F y x)
        = fun y => (Metric.ball x r)ᶜ.indicator
            (fun y => g x * (beurlingKernel x y * f y)) y := by
      funext y
      change (Metric.ball y r)ᶜ.indicator (fun x => beurlingKernel y x * f y * g x) x
        = (Metric.ball x r)ᶜ.indicator (fun y => g x * (beurlingKernel x y * f y)) y
      by_cases h : x ∈ Metric.ball y r
      · have hyc : y ∉ (Metric.ball x r)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_ball, not_not]
          rw [Metric.mem_ball, dist_comm] at h; exact h
        have hxc : x ∉ (Metric.ball y r)ᶜ := by simp [h]
        rw [Set.indicator_of_notMem hxc, Set.indicator_of_notMem hyc]
      · have hyc : y ∈ (Metric.ball x r)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt]
          rw [Metric.mem_ball, dist_comm, not_lt] at h; exact h
        have hxc : x ∈ (Metric.ball y r)ᶜ := by simp [h]
        rw [Set.indicator_of_mem hxc, Set.indicator_of_mem hyc, beurlingKernel_symm y x]; ring
    rw [hindEq, integral_indicator measurableSet_ball.compl]
    rw [show (∫ y in (Metric.ball x r)ᶜ, g x * (beurlingKernel x y * f y))
          = g x * ∫ y in (Metric.ball x r)ᶜ, beurlingKernel x y * f y from
        integral_const_mul _ _]
    change g x * czOperator beurlingKernel r f x = czOperator beurlingKernel r f x * g x
    rw [mul_comm]
  -- Absolute integrability of `uncurry F` on `volume.prod volume`.
  have hintF : Integrable (Function.uncurry F) (volume.prod volume) := by
    -- The "diagonal-shifted" support set, measurable in the product.
    have hSmeas : MeasurableSet {z : ℂ × ℂ | r ≤ dist z.2 z.1} :=
      measurableSet_le measurable_const (continuous_snd.dist continuous_fst).measurable
    have huncEq : Function.uncurry F
        = {z : ℂ × ℂ | r ≤ dist z.2 z.1}.indicator
            (fun z => beurlingKernel z.1 z.2 * f z.1 * g z.2) := by
      funext z
      change (Metric.ball z.1 r)ᶜ.indicator (fun x => beurlingKernel z.1 x * f z.1 * g x) z.2
        = {z : ℂ × ℂ | r ≤ dist z.2 z.1}.indicator
            (fun z => beurlingKernel z.1 z.2 * f z.1 * g z.2) z
      by_cases h : z.2 ∈ (Metric.ball z.1 r)ᶜ
      · have hz : z ∈ {z : ℂ × ℂ | r ≤ dist z.2 z.1} := by
          simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt] at h
          rw [Set.mem_ofPred_eq]; exact h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hz]
      · have hz : z ∉ {z : ℂ × ℂ | r ≤ dist z.2 z.1} := by
          simp only [Set.mem_compl_iff, Metric.mem_ball, not_not] at h
          rw [Set.mem_ofPred_eq, not_le]; exact h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hz]
    have hmeasF : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
      rw [huncEq]
      apply AEStronglyMeasurable.indicator _ hSmeas
      apply AEStronglyMeasurable.mul
      · apply AEStronglyMeasurable.mul
        · apply Measurable.aestronglyMeasurable
          show Measurable (fun z : ℂ × ℂ => beurlingKernel z.1 z.2)
          unfold beurlingKernel; fun_prop
        · exact hf.aestronglyMeasurable.comp_fst
      · exact hg.aestronglyMeasurable.comp_snd
    rw [MeasureTheory.integrable_prod_iff hmeasF]
    constructor
    · -- a.e. `y`: `x ↦ F y x` integrable.
      filter_upwards with y
      change Integrable (fun x => (Metric.ball y r)ᶜ.indicator
        (fun x => beurlingKernel y x * f y * g x) x) volume
      rw [MeasureTheory.integrable_indicator_iff measurableSet_ball.compl]
      have hkg : IntegrableOn (fun x => beurlingKernel y x * g x) (Metric.ball y r)ᶜ volume :=
        integrableOn_beurlingKernel_mul_Lp (p := p') (p' := p) hr y hp'1 hp'_top hg
      have heq : (fun x => beurlingKernel y x * f y * g x)
          = (fun x => f y • (beurlingKernel y x * g x)) := by
        funext x; rw [smul_eq_mul]; ring
      rw [heq]
      exact (hkg.smul (f y))
    · -- `y ↦ ∫ x, ‖F y x‖` integrable, dominated by `Kr · ‖g‖_{p'} · ‖f y‖`.
      set Cg : ℝ≥0∞ := Kr * eLpNorm g p' volume with hCg_def
      have hCg_ne_top : Cg ≠ ⊤ := ENNReal.mul_ne_top hKr_ne_top hg.eLpNorm_lt_top.ne
      have hbd : ∀ y, ‖∫ x, ‖F y x‖ ∂volume‖ ≤ Cg.toReal * ‖f y‖ := by
        intro y
        have hnn : 0 ≤ ∫ x, ‖F y x‖ ∂volume := integral_nonneg (fun x => norm_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        -- Express the real integral via its lintegral, then bound by Hölder.
        have hmeasFy : AEStronglyMeasurable (fun x => F y x) volume := by
          rw [hF_def]
          simp only
          apply AEStronglyMeasurable.indicator _ measurableSet_ball.compl
          apply AEStronglyMeasurable.mul _ (hg.aestronglyMeasurable)
          apply AEStronglyMeasurable.mul _ aestronglyMeasurable_const
          apply Measurable.aestronglyMeasurable
          unfold beurlingKernel; fun_prop
        have hle : (∫ x, ‖F y x‖ ∂volume) = (∫⁻ x, ‖F y x‖ₑ ∂volume).toReal :=
          integral_norm_eq_lintegral_eNorm hmeasFy
        rw [hle]
        -- `∫⁻ x, ‖F y x‖ₑ = ‖f y‖ₑ · ∫⁻_{(ball y r)ᶜ} ‖K y x‖ₑ ‖g x‖ₑ`.
        have hlintEq : (∫⁻ x, ‖F y x‖ₑ ∂volume)
            = ‖f y‖ₑ * ∫⁻ x in (Metric.ball y r)ᶜ, ‖beurlingKernel y x‖ₑ * ‖g x‖ₑ := by
          rw [hF_def]
          simp only
          rw [show (fun x => ‖(Metric.ball y r)ᶜ.indicator
                (fun x => beurlingKernel y x * f y * g x) x‖ₑ)
              = (Metric.ball y r)ᶜ.indicator
                (fun x => ‖f y‖ₑ * (‖beurlingKernel y x‖ₑ * ‖g x‖ₑ)) from ?_]
          · rw [lintegral_indicator measurableSet_ball.compl, lintegral_const_mul']
            exact eNorm_ne_top
          · funext x
            by_cases h : x ∈ (Metric.ball y r)ᶜ
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, eNorm_mul, eNorm_mul]; ring
            · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, eNorm_zero]
        rw [hlintEq]
        -- Hölder: `∫⁻_{(ball y r)ᶜ} ‖K y x‖ₑ ‖g x‖ₑ ≤ Kr · ‖g‖_{p'}`.
        have hHolder : (∫⁻ x in (Metric.ball y r)ᶜ, ‖beurlingKernel y x‖ₑ * ‖g x‖ₑ) ≤ Cg := by
          have hcs := ENNReal.lintegral_mul_le_eLpNorm_mul_eLqNorm
            (μ := volume.restrict (Metric.ball y r)ᶜ) (p := p) (q := p')
            (ENNReal.HolderConjugate.symm)
            (f := fun x => ‖beurlingKernel y x‖ₑ) (g := fun x => ‖g x‖ₑ)
            (aestronglyMeasurable_beurlingKernel_left _ _).eNorm
                hg.aestronglyMeasurable.restrict.eNorm
          rw [eLpNorm_eNorm _ (aestronglyMeasurable_beurlingKernel_left _ _),
            eLpNorm_eNorm _ hg.aestronglyMeasurable.restrict] at hcs
          refine le_trans hcs ?_
          rw [hCg_def]
          refine mul_le_mul' ?_ (eLpNorm_restrict_le g p' volume _)
          refine le_trans ?_ (hkermem_p y)
          rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.compl.nullMeasurableSet]
        calc (‖f y‖ₑ * ∫⁻ x in (Metric.ball y r)ᶜ, ‖beurlingKernel y x‖ₑ * ‖g x‖ₑ).toReal
            ≤ (‖f y‖ₑ * Cg).toReal := by
              apply ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hCg_ne_top)
              exact mul_le_mul' le_rfl hHolder
          _ = Cg.toReal * ‖f y‖ := by
              rw [ENNReal.toReal_mul, toReal_eNorm, mul_comm]
      refine Integrable.mono' (g := fun y => Cg.toReal * ‖f y‖) ?_ ?_ ?_
      · exact (hfint.norm.const_mul Cg.toReal)
      · exact (hmeasF.norm).integral_prod_right'
      · filter_upwards with y; exact hbd y
  -- Fubini: swap the order of integration.
  have hswap : ∫ y, ∫ x, F y x = ∫ x, ∫ y, F y x :=
    MeasureTheory.integral_integral_swap hintF
  -- Conclude.
  calc ∫ x, czOperator beurlingKernel r f x * g x ∂volume
      = ∫ x, ∫ y, F y x := by simp_rw [hFx]
    _ = ∫ y, ∫ x, F y x := hswap.symm
    _ = ∫ x, f x * czOperator beurlingKernel r g x ∂volume := by simp_rw [hFy]

private lemma memLp_of_memLp_two_and_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (hq_ge2 : (2 : ℝ) ≤ p.toReal) {h : ℂ → ℂ} (h2 : MemLp h 2 volume)
    (hinf : MemLp h ∞ volume) : MemLp h p volume := by
  have hq_pos := ENNReal.toReal_pos hp0 hp_top
  rw [memLp_iff_eLpNorm_of_ne_zero hp0,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top h2.aestronglyMeasurable]
  set C : ℝ≥0∞ := eLpNormEssSup h volume with hC_def
  have hC_top : C ≠ ⊤ := by
    rw [hC_def, ← eLpNorm_exponent_top h2.aestronglyMeasurable]; exact hinf.eLpNorm_lt_top.ne
  have hbd : ∀ᵐ x ∂volume, ‖h x‖ₑ ^ p.toReal ≤ C ^ (p.toReal - 2) * ‖h x‖ₑ ^ (2 : ℝ) := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with x hx
    by_cases hzero : ‖h x‖ₑ = 0
    · rw [hzero, ENNReal.zero_rpow_of_pos hq_pos,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), mul_zero]
    · have hnn : (0 : ℝ) ≤ p.toReal - 2 := by linarith
      have hxtop : ‖h x‖ₑ ≠ ⊤ := (hx.trans_lt (lt_top_iff_ne_top.mpr hC_top)).ne
      calc ‖h x‖ₑ ^ p.toReal
          = ‖h x‖ₑ ^ (p.toReal - 2) * ‖h x‖ₑ ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_add _ _ hzero hxtop]; ring_nf
        _ ≤ C ^ (p.toReal - 2) * ‖h x‖ₑ ^ (2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hx hnn) le_rfl
  refine lt_of_le_of_lt (lintegral_mono_ae hbd) ?_
  rw [lintegral_const_mul' _ _ (by
    apply ENNReal.rpow_ne_top_of_nonneg (by linarith) hC_top)]
  have h2lint : (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂volume) < ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (μ := volume) (f := h) (p := 2) (by simp) (by simp) h2.aestronglyMeasurable).mp
          h2.eLpNorm_lt_top
    simpa using this
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hC_top)) h2lint

/-- **Truncation `Lᵖ` bound for `p > 2`, by duality.** Using `Lᵖ` duality, the
truncation symmetry, and the `Lᵖ'` truncation bound (`p' ∈ (1,2)`),
`‖czOp r f‖_p ≤ beurlingTruncLpConst p' · ‖f‖_p` for all `f ∈ Lᵖ` (first for
bounded-finite-support `f`, then by density). -/
lemma eLpNorm_czOperator_beurling_Lp_high {p p' : ℝ≥0∞} (hp2 : 2 < p) (hp_top : p ≠ ⊤)
    [ENNReal.HolderConjugate p p'] {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : MemLp f p volume) :
    eLpNorm (czOperator beurlingKernel r f) p volume
      ≤ (beurlingTruncLpConst p' : ℝ≥0∞) * eLpNorm f p volume := by
  have : ENNReal.HolderConjugate p' p := ENNReal.HolderConjugate.symm
  have hp1 : 1 < p := lt_trans (by norm_num) hp2
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp1 (by simp)
  -- The conjugate exponent lies in `(1, 2)`.
  have hp'_top : p' ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).mpr hp1).ne
  have hp'1 : 1 < p' :=
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').mp (lt_of_le_of_ne le_top hp_top)
  have hp'0 : p' ≠ 0 := (ENNReal.HolderConjugate.pos p' p).ne'
  -- `p' < 2` from `2 < p` via the real Hölder identity.
  have hq2real : (2 : ℝ) < p.toReal := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal from by simp]
    exact (ENNReal.toReal_lt_toReal (by simp) hp_top).mpr hp2
  have hinvReal : (p.toReal)⁻¹ + (p'.toReal)⁻¹ = 1 := by
    have h := ENNReal.HolderConjugate.inv_add_inv_eq_one p p'
    have heq : (p⁻¹ + p'⁻¹).toReal = (1 : ℝ≥0∞).toReal := by rw [h]
    rwa [ENNReal.toReal_add (by simp [hp0]) (by simp [hp'0]), ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_one] at heq
  have hp'2 : p' < 2 := by
    have hp'pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'_top
    have hlt : p'.toReal < 2 := by
      have hppos : 0 < p.toReal := by linarith
      have hainv : (p.toReal)⁻¹ < 2⁻¹ := by
        rw [inv_lt_inv₀ hppos (by norm_num)]; exact hq2real
      have hbinv : 2⁻¹ < (p'.toReal)⁻¹ := by
        have hb : (p'.toReal)⁻¹ = 1 - (p.toReal)⁻¹ := by linarith
        rw [hb]; norm_num; linarith [hainv]
      rwa [inv_lt_inv₀ (by norm_num) hp'pos] at hbinv
    rw [← ENNReal.toReal_lt_toReal hp'_top (by simp), show (2 : ℝ≥0∞).toReal = 2 from by simp]
    exact hlt
  have hq_ge2 : (2 : ℝ) ≤ p.toReal := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal from by simp]
    exact ENNReal.toReal_le_toReal (by simp) hp_top |>.mpr hp2.le
  -- **MemLp helper:** a function in `L² ∩ L∞` is in `Lᵖ` for `2 ≤ p < ∞`.
  -- **Hölder pairing bound:** `‖∫ a·b‖ₑ ≤ eLpNorm a p · eLpNorm b p'`.
  have hPairing : ∀ a b : ℂ → ℂ, AEStronglyMeasurable a volume → AEStronglyMeasurable b volume →
      ‖∫ x, a x * b x ∂volume‖ₑ ≤ eLpNorm a p volume * eLpNorm b p' volume := by
    intro a b ha hb
    calc ‖∫ x, a x * b x ∂volume‖ₑ
        ≤ ∫⁻ x, ‖a x * b x‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x, ‖a x‖ₑ * ‖b x‖ₑ ∂volume := by simp_rw [eNorm_mul]
      _ ≤ eLpNorm a p volume * eLpNorm b p' volume := by
          have := ENNReal.lintegral_mul_le_eLpNorm_mul_eLqNorm
            (μ := volume) (p := p) (q := p') inferInstance
            (f := fun x => ‖a x‖ₑ) (g := fun x => ‖b x‖ₑ) ha.eNorm hb.eNorm
          rwa [eLpNorm_eNorm _ ha, eLpNorm_eNorm _ hb] at this
  -- **Part (a): the bound for `BoundedFiniteSupport` `f`.**
  have hBFS : ∀ h : ℂ → ℂ, BoundedFiniteSupport h volume →
      eLpNorm (czOperator beurlingKernel r h) p volume
        ≤ (beurlingTruncLpConst p' : ℝ≥0∞) * eLpNorm h p volume := by
    intro h hh
    have hhLp : MemLp h p volume := hh.memLp p
    -- `czOp r h ∈ L² ∩ L∞ ⊆ Lᵖ`.
    have hczL2 : MemLp (czOperator beurlingKernel r h) 2 volume :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        (lt_of_le_of_lt (eLpNorm_czOperator_beurling_L2 hr (hh.memLp 2))
          (ENNReal.mul_lt_top (by finiteness) (hh.memLp 2).eLpNorm_lt_top))
    -- The `L¹` operator eNorm bound: `‖czOp r h x‖ₑ ≤ ofReal(r⁻²)·‖h‖₁`.
    have hOpBoundE : ∀ x : ℂ, ‖czOperator beurlingKernel r h x‖ₑ
        ≤ ENNReal.ofReal ((r : ℝ) ^ (-2 : ℤ)) * eLpNorm h 1 volume := by
      intro x
      have hkernelEnorm : ∀ y ∈ (Metric.ball x r)ᶜ,
          ‖beurlingKernel x y‖ₑ ≤ ENNReal.ofReal ((r : ℝ) ^ (-2 : ℤ)) := by
        intro y hy
        have hr_le : r ≤ ‖x - y‖ := by
          rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] at hy
          rw [Complex.dist_eq] at hy; exact hy
        have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hr hr_le
        have hnorm : ‖beurlingKernel x y‖ = ‖x - y‖ ^ (-2 : ℤ) := by
          rw [beurlingKernel, norm_zpow]
        have hle : ‖beurlingKernel x y‖ ≤ (r : ℝ) ^ (-2 : ℤ) := by
          rw [hnorm, zpow_neg, zpow_neg, zpow_two, zpow_two]
          exact inv_anti₀ (by positivity) (mul_le_mul hr_le hr_le hr.le hxy_pos.le)
        calc ‖beurlingKernel x y‖ₑ = ENNReal.ofReal ‖beurlingKernel x y‖ :=
              (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal ((r : ℝ) ^ (-2 : ℤ)) := ENNReal.ofReal_le_ofReal hle
      have hczeq : czOperator beurlingKernel r h x
          = ∫ y in (Metric.ball x r)ᶜ, beurlingKernel x y * h y := rfl
      rw [hczeq]
      calc ‖∫ y in (Metric.ball x r)ᶜ, beurlingKernel x y * h y‖ₑ
          ≤ ∫⁻ y in (Metric.ball x r)ᶜ, ‖beurlingKernel x y * h y‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y in (Metric.ball x r)ᶜ, ‖beurlingKernel x y‖ₑ * ‖h y‖ₑ := by simp_rw [eNorm_mul]
        _ ≤ ∫⁻ y in (Metric.ball x r)ᶜ, ENNReal.ofReal ((r : ℝ) ^ (-2 : ℤ)) * ‖h y‖ₑ := by
            exact setLIntegral_mono' measurableSet_ball.compl
              (fun y hy => mul_le_mul' (hkernelEnorm y hy) le_rfl)
        _ = ENNReal.ofReal ((r : ℝ) ^ (-2 : ℤ))
              * ∫⁻ y in (Metric.ball x r)ᶜ, ‖h y‖ₑ := by rw [lintegral_const_mul']; finiteness
        _ ≤ ENNReal.ofReal ((r : ℝ) ^ (-2 : ℤ)) * ∫⁻ y, ‖h y‖ₑ :=
            mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
        _ = ENNReal.ofReal ((r : ℝ) ^ (-2 : ℤ)) * eLpNorm h 1 volume := by
            rw [eLpNorm_one_eq_lintegral_eNorm (hh.memLp 2).aestronglyMeasurable]
    have hczLinf : MemLp (czOperator beurlingKernel r h) ∞ volume := by
      set M : ℝ := (r : ℝ) ^ (-2 : ℤ) * (eLpNorm h 1 volume).toReal with hM_def
      refine memLp_top_of_bound
        (aestronglyMeasurable_czOperator_beurling' hhLp.aestronglyMeasurable) M ?_
      filter_upwards with x
      have hbE := hOpBoundE x
      rw [← ofReal_norm] at hbE
      have hh1 : eLpNorm h 1 volume ≠ ⊤ := (hh.memLp 1).eLpNorm_lt_top.ne
      have hprod : ENNReal.ofReal ((r : ℝ) ^ (-2 : ℤ)) * eLpNorm h 1 volume
          = ENNReal.ofReal M := by
        rw [hM_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hh1]
      rw [hprod] at hbE
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbE
    have hczLp : MemLp (czOperator beurlingKernel r h) p volume :=
      memLp_of_memLp_two_and_top hp0 hp_top hq_ge2 hczL2 hczLinf
    -- Duality: bound `‖czOp r h‖_p` by the supremum of the pairing.
    refine le_trans (eLpNorm_le_iSup_integral_mul (p' := p') hp1 hp_top hczLp) ?_
    refine iSup_le (fun g => iSup_le (fun hgmem => iSup_le (fun hgle => ?_)))
    -- Pairing symmetry + Hölder + `Lᵖ'` truncation bound.
    calc ‖∫ x, czOperator beurlingKernel r h x * g x ∂volume‖ₑ
        = ‖∫ x, h x * czOperator beurlingKernel r g x ∂volume‖ₑ := by
          rw [czOperator_beurling_pairing_symm hp1 hp_top hr hh hgmem]
      _ ≤ eLpNorm h p volume * eLpNorm (czOperator beurlingKernel r g) p' volume :=
          hPairing h (czOperator beurlingKernel r g) hhLp.aestronglyMeasurable
            (aestronglyMeasurable_czOperator_beurling' hgmem.aestronglyMeasurable)
      _ ≤ eLpNorm h p volume * ((beurlingTruncLpConst p' : ℝ≥0∞) * eLpNorm g p' volume) :=
          mul_le_mul' le_rfl (eLpNorm_czOperator_beurling_Lp hp'1 hp'2 hr hgmem)
      _ ≤ eLpNorm h p volume * ((beurlingTruncLpConst p' : ℝ≥0∞) * 1) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hgle)
      _ = (beurlingTruncLpConst p' : ℝ≥0∞) * eLpNorm h p volume := by
          rw [mul_one, mul_comm]
  -- **Part (b): density extension to all of `Lᵖ`.**
  have hp1' : (1 : ℝ≥0∞) ≤ p := hp1.le
  -- Smooth compactly-supported `Lᵖ`-approximating sequence (`BoundedFiniteSupport`).
  choose gg hggc hggsmooth hggle using fun n : ℕ =>
    hf.exist_eLpNorm_sub_le hp_top hp1' (ε := 1/(n+1)) (by positivity)
  have hggmem : ∀ n, MemLp (gg n) p volume := fun n =>
    (hggsmooth n).continuous.memLp_of_hasCompactSupport (hggc n)
  have hggBFS : ∀ n, BoundedFiniteSupport (gg n) volume := fun n =>
    boundedFiniteSupport_of_contDiff (hggsmooth n) (hggc n)
  have htend : Tendsto (fun n => eLpNorm (f - gg n) p volume) atTop (𝓝 0) := by
    have hto0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1/(n+1))) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
      refine ENNReal.tendsto_ofReal (Tendsto.div_atTop tendsto_const_nhds ?_)
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hto0
      (fun n => zero_le) hggle
  -- `czOp r (gg n) x → czOp r f x` for every `x` (uniform Hölder bound on the difference).
  have hconv : ∀ x : ℂ, Tendsto (fun n => czOperator beurlingKernel r (gg n) x) atTop
      (𝓝 (czOperator beurlingKernel r f x)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C := eLpNorm
      (fun y => (Metric.ball x r)ᶜ.indicator (fun y => beurlingKernel x y) y) p' volume with hCdef
    have hCne : C ≠ ⊤ := by
      rw [hCdef]
      exact (memLp_beurlingKernel_truncated hr x hp'1 hp'_top).eLpNorm_lt_top.ne
    -- The eNorm difference `→ 0`.
    have hbdE : ∀ n, ‖czOperator beurlingKernel r (gg n) x - czOperator beurlingKernel r f x‖ₑ
        ≤ C * eLpNorm (gg n - f) p volume := by
      intro n
      rw [← czOperator_beurling_sub_Lp hp1 hp_top hr x (hggmem n) hf]
      exact eNorm_czOperator_beurling_le (p' := p') r x ((hggmem n).sub hf)
    have hRHS0 : Tendsto (fun n => C * eLpNorm (gg n - f) p volume) atTop (𝓝 0) := by
      have heq : ∀ n, eLpNorm (gg n - f) p volume = eLpNorm (f - gg n) p volume := by
        intro n; rw [← eLpNorm_neg]; congr 1; funext y; simp
      have : Tendsto (fun n => C * eLpNorm (f - gg n) p volume) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul htend (Or.inr hCne)
      exact this.congr (fun n => by rw [heq n])
    have henorm0 : Tendsto
        (fun n => ‖czOperator beurlingKernel r (gg n) x - czOperator beurlingKernel r f x‖ₑ)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS0
        (fun n => zero_le) hbdE
    have := (ENNReal.tendsto_toReal (by simp)).comp henorm0
    simpa [Function.comp_def, toReal_eNorm] using this
  -- Fatou: pass the BFS bound `eLpNorm (czOp r (gg n)) p ≤ C_{p'} · ‖gg n‖_p` to the limit.
  have hggnorm := tendsto_eLpNorm_of_eLpNorm_sub_tendsto_zero hp1' htend
  have hCfin : Tendsto (fun n => (beurlingTruncLpConst p' : ℝ≥0∞) * eLpNorm (gg n) p volume) atTop
      (𝓝 ((beurlingTruncLpConst p' : ℝ≥0∞) * eLpNorm f p volume)) :=
    ENNReal.Tendsto.const_mul hggnorm (Or.inr ENNReal.coe_ne_top)
  -- The BFS bound holds for each `gg n`.
  have hggbd : ∀ n, eLpNorm (czOperator beurlingKernel r (gg n)) p volume
      ≤ (beurlingTruncLpConst p' : ℝ≥0∞) * eLpNorm (gg n) p volume :=
    fun n => hBFS (gg n) (hggBFS n)
  -- Pass to the limit by Fatou via the `ε`-route.
  set K := (beurlingTruncLpConst p' : ℝ≥0∞) * eLpNorm f p volume with hKdef
  have hKfin : K < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top
  refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
  have hKlt : K < K + (ε : ℝ≥0∞) := ENNReal.lt_add_right hKfin.ne (by exact_mod_cast hε.ne')
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (czOperator beurlingKernel r (gg n)) p volume ≤ K + (ε : ℝ≥0∞) := by
    have hev := hCfin.eventually_le_const hKlt
    filter_upwards [hev] with n hn
    exact le_trans (hggbd n) hn
  exact Lp.eLpNorm_le_of_ae_tendsto hbound
    (fun n => aestronglyMeasurable_czOperator_beurling' (hggmem n).aestronglyMeasurable)
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => aestronglyMeasurable_czOperator_beurling' (hggmem n).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun x => hconv x)))
    (Filter.Eventually.of_forall (fun x => hconv x))

/-- **Maximal-operator `Lᵖ` bound for `p > 2`** (the `p < 2` replication
`exists_eLpNorm_simpleNontangential_beurling_Lp` with the duality truncation bound
`eLpNorm_czOperator_beurling_Lp_high`). -/
lemma exists_eLpNorm_simpleNontangential_beurling_Lp_high {p : ℝ≥0∞} (hp2 : 2 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℂ, MemLp g p volume →
      eLpNorm (simpleNontangentialOperator beurlingKernel 0 g) p volume
        ≤ (C : ℝ≥0∞) * eLpNorm g p volume := by
  have hp1 : 1 < p := lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpinv_le_one : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp1.le
  have hHC : ENNReal.HolderConjugate p p' := by
    rw [show p' = (1 - p⁻¹)⁻¹ from rfl, ENNReal.holderConjugate_iff, inv_inv,
      add_tsub_cancel_of_le hpinv_le_one]
  exact exists_eLpNorm_simpleNontangential_beurling_of_truncation_bound hp1 hp_top
    (eLpNorm_czOperator_beurling_Lp_high hp2 hp_top (p' := p'))

/-- **A.e. existence of the principal-value limit on `Lᵖ` for `p > 2`** (the
`p < 2` replication with the high maximal bound). -/
lemma czOperator_beurling_ae_tendsto_Lp_high {p : ℝ≥0∞} (hp2 : 2 < p) (hp_top : p ≠ ⊤)
    {f : ℂ → ℂ} (hf : MemLp f p volume) :
    ∀ᵐ z ∂volume, ∃ L, Filter.Tendsto (fun r => czOperator beurlingKernel r f z)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hp1 : 1 < p := lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2
  have hp1' : (1 : ℝ≥0∞) ≤ p := hp1.le
  have hp_pos : p ≠ 0 := by rintro rfl; exact absurd hp1 (by simp)
  -- Inline helper: oscillation control by the maximal operator (the `Lᵖ` version of
  -- `edist_czOperator_oscillation`, using `czOperator_beurling_sub_Lp`).
  have edist_osc : ∀ {ν : ℂ → ℂ}, MemLp ν p volume → ∀ (z : ℂ) {r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ →
      edist (czOperator beurlingKernel r₁ f z) (czOperator beurlingKernel r₂ f z)
        ≤ edist (czOperator beurlingKernel r₁ ν z) (czOperator beurlingKernel r₂ ν z)
          + 2 * simpleNontangentialOperator beurlingKernel 0 (f - ν) z := by
    intro ν hν z r₁ r₂ hr₁ hr₂
    have hd1 : czOperator beurlingKernel r₁ f z - czOperator beurlingKernel r₁ ν z
        = czOperator beurlingKernel r₁ (f - ν) z :=
      (czOperator_beurling_sub_Lp hp1 hp_top hr₁ z hf hν).symm
    have hd2 : czOperator beurlingKernel r₂ f z - czOperator beurlingKernel r₂ ν z
        = czOperator beurlingKernel r₂ (f - ν) z :=
      (czOperator_beurling_sub_Lp hp1 hp_top hr₂ z hf hν).symm
    set Sf1 := czOperator beurlingKernel r₁ f z
    set Sf2 := czOperator beurlingKernel r₂ f z
    set Sn1 := czOperator beurlingKernel r₁ ν z
    set Sn2 := czOperator beurlingKernel r₂ ν z
    have hb1 : edist Sf1 Sn1 ≤ simpleNontangentialOperator beurlingKernel 0 (f - ν) z := by
      rw [eDist_eq_eNorm_sub, hd1]; exact enorm_czOperator_le_simpleNontangential hr₁ (f - ν) z
    have hb2 : edist Sn2 Sf2 ≤ simpleNontangentialOperator beurlingKernel 0 (f - ν) z := by
      rw [edist_comm, eDist_eq_eNorm_sub, hd2]
      exact enorm_czOperator_le_simpleNontangential hr₂ (f - ν) z
    calc edist Sf1 Sf2 ≤ edist Sf1 Sn1 + edist Sn1 Sn2 + edist Sn2 Sf2 := by
          refine le_trans (edist_triangle Sf1 Sn2 Sf2) ?_
          gcongr
          exact edist_triangle Sf1 Sn1 Sn2
      _ = edist Sn1 Sn2 + (edist Sf1 Sn1 + edist Sn2 Sf2) := by ring
      _ ≤ edist Sn1 Sn2 + 2 * simpleNontangentialOperator beurlingKernel 0 (f - ν) z := by
          gcongr; rw [two_mul]; gcongr
  -- Inline helper: per-point Cauchy from smooth convergence + small maximal value
  -- (the `Lᵖ` version of `eventually_edist_lt_of_smooth_conv`).
  have edist_lt_of_conv : ∀ {ν : ℂ → ℂ}, MemLp ν p volume → ∀ (z : ℂ) {a : ℝ≥0∞}, 0 < a →
      (∃ L, Tendsto (fun r => czOperator beurlingKernel r ν z) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      2 * simpleNontangentialOperator beurlingKernel 0 (f - ν) z < a / 2 →
      ∀ᶠ p in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        edist (czOperator beurlingKernel p.1 f z) (czOperator beurlingKernel p.2 f z) < a := by
    intro ν hν z a ha hconv hsmall
    obtain ⟨L, hL⟩ := hconv
    have hνcauchy : ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        edist (czOperator beurlingKernel q.1 ν z) (czOperator beurlingKernel q.2 ν z) < a / 2 := by
      have hmap : Tendsto (fun q : ℝ × ℝ =>
          (czOperator beurlingKernel q.1 ν z, czOperator beurlingKernel q.2 ν z))
          ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (L, L)) :=
        (hL.comp tendsto_fst).prodMk_nhds (hL.comp tendsto_snd)
      have ht : Tendsto (fun q : ℝ × ℝ =>
          edist (czOperator beurlingKernel q.1 ν z) (czOperator beurlingKernel q.2 ν z))
          ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (edist L L)) :=
        (continuous_edist.tendsto _).comp hmap
      rw [edist_self] at ht
      exact ht (Iio_mem_nhds (ENNReal.half_pos (ne_of_gt ha)))
    have hpos : ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)), 0 < q.1 ∧ 0 < q.2 := by
      rw [eventually_prod_iff]
      refine ⟨fun r => 0 < r, ?_, fun r => 0 < r, ?_, fun {r₁} h1 {r₂} h2 => ⟨h1, h2⟩⟩
      · exact eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono (fun x hx => hx)
      · exact eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono (fun x hx => hx)
    filter_upwards [hνcauchy, hpos] with q hq hqpos
    obtain ⟨hq1, hq2⟩ := hqpos
    calc edist (czOperator beurlingKernel q.1 f z) (czOperator beurlingKernel q.2 f z)
        ≤ edist (czOperator beurlingKernel q.1 ν z) (czOperator beurlingKernel q.2 ν z)
          + 2 * simpleNontangentialOperator beurlingKernel 0 (f - ν) z :=
          edist_osc hν z hq1 hq2
      _ < a / 2 + a / 2 := ENNReal.add_lt_add hq hsmall
      _ = a := ENNReal.add_halves a
  -- The smooth `Lᵖ`-dense sequence (inline version of `exists_contDiff_seq_tendsto_L2`).
  choose g hgc hgsmooth hgle using fun n : ℕ =>
    hf.exist_eLpNorm_sub_le hp_top hp1' (ε := 1/(n+1)) (by positivity)
  have hg : ∀ n, MemLp (g n) p volume := fun n =>
    (hgsmooth n).continuous.memLp_of_hasCompactSupport (hgc n)
  have htend : Tendsto (fun n => eLpNorm (f - g n) p volume) atTop (𝓝 0) := by
    have hto0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1/(n+1))) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
      refine ENNReal.tendsto_ofReal (Tendsto.div_atTop tendsto_const_nhds ?_)
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hto0
      (fun n => zero_le) hgle
  -- The maximal-`Lᵖ` Chebyshev bound (inline version of `volume_simpleNontangential_ge_le`).
  obtain ⟨C, hC⟩ := exists_eLpNorm_simpleNontangential_beurling_Lp_high hp2 hp_top
  have vol_ge : ∀ {h : ℂ → ℂ}, MemLp h p volume → ∀ {a : ℝ≥0∞}, a ≠ 0 → a ≠ ⊤ →
      volume {z | a ≤ simpleNontangentialOperator beurlingKernel 0 h z}
        ≤ a⁻¹ ^ p.toReal * ((C : ℝ≥0∞) * eLpNorm h p volume) ^ p.toReal := by
    intro h hh a hane hatop
    have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm volume hp_pos hp_top
      (f := simpleNontangentialOperator beurlingKernel 0 h)
      (ε := a) hane (fun heq => absurd heq hatop)
    refine le_trans hcheb (mul_le_mul' (le_refl (a⁻¹ ^ p.toReal)) ?_)
    exact ENNReal.rpow_le_rpow (hC h hh) (by positivity)
  -- Inline version of `volume_oscillation_set_eq_zero`.
  have osc_null : ∀ {a : ℝ≥0∞}, 0 < a → a ≠ ⊤ →
      volume {z | ¬ ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        edist (czOperator beurlingKernel q.1 f z) (czOperator beurlingKernel q.2 f z) < a} = 0 := by
    intro a ha ha'
    set b := a / 4 with hbdef
    have hbpos : 0 < b := ENNReal.div_pos (ne_of_gt ha) (by norm_num)
    have hbne : b ≠ 0 := ne_of_gt hbpos
    have hbtop : b ≠ ⊤ := (ENNReal.div_lt_top ha' (by norm_num)).ne
    set B := {z | ¬ ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        edist (czOperator beurlingKernel q.1 f z) (czOperator beurlingKernel q.2 f z) < a}
      with hBdef
    have hsubset : ∀ n, B ⊆ {z | b ≤ simpleNontangentialOperator beurlingKernel 0 (f - g n) z} := by
      intro n z hz
      by_contra hlt
      rw [Set.mem_ofPred_eq, not_le] at hlt
      apply hz
      refine edist_lt_of_conv (hg n) z ha
        ⟨_, czOperator_beurling_tendsto_neg_pi ((hgsmooth n).of_le (by exact_mod_cast le_top))
          (hgc n) z⟩ ?_
      rw [hbdef] at hlt
      calc 2 * simpleNontangentialOperator beurlingKernel 0 (f - g n) z
          < 2 * (a / 4) := by gcongr; exact (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        _ = a / 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_comm (2 : ℝ≥0∞) a, mul_assoc]
            congr 1
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have hmeas : ∀ n, volume B
        ≤ b⁻¹ ^ p.toReal * ((C : ℝ≥0∞) * eLpNorm (f - g n) p volume) ^ p.toReal :=
      fun n => le_trans (measure_mono (hsubset n)) (vol_ge (hf.sub (hg n)) hbne hbtop)
    have hto0 : Tendsto
        (fun n => b⁻¹ ^ p.toReal * ((C : ℝ≥0∞) * eLpNorm (f - g n) p volume) ^ p.toReal)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (C : ℝ≥0∞) * eLpNorm (f - g n) p volume) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.coe_ne_top)
      have h2 : Tendsto (fun n => ((C : ℝ≥0∞) * eLpNorm (f - g n) p volume) ^ p.toReal) atTop
          (𝓝 0) := by
        have h := (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp h1
        rw [show ((0 : ℝ≥0∞) ^ p.toReal) = 0 by
          rw [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp_pos hp_top)]] at h
        exact h
      have hbinv : b⁻¹ ^ p.toReal ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hbne)
      have h3 := ENNReal.Tendsto.const_mul (a := b⁻¹ ^ p.toReal) h2 (Or.inr hbinv)
      rw [mul_zero] at h3
      exact h3
    exact le_antisymm (ge_of_tendsto hto0 (Eventually.of_forall hmeas)) (zero_le)
  -- Assemble: union over the levels `1/(k+1)`, then `tendsto_of_cauchy_edist`.
  set Bk := fun k : ℕ => {z | ¬ ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      edist (czOperator beurlingKernel q.1 f z) (czOperator beurlingKernel q.2 f z)
        < 1/((k : ℝ≥0∞)+1)} with hBk
  have hBknull : ∀ k, volume (Bk k) = 0 := by
    intro k
    apply osc_null
    · apply ENNReal.div_pos one_ne_zero
      exact (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top k, ENNReal.one_lt_top⟩).ne
    · apply ENNReal.div_ne_top ENNReal.one_ne_top
      have hkp : (0 : ℝ≥0∞) < (k : ℝ≥0∞)+1 := by positivity
      exact hkp.ne'
  have hunionnull : volume (⋃ k, Bk k) = 0 := measure_iUnion_null hBknull
  rw [ae_iff]
  refine measure_mono_null ?_ hunionnull
  intro z hz
  rw [Set.mem_ofPred_eq] at hz
  rw [Set.mem_iUnion]
  by_contra hnot
  push Not at hnot
  apply hz
  apply tendsto_of_cauchy_edist
  intro ε hε
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hε)
  have hmem := hnot k
  simp only [hBk, Set.mem_ofPred_eq, not_not] at hmem
  refine hmem.mono (fun q hq => lt_of_lt_of_le hq ?_)
  rw [one_div]
  calc ((k : ℝ≥0∞)+1)⁻¹ ≤ ((k : ℝ≥0∞))⁻¹ := ENNReal.inv_le_inv.mpr le_self_add
    _ ≤ ε := le_of_lt hk

/-- **A.e. convergence of the truncations to `-π · beurling f` on `Lᵖ`, `p > 2`.** -/
lemma czOperator_beurling_ae_tendsto_neg_pi_Lp_high {p : ℝ≥0∞} (hp2 : 2 < p) (hp_top : p ≠ ⊤)
    {f : ℂ → ℂ} (hf : MemLp f p volume) :
    ∀ᵐ z ∂volume, Filter.Tendsto (fun r => czOperator beurlingKernel r f z) (𝓝[>] (0 : ℝ))
      (𝓝 (-(π : ℂ) * beurling f z)) := by
  filter_upwards [czOperator_beurling_ae_tendsto_Lp_high hp2 hp_top hf] with z hz
  obtain ⟨L, hL⟩ := hz
  have hlim : limUnder (𝓝[>] (0 : ℝ))
      (fun r => czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r f z) = L := by
    apply Filter.Tendsto.limUnder_eq
    have hcz : ∀ r : ℝ, czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r f z
        = czOperator beurlingKernel r f z := fun r => rfl
    simpa only [hcz] using hL
  have hb : beurling f z = -(1 / (π : ℂ)) * L := by rw [beurling, hlim]
  have hval : -(π : ℂ) * beurling f z = L := by
    rw [hb]; have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [hval]; exact hL

/-- **`Lᵖ` bound for the Beurling transform, `p > 2`, by duality.** The high
truncation bound (`eLpNorm_czOperator_beurling_Lp_high`) passed to the limit by
Fatou using the a.e. convergence `czOperator_beurling_ae_tendsto_neg_pi_Lp_high`.
The constant is `(1/π) · beurlingTruncLpConst p'`. -/
lemma eLpNorm_beurling_Lp_le_high {p : ℝ≥0∞} (hp2 : 2 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemLp f p volume →
      eLpNorm (beurling f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have hp1 : 1 < p := lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2
  -- The conjugate exponent `p' = (1 - p⁻¹)⁻¹` and its `HolderConjugate` instance.
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹ with hp'_def
  have hpinv_le_one : p⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; exact hp1.le
  have hHC : ENNReal.HolderConjugate p p' := by
    rw [hp'_def, ENNReal.holderConjugate_iff, inv_inv, add_tsub_cancel_of_le hpinv_le_one]
  -- The duality constant.
  set C : ℝ := 1 / π * (beurlingTruncLpConst p' : ℝ) with hCC_def
  refine ⟨C, by positivity, fun f hf => ?_⟩
  have hπpos : (0 : ℝ) < 1 / π := by positivity
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- Convert the real constant to the Fatou form `ofReal(1/π) * beurlingTruncLpConst p'`.
  have hCconv : ENNReal.ofReal C
      = ENNReal.ofReal (1 / π) * (beurlingTruncLpConst p' : ℝ≥0∞) := by
    rw [hCC_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  rw [hCconv]
  set Cbound : ℝ≥0∞ :=
    (ENNReal.ofReal (1 / π) * (beurlingTruncLpConst p' : ℝ≥0∞)) * eLpNorm f p volume
    with hCdef
  -- The scaled family `F r = (-(1/π)) • czOperator beurlingKernel r f`.
  set F : ℝ → ℂ → ℂ := fun r => (-(1 / π : ℂ)) • czOperator beurlingKernel r f with hFdef
  -- Bound `eLpNorm (F r) p ≤ Cbound` for `r > 0`.
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), eLpNorm (F r) p volume ≤ Cbound := by
    refine eventually_nhdsWithin_of_forall (fun r hr => ?_)
    rw [Set.mem_Ioi] at hr
    rw [hFdef, eLpNorm_const_smul]
    have hnorm : ‖(-(1 / π : ℂ))‖ₑ = ENNReal.ofReal (1 / π) := by
      rw [← ofReal_norm, norm_neg]
      congr 1
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hnorm, hCdef, mul_assoc]
    exact mul_le_mul' (le_refl _)
      (eLpNorm_czOperator_beurling_Lp_high (p' := p') hp2 hp_top hr hf)
  -- Measurability of each `F r`.
  have hmeas : ∀ r, AEStronglyMeasurable (F r) volume := by
    intro r
    rw [hFdef]
    exact (aestronglyMeasurable_czOperator_beurling' hf.aestronglyMeasurable).const_smul _
  -- a.e. tendsto: scale the a.e. limit by `-(1/π)`.
  have hae : ∀ᵐ z ∂volume, Tendsto (fun r => F r z) (𝓝[>] (0 : ℝ)) (𝓝 (beurling f z)) := by
    filter_upwards [czOperator_beurling_ae_tendsto_neg_pi_Lp_high hp2 hp_top hf] with z hz
    have hscaled := hz.const_mul (-(1 / π : ℂ))
    have heq : -(1 / π : ℂ) * (-(π : ℂ) * beurling f z) = beurling f z := by
      field_simp
    rw [heq] at hscaled
    have hFz : (fun r => F r z) = fun r => -(1 / π : ℂ) * czOperator beurlingKernel r f z := by
      funext r; rw [hFdef]; simp [Pi.smul_apply, smul_eq_mul]
    rw [hFz]; exact hscaled
  exact Lp.eLpNorm_le_of_ae_tendsto hbound hmeas (aestronglyMeasurable_of_tendsto_ae _ hmeas hae)
      hae

/-- **`Lᵖ` boundedness.** For `1 < p < ∞` the Beurling transform is bounded
`Lᵖ(ℂ) → Lᵖ(ℂ)` (Calderón–Zygmund). The range `1 < p < 2` is Marcinkiewicz
interpolation passed to the limit (`eLpNorm_beurling_Lp_le`), `p = 2` is the
`L²` isometry (`beurling_l2_isometry`), and `p > 2` is duality
(`eLpNorm_beurling_Lp_le_high`). -/
theorem beurling_lp_bound (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ, IsCalderonZygmundBound beurling p C := by
  rcases lt_trichotomy p 2 with hlt | heq | hgt
  · -- `1 < p < 2`: the truncation bound passed to the limit.
    refine ⟨1 / π * (beurlingTruncLpConst p : ℝ), by positivity, fun f hf => ?_⟩
    have hconv : ENNReal.ofReal (1 / π * (beurlingTruncLpConst p : ℝ))
        = ENNReal.ofReal (1 / π) * (beurlingTruncLpConst p : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    rw [hconv]
    exact eLpNorm_beurling_Lp_le hp hlt hf
  · -- `p = 2`: the `L²` isometry.
    subst heq
    exact ⟨1, zero_le_one, fun f hf => by
      rw [beurling_l2_isometry hf, ENNReal.ofReal_one, one_mul]⟩
  · -- `p > 2`: duality.
    obtain ⟨C, hC0, hCb⟩ := eLpNorm_beurling_Lp_le_high hgt hp'
    exact ⟨C, hC0, hCb⟩

/-! ## Operator-norm continuity at `p = 2` (Riesz–Thorin)

The Beurling transform is an `L²` isometry and `Lᵖ`-bounded for every `1 < p < ∞`,
so by Riesz–Thorin complex interpolation (`eLpNorm_interpolation_of_hasStrongType`)
its `Lᵖ` operator norm tends to `1` as `p → 2`. The a.e.-linearity inputs to
interpolation are recorded first. -/

/-- **A.e. convergence of the truncations to `-π · beurling f` on `L² ∪ L⁴`**, a
uniform restatement of the `L²` (`czOperator_beurling_ae_tendsto_neg_pi`) and
`p > 2` (`..._Lp_high`) results — the form consumed by Riesz–Thorin interpolation
(endpoints `p₀ = 2`, `p₁ = 4`). -/
lemma beurling_ae_tendsto_neg_pi_two_four {f : ℂ → ℂ}
    (hf : MemLp f 2 volume ∨ MemLp f 4 volume) :
    ∀ᵐ z ∂volume, Filter.Tendsto (fun r => czOperator beurlingKernel r f z) (𝓝[>] (0 : ℝ))
      (𝓝 (-(π : ℂ) * beurling f z)) := by
  rcases hf with hf | hf
  · exact czOperator_beurling_ae_tendsto_neg_pi hf
  · exact czOperator_beurling_ae_tendsto_neg_pi_Lp_high (by norm_num) (by norm_num) hf

/-- Integrability of the truncated Beurling integrand against an `L² ∪ L⁴`
function (`L²` Cauchy–Schwarz, or Hölder with the kernel section in `L^{4/3}`). -/
lemma integrableOn_beurling_two_four {r : ℝ} (hr : 0 < r) (x : ℂ) {f : ℂ → ℂ}
    (hf : MemLp f 2 volume ∨ MemLp f 4 volume) :
    IntegrableOn (fun y => beurlingKernel x y * f y) (Metric.ball x r)ᶜ volume := by
  rcases hf with hf | hf
  · exact integrableOn_beurlingKernel_mul hr x hf
  · have : ENNReal.HolderConjugate (4 : ℝ≥0∞) ((1 - (4 : ℝ≥0∞)⁻¹)⁻¹) :=
      ENNReal.holderConjugate_iff.mpr (by
        rw [inv_inv]; exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr (by norm_num)))
    exact integrableOn_beurlingKernel_mul_Lp (p' := (1 - (4 : ℝ≥0∞)⁻¹)⁻¹) hr x
      (by norm_num) (by norm_num) hf

/-- **`beurling` is additive a.e. on `L² ∪ L⁴`** (the truncations are additive and
the a.e. limits add; the limit pins the defining `limUnder` even though `f + g`
need not itself lie in `L² ∪ L⁴`). -/
lemma beurling_add_ae {f g : ℂ → ℂ} (hf : MemLp f 2 volume ∨ MemLp f 4 volume)
    (hg : MemLp g 2 volume ∨ MemLp g 4 volume) :
    beurling (f + g) =ᵐ[volume] beurling f + beurling g := by
  filter_upwards [beurling_ae_tendsto_neg_pi_two_four hf,
    beurling_ae_tendsto_neg_pi_two_four hg] with z hzf hzg
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hconv : Tendsto (fun r => czOperator beurlingKernel r (f + g) z) (𝓝[>] (0 : ℝ))
      (𝓝 (-(π : ℂ) * beurling f z + -(π : ℂ) * beurling g z)) := by
    refine (hzf.add hzg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (czOperator_beurling_add (integrableOn_beurling_two_four hr z hf)
      (integrableOn_beurling_two_four hr z hg)).symm
  have hlim : limUnder (𝓝[>] (0 : ℝ))
      (fun r => czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r (f + g) z)
      = -(π : ℂ) * beurling f z + -(π : ℂ) * beurling g z := by
    apply Filter.Tendsto.limUnder_eq
    have hcz : ∀ r : ℝ, czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r (f + g) z
        = czOperator beurlingKernel r (f + g) z := fun r => rfl
    simpa only [hcz] using hconv
  have hbfg : beurling (f + g) z = -(1 / (π : ℂ)) * limUnder (𝓝[>] (0 : ℝ))
      (fun r => czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r (f + g) z) := rfl
  have : beurling (f + g) z = beurling f z + beurling g z := by
    rw [hbfg, hlim]; field_simp; ring
  simpa [Pi.add_apply] using this

/-- **`beurling` is homogeneous a.e. on `L² ∪ L⁴`.** -/
lemma beurling_smul_ae (c : ℂ) {f : ℂ → ℂ} (hf : MemLp f 2 volume ∨ MemLp f 4 volume) :
    beurling (c • f) =ᵐ[volume] c • beurling f := by
  filter_upwards [beurling_ae_tendsto_neg_pi_two_four hf] with z hzf
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hconv : Tendsto (fun r => czOperator beurlingKernel r (c • f) z) (𝓝[>] (0 : ℝ))
      (𝓝 (c * (-(π : ℂ) * beurling f z))) := by
    refine (hzf.const_mul c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    exact (czOperator_beurling_const_smul c).symm
  have hlim : limUnder (𝓝[>] (0 : ℝ))
      (fun r => czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r (c • f) z)
      = c * (-(π : ℂ) * beurling f z) := by
    apply Filter.Tendsto.limUnder_eq
    have hcz : ∀ r : ℝ, czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r (c • f) z
        = czOperator beurlingKernel r (c • f) z := fun r => rfl
    simpa only [hcz] using hconv
  have hbcf : beurling (c • f) z = -(1 / (π : ℂ)) * limUnder (𝓝[>] (0 : ℝ))
      (fun r => czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r (c • f) z) := rfl
  have : beurling (c • f) z = c * beurling f z := by
    rw [hbcf, hlim]; field_simp
  simpa [Pi.smul_apply, smul_eq_mul] using this

/-- `beurling f` is a.e. strongly measurable for `f ∈ Lᵖ`, `p > 2`. -/
lemma aestronglyMeasurable_beurling_Lp_high {p : ℝ≥0∞} (hp2 : 2 < p) (hp_top : p ≠ ⊤)
    {f : ℂ → ℂ} (hf : MemLp f p volume) :
    AEStronglyMeasurable (beurling f) volume := by
  set r : ℕ → ℝ := fun n => 1/(n+1 : ℝ) with hr
  have hrpos : ∀ n, 0 < r n := fun n => by rw [hr]; positivity
  have hrto : Tendsto r atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop), ?_⟩
    filter_upwards with n; simp only [Set.mem_Ioi, hr]; positivity
  have hae : ∀ᵐ z ∂volume, Tendsto (fun n => czOperator beurlingKernel (r n) f z) atTop
      (𝓝 (-(π : ℂ) * beurling f z)) := by
    filter_upwards [czOperator_beurling_ae_tendsto_neg_pi_Lp_high hp2 hp_top hf] with z hz
    exact hz.comp hrto
  have hmeas : AEStronglyMeasurable (fun z => -(π : ℂ) * beurling f z) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => aestronglyMeasurable_czOperator_beurling' hf.aestronglyMeasurable) hae
  have heq : beurling f = fun z => (-(1/(π : ℂ))) * (-(π : ℂ) * beurling f z) := by
    funext z
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [heq]
  exact hmeas.const_mul _

/-- **Operator-norm continuity at `p = 2`.** The `Lᵖ` bound constant can be taken
arbitrarily close to `1` for `p` near `2` — the qualitative input the Neumann
series of the measurable Riemann mapping theorem consumes. Riesz–Thorin
interpolation between the `L²` isometry (`beurling_l2_isometry`, constant `1`) and
the `L⁴` bound (`beurling_lp_bound`, constant `C₄`) gives `‖T‖_{p→p} ≤ C₄^θ` at
`p = 4/(2-θ) ∈ (2,4)`; choosing `θ` small makes `C₄^θ < 1 + ε`. -/
theorem beurling_opNorm_continuous (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ ⊤ ∧ ∃ C : ℝ, C < 1 + ε ∧ IsCalderonZygmundBound beurling p C := by
  -- The `L⁴` bound `‖beurling f‖₄ ≤ ofReal C₄ · ‖f‖₄`.
  obtain ⟨Cq, hCq0, hCqb⟩ := beurling_lp_bound (p := 4) (by norm_num) (by norm_num)
  set M₁ : ℝ≥0 := Cq.toNNReal with hM₁
  have hM₁coe : (M₁ : ℝ) = Cq := Real.coe_toNNReal Cq hCq0
  -- Choose `θ ∈ (0,1)` with `Cq ^ θ < 1 + ε`.
  obtain ⟨θ, hθ0, hθ1, hθlt⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Cq ^ θ < 1 + ε := by
    by_cases hCq1 : Cq ≤ 1
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      calc Cq ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hCq0 hCq1 (by norm_num)
        _ = 1 := Real.one_rpow _
        _ < 1 + ε := by linarith
    · push Not at hCq1
      have hlogpos : 0 < Real.log Cq := Real.log_pos hCq1
      have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
      refine ⟨min (1 / 2) (Real.log (1 + ε) / (2 * Real.log Cq)),
        lt_min (by norm_num) (by positivity),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < Cq)]
      calc Real.exp (Real.log Cq * min (1 / 2) (Real.log (1 + ε) / (2 * Real.log Cq)))
          < Real.exp (Real.log (1 + ε)) := by
            apply Real.exp_lt_exp.mpr
            calc Real.log Cq * min (1 / 2) (Real.log (1 + ε) / (2 * Real.log Cq))
                ≤ Real.log Cq * (Real.log (1 + ε) / (2 * Real.log Cq)) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) hlogpos.le
              _ = Real.log (1 + ε) / 2 := by field_simp
              _ < Real.log (1 + ε) := by linarith
        _ = 1 + ε := Real.exp_log (by linarith)
  -- The intermediate exponent `p = 4/(2-θ) ∈ (2,4)`.
  have h2θpos : (0 : ℝ) < 2 - θ := by linarith
  have hppos : (0 : ℝ) < 4 / (2 - θ) := by positivity
  set p : ℝ≥0∞ := ENNReal.ofReal (4 / (2 - θ)) with hpdef
  have hp2 : (2 : ℝ≥0∞) < p := by
    rw [hpdef, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ENNReal.ofReal_lt_ofReal_iff hppos, lt_div_iff₀ h2θpos]; linarith
  have hptop : p ≠ ⊤ := by rw [hpdef]; exact ENNReal.ofReal_ne_top
  -- The interpolation exponent relation `1/p = (1-θ)/2 + θ/4`.
  have hprel : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
        show ENNReal.ofReal 2 = 2 by simp, one_div]
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
        show ENNReal.ofReal 4 = 4 by simp, one_div]
    rw [hpdef, ← ENNReal.ofReal_inv_of_pos hppos, h2, h4,
      ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 - θ),
      ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by norm_num))
        (mul_nonneg hθ0.le (by norm_num))]
    congr 1
    field_simp
    ring
  refine ⟨p, hp2, hptop, Cq ^ θ, hθlt, by positivity, fun f hf => ?_⟩
  -- Apply Riesz–Thorin (`p₀ = 2`, `M₀ = 1`; `p₁ = 4`, `M₁ = C₄`).
  have hinterp := eLpNorm_interpolation_of_hasStrongType
    (T := beurling) (p₀ := 2) (p₁ := 4) (M₀ := 1) (M₁ := M₁) (θ := θ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨hθ0, hθ1⟩ hprel
    (fun s hs => aestronglyMeasurable_beurling_Lp_high hp2 hptop hs)
    (fun s t hs ht => beurling_add_ae hs ht)
    (fun c s hs => beurling_smul_ae c hs)
    (fun s hs => by rw [beurling_l2_isometry hs]; simp)
    (fun s hs => hCqb s hs)
    hf
  refine le_trans hinterp (le_of_eq ?_)
  congr 1
  rw [NNReal.one_rpow, one_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, hM₁coe]

end NoWanderingDomains
