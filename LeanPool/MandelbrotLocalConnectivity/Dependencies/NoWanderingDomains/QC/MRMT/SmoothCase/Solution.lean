/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.SmoothCase.Regularity
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.Calculus.WeylLocal

/-!
# The smooth-case principal solution

For smooth data the `Lᵖ` fixed point of `φ ↦ μ·Sφ + g` is continuous with
continuous Beurling image and satisfies the equation pointwise; for a smooth
compactly supported coefficient the principal solution is `C¹` with
everywhere-positive Jacobian and nonvanishing `∂f`.

* `exists_continuous_fixedPoint_beltrami_of_contDiff` — the smooth fixed point.
* `exists_contDiffOne_principalSolution` — the `C¹` principal solution.
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped ContDiff ENNReal NNReal Topology

namespace NoWanderingDomains

/-! ## The smooth fixed point -/

private lemma differentiable_of_contDiff_top :
    ∀ {u : ℂ → ℂ}, ContDiff ℝ ∞ u → Differentiable ℝ u := by
  intro u hu
  exact (hu.of_le (by exact_mod_cast le_top : ((1 : ℕ∞) : WithTop ℕ∞) ≤ _)).differentiable
    one_ne_zero

private lemma contDiff_wirtinger_of_top : ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u →
    ContDiff ℝ ∞ (fun ζ => dz u ζ) ∧ ContDiff ℝ ∞ (fun ζ => dzbar u ζ) := by
  intro u hu
  have hfderiv_cinf : ContDiff ℝ ∞ (fun ζ => fderiv ℝ u ζ) :=
    hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  constructor
  · have hcomp : (fun ζ => dz u ζ)
        = (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 - Complex.I * D Complex.I))
          ∘ (fun ζ => fderiv ℝ u ζ) := by funext ζ; rfl
    have hΦ : ContDiff ℝ ∞
        (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 - Complex.I * D Complex.I)) := by
      have hΦ_lin : (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 - Complex.I * D Complex.I))
          = (fun D : ℂ →L[ℝ] ℂ =>
              (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) D
                - Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I D)) := by
        funext D; simp [ContinuousLinearMap.apply_apply, smul_eq_mul]
      rw [hΦ_lin]
      exact (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff).sub
        ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.const_smul Complex.I)).const_smul _
    rw [hcomp]; exact hΦ.comp hfderiv_cinf
  · have hcomp : (fun ζ => dzbar u ζ)
        = (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 + Complex.I * D Complex.I))
          ∘ (fun ζ => fderiv ℝ u ζ) := by funext ζ; rfl
    have hΦ : ContDiff ℝ ∞
        (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 + Complex.I * D Complex.I)) := by
      have hΦ_lin : (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 + Complex.I * D Complex.I))
          = (fun D : ℂ →L[ℝ] ℂ =>
              (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) D
                + Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I D)) := by
        funext D; simp [ContinuousLinearMap.apply_apply, smul_eq_mul]
      rw [hΦ_lin]
      exact (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff).add
        ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.const_smul Complex.I)).const_smul _
    rw [hcomp]; exact hΦ.comp hfderiv_cinf

private lemma hasCompactSupport_wirtinger : ∀ u : ℂ → ℂ, HasCompactSupport u →
    HasCompactSupport (fun ζ => dz u ζ) ∧ HasCompactSupport (fun ζ => dzbar u ζ) := by
  intro u huc
  have hfderiv_cs : HasCompactSupport (fun ζ => fderiv ℝ u ζ) := huc.fderiv (𝕜 := ℝ)
  constructor
  · have hcomp : (fun ζ => dz u ζ)
        = (fun D : ℂ →L[ℝ] ℂ => (1/2 : ℂ) * (D 1 - I * D I)) ∘ (fun ζ => fderiv ℝ u ζ) := by
      funext ζ; rfl
    rw [hcomp]; exact hfderiv_cs.comp_left (by simp)
  · have hcomp : (fun ζ => dzbar u ζ)
        = (fun D : ℂ →L[ℝ] ℂ => (1/2 : ℂ) * (D 1 + I * D I)) ∘ (fun ζ => fderiv ℝ u ζ) := by
      funext ζ; rfl
    rw [hcomp]; exact hfderiv_cs.comp_left (by simp)

private lemma wirtinger_zero_outside_closedBall {R : ℝ} :
    ∀ (u : ℂ → ℂ), (∀ z, R < ‖z‖ → u z = 0) → ∀ z, R < ‖z‖ →
    dz u z = 0 ∧ dzbar u z = 0 := by
  intro u hu z hz
  have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hev : u =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) (fun w hw => hu w hw)
  have hfd : fderiv ℝ u z = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  constructor <;> simp [dz, dzbar, hfd]

private lemma hasCompactSupport_of_zero_outside_closedBall {R : ℝ} :
    ∀ (u : ℂ → ℂ), (∀ z, R < ‖z‖ → u z = 0) → HasCompactSupport u := by
  intro u huv
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) ?_
  intro x hx
  refine huv x ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx

private lemma fderiv_apply_one_and_I :
    ∀ (f : ℂ → ℂ) (z : ℂ), (fderiv ℝ f z) 1 = dz f z + dzbar f z ∧
    (fderiv ℝ f z) Complex.I = Complex.I * (dz f z - dzbar f z) := by
  intro f z
  constructor
  · rw [dz, dzbar]; ring
  · rw [dz, dzbar]
    linear_combination ((fderiv ℝ f z) Complex.I) * Complex.I_mul_I

private lemma contDiffOne_wirtinger_tsum {v : ℕ → ℂ → ℂ} {a b c : ℕ → ℝ}
    (hsm : ∀ n, ContDiff ℝ ∞ (v n)) (ha : Summable a) (hb : Summable b) (hc : Summable c)
    (hKv : ∀ n z, ‖v n z‖ ≤ a n) (hKdz : ∀ n z, ‖dz (v n) z‖ ≤ b n)
    (hKdb : ∀ n z, ‖dzbar (v n) z‖ ≤ c n) :
    let φ := fun z : ℂ => ∑' n, v n z
    ContDiff ℝ 1 φ ∧ ∀ z, dz φ z = ∑' n, dz (v n) z := by
  set φ : ℂ → ℂ := fun z => ∑' n, v n z
  set u₁ : ℂ → ℂ := fun z => ∑' n, dz (v n) z
  set u₂ : ℂ → ℂ := fun z => ∑' n, dzbar (v n) z
  have hu₁cont : Continuous u₁ :=
    continuous_tsum (fun n => (contDiff_wirtinger_of_top _ (hsm n)).1.continuous) hb hKdz
  have hu₂cont : Continuous u₂ :=
    continuous_tsum (fun n => (contDiff_wirtinger_of_top _ (hsm n)).2.continuous) hc hKdb
  set s : ℕ → ℂ → ℂ := fun m z => ∑ n ∈ Finset.range m, v n z with hsdef
  set ds : ℕ → ℂ → ℂ := fun m z => ∑ n ∈ Finset.range m, dz (v n) z with hdsdef
  set db : ℕ → ℂ → ℂ := fun m z => ∑ n ∈ Finset.range m, dzbar (v n) z with hdbdef
  have hs_succ : ∀ m, s (m + 1) = fun z => s m z + v m z := by
    intro m; funext z; simp only [hsdef]; rw [Finset.sum_range_succ]
  have hds_succ : ∀ m z, ds (m + 1) z = ds m z + dz (v m) z := by
    intro m z; simp only [hdsdef]; rw [Finset.sum_range_succ]
  have hdb_succ : ∀ m z, db (m + 1) z = db m z + dzbar (v m) z := by
    intro m z; simp only [hdbdef]; rw [Finset.sum_range_succ]
  have hs_sm : ∀ m, ContDiff ℝ ∞ (s m) := by
    intro m
    induction m with
    | zero =>
      have h0 : s 0 = fun _ => (0 : ℂ) := by
        funext z; simp only [hsdef]; rw [Finset.range_zero, Finset.sum_empty]
      rw [h0]; exact contDiff_const
    | succ m ih =>
      rw [hs_succ m]; exact ih.add (hsm m)
  have hs_dz : ∀ m z, dz (s m) z = ds m z ∧ dzbar (s m) z = db m z := by
    intro m z
    induction m with
    | zero =>
      have h0 : s 0 = fun _ => (0 : ℂ) := by
        funext w; simp only [hsdef]; rw [Finset.range_zero, Finset.sum_empty]
      have hd0 : ds 0 z = 0 := by
        simp only [hdsdef]; rw [Finset.range_zero, Finset.sum_empty]
      have hb0 : db 0 z = 0 := by
        simp only [hdbdef]; rw [Finset.range_zero, Finset.sum_empty]
      rw [h0, hd0, hb0]
      have hfd : fderiv ℝ (fun _ : ℂ => (0 : ℂ)) z = 0 := fderiv_const_apply 0
      constructor <;> simp [dz, dzbar, hfd]
    | succ m ih =>
      rw [hs_succ m]
      have hd₁ : DifferentiableAt ℝ (s m) z := differentiable_of_contDiff_top (hs_sm m) z
      have hd₂ : DifferentiableAt ℝ (v m) z := differentiable_of_contDiff_top (hsm m) z
      constructor
      · rw [dz_add hd₁ hd₂, ih.1, hds_succ m z]
      · rw [dzbar_add hd₁ hd₂, ih.2, hdb_succ m z]
  -- ===== CLM assembly toolkit. =====
  have hCLMext : ∀ T S : ℂ →L[ℝ] ℂ, T 1 = S 1 → T Complex.I = S Complex.I → T = S := by
    intro T S h1 hI
    ext w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    rw [hw]
    simp only [map_add, map_smul, h1, hI]
  have hA_apply : ∀ a b : ℂ,
      (Complex.reCLM.smulRight a + Complex.imCLM.smulRight b) (1 : ℂ) = a
      ∧ (Complex.reCLM.smulRight a + Complex.imCLM.smulRight b) Complex.I = b := by
    intro a b
    constructor
    · simp [ContinuousLinearMap.smulRight_apply]
    · simp [ContinuousLinearMap.smulRight_apply]
  -- ===== Each partial sum has the assembled derivative. =====
  have hsFD : ∀ m z, HasFDerivAt (s m)
      (Complex.reCLM.smulRight (ds m z + db m z)
        + Complex.imCLM.smulRight (Complex.I * (ds m z - db m z))) z := by
    intro m z
    have hd : DifferentiableAt ℝ (s m) z := differentiable_of_contDiff_top (hs_sm m) z
    have hEq : fderiv ℝ (s m) z
        = Complex.reCLM.smulRight (ds m z + db m z)
          + Complex.imCLM.smulRight (Complex.I * (ds m z - db m z)) := by
      refine hCLMext _ _ ?_ ?_
      · rw [(fderiv_apply_one_and_I (s m) z).1, (hA_apply _ _).1, (hs_dz m z).1, (hs_dz m z).2]
      · rw [(fderiv_apply_one_and_I (s m) z).2, (hA_apply _ _).2, (hs_dz m z).1, (hs_dz m z).2]
    exact hEq ▸ hd.hasFDerivAt
  -- ===== Uniform convergence of the partial sums and their derivatives. =====
  have hsTU : TendstoUniformly (fun m z => s m z) φ atTop :=
    tendstoUniformly_tsum_nat ha (fun n z => hKv n z)
  have hdsTU : TendstoUniformly (fun m z => ds m z) u₁ atTop :=
    tendstoUniformly_tsum_nat hb (fun n z => hKdz n z)
  have hdbTU : TendstoUniformly (fun m z => db m z) u₂ atTop :=
    tendstoUniformly_tsum_nat hc (fun n z => hKdb n z)
  -- ===== Locally uniform convergence of the assembled derivatives. =====
  have hATLU : TendstoLocallyUniformlyOn
      (fun m z => Complex.reCLM.smulRight (ds m z + db m z)
        + Complex.imCLM.smulRight (Complex.I * (ds m z - db m z)))
      (fun z => Complex.reCLM.smulRight (u₁ z + u₂ z)
        + Complex.imCLM.smulRight (Complex.I * (u₁ z - u₂ z)))
      atTop Set.univ := by
    have hadd : UniformContinuous (fun w : ℂ × ℂ => w.1 + w.2) :=
      uniformContinuous_fst.add uniformContinuous_snd
    have hsub : UniformContinuous (fun w : ℂ × ℂ => Complex.I * (w.1 - w.2)) := by
      exact ((ContinuousLinearMap.lsmul ℂ ℂ) I).uniformContinuous.comp
        (uniformContinuous_fst.sub uniformContinuous_snd)
    have hclm :=
      ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).uniformContinuous.comp hadd).add
        ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).uniformContinuous.comp hsub)
    have hpair : TendstoUniformly (fun m z => (ds m z, db m z)) (fun z => (u₁ z, u₂ z)) atTop := by
      rw [Metric.tendstoUniformly_iff] at hdsTU hdbTU ⊢
      intro ε hε
      filter_upwards [hdsTU ε hε, hdbTU ε hε] with m hm₁ hm₂ z
      exact max_lt (hm₁ z) (hm₂ z)
    exact (hclm.comp_tendstoUniformly hpair).tendstoUniformlyOn.tendstoLocallyUniformlyOn
  -- ===== The limit: `φ` is differentiable with the assembled derivative. =====
  have hφFD : ∀ z, HasFDerivAt φ
      (Complex.reCLM.smulRight (u₁ z + u₂ z)
        + Complex.imCLM.smulRight (Complex.I * (u₁ z - u₂ z))) z := fun z =>
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hATLU
      (fun m x _ => hsFD m x) (fun x _ => hsTU.tendsto_at x) (Set.mem_univ z)
  have hφfeq : ∀ z, fderiv ℝ φ z
      = Complex.reCLM.smulRight (u₁ z + u₂ z)
        + Complex.imCLM.smulRight (Complex.I * (u₁ z - u₂ z)) := fun z =>
    (hφFD z).fderiv
  have hφC1 : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z => (hφFD z).differentiableAt, ?_⟩
    have heqf : fderiv ℝ φ = fun z =>
        Complex.reCLM.smulRight (u₁ z + u₂ z)
          + Complex.imCLM.smulRight (Complex.I * (u₁ z - u₂ z)) := funext hφfeq
    rw [heqf]
    have hc1 : Continuous (fun z => u₁ z + u₂ z) := hu₁cont.add hu₂cont
    have hc2 : Continuous (fun z => Complex.I * (u₁ z - u₂ z)) :=
      continuous_const.mul (hu₁cont.sub hu₂cont)
    exact (((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).continuous.comp hc1).add
      (((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).continuous.comp hc2)))
  -- ===== The Wirtinger derivatives of `φ` are the summed series. =====
  refine ⟨hφC1, fun z => ?_⟩
  change dz φ z = u₁ z
  have h1 : (fderiv ℝ φ z) 1 = u₁ z + u₂ z := by
    rw [hφfeq z]
    exact (hA_apply _ _).1
  have hI : (fderiv ℝ φ z) Complex.I = Complex.I * (u₁ z - u₂ z) := by
    rw [hφfeq z]
    exact (hA_apply _ _).2
  rw [dz, h1, hI]
  linear_combination (-(1 / 2 : ℂ) * (u₁ z - u₂ z)) * Complex.I_mul_I

private lemma smooth_beltrami_neumann_support {μ g : ℂ → ℂ} {R : ℝ}
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) (hgs : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hsupp : ∀ z : ℂ, R < ‖z‖ → μ z = 0 ∧ g z = 0) :
    ∀ n, let v := ((fun w z => μ z * beurling w z)^[n] g)
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ ∀ z, R < ‖z‖ → v z = 0 := by
  set T : (ℂ → ℂ) → (ℂ → ℂ) := fun w z => μ z * beurling w z with hTdef
  set v : ℕ → ℂ → ℂ := fun n => T^[n] g with hvdef
  have hvsucc : ∀ n, v (n + 1) = fun z => μ z * beurling (v n) z := by
    intro n
    simp only [hvdef]
    rw [Function.iterate_succ_apply']
  intro n
  induction n with
  | zero => exact ⟨hgs, hgc, fun z hz => (hsupp z hz).2⟩
  | succ n ih =>
    obtain ⟨hsm, hcs, hvan⟩ := ih
    change ContDiff ℝ ∞ (v (n + 1)) ∧ HasCompactSupport (v (n + 1)) ∧
      ∀ z, R < ‖z‖ → v (n + 1) z = 0
    rw [hvsucc n]
    refine ⟨hμs.mul (contDiff_beurling hsm hcs), hμc.mul_right, ?_⟩
    intro z hz; simp only [(hsupp z hz).1, zero_mul]

private lemma beurling_wirtinger_of_contDiff (u : ℂ → ℂ)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (z : ℂ) :
    dz (fun w => beurling u w) z = beurling (fun ζ => dz u ζ) z ∧
    dzbar (fun w => beurling u w) z = dz u z := by
  have hdzu_sm : ContDiff ℝ ∞ (fun ζ => dz u ζ) := (contDiff_wirtinger_of_top u hu).1
  have hdzu_cs : HasCompactSupport (fun ζ => dz u ζ) := (hasCompactSupport_wirtinger u huc).1
  have hdzu1 : ContDiff ℝ 1 (fun ζ => dz u ζ) :=
    hdzu_sm.of_le (by exact_mod_cast le_top)
  have hfun : (fun w => beurling u w) = cauchyTransform (fun ζ => dz u ζ) := by
    funext w; exact beurling_eq_cauchyTransform_dz hu huc w
  rw [hfun]
  exact ⟨beurling_eq_dz_cauchyTransform hdzu1 hdzu_cs z,
    dzbar_cauchyTransform hdzu1 hdzu_cs z⟩

private lemma smooth_beltrami_wirtinger {μ : ℂ → ℂ} {v : ℕ → ℂ → ℂ} (hμs : ContDiff ℝ ∞ μ)
    (hvprop : ∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n))
    (hvsucc : ∀ n, v (n + 1) = fun z => μ z * beurling (v n) z) (n : ℕ) (z : ℂ) :
      dz (v (n + 1)) z
        = dz μ z * beurling (v n) z + μ z * beurling (fun ζ => dz (v n) ζ) z ∧
      dzbar (v (n + 1)) z
        = dzbar μ z * beurling (v n) z + μ z * dz (v n) z := by
  obtain ⟨hsm, hcs⟩ := hvprop n
  have hμd : DifferentiableAt ℝ μ z := differentiable_of_contDiff_top hμs z
  have hSd : DifferentiableAt ℝ (fun w => beurling (v n) w) z :=
    differentiable_of_contDiff_top (contDiff_beurling hsm hcs) z
  have hzz := beurling_wirtinger_of_contDiff (v n) hsm hcs z
  rw [hvsucc n]
  constructor
  · rw [dz_mul hμd hSd, hzz.1]; ring
  · rw [dzbar_mul hμd hSd, hzz.2]; ring

private lemma smooth_beltrami_wirtinger_second {μ : ℂ → ℂ} {v : ℕ → ℂ → ℂ} (hμs : ContDiff ℝ ∞ μ)
    (hvprop : ∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n))
    (hvsucc : ∀ n, v (n + 1) = fun z => μ z * beurling (v n) z) (n : ℕ) (z : ℂ) :
      dz (fun ζ => dz (v (n + 1)) ζ) z
        = dz (fun ζ => dz μ ζ) z * beurling (v n) z
          + dz μ z * beurling (fun ζ => dz (v n) ζ) z
          + (dz μ z * beurling (fun ζ => dz (v n) ζ) z
            + μ z * beurling (fun ζ => dz (fun w => dz (v n) w) ζ) z) := by
  obtain ⟨hsm, hcs⟩ := hvprop n
  have hdzvn_sm : ContDiff ℝ ∞ (fun ζ => dz (v n) ζ) := (contDiff_wirtinger_of_top (v n) hsm).1
  have hdzvn_cs : HasCompactSupport (fun ζ => dz (v n) ζ) :=
    (hasCompactSupport_wirtinger (v n) hcs).1
  have hfun : (fun ζ => dz (v (n + 1)) ζ)
      = fun ζ => dz μ ζ * beurling (v n) ζ + μ ζ * beurling (fun w => dz (v n) w) ζ := by
    funext ζ; exact (smooth_beltrami_wirtinger hμs hvprop hvsucc n ζ).1
  rw [hfun]
  have hμd : DifferentiableAt ℝ (fun ζ => dz μ ζ) z :=
    differentiable_of_contDiff_top (contDiff_wirtinger_of_top μ hμs).1 z
  have hμd' : DifferentiableAt ℝ μ z := differentiable_of_contDiff_top hμs z
  have hS1 : DifferentiableAt ℝ (fun w => beurling (v n) w) z :=
    differentiable_of_contDiff_top (contDiff_beurling hsm hcs) z
  have hS2 : DifferentiableAt ℝ (fun w => beurling (fun ζ => dz (v n) ζ) w) z :=
    differentiable_of_contDiff_top (contDiff_beurling hdzvn_sm hdzvn_cs) z
  have hprod1 : DifferentiableAt ℝ (fun ζ => dz μ ζ * beurling (v n) ζ) z :=
    hμd.mul hS1
  have hprod2 : DifferentiableAt ℝ
      (fun ζ => μ ζ * beurling (fun w => dz (v n) w) ζ) z := hμd'.mul hS2
  rw [dz_add hprod1 hprod2, dz_mul hμd hS1, dz_mul hμd' hS2,
    (beurling_wirtinger_of_contDiff (v n) hsm hcs z).1,
    (beurling_wirtinger_of_contDiff (fun ζ => dz (v n) ζ) hdzvn_sm hdzvn_cs z).1]
  ring

private lemma smooth_beltrami_eLpNorm_recurrence {μ : ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    {p : ℝ≥0∞} {C M₁ M₂ : ℝ} (hp : 2 < p) (hμs : ContDiff ℝ ∞ μ)
    (hμc : HasCompactSupport μ) (hCb : IsCalderonZygmundBound beurling p C)
    (hvprop : ∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n))
    (hvsucc : ∀ n, v (n + 1) = fun z => μ z * beurling (v n) z)
    (hM₁ : ∀ z, ‖dz μ z‖ ≤ M₁) (hM₂ : ∀ z, ‖dz (fun w => dz μ w) z‖ ≤ M₂) :
    let k := (eLpNormEssSup μ volume).toReal
    let a := fun n => (eLpNorm (v n) p volume).toReal
    let b := fun n => (eLpNorm (fun z => dz (v n) z) p volume).toReal
    let c := fun n => (eLpNorm (fun z => dz (fun w => dz (v n) w) z) p volume).toReal
    (∀ n, a (n + 1) ≤ (k * C) * a n) ∧
    (∀ n, b (n + 1) ≤ M₁ * C * a n + (k * C) * b n) ∧
    (∀ n, c (n + 1) ≤ M₂ * C * a n + M₁ * C * b n + (M₁ * C * b n + (k * C) * c n)) := by
  set k : ℝ := (eLpNormEssSup μ volume).toReal with hkdef
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C := hCb.1
  have hr0 : 0 ≤ k * C := mul_nonneg hk0 hC0
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.le
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hrec := smooth_beltrami_wirtinger hμs hvprop hvsucc
  have hrec2 := smooth_beltrami_wirtinger_second hμs hvprop hvsucc
  have hmem : ∀ (u : ℂ → ℂ), Continuous u → HasCompactSupport u → MemLp u p volume :=
    fun u hu huc => hu.memLp_of_hasCompactSupport huc
  have hvmem : ∀ n, MemLp (v n) p volume := fun n =>
    hmem _ (hvprop n).1.continuous (hvprop n).2
  have hdzvmem : ∀ n, MemLp (fun ζ => dz (v n) ζ) p volume := fun n =>
    hmem _ ((contDiff_wirtinger_of_top _ (hvprop n).1).1).continuous
      ((hasCompactSupport_wirtinger _ (hvprop n).2).1)
  have hdz2vmem : ∀ n, MemLp (fun ζ => dz (fun w => dz (v n) w) ζ) p volume := fun n =>
    hmem _ ((contDiff_wirtinger_of_top _
      ((contDiff_wirtinger_of_top _ (hvprop n).1).1)).1).continuous
      ((hasCompactSupport_wirtinger _ ((hasCompactSupport_wirtinger _ (hvprop n).2).1)).1)
  -- ===== a.e. bound `‖μ‖ ≤ k`. =====
  have hμ_ae : ∀ᵐ z ∂(volume : Measure ℂ), ‖μ z‖ ≤ k := by
    have h1 : ∀ᵐ z ∂(volume : Measure ℂ), ‖μ z‖ₑ ≤ eLpNormEssSup μ volume :=
      ae_le_eLpNormEssSup
    have hfin : eLpNormEssSup μ volume ≠ ⊤ := by
      have h2 := (memLp_top_of_continuous_hasCompactSupport hμs.continuous hμc).eLpNorm_lt_top
      rw [eLpNorm_exponent_top hμs.continuous.aestronglyMeasurable] at h2
      exact h2.ne
    filter_upwards [h1] with z hz
    rw [← ofReal_norm] at hz
    have h3 := ENNReal.toReal_mono hfin hz
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h3
  -- ===== `Lᵖ` multiplication bound by an a.e.-bounded factor. =====
  have hmul : ∀ (afn h : ℂ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ᵐ z ∂(volume : Measure ℂ), ‖afn z‖ ≤ M) →
      AEStronglyMeasurable (fun z => afn z * h z) volume →
      eLpNorm (fun z => afn z * h z) p volume
        ≤ ENNReal.ofReal M * eLpNorm h p volume := by
    intro afn h M hM0 hb hm
    have hMnorm : ‖(M : ℂ)‖ = M := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0]
    have hpt : ∀ᵐ z ∂(volume : Measure ℂ), ‖afn z * h z‖ ≤ ‖(M : ℂ) * h z‖ := by
      filter_upwards [hb] with z hz
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hz.trans (le_of_eq hMnorm.symm)) (norm_nonneg _)
    calc eLpNorm (fun z => afn z * h z) p volume
        ≤ eLpNorm (fun z => (M : ℂ) * h z) p volume := eLpNorm_mono_ae hm hpt
      _ = ‖(M : ℂ)‖ₑ * eLpNorm h p volume := by
          have heq : (fun z => (M : ℂ) * h z) = (M : ℂ) • h := by
            funext z; rw [Pi.smul_apply, smul_eq_mul]
          rw [heq, eLpNorm_const_smul]
      _ = ENNReal.ofReal M * eLpNorm h p volume := by
          rw [← ofReal_norm, hMnorm]
  -- ===== The core term bound: `‖a·S u‖ₚ ≤ (M·C)·‖u‖ₚ`. =====
  have hterm : ∀ (M : ℝ) (afn u : ℂ → ℂ), 0 ≤ M →
      (∀ᵐ z ∂(volume : Measure ℂ), ‖afn z‖ ≤ M) → MemLp u p volume →
      AEStronglyMeasurable (fun z => afn z * beurling u z) volume →
      eLpNorm (fun z => afn z * beurling u z) p volume
        ≤ ENNReal.ofReal (M * C) * eLpNorm u p volume := by
    intro M afn u hM0 hb hu hm
    calc eLpNorm (fun z => afn z * beurling u z) p volume
        ≤ ENNReal.ofReal M * eLpNorm (beurling u) p volume := hmul afn _ M hM0 hb hm
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C * eLpNorm u p volume) :=
          mul_le_mul_right (hCb.2 u hu) _
      _ = ENNReal.ofReal (M * C) * eLpNorm u p volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM0]
  -- ===== The real-valued `Lᵖ` norms of the cascade. =====
  set a : ℕ → ℝ := fun n => (eLpNorm (v n) p volume).toReal with hadef
  set b : ℕ → ℝ := fun n => (eLpNorm (fun ζ => dz (v n) ζ) p volume).toReal with hbdef
  set c : ℕ → ℝ :=
    fun n => (eLpNorm (fun ζ => dz (fun w => dz (v n) w) ζ) p volume).toReal with hcdef
  -- Level 0: `a (n+1) ≤ (k·C)·a n`.
  have hab : ∀ n, a (n + 1) ≤ (k * C) * a n := by
    intro n
    have h1 : eLpNorm (v (n + 1)) p volume
        ≤ ENNReal.ofReal (k * C) * eLpNorm (v n) p volume := by
      rw [hvsucc n]
      exact hterm k μ (v n) hk0 hμ_ae (hvmem n)
        (hμs.continuous.mul (contDiff_beurling (hvprop n).1
          (hvprop n).2).continuous).aestronglyMeasurable
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvmem n).eLpNorm_lt_top.ne) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0] at h2
  -- Level 1: `b (n+1) ≤ M₁·C·a n + (k·C)·b n`.
  have hbb : ∀ n, b (n + 1) ≤ M₁ * C * a n + (k * C) * b n := by
    intro n
    obtain ⟨hsm, hcs⟩ := hvprop n
    have hfun : (fun ζ => dz (v (n + 1)) ζ)
        = fun ζ => dz μ ζ * beurling (v n) ζ
            + μ ζ * beurling (fun w => dz (v n) w) ζ := by
      funext ζ; exact (hrec n ζ).1
    have hcont1 : Continuous (fun ζ => dz μ ζ * beurling (v n) ζ) :=
      (contDiff_wirtinger_of_top μ hμs).1.continuous.mul (contDiff_beurling hsm hcs).continuous
    have hcont2 : Continuous (fun ζ => μ ζ * beurling (fun w => dz (v n) w) ζ) :=
      hμs.continuous.mul (contDiff_beurling (contDiff_wirtinger_of_top _ hsm).1
        (hasCompactSupport_wirtinger _ hcs).1).continuous
    have hadd : eLpNorm (fun ζ => dz (v (n + 1)) ζ) p volume
        ≤ ENNReal.ofReal (M₁ * C) * eLpNorm (v n) p volume
          + ENNReal.ofReal (k * C) * eLpNorm (fun w => dz (v n) w) p volume := by
      rw [hfun]
      refine le_trans
        (eLpNorm_add_le hp1) ?_
      exact add_le_add
        (hterm M₁ _ _ hM₁0 (Filter.Eventually.of_forall hM₁) (hvmem n)
          hcont1.aestronglyMeasurable)
        (hterm k μ _ hk0 hμ_ae (hdzvmem n) hcont2.aestronglyMeasurable)
    have hne1 : ENNReal.ofReal (M₁ * C) * eLpNorm (v n) p volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvmem n).eLpNorm_lt_top.ne
    have hne2 : ENNReal.ofReal (k * C) * eLpNorm (fun w => dz (v n) w) p volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdzvmem n).eLpNorm_lt_top.ne
    have h2 := ENNReal.toReal_mono (by
      rw [ENNReal.add_ne_top]; exact ⟨hne1, hne2⟩) hadd
    rwa [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hM₁0 hC0), ENNReal.toReal_ofReal hr0] at h2
  -- Level 2: `c (n+1) ≤ M₂·C·a n + M₁·C·b n + (M₁·C·b n + (k·C)·c n)`.
  have hcc : ∀ n, c (n + 1)
      ≤ (M₂ * C * a n + M₁ * C * b n) + (M₁ * C * b n + (k * C) * c n) := by
    intro n
    obtain ⟨hsm, hcs⟩ := hvprop n
    have hdzvn_sm : ContDiff ℝ ∞ (fun ζ => dz (v n) ζ) := (contDiff_wirtinger_of_top (v n) hsm).1
    have hdzvn_cs : HasCompactSupport (fun ζ => dz (v n) ζ) :=
      (hasCompactSupport_wirtinger (v n) hcs).1
    have hfun : (fun ζ => dz (fun w => dz (v (n + 1)) w) ζ)
        = fun ζ => (dz (fun w => dz μ w) ζ * beurling (v n) ζ
            + dz μ ζ * beurling (fun w => dz (v n) w) ζ)
          + (dz μ ζ * beurling (fun w => dz (v n) w) ζ
            + μ ζ * beurling (fun w => dz (fun t => dz (v n) t) w) ζ) := by
      funext ζ
      exact hrec2 n ζ
    have hcA : Continuous (fun ζ => dz (fun w => dz μ w) ζ * beurling (v n) ζ) :=
      ((contDiff_wirtinger_of_top _ (contDiff_wirtinger_of_top μ hμs).1).1).continuous.mul
        (contDiff_beurling hsm hcs).continuous
    have hcB : Continuous (fun ζ => dz μ ζ * beurling (fun w => dz (v n) w) ζ) :=
      (contDiff_wirtinger_of_top μ hμs).1.continuous.mul
        (contDiff_beurling hdzvn_sm hdzvn_cs).continuous
    have hcC : Continuous
        (fun ζ => μ ζ * beurling (fun w => dz (fun t => dz (v n) t) w) ζ) :=
      hμs.continuous.mul (contDiff_beurling (contDiff_wirtinger_of_top _ hdzvn_sm).1
        (hasCompactSupport_wirtinger _ hdzvn_cs).1).continuous
    have htA : eLpNorm (fun ζ => dz (fun w => dz μ w) ζ * beurling (v n) ζ) p volume
        ≤ ENNReal.ofReal (M₂ * C) * eLpNorm (v n) p volume :=
      hterm M₂ _ _ hM₂0 (Filter.Eventually.of_forall hM₂) (hvmem n)
        hcA.aestronglyMeasurable
    have htB : eLpNorm (fun ζ => dz μ ζ * beurling (fun w => dz (v n) w) ζ) p volume
        ≤ ENNReal.ofReal (M₁ * C) * eLpNorm (fun w => dz (v n) w) p volume :=
      hterm M₁ _ _ hM₁0 (Filter.Eventually.of_forall hM₁) (hdzvmem n)
        hcB.aestronglyMeasurable
    have htC : eLpNorm
        (fun ζ => μ ζ * beurling (fun w => dz (fun t => dz (v n) t) w) ζ) p volume
        ≤ ENNReal.ofReal (k * C)
            * eLpNorm (fun w => dz (fun t => dz (v n) t) w) p volume :=
      hterm k μ _ hk0 hμ_ae (hdz2vmem n) hcC.aestronglyMeasurable
    have hadd : eLpNorm (fun ζ => dz (fun w => dz (v (n + 1)) w) ζ) p volume
        ≤ (ENNReal.ofReal (M₂ * C) * eLpNorm (v n) p volume
            + ENNReal.ofReal (M₁ * C) * eLpNorm (fun w => dz (v n) w) p volume)
          + (ENNReal.ofReal (M₁ * C) * eLpNorm (fun w => dz (v n) w) p volume
            + ENNReal.ofReal (k * C)
                * eLpNorm (fun w => dz (fun t => dz (v n) t) w) p volume) := by
      rw [hfun]
      refine le_trans (eLpNorm_add_le hp1) ?_
      refine add_le_add ?_ ?_
      · exact le_trans (eLpNorm_add_le hp1) (add_le_add htA htB)
      · exact le_trans (eLpNorm_add_le hp1) (add_le_add htB htC)
    have hneA : ENNReal.ofReal (M₂ * C) * eLpNorm (v n) p volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvmem n).eLpNorm_lt_top.ne
    have hneB : ENNReal.ofReal (M₁ * C) * eLpNorm (fun w => dz (v n) w) p volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdzvmem n).eLpNorm_lt_top.ne
    have hneC : ENNReal.ofReal (k * C)
        * eLpNorm (fun w => dz (fun t => dz (v n) t) w) p volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdz2vmem n).eLpNorm_lt_top.ne
    have hneAB : ENNReal.ofReal (M₂ * C) * eLpNorm (v n) p volume
        + ENNReal.ofReal (M₁ * C) * eLpNorm (fun w => dz (v n) w) p volume ≠ ⊤ := by
      rw [ENNReal.add_ne_top]; exact ⟨hneA, hneB⟩
    have hneBC : ENNReal.ofReal (M₁ * C) * eLpNorm (fun w => dz (v n) w) p volume
        + ENNReal.ofReal (k * C)
            * eLpNorm (fun w => dz (fun t => dz (v n) t) w) p volume ≠ ⊤ := by
      rw [ENNReal.add_ne_top]; exact ⟨hneB, hneC⟩
    have h2 := ENNReal.toReal_mono (by
      rw [ENNReal.add_ne_top]; exact ⟨hneAB, hneBC⟩) hadd
    rwa [ENNReal.toReal_add hneAB hneBC, ENNReal.toReal_add hneA hneB,
      ENNReal.toReal_add hneB hneC, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hM₂0 hC0),
      ENNReal.toReal_ofReal (mul_nonneg hM₁0 hC0), ENNReal.toReal_ofReal hr0] at h2
  exact ⟨hab, hbb, hcc⟩

private lemma geometric_bound_of_recurrence {a : ℕ → ℝ} {r q A : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hqr : q < r) (hA : 0 ≤ A) (ha0 : 0 ≤ a 0)
    (hrec : ∀ n, a (n + 1) ≤ A * r ^ n + q * a n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, a n ≤ D * r ^ n := by
  set D := a 0 + A / (r - q)
  have hgap : 0 < r - q := sub_pos.mpr hqr
  have hD : 0 ≤ D := add_nonneg ha0 (div_nonneg hA hgap.le)
  have hmul : A ≤ (r - q) * D := by
    change A ≤ (r - q) * (a 0 + A / (r - q))
    rw [mul_add, mul_div_cancel₀ _ hgap.ne']
    exact le_add_of_nonneg_left (mul_nonneg hgap.le ha0)
  refine ⟨D, hD, ?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact le_add_of_nonneg_right (div_nonneg hA hgap.le)
  | succ n ih =>
    calc a (n + 1) ≤ A * r ^ n + q * a n := hrec n
      _ ≤ A * r ^ n + q * (D * r ^ n) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hq)
      _ = (A + q * D) * r ^ n := by ring
      _ ≤ ((r - q) * D + q * D) * r ^ n :=
        mul_le_mul_of_nonneg_right (add_le_add hmul le_rfl) (pow_nonneg hr _)
      _ = D * r ^ (n + 1) := by rw [pow_succ]; ring

private lemma smooth_beltrami_neumann_geometric_bound {μ g : ℂ → ℂ} {p : ℝ≥0∞} {C R : ℝ}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hCb : IsCalderonZygmundBound beurling p C)
    (hcontr : (eLpNormEssSup μ volume).toReal * C < 1)
    (hsupp : ∀ z : ℂ, R < ‖z‖ → μ z = 0 ∧ g z = 0) :
    ∃ (r' Kv Kdz Kdb : ℝ), 0 < r' ∧ r' < 1 ∧ 0 ≤ Kdz ∧ ∀ n z,
      let v := ((fun w z => μ z * beurling w z)^[n] g)
      ‖v z‖ ≤ Kv * r' ^ n ∧ ‖dz v z‖ ≤ Kdz * r' ^ n ∧ ‖dzbar v z‖ ≤ Kdb * r' ^ n := by
  set k : ℝ := (eLpNormEssSup μ volume).toReal
  have hC0 : 0 ≤ C := hCb.1
  have hr0 : 0 ≤ k * C := mul_nonneg ENNReal.toReal_nonneg hC0
  have hr1 : k * C < 1 := hcontr
  set r' : ℝ := (k * C + 1) / 2 with hr'def
  have hr'0 : 0 < r' := by rw [hr'def]; linarith only [hr0]
  have hrr' : k * C < r' := by rw [hr'def]; linarith only [hr1]
  have hr'1 : r' < 1 := by rw [hr'def]; linarith only [hr1]
  have hr'pow (n : ℕ) : 0 ≤ r' ^ n := pow_nonneg hr'0.le n
  -- ===== The Neumann iterates. =====
  set T : (ℂ → ℂ) → (ℂ → ℂ) := fun w z => μ z * beurling w z with hTdef
  set v : ℕ → ℂ → ℂ := fun n => T^[n] g with hvdef
  have hvsucc : ∀ n, v (n + 1) = fun z => μ z * beurling (v n) z := by
    intro n
    simp only [hvdef]
    rw [Function.iterate_succ_apply']
  have hvprop := smooth_beltrami_neumann_support hμs hμc hgs hgc hsupp
  have hrec := smooth_beltrami_wirtinger hμs (fun n => ⟨(hvprop n).1, (hvprop n).2.1⟩) hvsucc
  -- ===== Sup-norm bounds for the fixed smooth data. =====
  obtain ⟨M₀, hM₀⟩ := hμs.continuous.bounded_above_of_compact_support hμc
  obtain ⟨M₁, hM₁⟩ :=
    (contDiff_wirtinger_of_top μ hμs).1.continuous.bounded_above_of_compact_support
      (hasCompactSupport_wirtinger μ hμc).1
  obtain ⟨M₂, hM₂⟩ := ((contDiff_wirtinger_of_top (fun ζ => dz μ ζ)
    (contDiff_wirtinger_of_top μ hμs).1).1).continuous.bounded_above_of_compact_support
    ((hasCompactSupport_wirtinger (fun ζ => dz μ ζ) (hasCompactSupport_wirtinger μ hμc).1).1)
  obtain ⟨M₃, hM₃⟩ :=
    (contDiff_wirtinger_of_top μ hμs).2.continuous.bounded_above_of_compact_support
      (hasCompactSupport_wirtinger μ hμc).2
  have hM₀0 : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ 0)
  have hM₁0 : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂ 0)
  have hM₃0 : 0 ≤ M₃ := le_trans (norm_nonneg _) (hM₃ 0)
  set a : ℕ → ℝ := fun n => (eLpNorm (v n) p volume).toReal
  set b : ℕ → ℝ := fun n => (eLpNorm (fun ζ => dz (v n) ζ) p volume).toReal
  set c : ℕ → ℝ := fun n => (eLpNorm (fun ζ => dz (fun w => dz (v n) w) ζ) p volume).toReal
  have hrs :
      (∀ n, a (n + 1) ≤ (k * C) * a n) ∧
      (∀ n, b (n + 1) ≤ M₁ * C * a n + (k * C) * b n) ∧
      (∀ n, c (n + 1) ≤ M₂ * C * a n + M₁ * C * b n + (M₁ * C * b n + (k * C) * c n)) :=
    smooth_beltrami_eLpNorm_recurrence hp hμs hμc hCb
      (fun n => ⟨(hvprop n).1, (hvprop n).2.1⟩) hvsucc hM₁ hM₂
  obtain ⟨hab, hbb, hcc⟩ := hrs
  obtain ⟨D₀, hD₀0, haD⟩ := geometric_bound_of_recurrence (a := a) (A := 0)
    hr'0.le hr0 hrr' le_rfl ENNReal.toReal_nonneg
    (fun n => by simpa only [zero_mul, zero_add] using hab n)
  have hA₁ : 0 ≤ M₁ * C := mul_nonneg hM₁0 hC0
  obtain ⟨D₁, hD₁0, hbD⟩ := geometric_bound_of_recurrence (a := b) hr'0.le hr0 hrr'
    (mul_nonneg hA₁ hD₀0) ENNReal.toReal_nonneg (fun n => by
      refine (hbb n).trans ?_
      rw [mul_assoc (M₁ * C) D₀]
      exact add_le_add (mul_le_mul_of_nonneg_left (haD n) hA₁) le_rfl)
  have hA₂ : 0 ≤ M₂ * C := mul_nonneg hM₂0 hC0
  have hA := add_nonneg (mul_nonneg hA₂ hD₀0)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA₁) hD₁0)
  obtain ⟨D₂, _, hcD⟩ := geometric_bound_of_recurrence (a := c) hr'0.le hr0 hrr' hA
    ENNReal.toReal_nonneg (fun n => by
      have ha := mul_le_mul_of_nonneg_left (haD n) hA₂
      have hb := mul_le_mul_of_nonneg_left (hbD n) hA₁
      refine (hcc n).trans ((add_le_add (add_le_add ha hb) (add_le_add hb le_rfl)).trans ?_)
      apply le_of_eq
      ring)
  have hmem : ∀ (u : ℂ → ℂ), Continuous u → HasCompactSupport u → MemLp u p volume :=
    fun u hu huc => hu.memLp_of_hasCompactSupport huc
  -- ===== The uniform sup bound for the Cauchy transform. =====
  obtain ⟨CR, hCR0, hCR⟩ := norm_cauchyTransform_le_of_memLp_support (R := R) hp hp'
  -- Vanishing of iterate derivatives outside the support ball.
  have hdzv_van : ∀ n, ∀ z, R < ‖z‖ → dz (v n) z = 0 := fun n z hz =>
    (wirtinger_zero_outside_closedBall (v n) (hvprop n).2.2 z hz).1
  -- Sup bound for `S u` through the potential bound: `‖S u‖∞ ≤ CR·‖∂u‖ₚ`.
  have hSsup : ∀ (u : ℂ → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ z, R < ‖z‖ → u z = 0) → ∀ z,
      ‖beurling u z‖ ≤ CR * (eLpNorm (fun ζ => dz u ζ) p volume).toReal := by
    intro u hu huc huv z
    rw [beurling_eq_cauchyTransform_dz hu huc z]
    exact hCR _ (hmem _ ((contDiff_wirtinger_of_top u hu).1).continuous
      ((hasCompactSupport_wirtinger u huc).1))
      (fun w hw => (wirtinger_zero_outside_closedBall u huv w hw).1) z
  -- Sup decay of the transforms of the iterates.
  have hsupS : ∀ n z, ‖beurling (v n) z‖ ≤ CR * (D₁ * r' ^ n) := by
    intro n z
    refine le_trans (hSsup (v n) (hvprop n).1 (hvprop n).2.1 (hvprop n).2.2 z) ?_
    exact mul_le_mul_of_nonneg_left (hbD n) hCR0
  have hsupSdz : ∀ n z, ‖beurling (fun ζ => dz (v n) ζ) z‖ ≤ CR * (D₂ * r' ^ n) := by
    intro n z
    refine le_trans (hSsup (fun ζ => dz (v n) ζ) ((contDiff_wirtinger_of_top _ (hvprop n).1).1)
      ((hasCompactSupport_wirtinger _ (hvprop n).2.1).1) (hdzv_van n) z) ?_
    exact mul_le_mul_of_nonneg_left (hcD n) hCR0
  -- Sup bounds for the data `g`.
  obtain ⟨Mg, hMg⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  obtain ⟨Mg₁, hMg₁⟩ :=
    ((contDiff_wirtinger_of_top g hgs).1).continuous.bounded_above_of_compact_support
      ((hasCompactSupport_wirtinger g hgc).1)
  obtain ⟨Mg₂, hMg₂⟩ :=
    ((contDiff_wirtinger_of_top g hgs).2).continuous.bounded_above_of_compact_support
      ((hasCompactSupport_wirtinger g hgc).2)
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg 0)
  have hMg₁0 : 0 ≤ Mg₁ := le_trans (norm_nonneg _) (hMg₁ 0)
  have hMg₂0 : 0 ≤ Mg₂ := le_trans (norm_nonneg _) (hMg₂ 0)
  -- ===== Geometric sup decay of the iterates and their first derivatives. =====
  set Kv : ℝ := max Mg (M₀ * (CR * D₁) / r') with hKvdef
  have hKv0 : 0 ≤ Kv := le_trans hMg0 (le_max_left _ _)
  have hKv : ∀ n z, ‖v n z‖ ≤ Kv * r' ^ n := by
    intro n z
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      exact le_trans (hMg z) (le_max_left _ _)
    | succ n =>
      have h1 : v (n + 1) z = μ z * beurling (v n) z := congrFun (hvsucc n) z
      rw [h1, norm_mul]
      calc ‖μ z‖ * ‖beurling (v n) z‖
          ≤ M₀ * (CR * (D₁ * r' ^ n)) :=
            mul_le_mul (hM₀ z) (hsupS n z) (norm_nonneg _) hM₀0
        _ = (M₀ * (CR * D₁) / r') * r' ^ (n + 1) := by
            rw [pow_succ]; field_simp
        _ ≤ Kv * r' ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (hr'pow (n + 1))
  set Kdz : ℝ := max Mg₁ ((M₁ * (CR * D₁) + M₀ * (CR * D₂)) / r') with hKdzdef
  have hKdz0 : 0 ≤ Kdz := le_trans hMg₁0 (le_max_left _ _)
  have hKdz : ∀ n z, ‖dz (v n) z‖ ≤ Kdz * r' ^ n := by
    intro n z
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      exact le_trans (hMg₁ z) (le_max_left _ _)
    | succ n =>
      rw [(hrec n z).1]
      calc ‖dz μ z * beurling (v n) z + μ z * beurling (fun ζ => dz (v n) ζ) z‖
          ≤ ‖dz μ z * beurling (v n) z‖
            + ‖μ z * beurling (fun ζ => dz (v n) ζ) z‖ := norm_add_le _ _
        _ = ‖dz μ z‖ * ‖beurling (v n) z‖
            + ‖μ z‖ * ‖beurling (fun ζ => dz (v n) ζ) z‖ := by rw [norm_mul, norm_mul]
        _ ≤ M₁ * (CR * (D₁ * r' ^ n)) + M₀ * (CR * (D₂ * r' ^ n)) :=
            add_le_add (mul_le_mul (hM₁ z) (hsupS n z) (norm_nonneg _) hM₁0)
              (mul_le_mul (hM₀ z) (hsupSdz n z) (norm_nonneg _) hM₀0)
        _ = ((M₁ * (CR * D₁) + M₀ * (CR * D₂)) / r') * r' ^ (n + 1) := by
            rw [pow_succ]; field_simp
        _ ≤ Kdz * r' ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (hr'pow (n + 1))
  set Kdb : ℝ := max Mg₂ ((M₃ * (CR * D₁) + M₀ * Kdz) / r') with hKdbdef
  have hKdb0 : 0 ≤ Kdb := le_trans hMg₂0 (le_max_left _ _)
  have hKdb : ∀ n z, ‖dzbar (v n) z‖ ≤ Kdb * r' ^ n := by
    intro n z
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      exact le_trans (hMg₂ z) (le_max_left _ _)
    | succ n =>
      rw [(hrec n z).2]
      calc ‖dzbar μ z * beurling (v n) z + μ z * dz (v n) z‖
          ≤ ‖dzbar μ z * beurling (v n) z‖ + ‖μ z * dz (v n) z‖ := norm_add_le _ _
        _ = ‖dzbar μ z‖ * ‖beurling (v n) z‖ + ‖μ z‖ * ‖dz (v n) z‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ M₃ * (CR * (D₁ * r' ^ n)) + M₀ * (Kdz * r' ^ n) :=
            add_le_add (mul_le_mul (hM₃ z) (hsupS n z) (norm_nonneg _) hM₃0)
              (mul_le_mul (hM₀ z) (hKdz n z) (norm_nonneg _) hM₀0)
        _ = ((M₃ * (CR * D₁) + M₀ * Kdz) / r') * r' ^ (n + 1) := by
            rw [pow_succ]; field_simp
        _ ≤ Kdb * r' ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (hr'pow (n + 1))
  exact ⟨r', Kv, Kdz, Kdb, hr'0, hr'1, hKdz0, fun n z => ⟨hKv n z, hKdz n z, hKdb n z⟩⟩

private lemma eLpNorm_toReal_le_of_bound_on_support_ball {p : ℝ≥0∞} {R t : ℝ} {w : ℂ → ℂ}
    (hp0 : p ≠ 0) (hp' : p ≠ ⊤) (hwm : AEStronglyMeasurable w volume)
    (ht : 0 ≤ t) (hb : ∀ z, ‖w z‖ ≤ t) (hv : ∀ z, R < ‖z‖ → w z = 0) :
    (eLpNorm w p volume).toReal
      ≤ t * ((volume (Metric.closedBall (0 : ℂ) R)) ^ (1 / p.toReal)).toReal := by
  have hpt0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hVfin : volume (Metric.closedBall (0 : ℂ) R) ≠ ⊤ :=
    ((isCompact_closedBall (0 : ℂ) R).measure_lt_top).ne
  have hmono : eLpNorm w p volume
      ≤ eLpNorm ((Metric.closedBall (0 : ℂ) R).indicator (fun _ => t)) p volume := by
    apply eLpNorm_mono hwm
    intro ζ
    by_cases hζ : ζ ∈ Metric.closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem hζ, Real.norm_eq_abs, abs_of_nonneg ht]
      exact hb ζ
    · rw [Set.indicator_of_notMem hζ]
      have hout : R < ‖ζ‖ := by
        rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hζ
      rw [hv ζ hout]
      simp
  rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet hp0 hp'] at hmono
  have hne : ‖t‖ₑ * volume (Metric.closedBall (0 : ℂ) R) ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg zero_le_one hpt0.le) hVfin).ne
    rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono hne hmono
  rwa [ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_of_nonneg ht] at h2

/-- **Regularity of the Beltrami fixed point for smooth data** (AIM
Lemma 5.2.1 / Theorem 5.2.2, the regularity content). For a smooth compactly
supported multiplier `μ` and datum `g`, and contraction data at an exponent
`p > 2`, the fixed-point equation `φ = μ·Sφ + g` has a solution `φ ∈ Lᵖ`,
vanishing outside the common support ball, which is **continuous with
continuous Beurling transform** and satisfies the equation **pointwise**.
Internally: the `Lᵖ` fixed point of the proved `exists_lp_fixedPoint_beltrami`
is `W^{1,p}` (differentiate the equation: `∂φ` solves the same-multiplier
equation with datum `∂μ·Sφ + ∂g`), hence Hölder continuous by the Morrey
embedding (`Analysis/Sobolev/Morrey/OscillationBound.lean`), and `S` preserves
the Hölder class of compactly supported fields; continuity of both sides
upgrades the a.e. equation to a pointwise one. -/
theorem exists_continuous_fixedPoint_beltrami_of_contDiff {μ g : ℂ → ℂ}
    {p : ℝ≥0∞} {C R : ℝ}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hCb : IsCalderonZygmundBound beurling p C)
    (hcontr : (eLpNormEssSup μ volume).toReal * C < 1)
    (hsupp : ∀ z : ℂ, R < ‖z‖ → μ z = 0 ∧ g z = 0) :
    ∃ φ : ℂ → ℂ, MemLp φ p volume ∧ (∀ z : ℂ, R < ‖z‖ → φ z = 0) ∧
      Continuous φ ∧ Continuous (beurling φ) ∧
      ∀ z : ℂ, φ z = μ z * beurling φ z + g z := by
  classical
  have hp0 : p ≠ 0 := (lt_trans (by norm_num) hp).ne'
  -- ===== The Neumann iterates. =====
  set T : (ℂ → ℂ) → (ℂ → ℂ) := fun w z => μ z * beurling w z with hTdef
  set v : ℕ → ℂ → ℂ := fun n => T^[n] g with hvdef
  have hvsucc : ∀ n, v (n + 1) = fun z => μ z * beurling (v n) z := by
    intro n
    simp only [hvdef]
    rw [Function.iterate_succ_apply']
  have hvprop := smooth_beltrami_neumann_support hμs hμc hgs hgc hsupp
  obtain ⟨r', Kv, Kdz, Kdb, hr'0, hr'1, hKdz0, hbound⟩ :=
    smooth_beltrami_neumann_geometric_bound hp hp' hμs hμc hgs hgc hCb hcontr hsupp
  have hr'pow (n : ℕ) : 0 ≤ r' ^ n := pow_nonneg hr'0.le n
  have hKv n z := (hbound n z).1
  have hKdz n z := (hbound n z).2.1
  have hKdb n z := (hbound n z).2.2
  obtain ⟨CR, hCR0, hCR⟩ := norm_cauchyTransform_le_of_memLp_support (R := R) hp hp'
  have hdzv_van n z hz := (wirtinger_zero_outside_closedBall (v n) (hvprop n).2.2 z hz).1
  have hmem : ∀ (u : ℂ → ℂ), Continuous u → HasCompactSupport u → MemLp u p volume :=
    fun u hu huc => hu.memLp_of_hasCompactSupport huc
  have hdzvmem n := hmem (fun z => dz (v n) z)
    (contDiff_wirtinger_of_top _ (hvprop n).1).1.continuous
    (hasCompactSupport_wirtinger _ (hvprop n).2.1).1
  -- ===== Summability of the geometric envelopes. =====
  have hgeom : Summable (fun n : ℕ => r' ^ n) :=
    summable_geometric_of_lt_one hr'0.le hr'1
  have hsum_v : Summable (fun n => Kv * r' ^ n) := hgeom.mul_left Kv
  have hsum_dz : Summable (fun n => Kdz * r' ^ n) := hgeom.mul_left Kdz
  have hsum_db : Summable (fun n => Kdb * r' ^ n) := hgeom.mul_left Kdb
  -- ===== The limit functions. =====
  set φ : ℂ → ℂ := fun z => ∑' n, v n z with hφdef
  set u₁ : ℂ → ℂ := fun z => ∑' n, dz (v n) z with hu₁def
  have hφcont : Continuous φ :=
    continuous_tsum (fun n => (hvprop n).1.continuous) hsum_v (fun n z => hKv n z)
  have hu₁cont : Continuous u₁ :=
    continuous_tsum (fun n => ((contDiff_wirtinger_of_top _ (hvprop n).1).1).continuous) hsum_dz
      (fun n z => hKdz n z)
  have hφvan : ∀ z, R < ‖z‖ → φ z = 0 := by
    intro z hz
    have h0 : ∀ n, v n z = 0 := fun n => (hvprop n).2.2 z hz
    simp only [hφdef]
    rw [tsum_congr h0, tsum_zero]
  have hu₁van : ∀ z, R < ‖z‖ → u₁ z = 0 := by
    intro z hz
    have h0 : ∀ n, dz (v n) z = 0 := fun n => hdzv_van n z hz
    simp only [hu₁def]
    rw [tsum_congr h0, tsum_zero]
  have hφcs : HasCompactSupport φ := hasCompactSupport_of_zero_outside_closedBall φ hφvan
  have hu₁cs : HasCompactSupport u₁ := hasCompactSupport_of_zero_outside_closedBall u₁ hu₁van
  have hφmem : MemLp φ p volume := hmem φ hφcont hφcs
  obtain ⟨hφC1, hφdz⟩ := contDiffOne_wirtinger_tsum (fun n => (hvprop n).1)
    hsum_v hsum_dz hsum_db hKv hKdz hKdb
  set s : ℕ → ℂ → ℂ := fun m z => ∑ n ∈ Finset.range m, v n z with hsdef
  set ds : ℕ → ℂ → ℂ := fun m z => ∑ n ∈ Finset.range m, dz (v n) z with hdsdef
  -- ===== `S φ = P (∂φ)` pointwise (`φ` is `C¹` with compact support). =====
  have hbeurφ : ∀ z, beurling φ z = cauchyTransform (fun ζ => dz φ ζ) z := by
    intro z
    rw [beurling, cauchyTransform]
    congr 1
    refine Filter.Tendsto.limUnder_eq ?_
    have hcz : ∀ r : ℝ, czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r φ z
        = czOperator beurlingKernel r φ z := fun r => rfl
    simpa only [hcz] using czOperator_beurling_tendsto_smooth hφC1 hφcs z
  have hdzφfun : (fun ζ => dz φ ζ) = u₁ := by funext ζ; exact hφdz ζ
  have hbeurφ' : ∀ z, beurling φ z = cauchyTransform u₁ z := by
    intro z; rw [hbeurφ z, hdzφfun]
  have hSφcont : Continuous (beurling φ) := by
    have hfun : beurling φ = cauchyTransform u₁ := funext hbeurφ'
    rw [hfun]
    exact continuous_cauchyTransform_of_memLp_of_support hp hp'
      (hmem u₁ hu₁cont hu₁cs) hu₁van
  -- ===== Finite additivity of the Cauchy transform over the partial sums. =====
  have hds_cont : ∀ m, Continuous (fun ζ => ds m ζ) := by
    intro m
    have hc : ∀ n ∈ Finset.range m, Continuous (fun ζ => dz (v n) ζ) := fun n _ =>
      ((contDiff_wirtinger_of_top _ (hvprop n).1).1).continuous
    simpa only [hdsdef] using continuous_finsetSum _ hc
  have hds_van : ∀ m, ∀ ζ, R < ‖ζ‖ → ds m ζ = 0 := by
    intro m ζ hζ
    simp only [hdsdef]
    exact Finset.sum_eq_zero (fun n _ => hdzv_van n ζ hζ)
  have hPadd : ∀ m z, (∑ n ∈ Finset.range m,
      cauchyTransform (fun ζ => dz (v n) ζ) z) = cauchyTransform (fun ζ => ds m ζ) z := by
    intro m z
    have hint : ∀ n ∈ Finset.range m,
        Integrable (fun ζ => dz (v n) ζ / (ζ - z)) volume := fun n _ =>
      integrable_div_sub_of_memLp_of_support hp hp' (hdzvmem n) (hdzv_van n) z
    simp only [cauchyTransform]
    rw [← Finset.mul_sum]
    congr 1
    rw [← MeasureTheory.integral_finsetSum _ hint]
    congr 1
    funext ζ
    simp only [hdsdef]
    rw [Finset.sum_div]
  let Vp : ℝ := ((volume (Metric.closedBall (0 : ℂ) R)) ^ (1 / p.toReal)).toReal
  -- ===== The pointwise fixed-point equation. =====
  have heqn : ∀ z : ℂ, φ z = μ z * beurling φ z + g z := by
    intro z
    -- The partial-sum recursion at `z`.
    have hids : ∀ m, s (m + 1) z
        = μ z * cauchyTransform (fun ζ => ds m ζ) z + g z := by
      intro m
      have hv0 : v 0 z = g z := by
        simp only [hvdef]; rw [Function.iterate_zero_apply]
      have h1 : s (m + 1) z = (∑ n ∈ Finset.range m, v (n + 1) z) + g z := by
        simp only [hsdef]
        rw [Finset.sum_range_succ', hv0]
      have h2 : ∀ n, v (n + 1) z
          = μ z * cauchyTransform (fun ζ => dz (v n) ζ) z := by
        intro n
        rw [congrFun (hvsucc n) z,
          beurling_eq_cauchyTransform_dz (hvprop n).1 (hvprop n).2.1 z]
      rw [h1, Finset.sum_congr rfl (fun n _ => h2 n), ← Finset.mul_sum, hPadd m z]
    -- LHS: the partial sums converge to `φ z`.
    have hsummz : Summable (fun n => v n z) :=
      Summable.of_norm_bounded hsum_v (fun n => hKv n z)
    have hφz : Tendsto (fun m => s m z) atTop (𝓝 (φ z)) :=
      hsummz.hasSum.tendsto_sum_nat
    have hL : Tendsto (fun m => s (m + 1) z) atTop (𝓝 (φ z)) :=
      hφz.comp (tendsto_add_atTop_nat 1)
    -- RHS: `P (ds m) z → P u₁ z` by the uniform tail bound.
    have hu₁intz : Integrable (fun ζ => u₁ ζ / (ζ - z)) volume :=
      integrable_div_sub_of_memLp_of_support hp hp' (hmem u₁ hu₁cont hu₁cs) hu₁van z
    have hPdiff : ∀ m, cauchyTransform (fun ζ => ds m ζ) z - cauchyTransform u₁ z
        = cauchyTransform (fun ζ => ds m ζ - u₁ ζ) z := by
      intro m
      simp only [cauchyTransform]
      rw [← mul_sub]
      congr 1
      rw [← MeasureTheory.integral_sub
        (integrable_div_sub_of_memLp_of_support hp hp'
          (hmem _ (hds_cont m) (hasCompactSupport_of_zero_outside_closedBall _ (hds_van m)))
          (hds_van m) z) hu₁intz]
      congr 1
      funext ζ
      rw [← sub_div]
    have htail : ∀ m ζ, ‖ds m ζ - u₁ ζ‖ ≤ Kdz * (1 - r')⁻¹ * r' ^ m := by
      intro m ζ
      have hsummdzζ : Summable (fun n => dz (v n) ζ) :=
        Summable.of_norm_bounded hsum_dz (fun n => hKdz n ζ)
      have hsplit : ds m ζ + ∑' i, dz (v (i + m)) ζ = u₁ ζ := by
        simp only [hdsdef, hu₁def]
        exact hsummdzζ.sum_add_tsum_nat_add m
      have heqm : ds m ζ - u₁ ζ = -(∑' i, dz (v (i + m)) ζ) := by
        rw [← hsplit]; ring
      rw [heqm, norm_neg]
      have hb : ∀ i, ‖dz (v (i + m)) ζ‖ ≤ Kdz * r' ^ m * r' ^ i := by
        intro i
        calc ‖dz (v (i + m)) ζ‖ ≤ Kdz * r' ^ (i + m) := hKdz (i + m) ζ
          _ = Kdz * r' ^ m * r' ^ i := by rw [pow_add]; ring
      have hsum_geom : Summable (fun i : ℕ => Kdz * r' ^ m * r' ^ i) :=
        hgeom.mul_left _
      have hsumnorm : Summable (fun i => ‖dz (v (i + m)) ζ‖) :=
        Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hsum_geom
      calc ‖∑' i, dz (v (i + m)) ζ‖
          ≤ ∑' i, ‖dz (v (i + m)) ζ‖ := norm_tsum_le_tsum_norm hsumnorm
        _ ≤ ∑' i, Kdz * r' ^ m * r' ^ i := Summable.tsum_le_tsum hb hsumnorm hsum_geom
        _ = Kdz * r' ^ m * (1 - r')⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr'0.le hr'1]
        _ = Kdz * (1 - r')⁻¹ * r' ^ m := by ring
    have hPtail : ∀ m, ‖cauchyTransform (fun ζ => ds m ζ - u₁ ζ) z‖
        ≤ CR * (Kdz * (1 - r')⁻¹ * r' ^ m * Vp) := by
      intro m
      have hcontm : Continuous (fun ζ => ds m ζ - u₁ ζ) := (hds_cont m).sub hu₁cont
      have hvanm : ∀ ζ, R < ‖ζ‖ → ds m ζ - u₁ ζ = 0 := by
        intro ζ hζ; rw [hds_van m ζ hζ, hu₁van ζ hζ, sub_zero]
      have ht0 : 0 ≤ Kdz * (1 - r')⁻¹ * r' ^ m :=
        mul_nonneg (mul_nonneg hKdz0 (inv_nonneg.mpr (by linarith))) (hr'pow m)
      have hcs := hasCompactSupport_of_zero_outside_closedBall _ hvanm
      have h1 := hCR _ (hmem _ hcontm hcs) hvanm z
      refine le_trans h1 ?_
      exact mul_le_mul_of_nonneg_left
        (eLpNorm_toReal_le_of_bound_on_support_ball hp0 hp' hcontm.aestronglyMeasurable
          ht0 (fun ζ => htail m ζ) hvanm) hCR0
    have hto0 : Tendsto (fun m => CR * (Kdz * (1 - r')⁻¹ * r' ^ m * Vp)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => r' ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr'0.le hr'1
      have h2 : (fun m => CR * (Kdz * (1 - r')⁻¹ * r' ^ m * Vp))
          = fun m => (CR * (Kdz * (1 - r')⁻¹) * Vp) * r' ^ m := by
        funext m; ring
      rw [h2]
      simpa using h1.const_mul (CR * (Kdz * (1 - r')⁻¹) * Vp)
    have hPconv : Tendsto (fun m => cauchyTransform (fun ζ => ds m ζ) z) atTop
        (𝓝 (cauchyTransform u₁ z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hto0
      rw [hPdiff m]
      exact hPtail m
    have hR : Tendsto (fun m => μ z * cauchyTransform (fun ζ => ds m ζ) z + g z)
        atTop (𝓝 (μ z * cauchyTransform u₁ z + g z)) :=
      (hPconv.const_mul (μ z)).add_const (g z)
    have hL' : Tendsto (fun m => s (m + 1) z) atTop
        (𝓝 (μ z * cauchyTransform u₁ z + g z)) := by
      have hfe : (fun m => s (m + 1) z)
          = fun m => μ z * cauchyTransform (fun ζ => ds m ζ) z + g z := funext hids
      rw [hfe]; exact hR
    have hkey : φ z = μ z * cauchyTransform u₁ z + g z := tendsto_nhds_unique hL hL'
    rw [hkey, hbeurφ' z]
  -- ===== Assemble the witness. =====
  exact ⟨φ, hφmem, hφvan, hφcont, hSφcont, heqn⟩

/-! ## The smooth principal solution -/

private lemma contDiffOne_cauchyTransform_wirtinger {u : ℂ → ℂ} {p : ℝ≥0∞} {R : ℝ}
    (hp : 2 < p) (hp' : p ≠ ⊤) (hmem : MemLp u p volume)
    (hvan : ∀ z, R < ‖z‖ → u z = 0)
    (hcont : Continuous u) (hScont : Continuous (beurling u)) :
    ContDiff ℝ 1 (cauchyTransform u) ∧
      ∀ z, dz (cauchyTransform u) z = beurling u z ∧ dzbar (cauchyTransform u) z = u z := by
  let P := cauchyTransform u
  have hPcont : Continuous P :=
    continuous_cauchyTransform_of_memLp_of_support hp hp' hmem hvan
  have hPgrad := hasWeakGradient_cauchyTransform hp hp' hmem hvan
  have hPpkg := contDiffOne_of_continuous_hasWeakGradient hPcont hPgrad
    (hScont.add hcont) (continuous_const.mul (hScont.sub hcont))
  have hPC1 : ContDiff ℝ 1 P := hPpkg.1
  have hPdz : ∀ z, dz P z = beurling u z ∧ dzbar P z = u z := by
    intro z
    have h1 : (fderiv ℝ P z) 1 = beurling u z + u z := (hPpkg.2 z).1
    have hI : (fderiv ℝ P z) Complex.I = Complex.I * (beurling u z - u z) := (hPpkg.2 z).2
    constructor
    · rw [dz, h1, hI]
      linear_combination (-(1 / 2 : ℂ) * (beurling u z - u z)) * Complex.I_mul_I
    · rw [dzbar, h1, hI]
      linear_combination ((1 / 2 : ℂ) * (beurling u z - u z)) * Complex.I_mul_I
  exact ⟨hPC1, hPdz⟩

/-- A normalized smooth primitive is the Cauchy transform of its antiholomorphic derivative. -/
lemma eq_cauchyTransform_of_dzbar {A v : ℂ → ℂ} {p : ℝ≥0∞} {R : ℝ}
    (hp : 2 < p) (hp' : p ≠ ⊤) (hAC1 : ContDiff ℝ 1 A) (hvmem : MemLp v p volume)
    (hvvan : ∀ z, R < ‖z‖ → v z = 0) (hdzbarA : ∀ z, dzbar A z = v z)
    (hA0 : Tendsto A (Filter.cocompact ℂ) (𝓝 0)) :
    ∀ z, A z = cauchyTransform v z := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.le
  set B : ℂ → ℂ := cauchyTransform v with hBdef
  have hBgrad := hasWeakGradient_cauchyTransform hp hp' hvmem hvvan
  have hBcont : Continuous B :=
    continuous_cauchyTransform_of_memLp_of_support hp hp' hvmem hvvan
  set u : ℂ → ℂ := fun z => A z - B z with hudef
  have hucont : Continuous u := hAC1.continuous.sub hBcont
  have hwAx : HasWeakDirDeriv 1 (fun z => (fderiv ℝ A z) 1) A Set.univ :=
    HasWeakDirDeriv.of_contDiffOn isOpen_univ hAC1.contDiffOn
  have hwAy : HasWeakDirDeriv Complex.I (fun z => (fderiv ℝ A z) Complex.I) A Set.univ :=
    HasWeakDirDeriv.of_contDiffOn isOpen_univ hAC1.contDiffOn
  have hfdA_cont : Continuous (fun z => fderiv ℝ A z) := (contDiff_one_iff_fderiv.mp hAC1).2
  have hgAx_cont : Continuous (fun z => (fderiv ℝ A z) 1) :=
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous).comp hfdA_cont
  have hgAy_cont : Continuous (fun z => (fderiv ℝ A z) Complex.I) :=
    ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous).comp hfdA_cont
  have hSdzhmem : MemLp (beurling v) p volume :=
    memLp_beurling_of_memLp hp hp' hvmem
  have hgxB_LI : LocallyIntegrable (fun z => beurling v z + v z) :=
    (hSdzhmem.add hvmem).locallyIntegrable hp1
  have hgyB_LI : LocallyIntegrable
      (fun z => Complex.I * (beurling v z - v z)) :=
    ((hSdzhmem.sub hvmem).const_mul Complex.I).locallyIntegrable hp1
  have hwux : HasWeakDirDeriv 1
      (fun z => (fderiv ℝ A z) 1 - (beurling v z + v z)) u Set.univ :=
    HasWeakDirDeriv.sub hwAx hBgrad.1
      (locallyIntegrableOn_univ.mpr hAC1.continuous.locallyIntegrable)
      (locallyIntegrableOn_univ.mpr hBcont.locallyIntegrable)
      (locallyIntegrableOn_univ.mpr hgAx_cont.locallyIntegrable)
      (locallyIntegrableOn_univ.mpr hgxB_LI)
  have hwuy : HasWeakDirDeriv Complex.I
      (fun z => (fderiv ℝ A z) Complex.I
        - Complex.I * (beurling v z - v z)) u Set.univ :=
    HasWeakDirDeriv.sub hwAy hBgrad.2
      (locallyIntegrableOn_univ.mpr hAC1.continuous.locallyIntegrable)
      (locallyIntegrableOn_univ.mpr hBcont.locallyIntegrable)
      (locallyIntegrableOn_univ.mpr hgAy_cont.locallyIntegrable)
      (locallyIntegrableOn_univ.mpr hgyB_LI)
  have hcombpt : ∀ z,
      ((fderiv ℝ A z) 1 - (beurling v z + v z))
        + Complex.I * ((fderiv ℝ A z) Complex.I
          - Complex.I * (beurling v z - v z)) = 0 := by
    intro z
    rw [(fderiv_apply_one_and_I A z).1, (fderiv_apply_one_and_I A z).2, hdzbarA z]
    linear_combination (dz A z - beurling v z) * Complex.I_mul_I
  have hu_ent : Differentiable ℂ u :=
    differentiableOn_univ.1 <|
      weyl_lemma_on isOpen_univ hucont.continuousOn ⟨hwux, hwuy⟩
        (locallyIntegrableOn_univ.2 (hgAx_cont.locallyIntegrable.sub hgxB_LI))
        (locallyIntegrableOn_univ.2 (hgAy_cont.locallyIntegrable.sub hgyB_LI))
        (Filter.Eventually.of_forall fun z _ => hcombpt z)
  have hB0 : Tendsto B (Filter.cocompact ℂ) (𝓝 0) :=
    cauchyTransform_tendsto_cocompact hp hp' hvmem hvvan
  have hu0 : Tendsto u (Filter.cocompact ℂ) (𝓝 0) := by
    have h2 := hA0.sub hB0
    simpa [hudef] using h2
  exact fun z => sub_eq_zero.mp (hu_ent.apply_eq_of_tendsto_cocompact z hu0)

/-- **The smooth-case principal solution is a nondegenerate `C¹` map** (AIM
Theorem 5.2.3). For a Beltrami coefficient with smooth compactly supported `μ`
there is a principal solution `f` of class `C¹` whose Jacobian is positive at
**every** point and whose `∂`-derivative never vanishes. Exponential
representation: solve the auxiliary equation `ω = μ·Sω + ∂μ` (the fixed point
of `exists_continuous_fixedPoint_beltrami_of_contDiff` with datum `∂μ`), set
`σ = P ω` and `F = id + P(μ·e^σ)`; the identity `e^σ − 1 = S(μ·e^σ)` gives
`∂F = e^σ ≠ 0`, `∂BarF = μ·e^σ`, hence `J(z, F) = |e^σ|²·(1 − |μ|²) > 0`, and
`F` is itself a principal solution with field `h = μ·e^σ`. -/
theorem exists_contDiffOne_principalSolution (b : BeltramiCoeff)
    (hμs : ContDiff ℝ ∞ b.μ) (hμc : HasCompactSupport b.μ) :
    ∃ f : ℂ → ℂ, IsPrincipalSolution b f ∧ ContDiff ℝ 1 f ∧
      (∀ z : ℂ, 0 < (fderiv ℝ f z).det) ∧ ∀ z : ℂ, dz f z ≠ 0 := by
  classical
  -- ===== Constants and the pointwise coefficient bound. =====
  set k : ℝ := (eLpNormEssSup b.μ volume).toReal with hkdef
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hkfin : eLpNormEssSup b.μ volume ≠ ⊤ := (b.bound.trans_le le_top).ne
  have hk1 : k < 1 := by
    rw [hkdef, show (1 : ℝ) = (1 : ℝ≥0∞).toReal by simp]
    exact (ENNReal.toReal_lt_toReal hkfin ENNReal.one_ne_top).2 b.bound
  have hμ_ae : ∀ᵐ z ∂(volume : Measure ℂ), ‖b.μ z‖ ≤ k := by
    have h1 : ∀ᵐ z ∂(volume : Measure ℂ), ‖b.μ z‖ₑ ≤ eLpNormEssSup b.μ volume :=
      ae_le_eLpNormEssSup
    filter_upwards [h1] with z hz
    rw [← ofReal_norm] at hz
    have h3 := ENNReal.toReal_mono hkfin hz
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h3
  have hμpt : ∀ z, ‖b.μ z‖ ≤ k := by
    by_contra hcon
    obtain ⟨z₀, hz₀⟩ := not_forall.mp hcon
    rw [not_le] at hz₀
    have hopen : IsOpen {z : ℂ | k < ‖b.μ z‖} :=
      isOpen_lt continuous_const hμs.continuous.norm
    have hnull : volume {z : ℂ | k < ‖b.μ z‖} = 0 := by
      have h2 := hμ_ae
      rw [MeasureTheory.ae_iff] at h2
      have hset : {z : ℂ | ¬ ‖b.μ z‖ ≤ k} = {z : ℂ | k < ‖b.μ z‖} := by
        ext z; simp [not_le]
      rwa [hset] at h2
    exact absurd hnull (hopen.measure_pos volume ⟨z₀, hz₀⟩).ne'
  -- ===== A support radius. =====
  obtain ⟨R, hR⟩ : ∃ R : ℝ, tsupport b.μ ⊆ Metric.closedBall 0 R :=
    (hμc.isCompact.isBounded).subset_closedBall 0
  have hμvan : ∀ z : ℂ, R < ‖z‖ → b.μ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem'
    have h2 := hR hmem'
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    exact absurd h2 (not_le.mpr hz)
  -- ===== Contraction data and the σ-equation. =====
  obtain ⟨p, hp, hp', C, hCb, hcontr⟩ :=
    exists_p_gt_two_beurling_contraction b.measurable b.bound
  have hmem : ∀ (u : ℂ → ℂ), Continuous u → HasCompactSupport u → MemLp u p volume :=
    fun u hu huc => hu.memLp_of_hasCompactSupport huc
  have hsupp' : ∀ z : ℂ, R < ‖z‖ → b.μ z = 0 ∧ dz b.μ z = 0 := fun z hz =>
    ⟨hμvan z hz, (wirtinger_zero_outside_closedBall b.μ hμvan z hz).1⟩
  obtain ⟨ν, hνmem, hνvan, hνcont, hSνcont, hνeq⟩ :=
    exists_continuous_fixedPoint_beltrami_of_contDiff hp hp' hμs hμc
      (contDiff_wirtinger_of_top b.μ hμs).1 (hasCompactSupport_wirtinger b.μ hμc).1
      hCb hcontr hsupp'
  have hνeq' : ∀ z, ν z = b.μ z * beurling ν z + dz b.μ z := fun z => hνeq z
  set σ : ℂ → ℂ := cauchyTransform ν
  obtain ⟨hσC1, hσdz⟩ := contDiffOne_cauchyTransform_wirtinger hp hp' hνmem hνvan hνcont hSνcont
  have hσcont := hσC1.continuous
  have hσdiff (z : ℂ) : DifferentiableAt ℝ σ z := (hσC1.differentiable one_ne_zero).differentiableAt
  -- ===== The exponential `e^σ` and its Wirtinger derivatives. =====
  have hexpσC1 : ContDiff ℝ 1 (fun z => Complex.exp (σ z)) :=
    Complex.contDiff_exp.comp hσC1
  have hEdz : ∀ z, dz (fun w => Complex.exp (σ w)) z = Complex.exp (σ z) * beurling ν z
      ∧ dzbar (fun w => Complex.exp (σ w)) z = Complex.exp (σ z) * ν z := by
    intro z
    have hgd : DifferentiableAt ℂ Complex.exp (σ z) := Complex.differentiable_exp _
    have hgd' : DifferentiableAt ℝ Complex.exp (σ z) :=
      (Complex.contDiff_exp.differentiable one_ne_zero) (σ z)
    have hdzexp : dz Complex.exp (σ z) = Complex.exp (σ z) := by
      rw [dz_eq_deriv_of_differentiableAt hgd, Complex.deriv_exp]
    have hdzbarexp : dzbar Complex.exp (σ z) = 0 := dzbar_eq_zero_of_differentiableAt hgd
    constructor
    · rw [dz_comp (hσdiff z) hgd', hdzexp, hdzbarexp, (hσdz z).1]; ring
    · rw [dzbar_comp (hσdiff z) hgd', hdzexp, hdzbarexp, (hσdz z).2]; ring
  -- ===== The field `h = μ·e^σ`. =====
  set h : ℂ → ℂ := fun z => b.μ z * Complex.exp (σ z) with hhdef
  have hhC1 : ContDiff ℝ 1 h := (hμs.of_le (by exact_mod_cast le_top)).mul hexpσC1
  have hhcont : Continuous h := hhC1.continuous
  have hhcs : HasCompactSupport h := hμc.mul_right
  have hhvan : ∀ z, R < ‖z‖ → h z = 0 := by
    intro z hz; simp only [hhdef, hμvan z hz, zero_mul]
  have hhmem : MemLp h p volume := hmem h hhcont hhcs
  have hdzh : ∀ z, dz h z = Complex.exp (σ z) * ν z := by
    intro z
    have hμd : DifferentiableAt ℝ b.μ z := differentiable_of_contDiff_top hμs z
    have hEd : DifferentiableAt ℝ (fun w => Complex.exp (σ w)) z :=
      (hexpσC1.differentiable one_ne_zero).differentiableAt
    calc dz h z
        = b.μ z * dz (fun w => Complex.exp (σ w)) z
          + Complex.exp (σ z) * dz b.μ z := by
          rw [hhdef]; exact dz_mul hμd hEd
      _ = b.μ z * (Complex.exp (σ z) * beurling ν z)
          + Complex.exp (σ z) * dz b.μ z := by rw [(hEdz z).1]
      _ = Complex.exp (σ z) * (b.μ z * beurling ν z + dz b.μ z) := by ring
      _ = Complex.exp (σ z) * ν z := by rw [← hνeq' z]
  -- ===== `S h = P (∂h)` pointwise, and continuity of `S h`. =====
  have hbeurh : ∀ z, beurling h z = cauchyTransform (fun ζ => dz h ζ) z := by
    intro z
    rw [beurling, cauchyTransform]
    congr 1
    refine Filter.Tendsto.limUnder_eq ?_
    have hcz : ∀ r : ℝ, czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r h z
        = czOperator beurlingKernel r h z := fun r => rfl
    simpa only [hcz] using czOperator_beurling_tendsto_smooth hhC1 hhcs z
  have hdzhfun : (fun ζ => dz h ζ) = fun ζ => Complex.exp (σ ζ) * ν ζ := by
    funext ζ; exact hdzh ζ
  have hdzhcont : Continuous (fun ζ => dz h ζ) := by
    rw [hdzhfun]; exact (Complex.continuous_exp.comp hσcont).mul hνcont
  have hdzhvan : ∀ ζ, R < ‖ζ‖ → dz h ζ = 0 := fun ζ hζ =>
    (wirtinger_zero_outside_closedBall h hhvan ζ hζ).1
  have hdzhcs : HasCompactSupport (fun ζ => dz h ζ) :=
    hasCompactSupport_of_zero_outside_closedBall _ hdzhvan
  have hdzhmem : MemLp (fun ζ => dz h ζ) p volume := hmem _ hdzhcont hdzhcs
  have hShcont : Continuous (beurling h) := by
    have hfun : beurling h = cauchyTransform (fun ζ => dz h ζ) := funext hbeurh
    rw [hfun]
    exact continuous_cauchyTransform_of_memLp_of_support hp hp' hdzhmem hdzhvan
  obtain ⟨hPhC1, hPhdz⟩ := contDiffOne_cauchyTransform_wirtinger hp hp' hhmem hhvan hhcont hShcont
  -- ===== The comparison function `u = (e^σ − 1) − P(∂h)` is entire and vanishes. =====
  set A : ℂ → ℂ := fun z => Complex.exp (σ z) - 1 with hAdef
  have hAC1 : ContDiff ℝ 1 A := hexpσC1.sub contDiff_const
  have hdzbarA : ∀ z, dzbar A z = Complex.exp (σ z) * ν z := by
    intro z
    have hfdA : fderiv ℝ A z = fderiv ℝ (fun w => Complex.exp (σ w)) z := by
      rw [hAdef]; exact fderiv_sub_const 1
    have h2 := (hEdz z).2
    rw [dzbar] at h2 ⊢
    rw [hfdA]
    exact h2
  have hσ0 : Tendsto σ (Filter.cocompact ℂ) (𝓝 0) :=
    cauchyTransform_tendsto_cocompact hp hp' hνmem hνvan
  have hA0 : Tendsto A (Filter.cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z => Complex.exp (σ z)) (Filter.cocompact ℂ) (𝓝 1) := by
      have h2 := (Complex.continuous_exp.tendsto 0).comp hσ0
      simpa using! h2
    have h2 := h1.sub_const 1
    simpa [hAdef] using h2
  have hdzbar : ∀ z, dzbar A z = dz h z := fun z => (hdzbarA z).trans (hdzh z).symm
  have hcomparison := eq_cauchyTransform_of_dzbar hp hp' hAC1 hdzhmem hdzhvan hdzbar hA0
  -- ===== The key identity `e^σ = 1 + S h`. =====
  have hkey : ∀ z, Complex.exp (σ z) = 1 + beurling h z := by
    intro z
    rw [hbeurh z, ← hcomparison z, hAdef]
    ring
  -- ===== Assemble the principal solution `F = id + P h`. =====
  have hidd : ∀ z : ℂ, DifferentiableAt ℝ (fun w : ℂ => w) z :=
    fun z => differentiable_id.differentiableAt
  have hPd : ∀ z, DifferentiableAt ℝ (cauchyTransform h) z :=
    fun z => (hPhC1.differentiable one_ne_zero).differentiableAt
  have hdzid : ∀ z : ℂ, dz (fun w : ℂ => w) z = 1 ∧ dzbar (fun w : ℂ => w) z = 0 := by
    intro z
    have hfd : fderiv ℝ (fun w : ℂ => w) z = ContinuousLinearMap.id ℝ ℂ := fderiv_fun_id
    constructor
    · rw [dz, hfd]
      simp only [ContinuousLinearMap.id_apply]
      linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
    · rw [dzbar, hfd]
      simp only [ContinuousLinearMap.id_apply]
      linear_combination ((1 / 2 : ℂ)) * Complex.I_mul_I
  have hFdz : ∀ z, dz (fun w => w + cauchyTransform h w) z = Complex.exp (σ z)
      ∧ dzbar (fun w => w + cauchyTransform h w) z = h z := by
    intro z
    constructor
    · rw [dz_add (hidd z) (hPd z), (hdzid z).1, (hPhdz z).1, hkey z]
    · rw [dzbar_add (hidd z) (hPd z), (hdzid z).2, (hPhdz z).2, zero_add]
  refine ⟨fun w => w + cauchyTransform h w, ?_, ?_, ?_, ?_⟩
  · -- IsPrincipalSolution
    refine ⟨p, h, R, hp, hp', hhmem, hhvan, ?_, fun z => rfl⟩
    refine Filter.Eventually.of_forall (fun z => ?_)
    have h1 : h z = b.μ z * Complex.exp (σ z) := by rw [hhdef]
    rw [h1, hkey z]
    ring
  · -- C¹
    exact contDiff_id.add hPhC1
  · -- positive Jacobian
    intro z
    rw [det_fderiv_eq_wirtinger, (hFdz z).1, (hFdz z).2]
    have h1 : ‖h z‖ = ‖b.μ z‖ * ‖Complex.exp (σ z)‖ := by
      rw [hhdef]; exact norm_mul _ _
    have h2 : 0 < ‖Complex.exp (σ z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have h3 : ‖b.μ z‖ ≤ k := hμpt z
    have h4 : 0 ≤ ‖b.μ z‖ := norm_nonneg _
    rw [h1]
    have h5 : ‖b.μ z‖ * ‖b.μ z‖ ≤ k * k := mul_le_mul h3 h3 h4 hk0
    have h6 : k * k < 1 := by nlinarith
    have h7 : ‖b.μ z‖ * ‖b.μ z‖ < 1 := lt_of_le_of_lt h5 h6
    have h8 : 0 < ‖Complex.exp (σ z)‖ * ‖Complex.exp (σ z)‖ := mul_pos h2 h2
    nlinarith [mul_pos h8 (sub_pos.mpr h7)]
  · -- nonvanishing ∂F
    intro z
    rw [(hFdz z).1]
    exact Complex.exp_ne_zero _

end NoWanderingDomains
