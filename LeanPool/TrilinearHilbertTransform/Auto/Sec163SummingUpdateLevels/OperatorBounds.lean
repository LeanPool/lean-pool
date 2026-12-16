/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import LeanPool.TrilinearHilbertTransform.Auto.Sec162QuantitativeInequality
public import LeanPool.TrilinearHilbertTransform.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Rename

/-!
# Analytic bounds for the trilinear operator

The maximal-function bound and the duality and extension lemmas for the principal-value
argument.
-/

@[expose] public section

section

namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

section TrilinearExtension
variable {𝕜 E V W : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [CompleteSpace W]

/-! ### Unique bounded extension (blueprint lines 2999-3009) -/

/-- Bilinear step of the extension in blueprint lines 2999-3009: a bilinear map bounded by
`C ‖e a‖ ‖e b‖` along a dense linear map `e` extends to a bounded bilinear map with
`‖B' x‖ ≤ C ‖x‖`. -/
theorem bilinear_dense_extension (e : E →ₗ[𝕜] V) (hd : DenseRange e)
    (B : E →ₗ[𝕜] E →ₗ[𝕜] W) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ a b, ‖B a b‖ ≤ C * ‖e a‖ * ‖e b‖) :
    ∃ B' : V →L[𝕜] V →L[𝕜] W, (∀ a b, B' (e a) (e b) = B a b) ∧ ∀ x, ‖B' x‖ ≤ C * ‖x‖ := by
  have hb₂ : ∀ a b, ‖B a b‖ ≤ (C * ‖e a‖) * ‖e b‖ := hB
  let B₁ : E →ₗ[𝕜] (V →L[𝕜] W) :=
    { toFun := fun a => (B a).extendOfNorm e
      map_add' := fun a a' => by
        apply LinearMap.extendOfNorm_unique hd (C * ‖e (a + a')‖) (hb₂ (a + a'))
        ext b
        simp [LinearMap.extendOfNorm_eq hd ⟨_, hb₂ a⟩, LinearMap.extendOfNorm_eq hd ⟨_, hb₂ a'⟩]
      map_smul' := fun r a => by
        apply LinearMap.extendOfNorm_unique hd (C * ‖e (r • a)‖) (hb₂ (r • a))
        ext b
        simp [LinearMap.extendOfNorm_eq hd ⟨_, hb₂ a⟩] }
  have hB₁ : ∀ a b, B₁ a (e b) = B a b := fun a b => LinearMap.extendOfNorm_eq hd ⟨_, hb₂ a⟩ b
  have hb₁ : ∀ a, ‖B₁ a‖ ≤ C * ‖e a‖ := fun a =>
    LinearMap.opNorm_extendOfNorm_le hd (by positivity) (hb₂ a)
  refine ⟨B₁.extendOfNorm e, fun a b => ?_, LinearMap.norm_extendOfNorm_apply_le hd C hb₁⟩
  rw [LinearMap.extendOfNorm_eq hd ⟨_, hb₁⟩ a, hB₁]

/-- Blueprint `thm:main`, lines 2999-3009: a trilinear map on a space `E` with a dense linear
map `e : E → V` (Schwartz functions in `L³`), bounded by `C ‖e a‖ ‖e b‖ ‖e c‖` with values in a
complete space (`L¹`), has a unique bounded trilinear extension to `V`, with the same bound. -/
theorem trilinear_dense_extension (e : E →ₗ[𝕜] V) (hd : DenseRange e)
    (T : E →ₗ[𝕜] E →ₗ[𝕜] E →ₗ[𝕜] W) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ a b c, ‖T a b c‖ ≤ C * ‖e a‖ * ‖e b‖ * ‖e c‖) :
    ∃ T' : V →L[𝕜] V →L[𝕜] V →L[𝕜] W,
      (∀ a b c, T' (e a) (e b) (e c) = T a b c) ∧
      (∀ x y z, ‖T' x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖) ∧
      ∀ S : V →L[𝕜] V →L[𝕜] V →L[𝕜] W, (∀ a b c, S (e a) (e b) (e c) = T a b c) → S = T' := by
  -- extension in the last variable
  have! hb₃ : ∀ a b c, ‖T a b c‖ ≤ (C * ‖e a‖ * ‖e b‖) * ‖e c‖ := hT
  have! hT₁e : ∀ a b c, (T a b).extendOfNorm e (e c) = T a b c := fun a b c =>
    LinearMap.extendOfNorm_eq hd ⟨_, hb₃ a b⟩ c
  let T₁ : E →ₗ[𝕜] E →ₗ[𝕜] (V →L[𝕜] W) := LinearMap.mk₂ 𝕜
    (fun a b => (T a b).extendOfNorm e)
    (fun a a' b => by
      apply LinearMap.extendOfNorm_unique hd (C * ‖e (a + a')‖ * ‖e b‖) (hb₃ (a + a') b)
      ext c; simp [hT₁e])
    (fun r a b => by
      apply LinearMap.extendOfNorm_unique hd (C * ‖e (r • a)‖ * ‖e b‖) (hb₃ (r • a) b)
      ext c; simp [hT₁e])
    (fun a b b' => by
      apply LinearMap.extendOfNorm_unique hd (C * ‖e a‖ * ‖e (b + b')‖) (hb₃ a (b + b'))
      ext c; simp [hT₁e])
    (fun r a b => by
      apply LinearMap.extendOfNorm_unique hd (C * ‖e a‖ * ‖e (r • b)‖) (hb₃ a (r • b))
      ext c; simp [hT₁e])
  have! hT₁ : ∀ a b c, T₁ a b (e c) = T a b c := hT₁e
  have! hb₂ : ∀ a b, ‖T₁ a b‖ ≤ C * ‖e a‖ * ‖e b‖ := fun a b =>
    LinearMap.opNorm_extendOfNorm_le hd (by positivity) (hb₃ a b)
  obtain ⟨T', hT', hT'n⟩ := bilinear_dense_extension e hd T₁ hC hb₂
  refine ⟨T', fun a b c => by rw [hT', hT₁], fun x y z => ?_, fun S hS => ?_⟩
  · calc ‖T' x y z‖ ≤ ‖T' x y‖ * ‖z‖ := (T' x y).le_opNorm z
      _ ≤ ‖T' x‖ * ‖y‖ * ‖z‖ := by gcongr; exact (T' x).le_opNorm y
      _ ≤ C * ‖x‖ * ‖y‖ * ‖z‖ := by gcongr; exact hT'n x
  · -- uniqueness by density in each variable
    have! h₃ : ∀ a b, S (e a) (e b) = T' (e a) (e b) := fun a b =>
      ContinuousLinearMap.ext fun z => congrFun (hd.equalizer (S (e a) (e b)).continuous
        (T' (e a) (e b)).continuous (funext fun c => by simp [hS, hT', hT₁])) z
    have! h₂ : ∀ a, S (e a) = T' (e a) := fun a =>
      ContinuousLinearMap.ext fun y => congrFun (hd.equalizer (S (e a)).continuous
        (T' (e a)).continuous (funext fun b => h₃ a b)) y
    exact ContinuousLinearMap.ext fun x => congrFun (hd.equalizer S.continuous T'.continuous
      (funext fun a => h₂ a)) x

end TrilinearExtension

/-- `L³` is a normed space: `1 ≤ 3`. -/
instance fact_one_le_three_ennreal : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- Blueprint `thm:main`, lines 2999-3009, specialized: a trilinear operator on Schwartz triples
with values in `L¹(ℝ)` and the bound `‖T(f₁, f₂, f₃)‖₁ ≤ C Π ‖f_j‖₃` has a unique bounded
trilinear extension to `L³(ℝ)³` (Schwartz functions are dense in `L³`,
`SchwartzMap.denseRange_toLpCLM`). -/
theorem schwartz_L3_unique_extension
    (T : SchwartzMap ℝ ℂ →ₗ[ℂ] SchwartzMap ℝ ℂ →ₗ[ℂ] SchwartzMap ℝ ℂ →ₗ[ℂ]
      Lp ℂ 1 (volume : Measure ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ f₁ f₂ f₃, ‖T f₁ f₂ f₃‖ ≤ C * ‖f₁.toLp 3 (volume : Measure ℝ)‖ *
      ‖f₂.toLp 3 (volume : Measure ℝ)‖ * ‖f₃.toLp 3 (volume : Measure ℝ)‖) :
    ∃ T' : Lp ℂ 3 (volume : Measure ℝ) →L[ℂ] Lp ℂ 3 (volume : Measure ℝ) →L[ℂ]
        Lp ℂ 3 (volume : Measure ℝ) →L[ℂ] Lp ℂ 1 (volume : Measure ℝ),
      (∀ f₁ f₂ f₃, T' (f₁.toLp 3 (volume : Measure ℝ)) (f₂.toLp 3 (volume : Measure ℝ))
        (f₃.toLp 3 (volume : Measure ℝ)) = T f₁ f₂ f₃) ∧
      (∀ x y z, ‖T' x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖) ∧
      ∀ S : Lp ℂ 3 (volume : Measure ℝ) →L[ℂ] Lp ℂ 3 (volume : Measure ℝ) →L[ℂ]
        Lp ℂ 3 (volume : Measure ℝ) →L[ℂ] Lp ℂ 1 (volume : Measure ℝ),
        (∀ f₁ f₂ f₃, S (f₁.toLp 3 (volume : Measure ℝ)) (f₂.toLp 3 (volume : Measure ℝ))
          (f₃.toLp 3 (volume : Measure ℝ)) = T f₁ f₂ f₃) → S = T' := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ (3 : ℝ≥0∞) (volume : Measure ℝ)).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM (F := ℂ) (by norm_num)
  exact trilinear_dense_extension _ hd T hC hT

/-! ### The maximal-function bound (thm:main, blueprint lines 2976-2980) -/

open TrilinearHT.Auto.ClassicalMaximal in
/-- The uncentered powered maximal function is at most `2^{1/q}` times the centered one. -/
theorem scalarMaximalQ_le_hl {q : ℝ} (hq : 0 < q) (f : ℝ → ℂ) (x : ℝ) :
    scalarMaximalQ q f x ≤
      2 ^ (1 / q) * hlMaximal volume (fun y => ‖f y‖ ^ q) x ^ (1 / q) := by
  unfold scalarMaximalQ maximalQ
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow (uncenteredRealMaximal_le_two_centered _ x) (by positivity)

open TrilinearHT.Auto.ClassicalMaximal in
theorem scalarMaximalQ_le_of_bound {q : ℝ} (hq : 0 < q) {f : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ y, ‖f y‖ ≤ B) (x : ℝ) : scalarMaximalQ q f x ≤ ENNReal.ofReal B := by
  change uncenteredRealMaximal (fun y => ‖f y‖ ^ q) x ^ (1 / q) ≤ ENNReal.ofReal B
  have hbound : uncenteredRealMaximal (fun y => ‖f y‖ ^ q) x ≤ ENNReal.ofReal (B ^ q) := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun _ => ?_
    have hpt : ∀ y, ‖‖f y‖ ^ q‖ₑ ≤ ENNReal.ofReal (B ^ q) := fun y => by
      rw [Real.eNorm_eq_ofReal (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hf y) hq.le)
    calc (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Set.Icc a b, ‖‖f y‖ ^ q‖ₑ ≤
        (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ _ in Set.Icc a b, ENNReal.ofReal (B ^ q) := by
          gcongr with y; exact hpt y
      _ = ENNReal.ofReal (B ^ q) := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm, mul_assoc,
            ENNReal.mul_inv_cancel (by simpa using hab) ENNReal.ofReal_ne_top, mul_one]
  calc uncenteredRealMaximal (fun y => ‖f y‖ ^ q) x ^ (1 / q) ≤
      ENNReal.ofReal (B ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hbound (by positivity)
    _ = ENNReal.ofReal B := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hB,
          mul_one_div_cancel hq.ne', Real.rpow_one]

open TrilinearHT.Auto.ClassicalMaximal in
/-- The Hardy–Littlewood maximal theorem on `ℝ` (doubling constant `3`). -/
theorem eLpNorm_hlMaximal_le_real {p : ℝ} (hp : 1 < p) {h : ℝ → ℝ}
    (hh : AEStronglyMeasurable h volume) :
    eLpNorm (hlMaximal volume h) (ENNReal.ofReal p) volume ≤
      hlMaximalConst 3 p * eLpNorm h (ENNReal.ofReal p) volume := by
  apply eLpNorm_hlMaximal_le (fun _ _ => measure_closedBall_lt_top.ne) _ hp hh
  intro x r hr
  rw [Real.volume_closedBall, Real.volume_closedBall,
    show (2 : ℝ) * (3 * r) = 3 * (2 * r) by ring, ENNReal.ofReal_mul (by norm_num)]
  simp

open TrilinearHT.Auto.ClassicalMaximal in
/-- The `L³` norm of the centered powered maximal function, for `q < 3`:
`∫ (M (|f|^q))^{3/q} ≤ K^{3/q} ∫ |f|³` with `K = hlMaximalConst 3 (3/q)`. -/
theorem lintegral_hlMaximal_pow_le {q : ℝ} (hq : 0 < q) (hq3 : q < 3) {f : ℝ → ℂ}
    (hf : Measurable f) :
    ∫⁻ x, hlMaximal volume (fun y => ‖f y‖ ^ q) x ^ (3 / q) ≤
      hlMaximalConst 3 (3 / q) ^ (3 / q) * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
  have hp : 1 < 3 / q := by rw [lt_div_iff₀ hq]; linarith
  have hp0 : 0 < 3 / q := by positivity
  have hh : AEStronglyMeasurable (fun y => ‖f y‖ ^ q) volume :=
    (hf.norm.pow_const q).aestronglyMeasurable
  have h := eLpNorm_hlMaximal_le_real hp hh
  have hM : Measurable (hlMaximal volume (fun y => ‖f y‖ ^ q)) :=
    measurable_hlMaximal (fun _ _ => measure_closedBall_lt_top.ne) hh
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hM.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hh,
    ENNReal.toReal_ofReal hp0.le] at h
  have hpow := ENNReal.rpow_le_rpow h hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one] at hpow
  simp only [eNorm_eq_self] at hpow
  refine hpow.trans (le_of_eq ?_)
  congr 1
  apply lintegral_congr; intro y
  rw [Real.eNorm_eq_ofReal (by positivity), ← ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ← ENNReal.rpow_mul]
  congr 1; field_simp

open TrilinearHT.Auto.ClassicalMaximal in
/-- Blueprint lines 2976-2980: for `0 < q < 3`, `|f₀| ≤ B` and measurable `f₁, f₂, f₃`,
`∫ Π_j M_q f_j ≤ B Π_{j=1}^3 2^{1/q} K^{1/q} ‖f_j‖_3`, by Hölder in three `L³` factors and the
Hardy–Littlewood maximal theorem in `L^{3/q}`. -/
theorem maximal_product_bound {q : ℝ} (hq : 0 < q) (hq3 : q < 3) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ i, Measurable (f i)) {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ y, ‖f 0 y‖ ≤ B) :
    ∫⁻ x, ∏ i, scalarMaximalQ q (f i) x ≤ ENNReal.ofReal B *
      ∏ j : Fin 3, (2 ^ (1 / q) * hlMaximalConst 3 (3 / q) ^ (1 / q) *
        (∫⁻ x, ‖f j.succ x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ))) := by
  set K := hlMaximalConst 3 (3 / q)
  set g : Fin 3 → ℝ → ℝ≥0∞ := fun j x =>
    2 ^ (1 / q) * hlMaximal volume (fun y => ‖f j.succ y‖ ^ q) x ^ (1 / q)
  have! hgm : ∀ j, Measurable (g j) := fun j => by
    have := measurable_hlMaximal (μ := volume) (fun _ _ => measure_closedBall_lt_top.ne)
      (((hf j.succ).norm.pow_const q).aestronglyMeasurable)
    exact measurable_const.mul (this.pow_const _)
  have! hpt : ∀ x, ∏ i, scalarMaximalQ q (f i) x ≤ ENNReal.ofReal B * ∏ j, g j x := by
    intro x
    rw [Fin.prod_univ_succ]
    gcongr with j
    · exact scalarMaximalQ_le_of_bound hq hB h0 x
    · exact scalarMaximalQ_le_hl hq _ x
  have! hHolder : ∫⁻ x, ∏ j, g j x ≤ ∏ j, (∫⁻ x, g j x ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
    have! h := ENNReal.lintegral_prod_norm_pow_le (μ := volume) Finset.univ
      (f := fun j x => g j x ^ (3 : ℝ)) (fun j _ => ((hgm j).pow_const _).aemeasurable)
      (p := fun _ => 1 / 3) (by simp) (fun _ _ => by norm_num)
    refine le_trans (le_of_eq ?_) h
    congr 1; funext x
    apply Finset.prod_congr rfl; intro j _
    rw [← ENNReal.rpow_mul]; norm_num
  have! hpow : ∀ j, ∫⁻ x, g j x ^ (3 : ℝ) ≤
      2 ^ (3 / q) * (K ^ (3 / q) * ∫⁻ x, ‖f j.succ x‖ₑ ^ (3 : ℝ)) := by
    intro j
    have! e : ∀ x, g j x ^ (3 : ℝ) =
        2 ^ (3 / q) * hlMaximal volume (fun y => ‖f j.succ y‖ ^ q) x ^ (3 / q) := by
      intro x
      simp only [g]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2 <;> ring
    simp_rw [e]
    rw [lintegral_const_mul _ ((measurable_hlMaximal (fun _ _ => measure_closedBall_lt_top.ne)
      (((hf j.succ).norm.pow_const q).aestronglyMeasurable)).pow_const _)]
    gcongr
    exact lintegral_hlMaximal_pow_le hq hq3 (hf j.succ)
  calc ∫⁻ x, ∏ i, scalarMaximalQ q (f i) x ≤ ∫⁻ x, ENNReal.ofReal B * ∏ j, g j x :=
        lintegral_mono hpt
    _ = ENNReal.ofReal B * ∫⁻ x, ∏ j, g j x := lintegral_const_mul _
          (Finset.measurable_prod _ fun j _ => hgm j)
    _ ≤ ENNReal.ofReal B * ∏ j, (∫⁻ x, g j x ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by gcongr
    _ ≤ ENNReal.ofReal B * ∏ j : Fin 3, (2 ^ (3 / q) * (K ^ (3 / q) *
          ∫⁻ x, ‖f j.succ x‖ₑ ^ (3 : ℝ))) ^ (1 / (3 : ℝ)) := by
        gcongr with j
        exact hpow j
    _ = _ := by
        congr 1
        apply Finset.prod_congr rfl; intro j _
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← mul_assoc]
        congr 3 <;> ring

/-- Blueprint line 2985: the three-term telescoping product identity. -/
theorem three_term_telescope {R : Type*} [CommRing R] (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
      (a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃) := by
  ring

/-! ### The `L¹` bound by duality (thm:main, blueprint lines 2996-2999) -/

/-- Blueprint lines 2996-2999 (duality): a bounded measurable `g` whose pairings with all
measurable tests `|f₀| ≤ 1` supported in compact intervals are bounded by `Y` satisfies
`∫ |g| ≤ Y`. The test `f₀ = 1_{[-R,R]} conj(g)/|g|` gives `∫_{[-R,R]} |g|`, and monotone
convergence lets `R → ∞`. -/
theorem lintegral_enorm_le_of_duality {g : ℝ → ℂ} (hg : Measurable g) {Mg : ℝ}
    (hgb : ∀ x, ‖g x‖ ≤ Mg) {Y : ℝ≥0∞}
    (h : ∀ (f₀ : ℝ → ℂ) (T : ℝ), Measurable f₀ → (∀ x, ‖f₀ x‖ ≤ 1) → 0 ≤ T →
      (∀ x, T < |x| → f₀ x = 0) → ‖∫ x, f₀ x * g x‖ₑ ≤ Y) :
    ∫⁻ x, ‖g x‖ₑ ≤ Y := by
  set F : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Icc (-(n : ℝ)) n).indicator fun x => ‖g x‖ₑ
  have! hFm : ∀ n, Measurable (F n) := fun n =>
    hg.eNorm.indicator measurableSet_Icc
  have! hFmono : Monotone F := by
    intro m n hmn x
    apply Set.indicator_le_indicator_of_subset _ (fun _ => bot_le)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact Set.Icc_subset_Icc (by linarith only [this]) this
  have! hsup : ∀ x, ⨆ n, F n x = ‖g x‖ₑ := by
    intro x
    apply le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ x)
    refine le_iSup_of_le ⌈|x|⌉₊ (le_of_eq ?_)
    have! hx := Nat.le_ceil |x|
    exact (Set.indicator_of_mem
      (show x ∈ Set.Icc (-(⌈|x|⌉₊ : ℝ)) ⌈|x|⌉₊ from abs_le.mp hx)
        (fun y => ‖g y‖ₑ)).symm
  calc ∫⁻ x, ‖g x‖ₑ = ∫⁻ x, ⨆ n, F n x := by simp_rw [hsup]
    _ = ⨆ n, ∫⁻ x, F n x := lintegral_iSup hFm hFmono
    _ ≤ Y := by
      refine iSup_le fun n => ?_
      set s : Set ℝ := Set.Icc (-(n : ℝ)) n
      have! hgi : IntegrableOn g s := by
        have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr (by simp [s])
        exact Integrable.of_bound hg.aestronglyMeasurable Mg (Filter.Eventually.of_forall hgb)
      set f₀ : ℝ → ℂ := s.indicator fun x => (starRingEnd ℂ) (g x) / (‖g x‖ : ℂ)
      have! hf₀m : Measurable f₀ :=
        ((Complex.continuous_conj.measurable.comp hg).div
          (Complex.measurable_ofReal.comp hg.norm)).indicator measurableSet_Icc
      have! hf₀b : ∀ x, ‖f₀ x‖ ≤ 1 := by
        intro x
        simp only [f₀, Set.indicator_apply]
        split_ifs
        · rcases eq_or_ne (g x) 0 with h0 | h0
          · simp [h0]
          · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
        · simp
      have! hf₀T : ∀ x, (n : ℝ) < |x| → f₀ x = 0 := by
        intro x hx
        apply Set.indicator_of_notMem
        intro hmem
        exact absurd (abs_le.mpr hmem) (not_le.mpr hx)
      have! hprod : ∀ x, f₀ x * g x = s.indicator (fun x => ((‖g x‖ : ℝ) : ℂ)) x := by
        intro x
        simp only [f₀, Set.indicator_apply]
        split_ifs
        · rcases eq_or_ne (g x) 0 with h0 | h0
          · simp [h0]
          · have! hn : ((‖g x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
            rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            field_simp
            push_cast
            ring
        · simp
      have! hpair := h f₀ n hf₀m hf₀b (Nat.cast_nonneg n) hf₀T
      simp_rw [hprod] at hpair
      rw [integral_indicator measurableSet_Icc, integral_complex_ofReal,
        ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _),
        ofReal_integral_norm_eq_lintegral_eNorm hgi] at hpair
      rw [lintegral_indicator measurableSet_Icc]
      exact hpair

/-- Blueprint lines 2984-2989, uniformly in `x`: the odd part of the progression product along
`x - jt` is at most `12 M³ |t|` when the inputs and their derivatives are bounded by `M`. -/
theorem progression_odd_diff_le {f₁ f₂ f₃ : ℝ → ℂ} {M : ℝ}
    (hd : ∀ i, i ∈ [f₁, f₂, f₃] → Differentiable ℝ i)
    (hb : ∀ i, i ∈ [f₁, f₂, f₃] → ∀ x, ‖i x‖ ≤ M)
    (hb' : ∀ i, i ∈ [f₁, f₂, f₃] → ∀ x, ‖deriv i x‖ ≤ M) (x t : ℝ) :
    ‖f₁ (x - t) * f₂ (x - 2 * t) * f₃ (x - 3 * t) -
        f₁ (x - -t) * f₂ (x - 2 * -t) * f₃ (x - 3 * -t)‖ ≤ 12 * M ^ 3 * |t| := by
  have! hM : 0 ≤ M := (norm_nonneg _).trans (hb f₁ (by simp) 0)
  have! hlip : ∀ i, i ∈ [f₁, f₂, f₃] → ∀ a b, ‖i a - i b‖ ≤ M * |a - b| := by
    intro i hi a b
    have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := i) (fun x _ => (hd i hi x)) (fun x _ => hb' i hi x) (Set.mem_univ b)
      (Set.mem_univ a)
    rwa [Real.norm_eq_abs] at this
  rw [three_term_telescope]
  have l1 := hlip f₁ (by simp) (x - t) (x - -t)
  have l2 := hlip f₂ (by simp) (x - 2 * t) (x - 2 * -t)
  have l3 := hlip f₃ (by simp) (x - 3 * t) (x - 3 * -t)
  have e1 : |x - t - (x - -t)| = 2 * |t| := by
    rw [show x - t - (x - -t) = -2 * t by ring, abs_mul]; norm_num
  have e2 : |x - 2 * t - (x - 2 * -t)| = 4 * |t| := by
    rw [show x - 2 * t - (x - 2 * -t) = -4 * t by ring, abs_mul]; norm_num
  have e3 : |x - 3 * t - (x - 3 * -t)| = 6 * |t| := by
    rw [show x - 3 * t - (x - 3 * -t) = -6 * t by ring, abs_mul]; norm_num
  rw [e1] at l1; rw [e2] at l2; rw [e3] at l3
  have b1 := hb f₁ (by simp) (x - -t); have b2 := hb f₂ (by simp) (x - 2 * t)
  have b3 := hb f₃ (by simp) (x - 3 * t); have b2' := hb f₂ (by simp) (x - 2 * -t)
  have! ht := abs_nonneg t
  calc _ ≤ ‖(f₁ (x - t) - f₁ (x - -t)) * f₂ (x - 2 * t) * f₃ (x - 3 * t)‖ +
        ‖f₁ (x - -t) * (f₂ (x - 2 * t) - f₂ (x - 2 * -t)) * f₃ (x - 3 * t)‖ +
        ‖f₁ (x - -t) * f₂ (x - 2 * -t) * (f₃ (x - 3 * t) - f₃ (x - 3 * -t))‖ :=
        norm_add₃_le
    _ ≤ M * (2 * |t|) * M * M + M * (M * (4 * |t|)) * M + M * M * (M * (6 * |t|)) := by
        simp only [norm_mul]
        gcongr
    _ = 12 * M ^ 3 * |t| := by ring

/-- The integrable majorant `12 M³ 1_{(0,1]}(t) + M² (|f₁(x - t)| + |f₁(x + t)|)` of the odd part
`(g(t) - g(-t))/t` of the progression product. -/
noncomputable def oddIntegrandMajorant (f₁ : ℝ → ℂ) (M x t : ℝ) : ℝ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun _ => 12 * M ^ 3) t + M ^ 2 * (‖f₁ (x - t)‖ + ‖f₁ (x + t)‖)

theorem oddIntegrandMajorant_integrable {f₁ : ℝ → ℂ} (hi : Integrable f₁) (M x : ℝ) :
    Integrable (oddIntegrandMajorant f₁ M x) := by
  refine Integrable.add ?_ (((hi.comp_sub_left x).norm.add (hi.comp_add_left x).norm).const_mul _)
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))

/-- Blueprint lines 2984-2992, uniformly in `x`: for `t > 0` the odd part of the progression
product divided by `t` is dominated by `oddIntegrandMajorant`. -/
theorem oddIntegrand_le {f₁ f₂ f₃ : ℝ → ℂ} {M : ℝ}
    (hd : ∀ i, i ∈ [f₁, f₂, f₃] → Differentiable ℝ i)
    (hb : ∀ i, i ∈ [f₁, f₂, f₃] → ∀ x, ‖i x‖ ≤ M)
    (hb' : ∀ i, i ∈ [f₁, f₂, f₃] → ∀ x, ‖deriv i x‖ ≤ M) (x : ℝ) {t : ℝ} (htp : 0 < t) :
    ‖(f₁ (x - t) * f₂ (x - 2 * t) * f₃ (x - 3 * t) -
        f₁ (x - -t) * f₂ (x - 2 * -t) * f₃ (x - 3 * -t)) / (t : ℂ)‖ ≤
      oddIntegrandMajorant f₁ M x t := by
  have! hM : 0 ≤ M := (norm_nonneg _).trans (hb f₁ (by simp) 0)
  have! hg : ∀ t, ‖f₁ (x - t) * f₂ (x - 2 * t) * f₃ (x - 3 * t)‖ ≤ M ^ 2 * ‖f₁ (x - t)‖ := by
    intro t
    simp only [norm_mul]
    have := hb f₂ (by simp) (x - 2 * t); have := hb f₃ (by simp) (x - 3 * t)
    calc ‖f₁ (x - t)‖ * ‖f₂ (x - 2 * t)‖ * ‖f₃ (x - 3 * t)‖ ≤ ‖f₁ (x - t)‖ * M * M := by gcongr
      _ = _ := by ring
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp, div_le_iff₀ htp]
  have! hb0 : 0 ≤ M ^ 2 * (‖f₁ (x - t)‖ + ‖f₁ (x + t)‖) := by positivity
  by_cases h1 : t ≤ 1
  · have := progression_odd_diff_le hd hb hb' x t
    rw [abs_of_pos htp] at this
    simp only [oddIntegrandMajorant,
      Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨htp, h1⟩)]
    nlinarith only [htp, hb0, this]
  · push Not at h1
    simp only [oddIntegrandMajorant, Set.indicator_of_notMem (show t ∉ Set.Ioc (0 : ℝ) 1 from
      fun h => by linarith [h.2]), zero_add]
    have! h2 := hg t
    have! h3 : ‖f₁ (x - -t) * f₂ (x - 2 * -t) * f₃ (x - 3 * -t)‖ ≤
        M ^ 2 * ‖f₁ (x + t)‖ := (hg (-t)).trans_eq (by rw [show x - -t = x + t by ring])
    have := norm_sub_le (f₁ (x - t) * f₂ (x - 2 * t) * f₃ (x - 3 * t))
      (f₁ (x - -t) * f₂ (x - 2 * -t) * f₃ (x - 3 * -t))
    have! h4 : M ^ 2 * (‖f₁ (x - t)‖ + ‖f₁ (x + t)‖) * 1 ≤
        M ^ 2 * (‖f₁ (x - t)‖ + ‖f₁ (x + t)‖) * t := mul_le_mul_of_nonneg_left h1.le hb0
    nlinarith only [hb0, h1, h2, h3, this]

/-- The odd-part integrand `(g(t) - g(-t))/t` of the progression product is integrable on
`(0, ∞)`. -/
theorem oddIntegrand_integrableOn {f₁ f₂ f₃ : ℝ → ℂ} {M : ℝ}
    (hd : ∀ i, i ∈ [f₁, f₂, f₃] → Differentiable ℝ i)
    (hb : ∀ i, i ∈ [f₁, f₂, f₃] → ∀ x, ‖i x‖ ≤ M)
    (hb' : ∀ i, i ∈ [f₁, f₂, f₃] → ∀ x, ‖deriv i x‖ ≤ M) (hi : Integrable f₁) (x : ℝ) :
    IntegrableOn (fun t : ℝ => (f₁ (x - t) * f₂ (x - 2 * t) * f₃ (x - 3 * t) -
        f₁ (x - -t) * f₂ (x - 2 * -t) * f₃ (x - 3 * -t)) / (t : ℂ)) (Set.Ioi 0) := by
  have c₁ := (hd f₁ (by simp)).continuous
  have c₂ := (hd f₂ (by simp)).continuous
  have c₃ := (hd f₃ (by simp)).continuous
  have hm : Measurable fun t : ℝ => (f₁ (x - t) * f₂ (x - 2 * t) * f₃ (x - 3 * t) -
      f₁ (x - -t) * f₂ (x - 2 * -t) * f₃ (x - 3 * -t)) / (t : ℂ) := by
    have hc : Continuous fun t : ℝ => f₁ (x - t) * f₂ (x - 2 * t) * f₃ (x - 3 * t) -
        f₁ (x - -t) * f₂ (x - 2 * -t) * f₃ (x - 3 * -t) := by fun_prop
    exact hc.measurable.div Complex.measurable_ofReal
  refine Integrable.mono' (oddIntegrandMajorant_integrable hi M x).integrableOn
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact oddIntegrand_le hd hb hb' x ht

end TrilinearHT.Auto

end
