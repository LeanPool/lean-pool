/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.DensitySobolev
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Cancellation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Localized IBP -/

@[expose] public section

/-!
# Gaussian integration by parts on the common terminal cutoff

Z, `lem:mollified-ibp` and `eq:white-noise-kernel`. The finite-cutoff
Sobolev and product domains are proved before applying Gaussian duality.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF

private theorem spatial_coordinate {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) (W : LocalNoise.Noise n → PolyModel β n → ℝ)
    (hW : IsIsonormalProcess P W) (φ : RealMollifier) (ε : Scale)
    (hξ : ∀ i t, W (PiLp.single 2 i (φ.slopeTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => noiseε M φ ε i t) (x : ℝ) (γ : JumpTimes n) :
    W (LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x 0 γ) =ᵐ[P]
      fun M => velocityε M φ ε x 0 γ := by
  have h := LocalNoise.loading_coordinate P W hW (φ.slopeTest ⟨ε.val, ε.property.1⟩)
    (fun i t M => noiseε M φ ε i t) hξ x 0 γ
  exact h.trans (Eventually.of_forall fun M => (LocalNoise.velocity_formula M φ ε x 0 γ).symm)

private theorem joint_velocity_memLp_two {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (W : LocalNoise.Noise n → PolyModel β n → ℝ) (hW : IsIsonormalProcess P W)
    (φ : RealMollifier) (ε : Scale)
    (hξ : ∀ i t, W (PiLp.single 2 i (φ.slopeTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => noiseε M φ ε i t)
    (ν : Measure (JumpTimes n)) [IsFiniteMeasure ν] (x : ℝ) :
    MemLp (fun z : JumpTimes n × PolyModel β n => velocityε z.2 φ ε x 0 z.1) 2 (ν.prod P) := by
  let v : JumpTimes n → LocalNoise.Noise n := LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩)
    x 0
  have hc : Continuous v := LocalNoise.loading_continuous (φ.contDiff_slopeTest ⟨ε.val,
    ε.property.1⟩).continuous x 0
  have hm : AEStronglyMeasurable (fun z : JumpTimes n × PolyModel β n => velocityε z.2 φ ε x 0 z.1)
    (ν.prod P) :=
    ((LocalNoise.velocity_continuous (β := β) (n := n) φ ε x 0).comp
      (continuous_swap : Continuous (Prod.swap : JumpTimes n × PolyModel β n
        → _))).aestronglyMeasurable
  have he (γ : JumpTimes n) : (fun M => W (v γ) M * W (v γ) M) =ᵐ[P]
      fun M => velocityε M φ ε x 0 γ ^ 2 := by
    filter_upwards [spatial_coordinate P W hW φ ε hξ x γ] with M hM
    rw [hM, pow_two]
  have hi (γ : JumpTimes n) : Integrable (fun M => velocityε M φ ε x 0 γ ^ 2) P :=
    ((hW.2.2.2.2 (v γ) (v γ)).1).congr (he γ)
  have hnorm (γ : JumpTimes n) : (∫ M, ‖velocityε M φ ε x 0 γ ^ 2‖ ∂P) = ‖v γ‖ ^ 2 := by
    calc
      _ = ∫ M, velocityε M φ ε x 0 γ ^ 2 ∂P := integral_congr_ae
        (Eventually.of_forall fun M => Real.norm_of_nonneg (sq_nonneg _))
      _ = ∫ M, W (v γ) M * W (v γ) M ∂P := (integral_congr_ae (he γ)).symm
      _ = _ := by simpa only [real_inner_self_eq_norm_sq] using (hW.2.2.2.2 (v γ) (v γ)).2
  have hvi : Integrable (fun γ => ‖v γ‖ ^ 2) ν := by
    apply Integrable.of_bound (hc.norm.pow 2).aestronglyMeasurable
      (((2 * (n : ℝ) + 1) * ‖φ.slopeTest ⟨ε.val, ε.property.1⟩ 0‖) ^ 2)
    exact Eventually.of_forall fun γ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (LocalNoise.spatial_loading_bound φ ε x γ) 2
  apply (memLp_two_iff_integrable_sq hm).mpr
  exact (integrable_prod_iff (hm.pow 2)).mpr
    ⟨Eventually.of_forall hi, hvi.congr (Eventually.of_forall fun γ => (hnorm γ).symm)⟩

private theorem partial_memLp_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (f : BoundedGradientTest m) (F : Ω → Fin m → ℝ)
    (hF : MemLp F 2 P) (j : Fin m) : MemLp (fun M => testPartial f j (F M)) ∞ P := by
  obtain ⟨C, hC⟩ := f.property.2
  let B : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hb (v : Fin m → ℝ) : ‖fderiv ℝ f.val v‖ ≤ B := (hC v).trans (le_max_left _ _)
  apply memLp_top_of_bound
    (((f.property.1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp_aestronglyMeasurable
      hF.aestronglyMeasurable) B
  apply Eventually.of_forall
  intro M
  calc
    _ ≤ ‖fderiv ℝ f.val (F M)‖ * ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ B := by simpa only [Pi.norm_single, norm_one, mul_one] using hb (F M)

private theorem cutoff_contractions_integrable {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (W : LocalNoise.Noise n → PolyModel β n → ℝ) (hW : IsIsonormalProcess P W)
    (φ : RealMollifier) (ε : Scale)
    (hξ : ∀ i t, W (PiLp.single 2 i (φ.slopeTest ⟨ε.val, ε.property.1⟩ t)) =ᵐ[P]
      fun M => noiseε M φ ε i t)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x : Icc (-(A : ℝ)) A)
    (T : PolyModel β n → ℝ) (grad Dx : PolyModel β n → LocalNoise.Noise n)
    (hTm : AEStronglyMeasurable T P) (hgrad : AEStronglyMeasurable grad P)
    (hDxm : AEStronglyMeasurable Dx P) (G : PolyModel β n → ℝ) (hG : MemLp G 2 P)
    (hb : ∀ᵐ γ ∂(reference β n).restrict {γ | jump γ (Fin.last n) ≤ 2 * L.val + A}, ∀ M,
      |T M * cutoffDensity (smoothedModel M φ ε) A χ hχ L x 0 γ| +
      ‖cutoffDensity (smoothedModel M φ ε) A χ hχ L x 0 γ • grad M +
        T M • ((β.val * cutoffDensity (smoothedModel M φ ε) A χ hχ L x 0 γ) •
          (LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) x.val 0 γ - Dx M))‖ ≤ G M) :
    let ν : Measure (JumpTimes n) := (reference β n).restrict {γ | jump γ (Fin.last n) ≤ 2 * L.val +
      A}
    let ρ := fun γ M => cutoffDensity (smoothedModel M φ ε) A χ hχ L x 0 γ
    let S := LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x.val 0
    let g := LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) x.val 0
    Integrable (fun z : JumpTimes n × PolyModel β n =>
      T z.2 * ρ z.1 z.2 * velocityε z.2 φ ε x.val 0 z.1) (ν.prod P) ∧
    Integrable (fun z : JumpTimes n × PolyModel β n =>
      inner ℝ (ρ z.1 z.2 • grad z.2 + T z.2 • ((β.val * ρ z.1 z.2) • (g z.1 - Dx z.2))) (S z.1))
      (ν.prod P) := by
  let ν : Measure (JumpTimes n) := (reference β n).restrict {γ | jump γ (Fin.last n) ≤ 2 * L.val +
    A}
  let ρ := fun γ (M : PolyModel β n) => cutoffDensity (smoothedModel M φ ε) A χ hχ L x 0 γ
  let S : JumpTimes n → LocalNoise.Noise n := LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩)
    x.val 0
  let g : JumpTimes n → LocalNoise.Noise n := LocalNoise.loading (φ.intervalTest ⟨ε.val,
    ε.property.1⟩) x.val 0
  let DG := fun γ M => ρ γ M • grad M + T M • ((β.val * ρ γ M) • (g γ - Dx M))
  let U := fun z : JumpTimes n × PolyModel β n => T z.2 * ρ z.1 z.2 * velocityε z.2 φ ε x.val 0 z.1
  let V := fun z : JumpTimes n × PolyModel β n => inner ℝ (DG z.1 z.2) (S z.1)
  have hρ₀ := (LocalDensity.cutoff_density_measurable (β := β) (n := n) φ ε A χ hχ L x 0).comp
    (measurable_swap : Measurable (Prod.swap : JumpTimes (n - (0 : Fin (n + 1)).val) × PolyModel β n
      → _))
  have hρ : Measurable (fun z : JumpTimes n × PolyModel β n => ρ z.1 z.2) := by
    simpa only [Fin.val_zero, Nat.sub_zero, Function.comp_def, ρ] using! hρ₀
  have hS : Continuous S := LocalNoise.loading_continuous (φ.contDiff_slopeTest ⟨ε.val,
    ε.property.1⟩).continuous x.val 0
  have hg : Continuous g := LocalNoise.loading_continuous
    (φ.intervalTest_properties_provider ⟨ε.val, ε.property.1⟩).1.continuous x.val 0
  have hUm : AEStronglyMeasurable U (ν.prod P) :=
    ((hTm.comp_snd).mul hρ.aestronglyMeasurable).mul
      ((LocalNoise.velocity_continuous (β := β) (n := n) φ ε x.val 0).comp
        (continuous_swap : Continuous (Prod.swap : JumpTimes n × PolyModel β n
          → _))).aestronglyMeasurable
  have hVm : AEStronglyMeasurable V (ν.prod P) :=
    ((hρ.aestronglyMeasurable.smul hgrad.comp_snd).add
      (hTm.comp_snd.smul ((aestronglyMeasurable_const.mul hρ.aestronglyMeasurable).smul
        (hg.aestronglyMeasurable.comp_fst.sub hDxm.comp_snd)))).inner
          hS.aestronglyMeasurable.comp_fst
  let C := (2 * (n : ℝ) + 1) * ‖φ.slopeTest ⟨ε.val, ε.property.1⟩ 0‖
  have hbounds : ∀ᵐ z : JumpTimes n × PolyModel β n ∂ν.prod P,
      ‖U z‖ ≤ |G z.2| * |velocityε z.2 φ ε x.val 0 z.1| ∧ ‖V z‖ ≤ C * |G z.2| := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with z hz
    have h := (hz z.2).trans (le_abs_self _)
    have h₁ : |T z.2 * ρ z.1 z.2| ≤ |G z.2| := (le_add_of_nonneg_right (norm_nonneg _)).trans h
    have h₂ : ‖DG z.1 z.2‖ ≤ |G z.2| := (le_add_of_nonneg_left (abs_nonneg _)).trans h
    constructor
    · exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    · exact ((norm_inner_le_norm _ _).trans (mul_le_mul h₂
        (LocalNoise.spatial_loading_bound φ ε x.val z.1) (norm_nonneg _) (abs_nonneg _))).trans_eq
          (mul_comm _ _)
  have hUV := (hG.norm.comp_snd ν).integrable_mul (joint_velocity_memLp_two P W hW φ ε hξ ν
    x.val).norm
  exact ⟨hUV.mono' hUm (hbounds.mono fun _ h => h.1),
    (((hG.integrable (by norm_num)).norm.const_mul C).comp_snd ν).mono' hVm (hbounds.mono fun _ h
      => h.2)⟩

/-- Integration by parts for level-zero noise with the common absolute
terminal cutoff; Z, `eq:white-noise-kernel`, `lem:mollified-ibp`. -/
theorem localized_noise_ibp {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → Set.Icc (-(A : ℝ)) A)
    (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m)
    (x : Set.Icc (-(A : ℝ)) A) :
    Integrable (fun M => noiseε M φ ε 0 x *
      f.val (Fvec_L M φ ε A χ hχ L y k)) P ∧
    (∀ j, Integrable (fun M =>
      testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
        (if k j = 0 then J_L M φ ε A χ hχ L x (y j) else 0)) P) ∧
    (∫ M, noiseε M φ ε 0 x *
      f.val (Fvec_L M φ ε A χ hχ L y k) ∂P) =
      ∑ j, ∫ M,
        testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
          (if k j = 0 then J_L M φ ε A χ hχ L x (y j) else 0) ∂P := by
  classical
  -- Represent all Brownian levels by the same isonormal process.
  obtain ⟨W, hW, hrep⟩ := LocalNoise.exists_environment P hB hind
  have hEnv i t := (hrep φ ε i t).1
  obtain ⟨D, hD, hGrad, hT, _⟩ :=
    LocalDensity.cutoff_test_sobolev P hB W hW φ ε hEnv A χ hχ L y k f
  let v : LocalNoise.Noise n.val := PiLp.single 2 0 (φ.slopeTest ⟨ε.val, ε.property.1⟩ x.val)
  -- The first segment is the only energy component seen by level-zero noise.
  have hpair (j : Fin m) (M : PolyModel β n.val) : inner ℝ (D j M) v =
      if k j = 0 then J_L M φ ε A χ hχ L x (y j) else 0 := by
    rw [(hGrad j M).2]
    exact LocalCancellation.averaged_noise_pairing M φ ε A χ hχ L x (y j) (k j) (hGrad j M).1
  have hF : MemLp (fun M => Fvec_L M φ ε A χ hχ L y k) 2 P := MemLp.of_eval fun j => (hD j).1
  have hi (j : Fin m) : Integrable (fun M =>
      testPartial f j (Fvec_L M φ ε A χ hχ L y k) * inner ℝ (D j M) v) P :=
    ((partial_memLp_top P f _ hF j).mul (r := 2) ((hD j).2.1.inner_const v)).integrable (by
      norm_num)
  -- Apply duality only after the chain rule has placed the actual test in its domain.
  obtain ⟨hleft, _, hdual⟩ := GaussianSobolev.gaussian_ibp_provider P W hW _ _ hT v
  have heq : (fun M => f.val (Fvec_L M φ ε A χ hχ L y k) * W v M) =ᵐ[P]
      fun M => noiseε M φ ε 0 x * f.val (Fvec_L M φ ε A χ hχ L y k) := by
    filter_upwards [(hrep φ ε 0 x.val).2] with M hM
    change _ * W (PiLp.single 2 0 (φ.slopeTest ⟨ε.val, ε.property.1⟩ x.val)) M = _
    rw [hM, mul_comm]
  refine ⟨hleft.congr heq, fun j => (hi j).congr (Eventually.of_forall fun M =>
    congrArg (fun r : ℝ => testPartial f j (Fvec_L M φ ε A χ hχ L y k) * r) (hpair j M)), ?_⟩
  calc
    _ = ∫ M, f.val (Fvec_L M φ ε A χ hχ L y k) * W v M ∂P :=
      (integral_congr_ae heq).symm
    _ = ∫ M, inner ℝ (∑ j, testPartial f j (Fvec_L M φ ε A χ hχ L y k) • D j M) v ∂P := hdual
    _ = ∑ j, ∫ M, testPartial f j (Fvec_L M φ ε A χ hχ L y k) * inner ℝ (D j M) v ∂P := by
      simp_rw [sum_inner, real_inner_smul_left]
      exact integral_finsetSum _ (fun j _ => hi j)
    _ = _ := Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun M =>
      congrArg (fun r : ℝ => testPartial f j (Fvec_L M φ ε A χ hχ L y k) * r) (hpair j M))

/-- The common-cutoff velocity integration by parts identity, including
quenched and annealed absolute integrability; Z, `lem:mollified-ibp`,
`eq:bulk-cancellation`, `eq:terminal-cancellation`, `eq:covariance-kernel`. -/
theorem localized_ibp {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → Icc (-(A : ℝ)) A) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m) (x : Icc (-(A : ℝ)) A) :
    let T := fun M => f.val (Fvec_L M φ ε A χ hχ L y k)
    (∀ M : PolyModel β n.val, Integrable (velocityε M φ ε x 0) (Q_L M φ ε A χ hχ L x 0)) ∧
    Integrable (fun M => T M * (∫ γ, velocityε M φ ε x 0 γ ∂Q_L M φ ε A χ hχ L x 0)) P ∧
    (∀ j, Integrable (fun M => testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
      K_L M φ ε A χ hχ L (k j) x (y j)) P) ∧
    (∫ M, T M * (∫ γ, velocityε M φ ε x 0 γ ∂Q_L M φ ε A χ hχ L x 0) ∂P) =
      ∑ j, ∫ M, testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
        K_L M φ ε A χ hχ L (k j) x (y j) ∂P := by
  classical
  -- One Gaussian environment represents every level and every insertion.
  obtain ⟨W, hW, hrep⟩ := LocalNoise.exists_environment P hB hind
  have hEnv i t := (hrep φ ε i t).1
  have hξ i t := (hrep φ ε i t).2
  obtain ⟨D, Dx, hD, hGrad, hDx, hDxGrad, G, hG, he⟩ :=
    LocalDensity.cutoff_product_sobolev P hB W hW φ ε hEnv A χ hχ L y k f x
  let T := fun M : PolyModel β n.val => f.val (Fvec_L M φ ε A χ hχ L y k)
  let q : PolyModel β n.val → Measure (JumpTimes n.val) := fun M => Q_L M φ ε A χ hχ L x 0
  let ν : Measure (JumpTimes n.val) := (reference β n.val).restrict
    {γ | jump γ (Fin.last n.val) ≤ 2 * L.val + A}
  let ρ := fun (γ : JumpTimes n.val) (M : PolyModel β n.val) => cutoffDensity (smoothedModel M φ ε)
    A χ hχ L x 0 γ
  let g : JumpTimes n.val → LocalNoise.Noise n.val :=
    LocalNoise.loading (φ.intervalTest ⟨ε.val, ε.property.1⟩) x.val 0
  let S : JumpTimes n.val → LocalNoise.Noise n.val :=
    LocalNoise.loading (φ.slopeTest ⟨ε.val, ε.property.1⟩) x.val 0
  let grad := fun M => ∑ j, testPartial f j (Fvec_L M φ ε A χ hχ L y k) • D j M
  let DG := fun γ M => ρ γ M • grad M + T M • ((β.val * ρ γ M) • (g γ - Dx M))
  let U := fun z : JumpTimes n.val × PolyModel β n.val =>
    T z.2 * ρ z.1 z.2 * velocityε z.2 φ ε x.val 0 z.1
  let V := fun z : JumpTimes n.val × PolyModel β n.val => inner ℝ (DG z.1 z.2) (S z.1)
  have hF : MemLp (fun M => Fvec_L M φ ε A χ hχ L y k) 2 P := MemLp.of_eval fun j => (hD j).1
  have hT := GaussianSobolev.chain_provider P W hW _ D hD f
  have hS : Continuous S := LocalNoise.loading_continuous
    (φ.contDiff_slopeTest ⟨ε.val, ε.property.1⟩).continuous x.val 0
  let C := (2 * (n.val : ℝ) + 1) * ‖φ.slopeTest ⟨ε.val, ε.property.1⟩ 0‖
  have hSb (γ : JumpTimes n.val) : ‖S γ‖ ≤ C := LocalNoise.spatial_loading_bound φ ε x.val γ
  have hvel (M : PolyModel β n.val) := LocalDensity.cutoff_velocity_integrable M φ ε A χ hχ L x
  -- The product-domain majorant makes both signed Gaussian contractions integrable.
  obtain ⟨hUi, hVi⟩ := cutoff_contractions_integrable P W hW φ ε hξ A χ hχ L x
    T grad Dx hT.1.aestronglyMeasurable hT.2.1.aestronglyMeasurable
    hDx.2.1.aestronglyMeasurable G hG (he.mono fun _ h => h.2)
  have hswap : (∫ M, ∫ γ, U (γ, M) ∂ν ∂P) = ∫ M, ∫ γ, V (γ, M) ∂ν ∂P := by
    rw [← integral_integral_swap (f := fun γ M => U (γ, M)) hUi,
      ← integral_integral_swap (f := fun γ M => V (γ, M)) hVi]
    apply integral_congr_ae
    filter_upwards [he] with γ hγ
    obtain ⟨_, _, hd⟩ := GaussianSobolev.gaussian_ibp_provider P W hW _ _ hγ.1 (S γ)
    have hr := spatial_coordinate P W hW φ ε hξ x.val γ
    exact (integral_congr_ae (hr.mono fun M hM =>
      congrArg (fun r : ℝ => T M * ρ γ M * r) hM)).symm.trans hd
  have hprimal (M : PolyModel β n.val) :
      T M * (∫ γ, velocityε M φ ε x.val 0 γ ∂q M) = ∫ γ, U (γ, M) ∂ν := by
    have hh := (LocalDensity.cutoff_integral_density M φ ε A χ hχ L x 0 _ (hvel M)).2
    calc
      _ = T M * ∫ γ : JumpTimes n.val, ρ γ M * velocityε M φ ε x.val 0 γ ∂ν :=
        congrArg (fun r : ℝ => T M * r) hh
      _ = ∫ γ : JumpTimes n.val, T M * (ρ γ M * velocityε M φ ε x.val 0 γ) ∂ν :=
        (integral_const_mul _ _).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun _ => (mul_assoc _ _ _).symm)
  have hgi (M : PolyModel β n.val) : Integrable (fun γ => inner ℝ (grad M) (S γ)) (q M) := by
    have : IsProbabilityMeasure (q M) := Q_L_probability M φ ε A χ hχ L x 0
    exact (integrable_const (‖grad M‖ * C)).mono'
      (continuous_const.inner hS).aestronglyMeasurable (Eventually.of_forall fun γ =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hSb γ) (norm_nonneg _)))
  -- Bulk and terminal profile cancellations remove the centered-density derivative.
  have hdual (M : PolyModel β n.val) : (∫ γ, V (γ, M) ∂ν) =
      ∫ γ, inner ℝ (grad M) (S γ) ∂q M := by
    have : IsProbabilityMeasure (q M) := Q_L_probability M φ ε A χ hχ L x 0
    have hc : Integrable (fun γ : JumpTimes n.val => inner ℝ (g γ - ∫ η, g η ∂q M) (S γ)) (q M) ∧
        (∫ γ, inner ℝ (g γ - ∫ η, g η ∂q M) (S γ) ∂q M) = 0 :=
      LocalCancellation.centered_loading_cancellation φ ε (q M) x.val (hDxGrad M).1
    have hcomb : Integrable (fun γ : JumpTimes n.val => inner ℝ (grad M) (S γ) +
        (T M * β.val) * inner ℝ (g γ - ∫ η, g η ∂q M) (S γ)) (q M) :=
      (hgi M).add (hc.1.const_mul (T M * β.val))
    have hcenter : Dx M = ∫ η : JumpTimes n.val, g η ∂q M := (hDxGrad M).2
    calc
      _ = ∫ γ, inner ℝ (grad M) (S γ) + (T M * β.val) *
          inner ℝ (g γ - ∫ η, g η ∂q M) (S γ) ∂q M := by
        have hh := (LocalDensity.cutoff_integral_density M φ ε A χ hχ L x 0 _ hcomb).2
        apply Eq.trans _ hh.symm
        apply integral_congr_ae
        exact Eventually.of_forall fun γ => by
          change inner ℝ (DG γ M) (S γ) = ρ γ M * _
          dsimp only [DG]
          rw [hcenter, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, real_inner_smul_left]
          ring
      _ = _ := by rw [integral_add (hgi M) (hc.1.const_mul _), integral_const_mul, hc.2, mul_zero,
        add_zero]
  have hli : Integrable (fun M => T M * (∫ γ, velocityε M φ ε x.val 0 γ ∂q M)) P :=
    hUi.integral_prod_right.congr (Eventually.of_forall fun M => (hprimal M).symm)
  -- Each remaining replica pairing is exactly the stated covariance kernel.
  have hpair (j : Fin m) (M : PolyModel β n.val) :
      Integrable (fun γ => inner ℝ (D j M) (S γ)) (q M) ∧
      (∫ γ, inner ℝ (D j M) (S γ) ∂q M) = K_L M φ ε A χ hχ L (k j) x (y j) := by
    rw [(hGrad j M).2]
    exact LocalCancellation.averaged_loading_pairing M φ ε A χ hχ L x (y j) (k j) (hGrad j M).1
  have hρ : Measurable (fun z : PolyModel β n.val × JumpTimes n.val => ρ z.2 z.1) :=
    LocalDensity.cutoff_density_measurable (β := β) (n := n.val) φ ε A χ hχ L x 0
  have hKi (j : Fin m) : MemLp (fun M => K_L M φ ε A χ hχ L (k j) x (y j)) 2 P := by
    have hm : AEStronglyMeasurable (fun M => K_L M φ ε A χ hχ L (k j) x (y j)) P := by
      have hj : AEStronglyMeasurable (fun z : PolyModel β n.val × JumpTimes n.val =>
          ρ z.2 z.1 * inner ℝ (D j z.1) (S z.2)) (P.prod ν) :=
        hρ.aestronglyMeasurable.mul ((hD j).2.1.aestronglyMeasurable.comp_fst.inner
          hS.aestronglyMeasurable.comp_snd)
      apply hj.integral_prod_right'.congr
      exact Eventually.of_forall fun M =>
        ((LocalDensity.cutoff_integral_density M φ ε A χ hχ L x 0 _ (hpair j M).1).2).symm.trans
          (hpair j M).2
    apply ((hD j).2.1.norm.const_mul C).mono' hm
    exact Eventually.of_forall fun M => by
      have : IsProbabilityMeasure (q M) := Q_L_probability M φ ε A χ hχ L x 0
      rw [← (hpair j M).2]
      have hh := norm_integral_le_of_norm_le_const (μ := q M)
        (f := fun γ => inner ℝ (D j M) (S γ)) (C := C * ‖D j M‖)
        (Eventually.of_forall fun γ => ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hSb γ) (norm_nonneg _))).trans_eq (mul_comm _ _))
      simpa only [probReal_univ, mul_one] using hh
  have hi (j : Fin m) : Integrable (fun M => testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
      K_L M φ ε A χ hχ L (k j) x (y j)) P :=
    ((partial_memLp_top P f _ hF j).mul (r := 2) (hKi j)).integrable (by norm_num)
  have hrow (M : PolyModel β n.val) : (∫ γ, inner ℝ (grad M) (S γ) ∂q M) =
      ∑ j, testPartial f j (Fvec_L M φ ε A χ hχ L y k) * K_L M φ ε A χ hχ L (k j) x (y j) := by
    simp only [grad, sum_inner, real_inner_smul_left]
    rw [integral_finsetSum _ (fun j _ => (hpair j M).1.const_mul _)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, (hpair j M).2]
  refine ⟨hvel, hli, hi, ?_⟩
  calc
    _ = ∫ M, ∫ γ, U (γ, M) ∂ν ∂P := integral_congr_ae (Eventually.of_forall hprimal)
    _ = ∫ M, ∫ γ, V (γ, M) ∂ν ∂P := hswap
    _ = ∫ M, ∑ j, testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
        K_L M φ ε A χ hχ L (k j) x (y j) ∂P :=
      integral_congr_ae (Eventually.of_forall fun M => (hdual M).trans (hrow M))
    _ = _ := integral_finsetSum _ (fun j _ => hi j)

end PathLaws.StationaryOCY.BF
