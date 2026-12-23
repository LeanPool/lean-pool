/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Mollification
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The compactly supported `L¹` form of Rellich compactness
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
open scoped Convolution ContDiff ENNReal Pointwise
open ContinuousLinearMap Metric Set

/-- A uniformly bounded compactly supported sequence with bounded weak gradients admits a finite
partition into classes of small `L¹` diameter. -/
theorem discretize_L1_of_compactSupport {n : ℕ} {V : ℕ → (Fin n → ℝ) → ℝ} {G : ℕ → Fin n → (Fin
    n → ℝ) → ℝ}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hVm : ∀ j, Measurable (V j)) (hV : ∀ j, Integrable (V j) volume)
    (hGm : ∀ j i, Measurable (G j i)) (hGi : ∀ j i, Integrable (G j i) volume)
    (hW : ∀ j (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, V j x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G j i x * φ x)
    (hsupp : ∀ j x, x ∉ K → V j x = 0)
    {A : ℝ} (hA : ∀ j, ∫ x, ‖V j x‖ ≤ A)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hGB : ∀ j, ∑ i, ∫⁻ x, ‖G j i x‖ₑ ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ι : Type) (_ : Finite ι) (F : ℕ → ι → ℤ), (range F).Finite ∧
      ∀ j l, F j = F l → ∫⁻ x, ‖V j x - V l x‖ₑ < ENNReal.ofReal η := by
  have hA0 : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans (hA 0)
  set B' := B.toReal with hB'_def
  have hB'0 : 0 ≤ B' := ENNReal.toReal_nonneg
  set r := η / (4 * (B' + 1)) with hr_def
  have hr : 0 < r := by positivity
  have hrB : r * B' < η / 4 := by
    rw [hr_def, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let ρ : ContDiffBump (0 : Fin n → ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  set ψ := ρ.normed volume with hψ_def
  have hψc : HasCompactSupport ψ := ρ.hasCompactSupport_normed
  have hψcont : Continuous ψ := ρ.continuous_normed
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψc
    (ρ.contDiff_normed (μ := volume) (n := 1)) (by simp)
  obtain ⟨R, hR⟩ := hψc.exists_bound_of_continuous hψcont
  set f : ℕ → (Fin n → ℝ) → ℝ := fun j => V j ⋆[lsmul ℝ ℝ, volume] ψ with hf_def
  have hfc : ∀ j, Continuous (f j) := fun j =>
    hψc.continuous_convolution_right _ (hV j).locallyIntegrable hψcont
  have hfi : ∀ j x, Integrable (fun t => V j t * ψ (x - t)) volume := by
    intro j x
    have := hψc.convolutionExists_right (lsmul ℝ ℝ) (hV j).locallyIntegrable hψcont x
    unfold ConvolutionExistsAt at this
    simpa using this
  have hfdef : ∀ j x, f j x = ∫ t, V j t * ψ (x - t) := fun j x => by
    simp [hf_def, convolution_def]
  -- the mollification is uniformly Lipschitz
  have hlip : ∀ j x y, ‖f j x - f j y‖ ≤ L * dist x y * A := by
    intro j x y
    rw [hfdef, hfdef, ← integral_sub (hfi j x) (hfi j y)]
    calc ‖∫ t, (V j t * ψ (x - t) - V j t * ψ (y - t))‖
        ≤ ∫ t, ‖V j t‖ * (L * dist x y) := by
          refine norm_integral_le_of_norm_le ((hV j).norm.mul_const _)
            (Eventually.of_forall fun t => ?_)
          rw [← mul_sub, norm_mul]
          gcongr
          have := hL.dist_le_mul (x - t) (y - t)
          rwa [dist_sub_right, Real.dist_eq] at this
      _ = L * dist x y * ∫ t, ‖V j t‖ := by rw [integral_mul_const, mul_comm]
      _ ≤ L * dist x y * A := by gcongr; exact hA j
  -- the mollification is uniformly bounded
  have hbd : ∀ j x, ‖f j x‖ ≤ R * A := by
    intro j x
    rw [hfdef]
    calc ‖∫ t, V j t * ψ (x - t)‖ ≤ ∫ t, ‖V j t‖ * R := by
          refine norm_integral_le_of_norm_le ((hV j).norm.mul_const _)
            (Eventually.of_forall fun t => ?_)
          rw [norm_mul]
          gcongr
          exact hR _
      _ = R * ∫ t, ‖V j t‖ := by rw [integral_mul_const, mul_comm]
      _ ≤ R * A := by
          have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
          gcongr
          exact hA j
  -- the mollification vanishes off a fixed compact set
  set K' := K + closedBall (0 : Fin n → ℝ) r with hK'_def
  have hK' : IsCompact K' := hK.add (isCompact_closedBall 0 r)
  have hzero : ∀ j x, x ∉ K' → f j x = 0 := by
    intro j x hx
    rw [hfdef]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases htK : t ∈ K
    · have hψ0 : ψ (x - t) = 0 := by
        by_contra hne
        have hmem : x - t ∈ ball (0 : Fin n → ℝ) r := by
          rw [← ρ.support_normed_eq (μ := volume)]
          exact hne
        exact hx ⟨t, htK, x - t, ball_subset_closedBall hmem, add_sub_cancel t x⟩
      simp [hψ0]
    · simp [hsupp j t htK]
  set Λ := volume.real K' with hΛ_def
  have hΛ0 : 0 ≤ Λ := measureReal_nonneg
  have hvolK' : volume K' = ENNReal.ofReal Λ := by
    rw [hΛ_def, measureReal_def, ENNReal.ofReal_toReal hK'.measure_lt_top.ne]
  set c := η / (4 * (Λ + 1)) with hc_def
  have hc : 0 < c := by positivity
  have hcΛ : c * Λ < η / 4 := by
    rw [hc_def, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set γ := c / 2 with hγ_def
  have hγ : 0 < γ := by positivity
  set δ := c / (4 * (L * A + 1)) with hδ_def
  have hLA : 0 ≤ (L : ℝ) * A := mul_nonneg L.val_nonneg hA0
  have hδ : 0 < δ := by positivity
  have hδc : 2 * ((L : ℝ) * A * δ) ≤ c / 2 := by
    have h4 : 0 < 4 * ((L : ℝ) * A + 1) := by positivity
    have : (L : ℝ) * A * δ ≤ c / 4 := by
      rw [hδ_def, mul_div_assoc', div_le_div_iff₀ h4 (by norm_num)]
      nlinarith
    linarith
  obtain ⟨t, -, htf, hcover⟩ := finite_cover_balls_of_compact hK' hδ
  have : Finite t := htf.to_subtype
  let F : ℕ → t → ℤ := fun j x => ⌊f j x / γ⌋
  refine ⟨t, inferInstance, F, ?_, ?_⟩
  · -- finitely many labels
    refine (Set.Finite.pi (t := fun _ : t => Set.Icc (-(⌈R * A / γ⌉ + 1)) (⌈R * A / γ⌉ + 1))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨j, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro x
    have hy : |f j x / γ| ≤ R * A / γ := by
      rw [abs_div, abs_of_pos hγ]
      gcongr
      exact (Real.norm_eq_abs _ ▸ hbd j x)
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      have := Int.le_ceil (R * A / γ)
      linarith
    · refine (Int.floor_mono hy2).trans ?_
      exact (Int.floor_le_ceil _).trans (by omega)
  · -- equal labels give `L¹`-close functions
    intro j l hjl
    have hnet : ∀ x ∈ t, ‖f j x - f l x‖ < γ := by
      intro x hx
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hjl ⟨x, hx⟩)
      rw [← sub_div, abs_div, abs_of_pos hγ, div_lt_one hγ] at h1
      rwa [Real.norm_eq_abs]
    have hmid : ∀ y, ‖f j y - f l y‖ₑ ≤ K'.indicator (fun _ => ENNReal.ofReal c) y := by
      intro y
      by_cases hy : y ∈ K'
      · rw [indicator_of_mem hy, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover hy)
        have hd : dist y x ≤ δ := (mem_ball.1 hyx).le
        have e1 := hlip j y x
        have e2 := hlip l x y
        have e3 := hnet x hx
        rw [dist_comm] at e2
        calc ‖f j y - f l y‖ = ‖(f j y - f j x) + (f j x - f l x) + (f l x - f l y)‖ := by
              congr 1; ring
          _ ≤ ‖f j y - f j x‖ + ‖f j x - f l x‖ + ‖f l x - f l y‖ := norm_add₃_le
          _ ≤ L * δ * A + γ + L * δ * A := by
              gcongr
              · exact e1.trans (by gcongr)
              · exact e2.trans (by gcongr)
          _ ≤ c := by nlinarith
      · rw [indicator_of_notMem hy, hzero j y hy, hzero l y hy, sub_self, eNorm_zero]
    have hmol : ∀ j, ∫⁻ x, ‖f j x - V j x‖ₑ ≤ ENNReal.ofReal (r * B') := by
      intro j
      refine (lintegral_enorm_sub_mollify_le_of_weakGradient (hVm j) (hV j) (hGm j) (hGi j) (hW
          j) ρ).trans ?_
      rw [ENNReal.ofReal_mul hr.le, hB'_def, ENNReal.ofReal_toReal hB]
      exact mul_le_mul_right (hGB j) _
    have hm1 : Measurable (fun x => ‖V j x - f j x‖ₑ) :=
      ((hVm j).sub (hfc j).measurable).eNorm
    have hm2 : Measurable (fun x => ‖f j x - f l x‖ₑ) :=
      ((hfc j).measurable.sub (hfc l).measurable).eNorm
    calc ∫⁻ x, ‖V j x - V l x‖ₑ
        ≤ ∫⁻ x, (‖V j x - f j x‖ₑ + ‖f j x - f l x‖ₑ + ‖f l x - V l x‖ₑ) := by
          refine lintegral_mono fun x => ?_
          calc ‖V j x - V l x‖ₑ = ‖(V j x - f j x) + (f j x - f l x) + (f l x - V l x)‖ₑ := by
                congr 1; ring
            _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
      _ = (∫⁻ x, ‖V j x - f j x‖ₑ) + (∫⁻ x, ‖f j x - f l x‖ₑ) + ∫⁻ x, ‖f l x - V l x‖ₑ := by
          rw [lintegral_add_left (f := fun x => ‖V j x - f j x‖ₑ + ‖f j x - f l x‖ₑ)
            (hm1.add hm2), lintegral_add_left hm1]
      _ ≤ ENNReal.ofReal (r * B') + ENNReal.ofReal c * ENNReal.ofReal Λ +
            ENNReal.ofReal (r * B') := by
          refine add_le_add (add_le_add ?_ ?_) (hmol l)
          · simp_rw [eNorm_sub_rev (V j _)]
            exact hmol j
          · refine (lintegral_mono hmid).trans (le_of_eq ?_)
            rw [lintegral_indicator_const hK'.measurableSet, hvolK']
      _ < ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_lt_ofReal_iff hη]
          linarith

/-- Compactness in `L¹(ℝⁿ)`: a sequence with uniformly bounded `L¹` norms and weak gradients,
supported in a fixed compact set, has an `L¹`-convergent subsequence. -/
theorem exists_subseq_tendsto_L1_of_compactSupport {n : ℕ} {V : ℕ → (Fin n → ℝ) → ℝ}
    {G : ℕ → Fin n → (Fin n → ℝ) → ℝ}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hVm : ∀ j, Measurable (V j)) (hV : ∀ j, Integrable (V j) volume)
    (hGm : ∀ j i, Measurable (G j i)) (hGi : ∀ j i, Integrable (G j i) volume)
    (hW : ∀ j (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, V j x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G j i x * φ x)
    (hsupp : ∀ j x, x ∉ K → V j x = 0)
    {A : ℝ} (hA : ∀ j, ∫ x, ‖V j x‖ ≤ A)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hGB : ∀ j, ∑ i, ∫⁻ x, ‖G j i x‖ₑ ≤ B) :
    ∃ (k : ℕ → ℕ) (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ))), StrictMono k ∧
      Tendsto (fun j => ∫⁻ x, ‖V (k j) x - g x‖ₑ) atTop (𝓝 0) := by
  let P : ℕ → Lp ℝ 1 (volume : Measure (Fin n → ℝ)) := fun j => (hV j).toL1 (V j)
  have hP : ∀ j, ⇑(P j) =ᵐ[volume] V j := fun j => (hV j).coeFn_toL1
  have hdist : ∀ j l, dist (P j) (P l) = (∫⁻ x, ‖V j x - V l x‖ₑ).toReal := by
    intro j l
    rw [Lp.dist_def, eLpNorm_one_eq_lintegral_eNorm
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hP j, hP l] with x h1 h2
    simp [h1, h2]
  have htb : TotallyBounded (range P) := by
    rw [Metric.totallyBounded_iff]
    intro η hη
    obtain ⟨ι, _, F, hFfin, hF⟩ :=
      discretize_L1_of_compactSupport hK hVm hV hGm hGi hW hsupp hA hB hGB hη
    refine ⟨(fun z => P (Function.invFun F z)) '' range F, hFfin.image _, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine mem_iUnion₂.2 ⟨P (Function.invFun F (F j)), mem_image_of_mem _ ⟨j, rfl⟩, ?_⟩
    rw [mem_ball, hdist]
    have h := hF j (Function.invFun F (F j)) (Function.invFun_eq ⟨j, rfl⟩).symm
    exact ENNReal.toReal_lt_of_lt_ofReal h
  have hcpt : IsCompact (closure (range P)) := htb.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨g, -, k, hk, hlim⟩ := hcpt.tendsto_subseq fun j => subset_closure ⟨j, rfl⟩
  refine ⟨k, g, hk, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  refine hlim.congr fun j => ?_
  rw [eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  refine lintegral_congr_ae ?_
  filter_upwards [hP (k j)] with x hx
  simp [hx]

end

end PLaplace

end
