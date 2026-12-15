/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Exchange.Invol.FirstSuccess
import LeanPool.FPPFluctuations.Curvature.Exchange.Invol.Cancellation
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First-success cancellation, independent pair weights, and scale bounds
(pl:3533–3537, 5143–5166). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem cancel_abs_siteX_le_siteXabs (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample) (o : Site) :
    |siteX μ t L d n pr bL ω o| ≤ siteXabs μ t L d n pr bL ω o := by
  have hd : 0 ≤ (d : ℝ)⁻¹ := by positivity
  unfold siteX siteXabs
  rw [abs_mul, abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs (by linarith only [hbL])) hd

theorem cancel_siteY_nonneg (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (ω : RSample) (o : Site) : 0 ≤ siteY μ t L d pr ω o := by
  unfold siteY
  split <;> norm_num

theorem cancel_abs_cross_le {x a y x' a' y' : ℝ}
    (hx : |x| ≤ a) (hx' : |x'| ≤ a') (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    |x * y' - y * x'| ≤ (a + y) * (a' + y') := by
  have ha := (abs_nonneg x).trans hx
  have ha' := (abs_nonneg x').trans hx'
  calc
    |x * y' - y * x'| ≤ |x * y'| + |y * x'| := abs_sub _ _
    _ ≤ a * y' + y * a' := by
      rw [abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg hy']
      exact add_le_add (mul_le_mul_of_nonneg_right hx hy') (mul_le_mul_of_nonneg_left hx' hy)
    _ ≤ (a + y) * (a' + y') := by
      nlinarith only [mul_nonneg ha ha', mul_nonneg hy hy']

theorem cancel_firstSuccess_integral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {J : ℕ} {G : ℕ → Set Ω} {σ : ℕ → Ω → Ω}
    (hσ : ∀ j < J, MeasurePreserving (σ j) ν ν)
    (hinv : ∀ j < J, ∀ᵐ z ∂ν, σ j (σ j z) = z)
    (hG : ∀ j < J, MeasurableSet (G j))
    (hself : ∀ j < J, ∀ᵐ z ∂ν, (σ j z ∈ G j ↔ z ∈ G j))
    (hearlier : ∀ i j, i < j → j < J → ∀ᵐ z ∂ν, (σ j z ∈ G i ↔ z ∈ G i))
    {Z W g : Ω → ℝ} (hZ : Measurable Z) (hW : Integrable W ν)
    (hg : Measurable g) (hg₁ : ∀ z, |g z| ≤ 1) (hZW : ∀ z, |Z z| ≤ W z)
    (hanti : ∀ j < J, ∀ᵐ z ∂ν, z ∈ G j → Z (σ j z) = -Z z)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ j < J, ∀ᵐ z ∂ν, z ∈ G j → |g z - g (σ j z)| ≤ δ) :
    |∫ z, g z * Z z ∂ν| ≤ (δ / 2) * (∫ z, W z ∂ν) +
      ∫ z in {z | firstSuccess J G z = J}, W z ∂ν := by
  let S := {z | firstSuccess J G z < J}
  let Φ := firstSuccessMap J G σ
  have hS : MeasurableSet S := by
    have he : S = ⋃ j : Fin J, G j := by
      ext z
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, firstSuccess_lt_iff]
      exact ⟨fun ⟨j, hj, hz⟩ => ⟨⟨j, hj⟩, hz⟩, fun ⟨j, hz⟩ => ⟨j, j.isLt, hz⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => hG j j.isLt
  have hSc : Sᶜ = {z | firstSuccess J G z = J} := by
    ext z
    change ¬ firstSuccess J G z < J ↔ firstSuccess J G z = J
    have hj := firstSuccess_le J G z
    omega
  have hΦ := measurePreserving_firstSuccessMap hσ hG hself hearlier
  have hbound : ∀ᵐ z ∂ν.restrict S, |g z - g (Φ z)| ≤ δ := by
    have hall : ∀ᵐ z ∂ν, ∀ j : Fin J, z ∈ G j → |g z - g (σ j z)| ≤ δ :=
      ae_all_iff.mpr fun j => hdiff j j.isLt
    apply (ae_restrict_iff' hS).2
    filter_upwards [hall] with z hz hj
    change firstSuccess J G z < J at hj
    change |g z - g (firstSuccessMap J G σ z)| ≤ δ
    rw [firstSuccessMap, ite_eq_left hj]
    exact hz ⟨_, hj⟩ ((firstSuccess_eq_iff (G := G) (x := z) hj).mp rfl).1
  have hW₀ (z : Ω) : 0 ≤ W z := (abs_nonneg _).trans (hZW z)
  have hZg : Integrable (fun z => Z z * g z) ν :=
    (hW.mono' hZ.aestronglyMeasurable (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using hZW z)).mul_bdd hg.aestronglyMeasurable
      (ae_of_all _ (fun z => (Real.norm_eq_abs _).trans_le (hg₁ z)))
  have hdiffm : Measurable (fun z => |g z - g (Φ z)|) :=
    continuous_abs.measurable.comp (hg.sub (hg.comp hΦ.measurable))
  have hWd : Integrable (fun z => W z * |g z - g (Φ z)|) ν :=
    hW.mul_bdd (c := 2) hdiffm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith only [hg₁ z, hg₁ (Φ z)]))
  have hs₁ :
      (∫ z in S, W z * |g z - g (Φ z)| ∂ν) ≤ δ * ∫ z, W z ∂ν := by
    calc
      _ ≤ ∫ z in S, δ * W z ∂ν :=
        integral_mono_ae hWd.restrict (hW.const_mul δ).restrict
          (by
            filter_upwards [hbound] with z hz
            rw [mul_comm δ]
            exact mul_le_mul_of_nonneg_left hz (hW₀ z))
      _ = δ * ∫ z in S, W z ∂ν := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hW (ae_of_all _ hW₀)) hδ
  have hs₂ : |∫ z in Sᶜ, Z z * g z ∂ν| ≤ ∫ z in Sᶜ, W z ∂ν := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae hZg.restrict.abs hW.restrict ?_)
    exact ae_of_all _ (fun z => by
      change |Z z * g z| ≤ W z
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hg₁ z) (abs_nonneg _)).trans
        (by simpa only [mul_one] using hZW z))
  have hcancel := abs_setIntegral_firstSuccess_lt_le hσ hinv hG hself hearlier
    hZ.aestronglyMeasurable hW hg hg₁ (ae_of_all _ hZW) hanti
  calc
    |∫ z, g z * Z z ∂ν| = |(∫ z in S, Z z * g z ∂ν) + ∫ z in Sᶜ, Z z * g z ∂ν| := by
      simp_rw [mul_comm (g _)]
      rw [integral_add_compl hS hZg]
    _ ≤ |∫ z in S, Z z * g z ∂ν| + |∫ z in Sᶜ, Z z * g z ∂ν| := abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (δ * ∫ z, W z ∂ν) + ∫ z in Sᶜ, W z ∂ν :=
      add_le_add (hcancel.trans (mul_le_mul_of_nonneg_left hs₁ (by norm_num))) hs₂
    _ = _ := by rw [hSc]; ring

theorem cancel_radius_le_mul {J B : ℕ} {R : ℕ → ℕ}
    (hstep : ∀ j, j + 1 < J → 2 ^ B * R (j + 1) ≤ R j)
    {h : ℝ} (hB : (2 : ℝ)⁻¹ ^ B ≤ h) :
    ∀ i j, i < j → j < J → (R j : ℝ) ≤ h * R i := by
  have hmono : ∀ j, j < J → ∀ i ≤ j, R j ≤ R i := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      have : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j ih =>
      intro hj i hi
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact le_rfl
      · have hpow : 1 ≤ (2 : ℕ) ^ B := one_le_pow₀ (by decide)
        have hle : R (j + 1) ≤ 2 ^ B * R (j + 1) := by
          simpa only [one_mul] using Nat.mul_le_mul_right (R (j + 1)) hpow
        exact hle.trans ((hstep j hj).trans (ih (by omega) i (by omega)))
  intro i j hij hj
  have hi : i + 1 < J := by omega
  have hs : (2 : ℝ) ^ B * R (i + 1) ≤ R i := by exact_mod_cast hstep i hi
  calc
    (R j : ℝ) ≤ R (i + 1) := by exact_mod_cast hmono j hj (i + 1) (by omega)
    _ ≤ (2 : ℝ)⁻¹ ^ B * R i := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      simpa only [mul_comm] using hs
    _ ≤ h * R i := mul_le_mul_of_nonneg_right hB (by positivity)

private def cancel_raise_change {ι : Type*} {ν : ι → Measure ℝ≥0} {S : Set ι} {C C' : ℝ≥0∞}
    (T : LocalChange ν S C) (h : C ≤ C') : LocalChange ν S C' where
  toFun := T.toFun
  measurable_toFun := T.measurable_toFun
  apply_of_notMem := T.apply_of_notMem
  cond_map_le x := (T.cond_map_le x).trans (fun A => by
    rw [smul_apply, smul_apply]
    gcongr)

theorem cancel_exists_dyadic (a : ℝ) (ha : 0 < a) (j₀ : ℕ) :
    ∃ j : ℕ, j₀ ≤ j ∧ (2 : ℝ)⁻¹ ^ j < a := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨j, hj⟩ := eventually_atTop.mp (h.eventually_lt_const ha)
  exact ⟨max j₀ j, le_max_left .., hj _ (le_max_right ..)⟩

theorem cancel_scale_ratio (μ : PtNorm 1) (t n r h₀ c : ℝ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hh₀ : 0 < h₀) (hc : 0 < c)
    (hrn : r ≤ n ^ (1 - h₀ / 8))
    (hg : ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    0 < scaleR μ n t ∧ scaleR μ r t / scaleR μ n t ≤ c⁻¹ * n ^ (- (h₀ / 80)) := by
  have hn₀ : 0 < n := by linarith only [hn]
  have hr₀ : 0 < r := by linarith only [hr]
  have hrn' : r ≤ n := hrn.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hh₀] : 1 - h₀ / 8 ≤ 1))
  have hQ : 0 < scaleR μ n t := (by positivity : 0 < c * n ^ (1 / 4 : ℝ)).trans_le
    (hg r n hr hrn').2.2
  have hp : 0 < (n / r) ^ (1 / 10 : ℝ) := by positivity
  refine ⟨hQ, ?_⟩
  have hratio : scaleR μ r t / scaleR μ n t ≤ (c * (n / r) ^ (1 / 10 : ℝ))⁻¹ := by
    rw [div_le_iff₀ hQ, ← div_eq_inv_mul, le_div_iff₀ (mul_pos hc hp)]
    simpa only [mul_comm (scaleR μ r t)] using (hg r n hr hrn').1
  have hwindow : r / n ≤ n ^ (-(h₀ / 8)) := by
    rw [div_le_iff₀ hn₀, ← Real.rpow_add_one hn₀.ne']
    convert hrn using 1
    ring_nf
  calc
    _ ≤ (c * (n / r) ^ (1 / 10 : ℝ))⁻¹ := hratio
    _ = c⁻¹ * (r / n) ^ (1 / 10 : ℝ) := by
      rw [mul_inv_rev, mul_comm, ← Real.inv_rpow (by positivity), inv_div]
    _ ≤ c⁻¹ * (n ^ (-(h₀ / 8))) ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hwindow (by norm_num))
        (by positivity)
    _ = _ := by rw [← Real.rpow_mul hn₀.le]; congr 2; ring

theorem cancel_ref_data (μ : PtNorm 1) (t h₀ : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (h₂ : 2 ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000))
    (hW : 2 ≤ scaleW μ ((k : ℝ) ^ 20) t) :
    let pr := refProblem μ t (h₀ / 100) k
    pr.q = respTilt μ k t 0 ∧
    respLayers (h₀ / 100) k ≤ pr.m ∧ pr.m < 2 * respLayers (h₀ / 100) k ∧
    (∀ J, (pr.grp J).Nonempty) ∧
    (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) ∧
    (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
      scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) ∧
    (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) ∧ (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) := by
  let a := h₀ / 20000
  let n : ℝ := (k : ℝ) ^ 20
  let W := scaleW μ n t
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn : 0 < n := pow_pos hk' _
  have hW₀ : 0 ≤ W := by linarith only [hW]
  have hfloor₀ : (0 : ℝ) ≤ (⌊W⌋ : ℤ) := by exact_mod_cast Int.floor_nonneg.mpr hW₀
  have hhalf : W / 2 ≤ (⌊W⌋ : ℤ) :=
    le_of_lt (by linarith only [Int.lt_floor_add_one W, hW])
  have hwin : W ≤ n ^ a * W :=
    le_mul_of_one_le_left hW₀ (by linarith only [h₂])
  have hsep : n ^ (-a) * W ≤ (⌊W⌋ : ℤ) := by
    rw [Real.rpow_neg hn.le]
    calc
      (n ^ a)⁻¹ * W ≤ 2⁻¹ * W :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) h₂) hW₀
      _ = W / 2 := by ring
      _ ≤ _ := hhalf
  refine ⟨by simp [refProblem, respTilt], le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : 0 < respLayers (h₀ / 100) k := by
      unfold respLayers
      exact Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos (pow_pos hk' _) _) (pow_pos hk' _))
    change respLayers (h₀ / 100) k < 2 * respLayers (h₀ / 100) k
    omega
  · intro J
    cases J <;> exact Finset.singleton_nonempty _
  · intro J y hy
    cases J
    · have hy' : y = 0 := Finset.mem_singleton.mp hy
      subst y
      simpa only [Int.cast_zero, abs_zero] using hW₀.trans hwin
    · have hy' : y = ⌊W⌋ := Finset.mem_singleton.mp hy
      subst y
      simpa only [abs_of_nonneg hfloor₀] using (Int.floor_le W).trans hwin
  · intro y hy y' hy'
    have hya : y = 0 := Finset.mem_singleton.mp hy
    have hyb : y' = ⌊W⌋ := Finset.mem_singleton.mp hy'
    subst y y'
    simpa only [Int.cast_zero, sub_zero] using hsep
  · exact fun _ _ _ => le_rfl
  · intro J
    cases J
    · exact ⟨0, Finset.mem_singleton_self _, rfl⟩
    · exact ⟨⌊W⌋, Finset.mem_singleton_self _, rfl⟩

theorem cancel_pair_integrable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {f g : RSample → ℝ} (hf : Integrable f (sampleLaw F)) (hg : Integrable g (sampleLaw F)) :
    Integrable (fun z => f (sampleOf false z) * g (sampleOf true z)) (pairLaw F) := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  exact (measurePreserving_sampleOf F).integrable_comp_of_integrable (hf.mul_prod hg)

theorem cancel_integral_pair (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {f g : RSample → ℝ} (hf : Integrable f (sampleLaw F)) (hg : Integrable g (sampleLaw F)) :
    ∫ z, f (sampleOf false z) * g (sampleOf true z) ∂pairLaw F =
      (∫ ω, f ω ∂sampleLaw F) * ∫ ω, g ω ∂sampleLaw F := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  have hp := measurePreserving_sampleOf F
  have hi := hf.mul_prod hg
  calc
    _ = ∫ z, (fun q : RSample × RSample => f q.1 * g q.2) z ∂(pairLaw F).map
          (fun z => (sampleOf false z, sampleOf true z)) := by
      apply Eq.symm
      refine integral_map hp.measurable.aemeasurable ?_
      rw [hp.map_eq]
      exact hi.aestronglyMeasurable
    _ = _ := by rw [hp.map_eq, integral_prod_mul]

theorem cancel_ofReal_failure_integral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {S : Set Ω} (hS : MeasurableSet S) {W : Ω → ℝ}
    (hW : Integrable W ν) (hW₀ : ∀ z, 0 ≤ W z) :
    ENNReal.ofReal (∫ z in S, W z ∂ν) =
      ∫⁻ z, ENNReal.ofReal (W z) * S.indicator 1 z ∂ν := by
  rw [ofReal_integral_eq_lintegral_ofReal hW.restrict (ae_of_all _ hW₀),
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ S
  · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
  · simp only [Set.indicator_of_notMem hz, mul_zero]

theorem cancel_pow_budget {n a c₄ c C C₄ : ℝ} (hn : 1 ≤ n) (hc₄ : 0 < c₄)
    (hc : 0 < c) (hC : 0 < C) (hC₄ : 0 < C₄) :
    let β := min a c₄ / 2
    (4 * c⁻¹ * n ^ (-a) / 2) * ((C * n ^ (β / 2)) * (C * n ^ (β / 2))) +
      C₄ * n ^ (-c₄) ≤ (2 * c⁻¹ * C ^ 2 + C₄) * n ^ (-β) := by
  intro β
  have haβ : 2 * β ≤ a := by
    have := min_le_left a c₄
    dsimp [β]
    linarith only [this]
  have hcβ : β ≤ c₄ := by
    have := min_le_right a c₄
    dsimp [β]
    linarith only [this, hc₄]
  have hn₀ : 0 < n := by linarith only [hn]
  have he : n ^ (-a) * n ^ (β / 2) * n ^ (β / 2) ≤ n ^ (-β) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [haβ])
  calc
    _ = (2 * c⁻¹ * C ^ 2) * (n ^ (-a) * n ^ (β / 2) * n ^ (β / 2)) +
        C₄ * n ^ (-c₄) := by ring
    _ ≤ (2 * c⁻¹ * C ^ 2) * n ^ (-β) + C₄ * n ^ (-β) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hcβ]))
          hC₄.le)
    _ = _ := by ring

theorem cancel_choose_changes (F : Measure ℝ≥0)
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h η pstar : ℝ) (CT : ℝ≥0∞)
    (getChange : ∀ r ∈ markRadii h₀ k, ∃ Sstar : ℝ,
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
      ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
      ∃ (Test : Set PairSample)
        (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Set (PairSample × Fresh)),
        IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
          h η pstar CT Sstar r o ō Test T E) :
    ∃ (Test : Site → Site → ℕ → Set PairSample)
      (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
        (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō)) (max CT 1))
      (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
      ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
      ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
        ξ ξ' b h η pstar (max CT 1) (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r) := by
  classical
  let O := siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m
  let O' := siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k)
  let S (o ō : Site) (r : ℕ) :=
    pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
      (siteShift (k ^ 19) (respShift μ k t) o ō)
  let Sstar (r : ℕ) := if hr : r ∈ markRadii h₀ k then (getChange r hr).choose else 0
  let valid (o ō : Site) (r : ℕ) := o ∈ O ∧ ō ∈ O' ∧ r ∈ markRadii h₀ k
  have hex (o ō : Site) (r : ℕ) (hm : valid o ō r) :
      ∃ (Test : Set PairSample)
        (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) (S o ō r) CT)
        (E : Set (PairSample × Fresh)),
        IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h η pstar
          CT (Sstar r) r o ō Test T E := by
    rw [show Sstar r = (getChange r hm.2.2).choose from dite_eq_left hm.2.2]
    exact (getChange r hm.2.2).choose_spec o hm.1 ō hm.2.1
  let Test o ō r := if hm : valid o ō r then (hex o ō r hm).choose else Set.univ
  let T o ō r := if hm : valid o ō r then
      cancel_raise_change (hex o ō r hm).choose_spec.choose (le_max_left CT 1)
    else cancel_raise_change (LocalChange.id (ν := fun c : Bool × RCoord => coordLaw F c.2.1)
      (S o ō r)) (le_max_right CT 1)
  let E o ō r := if hm : valid o ō r then (hex o ō r hm).choose_spec.choose_spec.choose else ∅
  refine ⟨Test, T, E, Sstar, fun o ho ō hō r hr => ?_⟩
  have hm : valid o ō r := ⟨ho, hō, hr⟩
  simp only [Test, T, E, dite_eq_left hm]
  exact (hex o ō r hm).choose_spec.choose_spec.choose_spec

theorem cancel_pairZ_flip (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ)
    (pr : LayerProblem) (o ō : Site) (z z' : PairSample)
    (h₁ : pairVector μ t k h₀ B₀ pr o ō false (sampleOf false z') =
      pairVector μ t k h₀ B₀ pr o ō true (sampleOf true z))
    (h₂ : pairVector μ t k h₀ B₀ pr o ō true (sampleOf true z') =
      pairVector μ t k h₀ B₀ pr o ō false (sampleOf false z)) :
    pairZ μ t k h₀ B₀ pr o ō z' = -pairZ μ t k h₀ B₀ pr o ō z := by
  have hx₁ := congrArg Prod.fst h₁
  have hx₂ := congrArg Prod.fst h₂
  have hy₁ := congrArg (fun v => v.2.2.1) h₁
  have hy₂ := congrArg (fun v => v.2.2.1) h₂
  simp only [pairVector, pairProblem, pairSite, Bool.false_eq_true, ite_false, ite_true]
    at hx₁ hx₂ hy₁ hy₂
  rw [pairZ, pairZ, hx₁, hx₂, hy₁, hy₂]
  ring

theorem cancel_test_difference {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    {Δ Δ' Q q a : ℝ} (hQ : 0 < Q) (hΔ : |Δ' - Δ| ≤ 4 * q)
    (hq : q / Q ≤ a) : |φ (Δ / Q) - φ (Δ' / Q)| ≤ 4 * a := by
  have h := hφ.dist_le_mul (Δ / Q) (Δ' / Q)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div, abs_of_pos hQ] at h
  rw [abs_sub_comm Δ Δ'] at h
  exact h.trans ((div_le_div_of_nonneg_right hΔ hQ.le).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq (by norm_num)))

end FPPCurvature
