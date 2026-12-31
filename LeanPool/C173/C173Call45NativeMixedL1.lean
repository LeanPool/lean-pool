/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call45NativeMixedGridMoment
public import LeanPool.C173.C173Call42NativeTelescope
public import LeanPool.C173.C173StoppedVitali
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The native fixed-radius mixed likelihood converges in L¹ and has mass one -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace C173.Call45
open Call30 Call33
open RootDensity (harmonicGraphMatrix)
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The actual stopped continuum mixed weight, with the printed ratio of
the baseline and mixed partition functions; mass is proved separately. -/
def mixedStoppedWeight (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (w : Ω) : ℝ :=
  (gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp (nativeStoppedAction path u R τ w +
      nativeQuadraticStoppedAction path K u R τ w)

private theorem normalizer_nonneg (g : ι → ℝ) (K : ι → ι → ℝ) (T : ℝ) :
    0 ≤ gibbsNormalizer g 0 K T :=
  integral_nonneg (fun _ ↦ Real.exp_nonneg _)

private theorem mixed_log_aemeasurable (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    AEMeasurable (nativeMixedStoppedLog path K u R τ t n) P := by
  have he : nativeMixedStoppedLog path K u R τ t n =
      fun w ↦ nativeStoppedLog path u R τ t n w + Call37.addedNativeLog path K u R τ t n w := by
    funext w
    have hd := native_mixed_relative_log_diff path K u R τ t n w
    change nativeMixedStoppedLog path K u R τ t n w - nativeStoppedLog path u R τ t n w =
      Call37.addedNativeLog path K u R τ t n w at hd
    linarith only [hd]
  rw [he]
  exact (nativeStoppedLog_aemeasurable path u R τ t n).add
    (Call42.added_native_log_aestronglyMeasurable path K u R τ t n).aemeasurable

/-- Literal finite-grid densities are finite everywhere and a.e. measurable. -/
theorem mixed_grid_finite_measurable (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    (∀ w, mixedGridDensity path K u R τ t n w < ⊤) ∧
      AEMeasurable (mixedGridDensity path K u R τ t n) P := by
  have he : mixedGridDensity path K u R τ t n = fun w ↦
      ENNReal.ofReal ((gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
        Real.exp (nativeMixedStoppedLog path K u R τ t n w)) :=
    funext (native_mixed_grid_eq_exp path K u R τ t n)
  rw [he]
  exact ⟨fun _ ↦ ENNReal.ofReal_lt_top, (aemeasurable_const.mul
    (Real.continuous_exp.measurable.comp_aemeasurable
      (mixed_log_aemeasurable path K u R τ t n))).ennreal_ofReal⟩

/-- Exponentiating the checked native mixed-log limit yields convergence
in measure of the literal real grid densities. -/
theorem native_mixed_weight_tendstoInMeasure [IsProbabilityMeasure P] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ a k : ℝ}
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hT : 0 < T) (u R : ℝ) (hR : 0 ≤ R) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ j, Monotone (t j)) (h0 : ∀ j, (t j 0 : ℝ) = 0)
    (hend : ∀ j, (t j (n j) : ℝ) = τ) (hδ : ∀ j, 0 ≤ δ j)
    (hm : ∀ j l, l < n j → (t j (l + 1) : ℝ) - t j l ≤ δ j)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    let K : ι → ι → ℝ := harmonicGraphMatrix G a k
    TendstoInMeasure P (fun j w ↦ (mixedGridDensity path K u R τ (t j) (n j) w).toReal)
      atTop (mixedStoppedWeight path K u R τ) := by
  let K : ι → ι → ℝ := harmonicGraphMatrix G a k
  let c := gibbsNormalizer 0 0 (harmonicGraphMatrix G α κ) T /
    gibbsNormalizer (fun _ ↦ u) 0 K T
  let F (j : ℕ) (w : Ω) : ℝ := c * Real.exp (nativeMixedStoppedLog path K u R τ (t j) (n j) w)
  have hc : 0 ≤ c := div_nonneg (normalizer_nonneg _ _ _) (normalizer_nonneg _ _ _)
  have hlog := Call42.mixed_native_log_tendsto G α κ a k path hT u R hR hτ ht h0 hend hδ hm hlim
  have hcast (j : ℕ) (w : Ω) :
      (mixedGridDensity path K u R τ (t j) (n j) w).toReal = F j w := by
    have he : mixedGridDensity path K u R τ (t j) (n j) w =
        ENNReal.ofReal (F j w) := native_mixed_grid_eq_exp path K u R τ (t j) (n j) w
    exact (congrArg ENNReal.toReal he).trans
      (ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_nonneg _)))
  have hEq : (fun j w ↦ (mixedGridDensity path K u R τ (t j) (n j) w).toReal) = F :=
    funext fun j ↦ funext (hcast j)
  have hf (j : ℕ) : AEStronglyMeasurable (F j) P :=
    (aemeasurable_const.mul (Real.continuous_exp.measurable.comp_aemeasurable
      (mixed_log_aemeasurable path K u R τ (t j) (n j)))).aestronglyMeasurable
  have hF : TendstoInMeasure P F atTop (mixedStoppedWeight path K u R τ) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hf).2
    intro q hq
    obtain ⟨r, hr, he⟩ := (hlog.comp hq.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨r, hr, he.mono (fun _ hw ↦
      (tendsto_const_nhds (x := c)).mul (Real.continuous_exp.continuousAt.tendsto.comp hw))⟩
  change TendstoInMeasure P
    (fun j w => (mixedGridDensity path K u R τ (t j) (n j) w).toReal) atTop
    (mixedStoppedWeight path K u R τ)
  rw [hEq]
  exact hF

private theorem real_L2_of_encoded {q : Ω → ℝ≥0∞}
    (hq : AEMeasurable q P) (hfin : ∀ w, q w < ⊤) {C : ℝ≥0∞}
    (hC : (∫⁻ w, q w ^ 2 ∂P) ≤ C) :
    eLpNorm (fun w ↦ (q w).toReal) 2 P ≤ C ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hq.ennreal_toReal.aestronglyMeasurable]
  have he (w : Ω) : ‖(q w).toReal‖ₑ ^ ((2 : ℝ≥0∞).toReal) = q w ^ 2 := by
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hfin w).ne]
  simp_rw [he, ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow hC (by norm_num)

/-- In the literal signed matrix-entry neighborhood of the harmonic graph,
the actual fixed-radius mixed weights converge strongly in L¹ to a
square-integrable weight of unit mass. No stopped target law is asserted. -/
theorem native_mixed_L1_and_mass [IsProbabilityMeasure P] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ a k u R τ : ℝ}
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u)
    (hnear : stiffnessShiftSize (harmonicGraphMatrix G α κ) (harmonicGraphMatrix G a k) < α / 4)
    (hR : 0 < R) (hτ : 0 < τ)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ j, StrictMono (t j)) (h0 : ∀ j, t j 0 = 0)
    (hend : ∀ j, (t j (n j) : ℝ) = τ) (hδ : ∀ j, 0 ≤ δ j)
    (hm : ∀ j l, l < n j → (t j (l + 1) : ℝ) - t j l ≤ δ j)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    let K := harmonicGraphMatrix G a k
    let f := fun j w ↦ (mixedGridDensity path K u R τ (t j) (n j) w).toReal
    let r := mixedStoppedWeight path K u R τ
    MemLp r 2 P ∧ (∀ j, Integrable (f j) P) ∧
      Tendsto (fun j ↦ ∫ w, |f j w - r w| ∂P) atTop (𝓝 0) ∧
      (∫ w, r w ∂P) = 1 ∧ P.withDensity (fun w ↦ ENNReal.ofReal (r w)) univ = 1 := by
  let K₀ : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let K : ι → ι → ℝ := harmonicGraphMatrix G a k
  let q := fun j ↦ mixedGridDensity path K u R τ (t j) (n j)
  let f := fun j w ↦ (q j w).toReal
  let r := mixedStoppedWeight path K u R τ
  let C := ENNReal.ofReal (initialSecondFactor K₀ K u T) *
    ENNReal.ofReal (Real.exp (τ * ((Fintype.card ι : ℝ) * (mixedHeightBound K₀ K u R T) ^ 2)))
  change MemLp r 2 P ∧ (∀ j, Integrable (f j) P) ∧ _ ∧ _ ∧ _
  obtain ⟨_, hstart, hstart₂, _, hsquare⟩ := native_graph_initial_facts G path hα hκ hT hu hnear
  have hC : C < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)
  have hbound (j : ℕ) : (∫⁻ w, q j w ^ 2 ∂P) ≤ C :=
    mixed_grid_second_moment path K hT u hR (ht j) (h0 j) (n j) (hend j) hstart₂ hsquare
  have hfin (j : ℕ) : ∀ w, q j w < ⊤ :=
    (mixed_grid_finite_measurable path K u R τ (t j) (n j)).1
  have hq (j : ℕ) : AEMeasurable (q j) P :=
    (mixed_grid_finite_measurable path K u R τ (t j) (n j)).2
  have hf (j : ℕ) : AEStronglyMeasurable (f j) P := (hq j).ennreal_toReal.aestronglyMeasurable
  have he2 (j : ℕ) : eLpNorm (f j) 2 P ≤ C ^ (1 / 2 : ℝ) :=
    real_L2_of_encoded (hq j) (hfin j) (hbound j)
  have hb : C ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.ne
  have htm : TendstoInMeasure P f atTop r :=
    native_mixed_weight_tendstoInMeasure G path hT u R hR.le hτ
      (fun j ↦ (ht j).monotone) (fun j ↦ by simp [h0 j]) hend hδ hm hlim
  obtain ⟨hr2, hL1⟩ := Call21.vitali_L1_of_L2 hf hb he2 htm
  have hOneTwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hfi (j : ℕ) : Integrable (f j) P := by
    have hMem : MemLp (f j) 2 P := by
      rw [memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)]
      exact (he2 j).trans_lt hb
    exact memLp_one_iff_integrable.mp (hMem.mono_exponent hOneTwo)
  have hri : Integrable r P := memLp_one_iff_integrable.mp (hr2.mono_exponent hOneTwo)
  have hmass (j : ℕ) : P.withDensity (q j) univ = 1 :=
    (native_mixed_grid_rectangles path K hT u R τ (ht j) (h0 j) (n j) hstart).1
  have hmean (j : ℕ) : (∫ w, f j w ∂P) = 1 := by
    have hlin : (∫⁻ w, q j w ∂P) = 1 := by
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hmass j
    calc
      _ = (∫⁻ w, q j w ∂P).toReal := integral_toReal (hq j) (Eventually.of_forall (hfin j))
      _ = 1 := by rw [hlin, ENNReal.toReal_one]
  have hrpos : ∀ᵐ w ∂P, 0 ≤ r w := by
    apply Eventually.of_forall
    intro w
    exact mul_nonneg (div_nonneg (normalizer_nonneg _ _ _) (normalizer_nonneg _ _ _))
      (Real.exp_nonneg _)
  obtain ⟨hconv, hmeanR, hmassR⟩ := Call21.normalized_real_L1 hfi hri hmean hrpos hL1
  exact ⟨hr2, hfi, hconv, hmeanR, hmassR⟩

end C173.Call45
