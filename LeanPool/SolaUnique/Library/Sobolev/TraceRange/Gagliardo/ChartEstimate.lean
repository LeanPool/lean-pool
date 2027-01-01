/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Gagliardo.FlatEstimate
public import LeanPool.SolaUnique.Library.Common.Sobolev.BoundaryCharts

/-!
# Near-diagonal fractional estimates in boundary charts

Control segments through a Lipschitz chart, transport the kernel and
apply the flat estimate to boundary pairs in the same chart.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open Set Metric
open scoped ENNReal NNReal

/-- A segment through a bi-Lipschitz chart is Lipschitz. -/
theorem DT8_curve_lip {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {A : ℝ≥0}
    (hA : LipPair Ψ A A) {a e : Fin n → ℝ} {S : Set ℝ} (hS : ∀ s ∈ S, a + s • e ∈ Ψ.source) :
    LipschitzOnWith (A * (len e).toNNReal) (fun s : ℝ => Ψ (a + s • e)) S := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
  rw [dist_eq_norm, Real.dist_eq]
  calc ‖Ψ (a + s • e) - Ψ (a + s' • e)‖ ≤ len (Ψ (a + s • e) - Ψ (a + s' • e)) :=
        PLaplace.norm_le_len _
    _ ≤ A * len ((a + s • e) - (a + s' • e)) := hA.1 _ (hS s hs) _ (hS s' hs')
    _ = A * (|s - s'| * len e) := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, DT8_len_smul]
    _ = ↑(A * (len e).toNNReal : ℝ≥0) * |s - s'| := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (PLaplace.len_nonneg e)]; ring

/-- The derivative of `φ ∘ γ` for a `C¹` function `φ` and a locally Lipschitz curve `γ`. -/
theorem DT8_deriv_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {γ : ℝ → Fin n → ℝ} {L : ℝ≥0} {U : Set ℝ} {s : ℝ} (hU : U ∈ 𝓝 s)
    (hγ : LipschitzOnWith L γ U) (hγc : ContinuousAt γ s) :
    ‖deriv (fun r => φ (γ r)) s‖ ≤ L * ‖fderiv ℝ φ (γ s)‖ := by
  set c := ‖fderiv ℝ φ (γ s)‖ with hc
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' := ε / ((L : ℝ) + 1) with hε'
  have hL0 : (0 : ℝ) ≤ L := L.val_nonneg
  have hε'0 : 0 < ε' := div_pos hε (by positivity)
  have hcont := (hφ.continuous_fderiv (by norm_num)).continuousAt (x := γ s)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε' hε'0
  have hc0 : 0 ≤ c + ε' := by positivity
  have hbound : ∀ x ∈ ball (γ s) δ, ‖fderiv ℝ φ x‖₊ ≤ (c + ε').toNNReal := by
    intro x hx
    have h1 := hball (Metric.mem_ball.1 hx)
    rw [dist_eq_norm] at h1
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hc0]
    calc ‖fderiv ℝ φ x‖ ≤ ‖fderiv ℝ φ (γ s)‖ + ‖fderiv ℝ φ x - fderiv ℝ φ (γ s)‖ :=
          norm_le_insert' _ _
      _ ≤ c + ε' := by rw [hc]; linarith
  have hlipφ : LipschitzOnWith (c + ε').toNNReal φ (ball (γ s) δ) :=
    (convex_ball _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ => (hφ.differentiable (by norm_num)).differentiableAt) hbound
  have hV : U ∩ γ ⁻¹' ball (γ s) δ ∈ 𝓝 s :=
    inter_mem hU (hγc.preimage_mem_nhds (ball_mem_nhds _ hδ))
  have hγ' : LipschitzOnWith L γ (U ∩ γ ⁻¹' ball (γ s) δ) :=
    hγ.mono inter_subset_left
  have hmaps : MapsTo γ (U ∩ γ ⁻¹' ball (γ s) δ) (ball (γ s) δ) := by
    intro r hr
    exact hr.2
  have hlip := hlipφ.comp hγ' hmaps
  have h2 := norm_deriv_le_of_lipschitzOn hV hlip
  have h3 : ε' * L ≤ ε := by
    rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : ‖deriv (fun r => φ (γ r)) s‖ ≤ (c + ε') * L := by
    have : (fun r => φ (γ r)) = φ ∘ γ := rfl
    rw [this]
    rwa [NNReal.coe_mul, Real.coe_toNNReal _ hc0] at h2
  nlinarith

/-- The fundamental theorem of calculus along a segment through a bi-Lipschitz chart. -/
theorem DT8_segment {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {A : ℝ≥0}
    (hA : LipPair Ψ A A) {a e : Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ s ∈ Icc 0 T, a + s • e ∈ Ψ.source) :
    ‖φ (Ψ (a + T • e)) - φ (Ψ a)‖ₑ ≤
      ∫⁻ s in Ioo 0 T, ENNReal.ofReal (A * len e) * ‖fderiv ℝ φ (Ψ (a + s • e))‖ₑ := by
  set f : ℝ → ℝ := fun s => φ (Ψ (a + s • e)) with hf
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by norm_num)
  have hγ := DT8_curve_lip hA hseg
  have hflip : LipschitzOnWith (K * (A * (len e).toNNReal)) f (Icc 0 T) :=
    hK.comp_lipschitzOnWith hγ
  have hflip' : LipschitzOnWith (K * (A * (len e).toNNReal)) f (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact hflip
  have hac : AbsolutelyContinuousOnInterval f 0 T := hflip'.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  have hf0 : f 0 = φ (Ψ a) := by simp [hf]
  have hfT : f T = φ (Ψ (a + T • e)) := rfl
  rw [← hfT, ← hf0, ← hftc, intervalIntegral.integral_of_le hT]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hsrc : a + s • e ∈ Ψ.source := hseg s (Ioo_subset_Icc_self hs)
  have hcont : ContinuousAt (fun r : ℝ => Ψ (a + r • e)) s := by
    have h1 : ContinuousAt (fun r : ℝ => a + r • e) s :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact ContinuousAt.comp (g := Ψ) (Ψ.continuousAt hsrc) h1
  have hd := DT8_deriv_le hφ (Icc_mem_nhds hs.1 hs.2) hγ hcont
  rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ← ofReal_norm]
  calc ENNReal.ofReal ‖deriv f s‖
      ≤ ENNReal.ofReal ((A : ℝ) * len e * ‖fderiv ℝ φ (Ψ (a + s • e))‖) :=
        ENNReal.ofReal_le_ofReal (hd.trans (le_of_eq (by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (PLaplace.len_nonneg e)])))
    _ = _ := ENNReal.ofReal_mul (mul_nonneg A.val_nonneg (PLaplace.len_nonneg e))

/-- Linearity of the insertion of the normal coordinate. -/
theorem DT8_ins_lin {k : ℕ} (t t' s : ℝ) (y y' : Fin k → ℝ) :
    (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) +
        s • (Fin.insertNth (Fin.last k) t' y' : Fin (k + 1) → ℝ) =
      Fin.insertNth (Fin.last k) (t + s * t') (y + s • y') := by
  have h : ∀ i, ((Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) +
      s • (Fin.insertNth (Fin.last k) t' y' : Fin (k + 1) → ℝ)) i =
      (Fin.insertNth (Fin.last k) (t + s * t') (y + s • y') : Fin (k + 1) → ℝ) i := by
    refine (Fin.forall_iff_succAbove (Fin.last k)).2 ⟨?_, fun j => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_same, smul_eq_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_succAbove, smul_eq_mul]
  exact funext h

theorem DT8_len_ins {k : ℕ} (t : ℝ) (y : Fin k → ℝ) :
    len (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) = Real.sqrt (t * t + dot y y) := by
  unfold len dot
  rw [Fin.sum_univ_succAbove _ (Fin.last k)]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem DT8_len_e {k : ℕ} :
    len (Fin.insertNth (Fin.last k) (1 : ℝ) (0 : Fin k → ℝ) : Fin (k + 1) → ℝ) = 1 := by
  rw [DT8_len_ins]
  simp [dot]

/-- The face `(-1, 1)^k`. -/
abbrev dt8Face (k : ℕ) : TopologicalSpace.Opens (Fin k → ℝ) := cubeFace k

theorem DT8_convex_face (k : ℕ) : Convex ℝ (dt8Face k : Set (Fin k → ℝ)) := by
  simp only [dt8Face, cubeFace, openBox, TopologicalSpace.Opens.coe_mk]
  exact convex_pi fun _ _ => convex_Ioo _ _

/-- The inverse of a bi-Lipschitz chart enlarges Lebesgue measure by at most `A^n`. -/
theorem DT8_vol_image_le {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {A : ℝ≥0} (hA : LipPair Ψ A A) {S : Set (Fin n → ℝ)} (hS : S ⊆ Ψ.target) :
    volume (Ψ.symm '' S) ≤ (A : ℝ≥0∞) ^ n * volume S := by
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z => WithLp.toLp 2 (Ψ.symm (WithLp.ofLp z)) with hG
  have hGlip : LipschitzOnWith A G (WithLp.toLp 2 '' S) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hz'
    rw [dist_eq_norm, dist_eq_norm, hG]
    simp only [← WithLp.toLp_sub, ← PLaplace.len_eq_euclideanNorm]
    exact hA.2 _ (hS hy) _ (hS hy')
  have himg : WithLp.toLp 2 '' (Ψ.symm '' S) = G '' (WithLp.toLp 2 '' S) := by
    rw [Set.image_image, Set.image_image]
  rw [← hausdorffMeasure_toLp_image, ← hausdorffMeasure_toLp_image, himg]
  exact hausdorffMeasure_image_le_mul hGlip n

/-- Change of variables inequality on the upper half of a boundary chart. -/
theorem DT8_cov {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hup : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω)
    {F : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w in (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
        {y | 0 < y (Fin.last k)}, F (Ψ w) ≤
      (A : ℝ≥0∞) ^ (k + 1) * ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), F x := by
  classical
  set Q : Set (Fin (k + 1) → ℝ) :=
    (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
      {y | 0 < y (Fin.last k)} with hQ
  have hQm : MeasurableSet Q :=
    (openBox _ _).isOpen.measurableSet.inter (measurableSet_lt measurable_const
      (measurable_pi_apply _))
  have hQs : Q ⊆ Ψ.source := by rw [hsrc]; exact Set.inter_subset_left
  set Ψ' : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := Q.piecewise Ψ fun _ => 0 with hΨ'
  have hΨ'm : Measurable Ψ' :=
    (Ψ.continuousOn.mono hQs).measurable_piecewise continuousOn_const hQm
  have hle : (volume.restrict Q).map Ψ' ≤
      ((A : ℝ≥0∞) ^ (k + 1)) • volume.restrict (Ω : Set (Fin (k + 1) → ℝ)) := by
    rw [Measure.le_iff]
    intro E hE
    rw [Measure.map_apply hΨ'm hE, Measure.restrict_apply (hΨ'm hE), smul_apply,
      Measure.restrict_apply hE, smul_eq_mul]
    have hsub : Ψ' ⁻¹' E ∩ Q ⊆ Ψ.symm '' (E ∩ (Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)))) := by
      intro w hw
      have hΨw : Ψ' w = Ψ w := by simp [hΨ', hw.2]
      refine ⟨Ψ w, ⟨?_, ?_⟩, Ψ.left_inv (hQs hw.2)⟩
      · have := hw.1
        simp only [Set.mem_preimage, hΨw] at this
        exact this
      · rw [← hup]; exact ⟨w, hw.2, rfl⟩
    calc volume (Ψ' ⁻¹' E ∩ Q)
        ≤ volume (Ψ.symm '' (E ∩ (Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ))))) := measure_mono hsub
      _ ≤ (A : ℝ≥0∞) ^ (k + 1) * volume (E ∩ (Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)))) :=
          DT8_vol_image_le hlip (fun x hx => hx.2.1)
      _ ≤ (A : ℝ≥0∞) ^ (k + 1) * volume (E ∩ (Ω : Set (Fin (k + 1) → ℝ))) := by
          gcongr
          exact fun x hx => hx.2
  calc ∫⁻ w in Q, F (Ψ w) = ∫⁻ w in Q, F (Ψ' w) := by
        refine setLIntegral_congr_fun hQm fun w hw => ?_
        simp [hΨ', hw]
    _ = ∫⁻ x, F x ∂((volume.restrict Q).map Ψ') := (lintegral_map hF hΨ'm).symm
    _ ≤ ∫⁻ x, F x ∂(((A : ℝ≥0∞) ^ (k + 1)) • volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) :=
        lintegral_mono' hle le_rfl
    _ = _ := lintegral_smul_measure _ _

/-- Fubini with the last coordinate split off. -/
theorem DT8_fubini {k : ℕ} {H : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y : Fin k → ℝ, ∫⁻ t : ℝ, H (Fin.insertNth (Fin.last k) t y) = ∫⁻ x, H x := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hmp : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod_symm (fun a => H (e.symm a)) ((hH.comp e.symm.measurable).aemeasurable)]
  rfl

/-- The Slobodeckij kernel of order `1 - 1/p` on the `(n - 1)`-dimensional boundary. -/
noncomputable def dt8K (n : ℕ) (p : ℝ) (f : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  if x = y then 0 else
    ENNReal.ofReal (|f x - f y| ^ p / len (x - y) ^ ((n : ℝ) - 1 + (p - 1)))

/-- Transport of a double integral along a measure comparison. -/
theorem DT8_transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {c : ℝ≥0∞} (hc : c ≠ ⊤) {g : Y → X} (hg : Measurable g)
    (hle : μ ≤ c • ν.map g) (N : X → X → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ y, N x y ∂μ ∂μ ≤ c * c * ∫⁻ a, ∫⁻ b, N (g a) (g b) ∂ν ∂ν := by
  calc ∫⁻ x, ∫⁻ y, N x y ∂μ ∂μ ≤ ∫⁻ x, c * ∫⁻ b, N x (g b) ∂ν ∂μ := by
        refine lintegral_mono fun x => (lintegral_mono' hle le_rfl).trans ?_
        rw [lintegral_smul_measure]
        exact mul_le_mul' le_rfl (lintegral_map_le _ hg.aemeasurable)
    _ ≤ ∫⁻ x, c * ∫⁻ b, N x (g b) ∂ν ∂(c • ν.map g) := lintegral_mono' hle le_rfl
    _ = c * ∫⁻ x, c * ∫⁻ b, N x (g b) ∂ν ∂(ν.map g) := lintegral_smul_measure _ _
    _ ≤ c * ∫⁻ a, c * ∫⁻ b, N (g a) (g b) ∂ν ∂ν :=
        mul_le_mul' le_rfl (lintegral_map_le _ hg.aemeasurable)
    _ = c * c * ∫⁻ a, ∫⁻ b, N (g a) (g b) ∂ν ∂ν := by
        rw [lintegral_const_mul' _ _ hc, mul_assoc]

/-- The kernel through a chart is controlled by the flat kernel. -/
theorem DT8_near_pt {k : ℕ} {p : ℝ} (hp : 1 < p) {φ : (Fin (k + 1) → ℝ) → ℝ}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)} {A : ℝ≥0}
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A) {δ : ℝ} (hδ : A * δ ≤ 1 / 4) {a b : Fin k → ℝ}
    (ha : a ∈ (dt8Face k : Set (Fin k → ℝ))) (hb : b ∈ (dt8Face k : Set (Fin k → ℝ))) :
    (if len (Ψ (Fin.insertNth (Fin.last k) 0 a) - Ψ (Fin.insertNth (Fin.last k) 0 b)) < δ then
      dt8K (k + 1) p φ (Ψ (Fin.insertNth (Fin.last k) 0 a))
        (Ψ (Fin.insertNth (Fin.last k) 0 b)) else 0) ≤
      ENNReal.ofReal ((A : ℝ) ^ ((k : ℝ) - 1 + p)) * (if len (b - a) < 1 / 4 then
        ENNReal.ofReal (|φ (Ψ (Fin.insertNth (Fin.last k) 0 a)) -
          φ (Ψ (Fin.insertNth (Fin.last k) 0 b))| ^ p / len (b - a) ^ ((k : ℝ) - 1 + p))
        else 0) := by
  set x := Ψ (Fin.insertNth (Fin.last k) 0 a) with hx
  set y := Ψ (Fin.insertNth (Fin.last k) 0 b) with hy
  have hq : (((k + 1 : ℕ) : ℝ) - 1 + (p - 1)) = (k : ℝ) - 1 + p := by push_cast; ring
  have hq0 : 0 ≤ (k : ℝ) - 1 + p := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have has : (Fin.insertNth (Fin.last k) 0 a : Fin (k + 1) → ℝ) ∈ Ψ.source := by
    rw [hsrc]; exact (insertLast_mem_openCube 0 a).2 ⟨⟨by norm_num, by norm_num⟩, ha⟩
  have hbs : (Fin.insertNth (Fin.last k) 0 b : Fin (k + 1) → ℝ) ∈ Ψ.source := by
    rw [hsrc]; exact (insertLast_mem_openCube 0 b).2 ⟨⟨by norm_num, by norm_num⟩, hb⟩
  have hlow : len (b - a) ≤ A * len (x - y) := by
    have h := hlip.2 x (Ψ.map_source has) y (Ψ.map_source hbs)
    rw [hx, hy, Ψ.left_inv has, Ψ.left_inv hbs, insertLast_zero_sub, len_insertLast_zero] at h
    rw [len_sub_comm]
    exact h
  by_cases h1 : len (x - y) < δ
  · simp only [h1, ↓reduceIte]
    unfold dt8K
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]; positivity
    simp only [hxy, ↓reduceIte]
    rw [hq]
    have hM : 0 < len (x - y) := by
      rcases (PLaplace.len_nonneg (x - y)).lt_or_eq with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 (DT8_len_eq_zero h.symm)) hxy
    have hL : 0 < len (b - a) := by
      rcases (PLaplace.len_nonneg (b - a)).lt_or_eq with h | h
      · exact h
      · have hab : b = a := sub_eq_zero.1 (DT8_len_eq_zero h.symm)
        exact absurd (by rw [hx, hy, hab]) hxy
    have hA0 : 0 < (A : ℝ) := by
      rcases (NNReal.coe_nonneg A).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hlow; linarith
    have h2 : len (b - a) < 1 / 4 :=
      lt_of_le_of_lt hlow (lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 hA0) hδ)
    simp only [h2, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg A) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLq : len (b - a) ^ ((k : ℝ) - 1 + p) ≤
        (A : ℝ) ^ ((k : ℝ) - 1 + p) * len (x - y) ^ ((k : ℝ) - 1 + p) := by
      rw [← Real.mul_rpow (NNReal.coe_nonneg A) hM.le]
      exact Real.rpow_le_rpow hL.le hlow hq0
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hM _)
      (Real.rpow_pos_of_pos hL _)]
    have hX : 0 ≤ |φ x - φ y| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith
  · simp only [h1, ↓reduceIte]; positivity

/-- The near part of the Slobodeckij integral on one boundary chart, for a smooth function. -/
theorem DT8_chart_near {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hup : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω)
    (hface : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)))
    {δ : ℝ} (hδ : A * δ ≤ 1 / 4) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫⁻ x in Ψ.target, ∫⁻ y in Ψ.target,
          (if len (x - y) < δ then dt8K (k + 1) p φ x y else 0)
          ∂surfaceMeasure Ω ∂surfaceMeasure Ω ≤
        C * ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ φ x‖ₑ ^ p := by
  classical
  have hp0 : 0 < p := by linarith
  obtain ⟨Cf, hCf, hflat⟩ := DT8_flat hk hp
  obtain ⟨g', hg'm, hg'D, hle⟩ := surfaceMeasure_restrict_le_map Ω Ψ A hsrc hlip hface
  have hc : ((A : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hAp : ENNReal.ofReal A ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  refine ⟨(A : ℝ≥0∞) ^ k * (A : ℝ≥0∞) ^ k * (ENNReal.ofReal ((A : ℝ) ^ ((k : ℝ) - 1 + p)) *
    (Cf * (ENNReal.ofReal A ^ p * (A : ℝ≥0∞) ^ (k + 1)))),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hCf (ENNReal.mul_ne_top hAp
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)))), fun φ hφ hφc => ?_⟩
  set D : Set (Fin k → ℝ) := (dt8Face k : Set (Fin k → ℝ)) with hD
  have hDm : MeasurableSet D := (dt8Face k).isOpen.measurableSet
  set Q : Set (Fin (k + 1) → ℝ) :=
    (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) with hQ
  have hQm : MeasurableSet Q := (openBox _ _).isOpen.measurableSet
  have hΨQ : ContinuousOn Ψ Q := by rw [← hsrc]; exact Ψ.continuousOn
  have hdφ : Continuous fun x => ‖fderiv ℝ φ x‖ₑ :=
    continuous_eNorm.comp (hφ.continuous_fderiv (by norm_num))
  set G0 : (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
    Q.piecewise (fun w => ENNReal.ofReal A * ‖fderiv ℝ φ (Ψ w)‖ₑ) 0 with hG0def
  have hG0 : Measurable G0 :=
    ContinuousOn.measurable_piecewise ((ENNReal.continuous_const_mul
        ENNReal.ofReal_ne_top).comp_continuousOn
      (hdφ.comp_continuousOn hΨQ)) continuousOn_const hQm
  set g : (Fin k → ℝ) → ℝ → ℝ≥0∞ := fun y t => G0 (Fin.insertNth (Fin.last k) t y) with hgdef
  have hgm : Measurable (Function.uncurry g) :=
    hG0.comp (Continuous.finInsertNth (Fin.last k) continuous_snd continuous_fst).measurable
  have hgval : ∀ y t, (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) ∈ Q →
      g y t = ENNReal.ofReal A * ‖fderiv ℝ φ (Ψ (Fin.insertNth (Fin.last k) t y))‖ₑ :=
    fun y t h => by simp only [hgdef, hG0def, Set.piecewise_eq_of_mem _ _ _ h]
  -- the vertical segments
  have hV : ∀ y ∈ D, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(fun y t => φ (Ψ (Fin.insertNth (Fin.last k) t y))) y t -
        (fun y t => φ (Ψ (Fin.insertNth (Fin.last k) t y))) y 0‖ₑ ≤
        ∫⁻ τ in Ioo 0 t, g y τ := by
    intro y hy t ht
    have hins : ∀ s : ℝ, (Fin.insertNth (Fin.last k) 0 y : Fin (k + 1) → ℝ) +
        s • (Fin.insertNth (Fin.last k) 1 (0 : Fin k → ℝ) : Fin (k + 1) → ℝ) =
        Fin.insertNth (Fin.last k) s y := by
      intro s; rw [DT8_ins_lin]; simp
    have hmem : ∀ s ∈ Icc (0 : ℝ) t, (Fin.insertNth (Fin.last k) s y : Fin (k + 1) → ℝ) ∈ Q :=
      fun s hs => (insertLast_mem_openCube s y).2 ⟨⟨by linarith [hs.1], by linarith [hs.2,
          ht.2]⟩, hy⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) t, (Fin.insertNth (Fin.last k) 0 y : Fin (k + 1) → ℝ) +
        s • (Fin.insertNth (Fin.last k) 1 (0 : Fin k → ℝ) : Fin (k + 1) → ℝ) ∈ Ψ.source := by
      intro s hs; rw [hins, hsrc]; exact hmem s hs
    have h := DT8_segment hφ hφc hlip ht.1.le hseg
    simp_rw [hins] at h
    rw [DT8_len_e, mul_one] at h
    refine h.trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_))
    rw [hgval y s (hmem s (Ioo_subset_Icc_self hs))]
  -- the horizontal segments
  have hH : ∀ y ∈ D, ∀ y' ∈ D, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(fun y t => φ (Ψ (Fin.insertNth (Fin.last k) t y))) y' t -
        (fun y t => φ (Ψ (Fin.insertNth (Fin.last k) t y))) y t‖ₑ ≤
        ENNReal.ofReal (len (y' - y)) * ∫⁻ s in Ioo (0 : ℝ) 1, g (y + s • (y' - y)) t := by
    intro y hy y' hy' t ht
    have hins : ∀ s : ℝ, (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) +
        s • (Fin.insertNth (Fin.last k) 0 (y' - y) : Fin (k + 1) → ℝ) =
        Fin.insertNth (Fin.last k) t (y + s • (y' - y)) := by
      intro s; rw [DT8_ins_lin]; simp
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1,
        (Fin.insertNth (Fin.last k) t (y + s • (y' - y)) : Fin (k + 1) → ℝ) ∈ Q :=
      fun s hs => (insertLast_mem_openCube t _).2 ⟨⟨by linarith [ht.1], ht.2⟩,
        (DT8_convex_face k).add_smul_sub_mem hy hy' hs⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) +
        s • (Fin.insertNth (Fin.last k) 0 (y' - y) : Fin (k + 1) → ℝ) ∈ Ψ.source := by
      intro s hs; rw [hins, hsrc]; exact hmem s hs
    have h := DT8_segment hφ hφc hlip zero_le_one hseg
    simp_rw [hins] at h
    rw [len_insertLast_zero, show y + (1 : ℝ) • (y' - y) = y' by simp] at h
    refine h.trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [hgval _ _ (hmem s (Ioo_subset_Icc_self hs)),
      ENNReal.ofReal_mul (NNReal.coe_nonneg A)]
    ring
  have hF := hflat D (fun y t => φ (Ψ (Fin.insertNth (Fin.last k) t y))) g hDm hgm hV hH
  -- the right-hand side
  set Qp : Set (Fin (k + 1) → ℝ) := Q ∩ {w | 0 < w (Fin.last k)} with hQp
  have hQpm : MeasurableSet Qp :=
    hQm.inter (measurableSet_lt measurable_const (measurable_pi_apply _))
  have hKf : Measurable (Qp.piecewise (fun w => ‖fderiv ℝ φ (Ψ w)‖ₑ ^ p) 0) :=
    ContinuousOn.measurable_piecewise ((ENNReal.continuous_rpow_const.comp hdφ).comp_continuousOn
      (hΨQ.mono Set.inter_subset_left)) continuousOn_const hQpm
  have hpt : ∀ y, ∀ t ∈ Ioo (0 : ℝ) 1, g y t ^ p ≤ ENNReal.ofReal A ^ p *
      Qp.piecewise (fun w => ‖fderiv ℝ φ (Ψ w)‖ₑ ^ p) 0 (Fin.insertNth (Fin.last k) t y) := by
    intro y t ht
    by_cases hQ' : (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) ∈ Q
    · have hQp' : (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) ∈ Qp := by
        refine ⟨hQ', ?_⟩
        change 0 < (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) (Fin.last k)
        rw [Fin.insertNth_apply_same]; exact ht.1
      rw [hgval y t hQ', ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        Set.piecewise_eq_of_mem _ _ _ hQp']
    · have : g y t = 0 := by
        simp only [hgdef, hG0def, Set.piecewise_eq_of_notMem _ _ _ hQ', Pi.zero_apply]
      rw [this, ENNReal.zero_rpow_of_pos hp0]
      positivity
  have hR : ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) 1, g y t ^ p ≤ ENNReal.ofReal A ^ p *
      ((A : ℝ≥0∞) ^ (k + 1) * ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ φ x‖ₑ ^ p) := by
    calc ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) 1, g y t ^ p
        ≤ ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal A ^ p *
            Qp.piecewise (fun w => ‖fderiv ℝ φ (Ψ w)‖ₑ ^ p) 0 (Fin.insertNth (Fin.last k) t y) :=
          lintegral_mono fun y => setLIntegral_mono' measurableSet_Ioo fun t ht => hpt y t ht
      _ ≤ ∫⁻ y, ∫⁻ t, ENNReal.ofReal A ^ p *
            Qp.piecewise (fun w => ‖fderiv ℝ φ (Ψ w)‖ₑ ^ p) 0 (Fin.insertNth (Fin.last k) t y) :=
          lintegral_mono fun y => setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal A ^ p * ∫⁻ w, Qp.piecewise (fun w => ‖fderiv ℝ φ (Ψ w)‖ₑ ^ p) 0 w := by
          simp_rw [lintegral_const_mul' _ _ hAp]
          rw [DT8_fubini hKf]
      _ = ENNReal.ofReal A ^ p * ∫⁻ w in Qp, ‖fderiv ℝ φ (Ψ w)‖ₑ ^ p := by
          rw [Set.piecewise_eq_indicator, lintegral_indicator hQpm]
      _ ≤ _ := by
          gcongr
          exact DT8_cov Ω Ψ A hsrc hlip hup (F := fun x => ‖fderiv ℝ φ x‖ₑ ^ p)
            (ENNReal.continuous_rpow_const.comp hdφ).measurable
  -- assemble
  have hT := DT8_transport hc hg'm hle
    (fun x y => if len (x - y) < δ then dt8K (k + 1) p φ x y else 0)
  calc ∫⁻ x in Ψ.target, ∫⁻ y in Ψ.target,
          (if len (x - y) < δ then dt8K (k + 1) p φ x y else 0)
          ∂surfaceMeasure Ω ∂surfaceMeasure Ω
      ≤ (A : ℝ≥0∞) ^ k * (A : ℝ≥0∞) ^ k * ∫⁻ a in D, ∫⁻ b in D,
          (if len (g' a - g' b) < δ then dt8K (k + 1) p φ (g' a) (g' b) else 0) := hT
    _ = (A : ℝ≥0∞) ^ k * (A : ℝ≥0∞) ^ k * ∫⁻ a in D, ∫⁻ b in D,
          (if len (Ψ (Fin.insertNth (Fin.last k) 0 a) - Ψ (Fin.insertNth (Fin.last k) 0 b)) < δ
            then dt8K (k + 1) p φ (Ψ (Fin.insertNth (Fin.last k) 0 a))
              (Ψ (Fin.insertNth (Fin.last k) 0 b)) else 0) := by
        congr 1
        refine setLIntegral_congr_fun hDm fun a ha => setLIntegral_congr_fun hDm fun b hb => ?_
        rw [hg'D a ha, hg'D b hb]
    _ ≤ (A : ℝ≥0∞) ^ k * (A : ℝ≥0∞) ^ k * ∫⁻ a in D, ∫⁻ b in D,
          ENNReal.ofReal ((A : ℝ) ^ ((k : ℝ) - 1 + p)) * (if len (b - a) < 1 / 4 then
            ENNReal.ofReal (|φ (Ψ (Fin.insertNth (Fin.last k) 0 a)) -
              φ (Ψ (Fin.insertNth (Fin.last k) 0 b))| ^ p / len (b - a) ^ ((k : ℝ) - 1 + p))
            else 0) := by
        refine mul_le_mul' le_rfl ?_
        refine setLIntegral_mono' hDm fun a ha => setLIntegral_mono' hDm fun b hb => ?_
        exact DT8_near_pt hp hsrc hlip hδ ha hb
    _ = (A : ℝ≥0∞) ^ k * (A : ℝ≥0∞) ^ k * (ENNReal.ofReal ((A : ℝ) ^ ((k : ℝ) - 1 + p)) *
          ∫⁻ a in D, ∫⁻ b in D, (if len (b - a) < 1 / 4 then
            ENNReal.ofReal (|φ (Ψ (Fin.insertNth (Fin.last k) 0 a)) -
              φ (Ψ (Fin.insertNth (Fin.last k) 0 b))| ^ p / len (b - a) ^ ((k : ℝ) - 1 + p))
            else 0)) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (A : ℝ≥0∞) ^ k * (A : ℝ≥0∞) ^ k * (ENNReal.ofReal ((A : ℝ) ^ ((k : ℝ) - 1 + p)) *
          (Cf * (ENNReal.ofReal A ^ p * ((A : ℝ≥0∞) ^ (k + 1) *
            ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ φ x‖ₑ ^ p)))) := by
        gcongr
        exact hF.trans (mul_le_mul' le_rfl hR)
    _ = _ := by ring

end PLaplace
