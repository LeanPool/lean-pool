/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.NormalFourierCrop
public import LeanPool.C182DirectionalRank.U22P.PlancherelCrop

/-! Exact band clipping in the normal coordinate, with arbitrary physical
center p and the 2π conversion to mathlib's unitary cycle-frequency
convention. Both Fourier representatives and all L1/L2 premises are proved
for the continued exterior packet, rather than posited. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory FourierTransform Set Complex Real
open scoped FourierTransform
/-- The Gaussian packet on the real normal line, modulated by the phase at frequency `p`. -/
def normalField {N : ℕ} (q : Fin (N + 1) → ℂ) (R b p x : ℝ) :=
  Complex.exp (I*p*x)*gaussPacket q R b x

theorem normalField_fourier {N : ℕ} (q : Fin (N + 1) → ℂ) (R b p k : ℝ) :
    𝓕 (normalField q R b p) k = rawFourier (gaussPacket q R b) (2*Real.pi*k-p) := by
  rw [Real.fourier_real_eq_integral_exp_smul, rawFourier]
  apply integral_congr_ae; filter_upwards with x
  simp only [normalField,smul_eq_mul,←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast; ring

private theorem normalField_cont {N : ℕ} (q : Fin (N + 1) → ℂ) (R b p :
    ℝ) : Continuous (normalField q R b p) := by
  exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (I*p*x))).mul
    ((gaussPacket_diff q R b).continuous.comp Complex.continuous_ofReal)

theorem normalField_L1_L2 {N : ℕ} (q : Fin (N + 1) → ℂ) {R b r : ℝ} (p : ℝ)
    (hR : 0 < R) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r < 1) :
    Integrable (normalField q R b p) ∧ MemLp (normalField q R b p) 2 (volume : Measure ℝ) := by
  let A := coeffAmp q r * Real.exp (R*stripCost b r 0)
  have hm : AEStronglyMeasurable (normalField q R b p) volume := (normalField_cont q R b
      p).aestronglyMeasurable
  have hn (x : ℝ) : ‖normalField q R b p x‖ ≤ A * Real.exp (-(R/4)*(x+b)^2) := by
    simpa [normalField,A,norm_mul,Complex.norm_exp,mul_re,mul_im] using
      gaussian_strip_bound q hR hb hr h1 x 0 (by simp : |(0:ℝ)|≤0)
  refine ⟨((integrable_exp_neg_mul_sq (show 0<R/4 by positivity)).comp_add_right b |>.const_mul
      A).mono' hm (.of_forall hn),?_⟩
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((integrable_exp_neg_mul_sq (show 0<R/2 by positivity)).comp_add_right b |>.const_mul
      (A^2)).mono'
    (((normalField_cont q R b p).norm.pow 2).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have e := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hn x))).mpr (hn x)
  have hexp : (Real.exp (-(R/4)*(x+b)^2))^2 = Real.exp (-(R/2)*(x+b)^2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, hexp] at e
  exact e

private theorem intAbs {a : ℝ} (ha : 0 < a) : Integrable (fun x : ℝ => Real.exp (-a* |x|)) := by
  have l : IntegrableOn (fun x : ℝ => Real.exp (-a* |x|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun (fun x hx =>
        by simp [abs_of_nonpos (show x≤0 from hx)]) measurableSet_Iic
  have r : IntegrableOn (fun x : ℝ => Real.exp (-a* |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun (fun x hx =>
        by simp [abs_of_pos (show 0<x from hx)]) measurableSet_Ioi
  simpa [Iic_union_Ioi] using l.union r

theorem rawFourier_sq_integrable {N : ℕ} (q : Fin (N + 1) → ℂ) {R b r H : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r < 1) (hH : 0 < H) :
    Integrable (fun k : ℝ => ‖rawFourier (gaussPacket q R b) k‖^2) := by
  let A := cropPref q R b r H
  have hm := rawFourier_measurable _ (gaussPacket_diff q R b).continuous
  apply ((intAbs (show 0<2*H by positivity)).const_mul (A^2)).mono' ((hm.norm.pow_const
      2).aestronglyMeasurable)
  filter_upwards with k
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have p := gaussian_fourier_decay q hR hb hr h1 hH.le k
  have e := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans p)).mpr p
  have hexp : (Real.exp (-H* |k|))^2=Real.exp (-(2*H)* |k|) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, hexp] at e
  exact e

/-- The band where the angular-frequency offset `2 * π * x - p` lies in `(-L, L]`. -/
def cycleBand (p L : ℝ) : Set ℝ := (fun x => 2*Real.pi*x-p) ⁻¹' Ioc (-L) L

theorem cycleBand_measurable (p L : ℝ) : MeasurableSet (cycleBand p L) :=
  measurableSet_Ioc.preimage (by fun_prop : Measurable (fun x : ℝ => 2*Real.pi*x-p))

theorem physicalNormalBand {N : ℕ} (q : Fin (N + 1) → ℂ) (p : ℝ) {R b r H L : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r < 1) (hH : 0 < H) (hL : 0 ≤ L) :
    ∃ (g v : Lp ℂ 2 (volume : Measure ℝ)),
      (⇑g =ᵐ[volume] normalField q R b p) ∧
      (⇑(𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        (cycleBand p L).indicator (𝓕 (normalField q R b p))) ∧
      ‖v-g‖^2 ≤ (2*Real.pi)⁻¹*((cropPref q R b r H)^2 * Real.exp (-2*H*L) / H) := by
  let f := normalField q R b p
  let F := rawFourier (gaussPacket q R b)
  let K := 2*Real.pi
  let S := cycleBand p L
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨hf,hf2⟩ := normalField_L1_L2 q p hR hb hr h1
  have hF := rawFourier_sq_integrable q hR hb hr h1 hH
  have eqf : (𝓕 f : ℝ → ℂ) = (fun k : ℝ => F (K*k-p)) := funext (normalField_fourier q R b p)
  have hf' : MemLp (𝓕 f) 2 (volume : Measure ℝ) := by
    rw [eqf]
    apply (memLp_two_iff_integrable_sq_norm ?_).mpr ((hF.comp_sub_right p).comp_mul_left' hK.ne')
    exact ((rawFourier_measurable _ (gaussPacket_diff q R b).continuous).comp
        (by fun_prop)).aestronglyMeasurable
  refine ⟨hf2.toLp f,inverseClip hf' S (cycleBand_measurable _ _),hf2.coeFn_toLp,
    inverseClip_fourier _ _ _,?_⟩
  rw [inverseClip_loss hf hf2 hf']
  have changeVar : (∫ k in Sᶜ, ‖𝓕 f k‖^2) = K⁻¹*(∫ u in (Ioc (-L) L)ᶜ, ‖F u‖^2) := by
    rw [←integral_indicator (cycleBand_measurable _ _).compl,
        ←integral_indicator measurableSet_Ioc.compl,eqf]
    let D := ((Ioc (-L) L)ᶜ).indicator (fun u => ‖F u‖^2)
    change (∫ k, Sᶜ.indicator (fun a => ‖F (K*a-p)‖^2) k) = K⁻¹*∫ u, D u
    have ed (k : ℝ) : Sᶜ.indicator (fun a => ‖F (K*a-p)‖^2) k = D (K*k-p) := by
      dsimp only [D]
      by_cases hx : K*k-p ∈ Ioc (-L) L
      · have hx' : k ∈ S := hx
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx'),
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      · have hx' : k ∉ S := hx
        rw [Set.indicator_of_mem hx',Set.indicator_of_mem hx]
    simp_rw [ed]
    rw [Measure.integral_comp_mul_left (fun x => D (x-p)),integral_sub_right_eq_self,
      abs_of_pos (inv_pos.mpr hK),smul_eq_mul]
  rw [changeVar,compl_Ioc,setIntegral_union (Set.disjoint_left.mpr (fun x hx hy => by
    change x ≤ -L at hx; change L<x at hy; linarith)) measurableSet_Ioi hF.integrableOn
        hF.integrableOn]
  exact mul_le_mul_of_nonneg_left (outsideNormalBand q hR hb hr h1 hH L hL) (inv_nonneg.mpr hK.le)

end U22P
