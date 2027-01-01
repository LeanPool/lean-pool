/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.InfinitePhase

/-! # A nonzero infinite C19 packet whose actual autocorrelation decays -/

@[expose] public section

open Complex ComplexConjugate Ehrenfest MeasureTheory Filter
open scoped Ehrenfest Interval Topology

namespace C19Recurrence

noncomputable section

/-- A continuous native spectral amplitude. Its squared norm is the absolute
phase slope, which permits an exact one-dimensional change of phase. -/
def dephasingSpectrum {h : ℝ} (hs : StableStep h) : Spectrum :=
  ⟨fun x => (Real.sqrt |phaseSlope h x| : ℂ),
    Complex.continuous_ofReal.comp (continuous_phaseSlope hs).abs.sqrt⟩

private theorem spectrum_weight {h : ℝ} (hs : StableStep h) (x : Torus) :
    normSq (dephasingSpectrum hs x) = |phaseSlope h x| := by
  change normSq (Real.sqrt |phaseSlope h x| : ℂ) = _
  rw [normSq_ofReal, Real.mul_self_sqrt (abs_nonneg _)]

/-- Autocorrelation of the literal site fields, with the same Fourier
normalization and integer ticks as the Ehrenfest packet. -/
def infiniteOverlap (h : ℝ) (F : Spectrum) (n : ℕ) : ℂ :=
  ∑' i, conj (packetAt h F 0 i) * packetAt h F n i

private def wave (n : ℕ) (θ : ℝ) : ℂ := Complex.exp ((-(n : ℂ) * I) * (θ : ℂ))

private theorem norm_wave (n : ℕ) (θ : ℝ) : ‖wave n θ‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem wave_derivative {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => wave n (f t)) ((-(n : ℂ) * I) * ((d x : ℂ) * wave n (f x))) x := by
  have hc := (hf x).ofReal_comp
  have hex := ((hc.const_mul (-(n : ℂ) * I)).cexp)
  convert hex using 1 <;> simp [wave, mul_assoc, mul_left_comm, mul_comm]

private theorem signed_interval_bound {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : Continuous d) {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    ‖∫ t in a..b, (d t : ℂ) * wave n (f t)‖ ≤ 2 / (n : ℝ) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hw : Continuous (fun t => wave n (f t)) := by unfold wave; fun_prop
  let q : ℂ := -(n : ℂ) * I
  have hc : Continuous (fun t => q * ((d t : ℂ) * wave n (f t))) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp hd).mul hw)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => wave_derivative hf n x) (hc.intervalIntegrable a b)
  change (∫ t in a..b, q * ((d t : ℂ) * wave n (f t))) = _ at hft
  rw [intervalIntegral.integral_const_mul] at hft
  have hb := norm_sub_le (wave n (f b)) (wave n (f a))
  rw [← hft, norm_mul, norm_wave, norm_wave] at hb
  have hq : ‖q‖ = (n : ℝ) := by simp [q]
  rw [hq] at hb
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2
  rw [mul_comm]
  linarith

private theorem abs_interval_bound {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : Continuous d) {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    (sign : (∀ x ∈ Set.Icc a b, 0 ≤ d x) ∨ (∀ x ∈ Set.Icc a b, d x ≤ 0)) :
    ‖∫ t in a..b, Complex.ofReal |d t| * wave n (f t)‖ ≤ 2 / (n : ℝ) := by
  rcases sign with hp | hm
  · rw [intervalIntegral.integral_congr (g := fun t => (d t : ℂ) * wave n (f t))
      (fun t ht => by rw [abs_of_nonneg (hp t (by simpa [Set.uIcc_of_le hab] using ht))])]
    exact signed_interval_bound hf hd hn a b
  · rw [intervalIntegral.integral_congr (g := fun t => -((d t : ℂ) * wave n (f t)))
      (fun t ht => by rw [abs_of_nonpos (hm t (by simpa [Set.uIcc_of_le hab] using ht)),
        Complex.ofReal_neg, neg_mul]), intervalIntegral.integral_neg, norm_neg]
    exact signed_interval_bound hf hd hn a b

private theorem continuous_fiber : Continuous (fun p : UnitAddCircle × Slice => fiber p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

private theorem torus_integral_fibers (f : Torus → ℂ) (hf : Continuous f) :
    ∫ x, f x = ∫ y : Slice, ∫ t in (0 : ℝ)..1, f (fiber t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).symm
  have hm : MeasurePreserving e (volume : Measure (UnitAddCircle × Slice))
      (volume : Measure Torus) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).symm _
  have he (p : UnitAddCircle × Slice) : e p = fiber p.1 p.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero', fiber]
  let g (p : UnitAddCircle × Slice) := f (fiber p.1 p.2)
  have hg : Continuous g := hf.comp continuous_fiber
  have hi : Integrable g ((volume : Measure UnitAddCircle).prod (volume : Measure Slice)) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ p, g p := by
      have eq := hm.integral_comp' f
      simp only [he] at eq
      exact eq.symm
    _ = ∫ y : Slice, ∫ x : UnitAddCircle, f (fiber x y) := by
      rw [Measure.volume_eq_prod, integral_prod_symm g hi]
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hμ : @volume UnitAddCircle (AddCircle.measureSpace 1) =
        (volume : Measure UnitAddCircle) := by
        change _ = AddCircle.haarAddCircle
        rw [AddCircle.volume_eq_smul_haarAddCircle]
        simp
      have hI := UnitAddCircle.intervalIntegral_preimage 0 (fun x => f (fiber x y))
      rw [hμ] at hI
      simpa using hI.symm

private theorem fiber_sign (h : ℝ) (y : Slice) {a b : ℝ}
    (sineSign : (∀ t ∈ Set.Icc a b, 0 ≤ Real.sin (2 * Real.pi * t)) ∨
      (∀ t ∈ Set.Icc a b, Real.sin (2 * Real.pi * t) ≤ 0)) :
    (∀ t ∈ Set.Icc a b, 0 ≤ phaseSlope h (fiber t y)) ∨
      (∀ t ∈ Set.Icc a b, phaseSlope h (fiber t y) ≤ 0) := by
  have hp : 0 ≤ h ^ 2 * 8 * Real.pi := by positivity
  rcases sineSign with hsin | hsin <;> rcases le_total 0 (sliceCoefficient y) with hy | hy
  · left; intro t ht; rw [phaseSlope_fiber]
    exact div_nonneg (mul_nonneg (mul_nonneg hp (hsin t ht)) hy) (Real.sqrt_nonneg _)
  · right; intro t ht; rw [phaseSlope_fiber]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (hsin t ht)) hy)
      (Real.sqrt_nonneg _)
  · right; intro t ht; rw [phaseSlope_fiber]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hp (hsin t ht)) hy) (Real.sqrt_nonneg _)
  · left; intro t ht; rw [phaseSlope_fiber]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hp (hsin t ht)) hy) (Real.sqrt_nonneg _)

private theorem each_fiber_bound {h : ℝ} (hs : StableStep h) {n : ℕ} (hn : 0 < n) (y : Slice) :
    ‖∫ t in (0 : ℝ)..1, Complex.ofReal |phaseSlope h (fiber t y)| * wave n (angle h (fiber t y))‖ ≤
      4 / (n : ℝ) := by
  let f (t : ℝ) := angle h (fiber t y)
  let d (t : ℝ) := phaseSlope h (fiber t y)
  have hf (t : ℝ) : HasDerivAt f (d t) t := angle_fiber_derivative hs y t
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hd : Continuous d := (continuous_phaseSlope hs).comp
    (continuous_fiber.comp (Continuous.prodMk
      (AddCircle.continuous_mk' (1 : ℝ) : Continuous fun x : ℝ => (x : UnitAddCircle))
        continuous_const))
  have h₁ : ∀ t ∈ Set.Icc (0 : ℝ) (1/2), 0 ≤ Real.sin (2 * Real.pi * t) := by
    intro t ht
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) ht.1
    · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 ht.2)]
  have h₂ : ∀ t ∈ Set.Icc (1/2 : ℝ) 1, Real.sin (2 * Real.pi * t) ≤ 0 := by
    intro t ht
    have hp : 0 ≤ Real.sin (2 * Real.pi * t - Real.pi) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 ht.1)]
      · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 ht.2)]
    rw [Real.sin_sub_pi] at hp
    linarith
  have b₁ := abs_interval_bound hf hd hn (by norm_num : (0 : ℝ) ≤ 1/2)
    (fiber_sign h y (Or.inl h₁))
  have b₂ := abs_interval_bound hf hd hn (by norm_num : (1/2 : ℝ) ≤ 1)
    (fiber_sign h y (Or.inr h₂))
  have hc : Continuous (fun t => Complex.ofReal |d t| * wave n (f t)) := by
    unfold wave
    exact (Complex.continuous_ofReal.comp hd.abs).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hfcont)))
  change ‖∫ t in (0 : ℝ)..1, Complex.ofReal |d t| * wave n (f t)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1)]
  refine (norm_add_le _ _).trans ((add_le_add b₁ b₂).trans_eq ?_)
  ring

private theorem infiniteOverlap_eq {h : ℝ} (hs : StableStep h) (n : ℕ) :
    infiniteOverlap h (dephasingSpectrum hs) n =
      ∫ x : Torus, Complex.ofReal |phaseSlope h x| * wave n (angle h x) := by
  unfold infiniteOverlap packetAt
  rw [(synthesis_pair _ _).tsum_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change conj (timeRoot h (energySq x)^0 * dephasingSpectrum hs x) *
    (timeRoot h (energySq x)^n * dephasingSpectrum hs x) = _
  rw [pow_zero, one_mul, timeRoot_eq_angle hs, ← Complex.exp_natCast_mul]
  have hwave : Complex.exp ((n : ℂ) * -((angle h x : ℂ) * I)) = wave n (angle h x) := by
    unfold wave; congr 1; ring
  rw [hwave, show conj (dephasingSpectrum hs x) * (wave n (angle h x) * dephasingSpectrum hs x) =
      (dephasingSpectrum hs x * conj (dephasingSpectrum hs x)) * wave n (angle h x) by ring,
    Complex.mul_conj, spectrum_weight]

/-- The literal infinite-lattice overlap has an explicit decay bound. -/
theorem infinite_overlap_bound {h : ℝ} (hs : StableStep h) {n : ℕ} (hn : 0 < n) :
    ‖infiniteOverlap h (dephasingSpectrum hs) n‖ ≤ 4 / (n : ℝ) := by
  rw [infiniteOverlap_eq hs]
  have ha : Continuous (angle h) := Real.continuous_arccos.comp (continuous_argument h)
  have hc : Continuous (fun x : Torus => Complex.ofReal |phaseSlope h x| * wave n (angle h x)) := by
    unfold wave
    exact (Complex.continuous_ofReal.comp (continuous_phaseSlope hs).abs).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ha)))
  rw [torus_integral_fibers _ hc]
  simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure Slice))
    (Eventually.of_forall (each_fiber_bound hs hn))

/-- The infinite-lattice dephasing packet is nonzero in the actual square
summable site-field norm. -/
theorem infinite_packet_mass_positive {h : ℝ} (hs : StableStep h) :
    0 < mass (packetAt h (dephasingSpectrum hs) 0) := by
  unfold packetAt
  rw [synthesis_mass]
  have he (x : Torus) : normSq (spectrumAt h (dephasingSpectrum hs) 0 x) =
      |phaseSlope h x| := by rw [spectrum_mass_fixed h _ hs, spectrum_weight]
  simp_rw [he]
  let y : Slice := fun _ => ((0 : ℝ) : UnitAddCircle)
  let z := fiber ((1/4 : ℝ) : UnitAddCircle) y
  have hy : sliceCoefficient y = 3 := by
    change 1 + qcos (0 : ℝ) + qcos (0 : ℝ) = 3
    have hc : qcos ((0 : ℝ) : UnitAddCircle) = 1 := (qcos_lift 0).trans (by simp)
    rw [hc]
    norm_num
  have hp : 0 < phaseSlope h z := by
    change 0 < phaseSlope h (fiber ((1/4 : ℝ) : UnitAddCircle) y)
    rw [phaseSlope_fiber, hy, show 2 * Real.pi * (1/4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    have hh := hs.1
    exact div_pos (by positivity) (Real.sqrt_pos.2 (radicand_pos hs _))
  exact integral_pos_of_integrable_nonneg_ne_zero (continuous_phaseSlope hs).abs
    (continuous_integrable (continuous_phaseSlope hs).abs) (fun x => abs_nonneg _)
    (ne_of_gt (abs_pos.2 (ne_of_gt hp)))

/-- A nonzero exact Ehrenfest Fourier packet dephases, with no replay of
individual lattice steps. -/
theorem infinite_overlap_tendsto_zero {h : ℝ} (hs : StableStep h) :
    Tendsto (infiniteOverlap h (dephasingSpectrum hs)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun n : ℕ => 4 / (n : ℝ))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact infinite_overlap_bound hs (by omega)
  · exact tendsto_const_div_atTop_nhds_zero_nat _

end
end C19Recurrence
