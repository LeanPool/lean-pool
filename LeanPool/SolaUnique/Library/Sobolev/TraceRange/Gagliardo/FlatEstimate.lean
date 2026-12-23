/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# The fractional trace estimate on a flat face

Radial tail integrals and weighted estimates bound the two terms in
the double integral of the flat boundary trace.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open Set Metric
open scoped ENNReal NNReal

theorem DT8_len_smul {n : ℕ} (c : ℝ) (z : Fin n → ℝ) : len (c • z) = |c| * len z := by
  rw [PLaplace.len_eq_euclideanNorm, PLaplace.len_eq_euclideanNorm, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs]

theorem DT8_len_eq_zero {n : ℕ} {z : Fin n → ℝ} (h : len z = 0) : z = 0 := by
  rw [PLaplace.len_eq_euclideanNorm, norm_eq_zero] at h
  simpa using congrArg WithLp.ofLp h

/-- The radial tail integral in `EuclideanSpace`. -/
theorem DT8_tail_E {k : ℕ} (hk : 1 ≤ k) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫⁻ x : EuclideanSpace ℝ (Fin k), ENNReal.ofReal ((Ioi r).indicator
      (fun y : ℝ => y ^ (-((k : ℝ) + α))) ‖x‖) =
    ENNReal.ofReal (k * (volume : Measure (EuclideanSpace ℝ (Fin k))).real (ball 0 1) *
      (r ^ (-α) / α)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    infer_instance
  set f : ℝ → ℝ := (Ioi r).indicator (fun y : ℝ => y ^ (-((k : ℝ) + α))) with hf
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have key : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1) • f y =
      (Ioi r).indicator (fun y : ℝ => y ^ (-1 - α)) y := by
    intro y hy
    simp only [hf, smul_eq_mul, Set.indicator]
    split_ifs with h
    · rw [hfin, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one, ← Real.rpow_add hy]
      ring_nf
    · simp
  have hI : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1) •
      f y) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => (key y hy).symm) measurableSet_Ioi
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_left.2 hr.le]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) hr
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin k) => f ‖x‖) :=
    (integrable_fun_norm_addHaar volume).2 hI
  have hnn : ∀ y, 0 ≤ f y := fun y => by
    simp only [hf, Set.indicator]
    split_ifs with h
    · exact Real.rpow_nonneg (le_of_lt (hr.trans h)) _
    · exact le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun x => hnn _),
    integral_fun_norm_addHaar volume f]
  congr 1
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1) • f y =
      r ^ (-α) / α := by
    rw [setIntegral_congr_fun measurableSet_Ioi key, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_left.2 hr.le,
      integral_Ioi_rpow_of_lt (by linarith) hr]
    have : -1 - α + 1 = -α := by ring
    rw [this, neg_div_neg_eq]
  rw [h2, hfin, nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- The radial tail integral for the Euclidean length on `Fin k → ℝ`. -/
theorem DT8_tail {k : ℕ} (hk : 1 ≤ k) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫⁻ z : Fin k → ℝ, ENNReal.ofReal ((Ioi r).indicator
      (fun y : ℝ => y ^ (-((k : ℝ) + α))) (len z)) =
    ENNReal.ofReal (k * (volume : Measure (EuclideanSpace ℝ (Fin k))).real (ball 0 1) *
      (r ^ (-α) / α)) := by
  rw [← DT8_tail_E hk hα hr]
  simp_rw [PLaplace.len_eq_euclideanNorm]
  exact (PiLp.volume_preserving_toLp (Fin k)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin k) => ENNReal.ofReal ((Ioi r).indicator
      (fun y : ℝ => y ^ (-((k : ℝ) + α))) ‖x‖))

/-- Jensen's inequality for a finite measure. -/
theorem DT8_jensen {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : ℝ} (hs : 1 ≤ s)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ t, f t ∂μ) ^ s ≤ μ univ ^ (s - 1) * ∫⁻ t, f t ^ s ∂μ := by
  have hs0 : 0 < s := by linarith
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun t => f t ^ s) (g := fun _ => 1) (hf.pow_const s) aemeasurable_const
    (p := 1 / s) (q := 1 - 1 / s) (by positivity)
    (by rw [sub_nonneg, div_le_one hs0]; exact hs) (by ring)
  have e : ∀ t, (f t ^ s) ^ (1 / s) = f t := fun t => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
  simp only [ENNReal.one_rpow, mul_one, e, lintegral_const, one_mul] at hH
  calc (∫⁻ t, f t ∂μ) ^ s
      ≤ ((∫⁻ t, f t ^ s ∂μ) ^ (1 / s) * μ univ ^ (1 - 1 / s)) ^ s :=
        ENNReal.rpow_le_rpow hH hs0.le
    _ = μ univ ^ (s - 1) * ∫⁻ t, f t ^ s ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        field_simp

/-- `∫₀ᶜ τ^(-1/2) dτ = 2 c^(1/2)`. -/
theorem DT8_int_rpow_half {c : ℝ} (hc : 0 < c) :
    ∫⁻ τ in Ioo (0 : ℝ) c, ENNReal.ofReal τ ^ (-(1 / 2 : ℝ)) =
      ENNReal.ofReal (2 * c ^ (1 / 2 : ℝ)) := by
  have hcongr : ∀ τ ∈ Ioo (0 : ℝ) c, ENNReal.ofReal τ ^ (-(1 / 2 : ℝ)) =
      ENNReal.ofReal (τ ^ (-(1 / 2 : ℝ))) := fun τ hτ =>
    ENNReal.ofReal_rpow_of_pos hτ.1
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
  have hint : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Ioo 0 c) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hc]; norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun τ hτ =>
      Real.rpow_nonneg hτ.1.le _))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le,
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- The weighted Hölder inequality behind the Hardy estimate, with weight `τ^((p-1)/2)`. -/
theorem DT8_weighted {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ τ in Ioo (0 : ℝ) c, f τ) ^ p ≤ ENNReal.ofReal (2 ^ (p - 1) * c ^ ((p - 1) / 2)) *
      ∫⁻ τ in Ioo (0 : ℝ) c, f τ ^ p * ENNReal.ofReal τ ^ ((p - 1) / 2) := by
  have hp0 : 0 < p := by linarith
  set α := (p - 1) / 2 with hα
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (Ioo (0 : ℝ) c))
    (f := fun τ => f τ ^ p * ENNReal.ofReal τ ^ α)
    (g := fun τ => ENNReal.ofReal τ ^ (-(1 / 2 : ℝ)))
    ((hf.pow_const p).mul (ENNReal.measurable_ofReal.pow_const α)).aemeasurable
    (ENNReal.measurable_ofReal.pow_const _).aemeasurable
    (p := 1 / p) (q := 1 - 1 / p) (by positivity)
    (by rw [sub_nonneg, div_le_one hp0]; exact hp.le) (by ring)
  have e : ∀ τ ∈ Ioo (0 : ℝ) c, (f τ ^ p * ENNReal.ofReal τ ^ α) ^ (1 / p) *
      (ENNReal.ofReal τ ^ (-(1 / 2 : ℝ))) ^ (1 - 1 / p) = f τ := by
    intro τ hτ
    have h0 : ENNReal.ofReal τ ≠ 0 := by simpa using hτ.1
    have h1 : ENNReal.ofReal τ ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc,
      ← ENNReal.rpow_add _ _ h0 h1]
    have : α * (1 / p) + -(1 / 2) * (1 - 1 / p) = 0 := by
      rw [hα]; field_simp; ring
    rw [this, ENNReal.rpow_zero, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo e, DT8_int_rpow_half hc] at hH
  calc (∫⁻ τ in Ioo (0 : ℝ) c, f τ) ^ p
      ≤ ((∫⁻ τ in Ioo (0 : ℝ) c, f τ ^ p * ENNReal.ofReal τ ^ α) ^ (1 / p) *
          ENNReal.ofReal (2 * c ^ (1 / 2 : ℝ)) ^ (1 - 1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hH hp0.le
    _ = ENNReal.ofReal (2 * c ^ (1 / 2 : ℝ)) ^ (p - 1) *
          ∫⁻ τ in Ioo (0 : ℝ) c, f τ ^ p * ENNReal.ofReal τ ^ α := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        field_simp
    _ = _ := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hc.le]
        congr 3
        ring

/-- Convexity of `x ↦ xᵖ` for three terms. -/
theorem DT8_pow3 {p : ℝ} (hp : 1 ≤ p) (a b c : ℝ≥0∞) :
    (a + b + c) ^ p ≤ 4 ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) * 2 ^ (p - 1) = 4 ^ (p - 1) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]; norm_num
  have h1 : (1 : ℝ≥0∞) ≤ 2 ^ (p - 1) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show (0 : ℝ) ≤ p - 1 by linarith)
  calc (a + b + c) ^ p ≤ 2 ^ (p - 1) * ((a + b) ^ p + c ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * (a ^ p + b ^ p) + 2 ^ (p - 1) * c ^ p) := by
        gcongr
        · exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
        · exact le_mul_of_one_le_left (by positivity) h1
    _ = 4 ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
        rw [← h2]; ring

/-- The kernel term as an extended real. -/
theorem DT8_ofReal_div {p q L : ℝ} (hp : 0 < p) (hL : 0 < L) (a b : ℝ) :
    ENNReal.ofReal (|a - b| ^ p / L ^ q) = ‖a - b‖ₑ ^ p * ENNReal.ofReal (L ^ (-q)) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hL.le, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, Real.eNorm_eq_ofReal_abs]

/-- The pointwise flat estimate for a pair of nearby points of the face. -/
theorem DT8_flat_pt {k : ℕ} {p : ℝ} (hp : 1 < p) {D : Set (Fin k → ℝ)}
    {v : (Fin k → ℝ) → ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g))
    (hV : ∀ y ∈ D, ∀ t ∈ Ioo (0 : ℝ) 1, ‖v y t - v y 0‖ₑ ≤ ∫⁻ τ in Ioo 0 t, g y τ)
    (hH : ∀ y ∈ D, ∀ y' ∈ D, ∀ t ∈ Ioo (0 : ℝ) 1, ‖v y' t - v y t‖ₑ ≤
      ENNReal.ofReal (len (y' - y)) * ∫⁻ s in Ioo (0 : ℝ) 1, g (y + s • (y' - y)) t)
    {y y' : Fin k → ℝ} (hy : y ∈ D) (hy' : y' ∈ D) {L : ℝ} (hL : len (y' - y) = L)
    (hL0 : 0 < L) (hL1 : L < 1 / 4) :
    ENNReal.ofReal (|v y 0 - v y' 0| ^ p / L ^ ((k : ℝ) - 1 + p)) ≤
      4 ^ (p - 1) * (ENNReal.ofReal (2 ^ (p - 1) * (2 * L) ^ ((p - 1) / 2)) *
          (∫⁻ τ in Ioo (0 : ℝ) (2 * L), g y τ ^ p * ENNReal.ofReal τ ^ ((p - 1) / 2)) +
          ENNReal.ofReal (2 ^ (p - 1) * (2 * L) ^ ((p - 1) / 2)) *
          (∫⁻ τ in Ioo (0 : ℝ) (2 * L), g y' τ ^ p * ENNReal.ofReal τ ^ ((p - 1) / 2)) +
          ENNReal.ofReal L ^ (p - 1) *
          ∫⁻ t in Ioo L (2 * L), ∫⁻ s in Ioo (0 : ℝ) 1, g (y + s • (y' - y)) t ^ p) *
          ENNReal.ofReal (L ^ (-((k : ℝ) - 1 + p))) := by
  have hp0 : 0 < p := by linarith
  set a := ∫⁻ τ in Ioo (0 : ℝ) (2 * L), g y τ with ha
  set a' := ∫⁻ τ in Ioo (0 : ℝ) (2 * L), g y' τ with ha'
  set I : ℝ → ℝ≥0∞ := fun t => ∫⁻ s in Ioo (0 : ℝ) 1, g (y + s • (y' - y)) t with hIdef
  have hgm : ∀ y0, Measurable (g y0) := fun y0 =>
    hg.comp (measurable_const.prodMk measurable_id)
  have hIs : ∀ t, Measurable fun s : ℝ => g (y + s • (y' - y)) t := fun t =>
    hg.comp ((measurable_const.add (measurable_id.smul measurable_const)).prodMk
      measurable_const)
  have hI : Measurable I := by
    have : Measurable fun q : ℝ × ℝ => g (y + q.2 • (y' - y)) q.1 :=
      hg.comp ((measurable_const.add (measurable_snd.smul measurable_const)).prodMk
        measurable_fst)
    exact this.lintegral_prod_right'
  have hptt : ∀ t ∈ Ioo L (2 * L), ‖v y 0 - v y' 0‖ₑ ≤ (a + a') + ENNReal.ofReal L * I t := by
    intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hm : ∀ y0, ∫⁻ τ in Ioo 0 t, g y0 τ ≤ ∫⁻ τ in Ioo (0 : ℝ) (2 * L), g y0 τ :=
      fun y0 => lintegral_mono_set (Ioo_subset_Ioo le_rfl ht.2.le)
    have h1 := (hV y hy t ht01).trans (hm y)
    have h2 := (hV y' hy' t ht01).trans (hm y')
    have h3 := hH y hy y' hy' t ht01
    rw [hL] at h3
    calc ‖v y 0 - v y' 0‖ₑ = ‖(v y' t - v y' 0) - (v y t - v y 0) - (v y' t - v y t)‖ₑ := by
          congr 1; ring
      _ ≤ ‖(v y' t - v y' 0) - (v y t - v y 0)‖ₑ + ‖v y' t - v y t‖ₑ := eNorm_sub_le
      _ ≤ ‖v y' t - v y' 0‖ₑ + ‖v y t - v y 0‖ₑ + ‖v y' t - v y t‖ₑ := by
          gcongr; exact eNorm_sub_le
      _ ≤ a' + a + ENNReal.ofReal L * I t := by gcongr
      _ = (a + a') + ENNReal.ofReal L * I t := by ring
  have hvol : volume (Ioo L (2 * L)) = ENNReal.ofReal L := by
    rw [Real.volume_Ioo]; ring_nf
  have hL0' : ENNReal.ofReal L ≠ 0 := by simpa using hL0
  have hmain : ‖v y 0 - v y' 0‖ₑ ≤ a + a' + ∫⁻ t in Ioo L (2 * L), I t := by
    have hint := setLIntegral_mono' (μ := volume) measurableSet_Ioo hptt
    rw [setLIntegral_const, lintegral_add_left measurable_const, setLIntegral_const,
      lintegral_const_mul _ hI, hvol] at hint
    rw [mul_comm (a + a'), ← mul_add, mul_comm] at hint
    exact (ENNReal.mul_le_mul_iff_right hL0' ENNReal.ofReal_ne_top).1 hint
  have hB : (∫⁻ t in Ioo L (2 * L), I t) ^ p ≤ ENNReal.ofReal L ^ (p - 1) *
      ∫⁻ t in Ioo L (2 * L), ∫⁻ s in Ioo (0 : ℝ) 1, g (y + s • (y' - y)) t ^ p := by
    refine (DT8_jensen hp.le hI.aemeasurable).trans ?_
    rw [Measure.restrict_apply_univ, hvol]
    gcongr with t
    have := DT8_jensen (μ := volume.restrict (Ioo (0 : ℝ) 1)) hp.le
      (f := fun s => g (y + s • (y' - y)) t) (hIs t).aemeasurable
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.one_rpow, one_mul] at this
    exact this
  have hA := DT8_weighted hp (by linarith : (0 : ℝ) < 2 * L) (hgm y)
  have hA' := DT8_weighted hp (by linarith : (0 : ℝ) < 2 * L) (hgm y')
  rw [DT8_ofReal_div hp0 hL0]
  calc ‖v y 0 - v y' 0‖ₑ ^ p * ENNReal.ofReal (L ^ (-((k : ℝ) - 1 + p)))
      ≤ (a + a' + ∫⁻ t in Ioo L (2 * L), I t) ^ p *
          ENNReal.ofReal (L ^ (-((k : ℝ) - 1 + p))) := by
        gcongr
    _ ≤ 4 ^ (p - 1) * (a ^ p + a' ^ p + (∫⁻ t in Ioo L (2 * L), I t) ^ p) *
          ENNReal.ofReal (L ^ (-((k : ℝ) - 1 + p))) := by
        gcongr
        exact DT8_pow3 hp.le _ _ _
    _ ≤ _ := by
        gcongr

/-- Measurability of an integral over a variable interval. -/
theorem DT8_meas_Ioo {X : Type*} [MeasurableSpace X] {H : X → ℝ → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) {a b : X → ℝ} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun x => ∫⁻ τ in Ioo (a x) (b x), H x τ := by
  have e : (fun x => ∫⁻ τ in Ioo (a x) (b x), H x τ) =
      fun x => ∫⁻ τ, (if a x < τ ∧ τ < b x then H x τ else 0) := by
    funext x
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    funext τ
    simp only [Set.indicator_apply, Set.mem_Ioo]
  rw [e]
  refine Measurable.lintegral_prod_right'
    (f := fun q : X × ℝ => if a q.1 < q.2 ∧ q.2 < b q.1 then H q.1 q.2 else 0) ?_
  refine Measurable.ite ?_ hH measurable_const
  exact (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (hb.comp measurable_fst))

/-- The first Hardy-type term of the flat estimate. -/
noncomputable def DT8_TA (k : ℕ) (p : ℝ) (g : (Fin k → ℝ) → ℝ → ℝ≥0∞)
    (y y' : Fin k → ℝ) : ℝ≥0∞ :=
  if 0 < len (y' - y) ∧ len (y' - y) < 1 / 4 then
    ENNReal.ofReal (len (y' - y) ^ (-((k : ℝ) - 1 + p))) *
      (ENNReal.ofReal (2 ^ (p - 1) * (2 * len (y' - y)) ^ ((p - 1) / 2)) *
        ∫⁻ τ in Ioo (0 : ℝ) (2 * len (y' - y)), g y τ ^ p * ENNReal.ofReal τ ^ ((p - 1) / 2))
  else 0

theorem DT8_TA_meas {k : ℕ} {p : ℝ} {g : (Fin k → ℝ) → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (DT8_TA k p g)) := by
  have hL : Measurable fun x : (Fin k → ℝ) × (Fin k → ℝ) => len (x.2 - x.1) :=
    PLaplace.continuous_len.measurable.comp (measurable_snd.sub measurable_fst)
  have hJ : Measurable fun x : (Fin k → ℝ) × (Fin k → ℝ) =>
      ∫⁻ τ in Ioo (0 : ℝ) (2 * len (x.2 - x.1)),
        g x.1 τ ^ p * ENNReal.ofReal τ ^ ((p - 1) / 2) := by
    refine DT8_meas_Ioo (H := fun x τ => g x.1 τ ^ p * ENNReal.ofReal τ ^ ((p - 1) / 2)) ?_
      measurable_const (measurable_const.mul hL)
    exact ((hg.comp (measurable_fst.fst.prodMk measurable_snd)).pow_const p).mul
      ((ENNReal.measurable_ofReal.comp measurable_snd).pow_const _)
  change Measurable fun x : (Fin k → ℝ) × (Fin k → ℝ) => DT8_TA k p g x.1 x.2
  unfold DT8_TA
  refine Measurable.ite ((measurableSet_lt measurable_const hL).inter
    (measurableSet_lt hL measurable_const)) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (hL.pow_const _)).mul
    ((ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_const.mul hL).pow_const _))).mul hJ)

/-- The bound of the first Hardy-type term. -/
theorem DT8_flat_A {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : (Fin k → ℝ) → ℝ → ℝ≥0∞, Measurable (Function.uncurry g) →
      ∫⁻ y, ∫⁻ y', DT8_TA k p g y y' ≤ C * ∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) 1, g y τ ^ p := by
  set α := (p - 1) / 2 with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  set Ct := (k : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin k))).real (ball 0 1) with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  set c0 : ℝ := 2 ^ (p - 1) * 2 ^ α with hc0
  have hc00 : 0 ≤ c0 := by positivity
  refine ⟨ENNReal.ofReal (c0 * (Ct * (2 ^ α / α))), ENNReal.ofReal_ne_top, fun g hg => ?_⟩
  have hLm : Measurable (len : (Fin k → ℝ) → ℝ) := PLaplace.continuous_len.measurable
  have hWm : Measurable fun q : (Fin k → ℝ) × ℝ => ENNReal.ofReal
      (if q.2 / 2 < len q.1 then len q.1 ^ (-((k : ℝ) + α)) else 0) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite
      (measurableSet_lt (measurable_snd.div_const 2) (hLm.comp measurable_fst))
      ((hLm.comp measurable_fst).pow_const _) measurable_const)
  have hGm : ∀ y, Measurable fun τ => g y τ ^ p * ENNReal.ofReal τ ^ α := fun y =>
    ((hg.comp (measurable_const.prodMk measurable_id)).pow_const p).mul
      (ENNReal.measurable_ofReal.pow_const α)
  have hpt : ∀ y z, DT8_TA k p g y (y + z) ≤ ∫⁻ τ in Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal c0 * (ENNReal.ofReal
        (if τ / 2 < len z then len z ^ (-((k : ℝ) + α)) else 0) *
          (g y τ ^ p * ENNReal.ofReal τ ^ α)) := by
    intro y z
    simp only [DT8_TA, add_sub_cancel_left]
    split_ifs with h
    · obtain ⟨h0, h1⟩ := h
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_Ioo fun τ hτ => ?_).trans
        (lintegral_mono_set (Ioo_subset_Ioo le_rfl (by linarith)))
      have hτL : τ / 2 < len z := by linarith [hτ.2]
      simp only [hτL, ↓reduceIte]
      rw [← hα]
      have eL : ∀ (A B : ℝ) (X : ℝ≥0∞), 0 ≤ A →
          ENNReal.ofReal A * (ENNReal.ofReal B * X) = ENNReal.ofReal (A * B) * X := by
        intro A B X hA
        rw [ENNReal.ofReal_mul hA, mul_assoc]
      rw [eL _ _ _ (by positivity), eL _ _ _ hc00]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
      have e1 : len z ^ (-((k : ℝ) - 1 + p)) * len z ^ α = len z ^ (-((k : ℝ) + α)) := by
        rw [← Real.rpow_add h0]; congr 1; rw [hα]; ring
      rw [hc0, Real.mul_rpow (by norm_num) h0.le]
      calc len z ^ (-((k : ℝ) - 1 + p)) * (2 ^ (p - 1) * (2 ^ α * len z ^ α))
          = 2 ^ (p - 1) * 2 ^ α * (len z ^ (-((k : ℝ) - 1 + p)) * len z ^ α) := by ring
        _ = _ := by rw [e1]
    · positivity
  have htail : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), ∫⁻ z : Fin k → ℝ, ENNReal.ofReal
      (if τ / 2 < len z then len z ^ (-((k : ℝ) + α)) else 0) =
      ENNReal.ofReal (Ct * ((τ / 2) ^ (-α) / α)) := by
    intro τ hτ
    rw [hCt, ← DT8_tail hk hα0 (half_pos hτ.1)]
    congr 1
  calc ∫⁻ y, ∫⁻ y', DT8_TA k p g y y' = ∫⁻ y, ∫⁻ z, DT8_TA k p g y (y + z) := by
        congr 1; funext y
        exact (lintegral_add_left_eq_self (fun y' => DT8_TA k p g y y') y).symm
    _ ≤ ∫⁻ y, ∫⁻ z, ∫⁻ τ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal c0 * (ENNReal.ofReal
          (if τ / 2 < len z then len z ^ (-((k : ℝ) + α)) else 0) *
            (g y τ ^ p * ENNReal.ofReal τ ^ α)) := by
        gcongr with y z
        exact hpt y z
    _ = ∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) (1 / 2), ∫⁻ z, ENNReal.ofReal c0 * (ENNReal.ofReal
          (if τ / 2 < len z then len z ^ (-((k : ℝ) + α)) else 0) *
            (g y τ ^ p * ENNReal.ofReal τ ^ α)) := by
        congr 1; funext y
        exact lintegral_lintegral_swap
          (measurable_const.mul (hWm.mul ((hGm y).comp measurable_snd))).aemeasurable
    _ = ∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal c0 * ((∫⁻ z : Fin k → ℝ,
          ENNReal.ofReal (if τ / 2 < len z then len z ^ (-((k : ℝ) + α)) else 0)) *
            (g y τ ^ p * ENNReal.ofReal τ ^ α)) := by
        congr 1; funext y; congr 1; funext τ
        have hz : Measurable fun z : Fin k → ℝ => ENNReal.ofReal
            (if τ / 2 < len z then len z ^ (-((k : ℝ) + α)) else 0) :=
          hWm.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const _ hz]
    _ ≤ ∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (c0 * (Ct * (2 ^ α / α))) *
          g y τ ^ p := by
        refine lintegral_mono fun y => ?_
        refine setLIntegral_mono' measurableSet_Ioo fun τ hτ => le_of_eq ?_
        rw [htail τ hτ, ENNReal.ofReal_rpow_of_pos hτ.1]
        have key : (τ / 2) ^ (-α) * τ ^ α = 2 ^ α := by
          rw [Real.rpow_neg (by linarith [hτ.1]), Real.div_rpow hτ.1.le (by norm_num)]
          have : τ ^ α ≠ 0 := (Real.rpow_pos_of_pos hτ.1 α).ne'
          field_simp
        calc ENNReal.ofReal c0 * (ENNReal.ofReal (Ct * ((τ / 2) ^ (-α) / α)) *
              (g y τ ^ p * ENNReal.ofReal (τ ^ α)))
            = ENNReal.ofReal (c0 * (Ct * ((τ / 2) ^ (-α) / α)) * τ ^ α) * g y τ ^ p := by
              rw [ENNReal.ofReal_mul (show 0 ≤ c0 * (Ct * ((τ / 2) ^ (-α) / α)) from
                  mul_nonneg hc00 (mul_nonneg hCt0 (div_nonneg
                    (Real.rpow_nonneg (by linarith [hτ.1]) _) hα0.le))),
                ENNReal.ofReal_mul hc00]
              ring
          _ = _ := by
              congr 2
              rw [show c0 * (Ct * ((τ / 2) ^ (-α) / α)) * τ ^ α =
                c0 * (Ct * (((τ / 2) ^ (-α) * τ ^ α) / α)) by ring, key]
    _ ≤ ENNReal.ofReal (c0 * (Ct * (2 ^ α / α))) *
          ∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) 1, g y τ ^ p := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr with y
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono_set (Ioo_subset_Ioo le_rfl (by norm_num))

/-- The horizontal term of the flat estimate. -/
noncomputable def DT8_TB (k : ℕ) (p : ℝ) (g : (Fin k → ℝ) → ℝ → ℝ≥0∞)
    (y y' : Fin k → ℝ) : ℝ≥0∞ :=
  if 0 < len (y' - y) ∧ len (y' - y) < 1 / 4 then
    ENNReal.ofReal (len (y' - y)) ^ (p - 1) *
      (∫⁻ t in Ioo (len (y' - y)) (2 * len (y' - y)),
        ∫⁻ s in Ioo (0 : ℝ) 1, g (y + s • (y' - y)) t ^ p) *
      ENNReal.ofReal (len (y' - y) ^ (-((k : ℝ) - 1 + p)))
  else 0

theorem DT8_X_meas {k : ℕ} {p α : ℝ} {g : (Fin k → ℝ) → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) {X : Type*} [MeasurableSpace X]
    {Y Z : X → Fin k → ℝ} {T S : X → ℝ} (hY : Measurable Y) (hZ : Measurable Z)
    (hT : Measurable T) (hS : Measurable S) :
    Measurable fun ω => ENNReal.ofReal (T ω ^ α * (if T ω / 2 < len (Z ω) then
      len (Z ω) ^ (-((k : ℝ) + α)) else 0)) * g (Y ω + S ω • Z ω) (T ω) ^ p := by
  have hL : Measurable fun ω => len (Z ω) := PLaplace.continuous_len.measurable.comp hZ
  refine (ENNReal.measurable_ofReal.comp ((hT.pow_const α).mul (Measurable.ite
    (measurableSet_lt (hT.div_const 2) hL) (hL.pow_const _) measurable_const))).mul ?_
  exact (hg.comp ((hY.add (hS.smul hZ)).prodMk hT)).pow_const p

/-- The bound of the horizontal term. -/
theorem DT8_flat_B {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : (Fin k → ℝ) → ℝ → ℝ≥0∞, Measurable (Function.uncurry g) →
      ∫⁻ y, ∫⁻ y', DT8_TB k p g y y' ≤ C * ∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) 1, g y τ ^ p := by
  set α := (p - 1) / 2 with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  set Ct := (k : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin k))).real (ball 0 1) with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  refine ⟨ENNReal.ofReal (Ct * (2 ^ α / α)), ENNReal.ofReal_ne_top, fun g hg => ?_⟩
  set V : ℝ → ℝ → ℝ := fun t r => t ^ α * (if t / 2 < r then r ^ (-((k : ℝ) + α)) else 0)
    with hV
  have hpt : ∀ y z, DT8_TB k p g y (y + z) ≤ ∫⁻ t in Ioo (0 : ℝ) (1 / 2),
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (V t (len z)) * g (y + s • z) t ^ p := by
    intro y z
    simp only [DT8_TB, add_sub_cancel_left]
    split_ifs with h
    · obtain ⟨h0, h1⟩ := h
      have hc : ENNReal.ofReal (len z) ^ (p - 1) * ENNReal.ofReal (len z ^ (-((k : ℝ) - 1 + p)))
          = ENNReal.ofReal (len z ^ (-(k : ℝ))) := by
        rw [ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _),
          ← Real.rpow_add h0]
        congr 2; ring
      rw [mul_comm, ← mul_assoc, mul_comm (ENNReal.ofReal _), hc,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_).trans
        (lintegral_mono_set (Ioo_subset_Ioo h0.le (by linarith)))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun s => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have htL : t / 2 < len z := by linarith [ht.2]
      simp only [hV, htL, ↓reduceIte]
      have e1 : len z ^ (-(k : ℝ)) = len z ^ α * len z ^ (-((k : ℝ) + α)) := by
        rw [← Real.rpow_add h0]; congr 1; ring
      rw [e1]
      gcongr
      exact ht.1.le
    · positivity
  have hGt : Measurable fun t => ∫⁻ y, g y t ^ p := (hg.pow_const p).lintegral_prod_left'
  have hVz : ∀ t, Measurable fun z : Fin k → ℝ => ENNReal.ofReal (V t (len z)) := by
    intro t
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.mul (Measurable.ite (measurableSet_lt measurable_const
      PLaplace.continuous_len.measurable) (PLaplace.continuous_len.measurable.pow_const _)
      measurable_const))
  have htail : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (V t (len z)) = ENNReal.ofReal (Ct * (2 ^ α / α)) := by
    intro t ht
    have e : ∀ z : Fin k → ℝ, ENNReal.ofReal (V t (len z)) = ENNReal.ofReal (t ^ α) *
        ENNReal.ofReal ((Ioi (t / 2)).indicator (fun r : ℝ => r ^ (-((k : ℝ) + α))) (len z)) := by
      intro z
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
      simp only [hV, Set.indicator_apply, Set.mem_Ioi]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, DT8_tail hk hα0 (half_pos ht.1),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ← hCt]
    congr 1
    have key : t ^ α * (t / 2) ^ (-α) = 2 ^ α := by
      rw [Real.rpow_neg (by linarith [ht.1]), Real.div_rpow ht.1.le (by norm_num)]
      have : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht.1 α).ne'
      field_simp
    calc t ^ α * (Ct * ((t / 2) ^ (-α) / α)) = Ct * ((t ^ α * (t / 2) ^ (-α)) / α) := by ring
      _ = _ := by rw [key]
  calc ∫⁻ y, ∫⁻ y', DT8_TB k p g y y' = ∫⁻ y, ∫⁻ z, DT8_TB k p g y (y + z) := by
        congr 1; funext y
        exact (lintegral_add_left_eq_self (fun y' => DT8_TB k p g y y') y).symm
    _ ≤ ∫⁻ y, ∫⁻ z, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ∫⁻ s in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (V t (len z)) * g (y + s • z) t ^ p := by
        gcongr with y z
        exact hpt y z
    _ = ∫⁻ z, ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ∫⁻ s in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (V t (len z)) * g (y + s • z) t ^ p := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (DT8_X_meas (α := α) hg
          (Y := fun ω : (((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) × ℝ => ω.1.1.1)
          (Z := fun ω => ω.1.1.2) (T := fun ω => ω.1.2) (S := fun ω => ω.2)
          measurable_fst.fst.fst measurable_fst.fst.snd measurable_fst.snd
          measurable_snd).lintegral_prod_right'.lintegral_prod_right'
    _ = ∫⁻ z, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ∫⁻ y, ∫⁻ s in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (V t (len z)) * g (y + s • z) t ^ p := by
        congr 1; funext z
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (DT8_X_meas (α := α) hg (Y := fun ω : ((Fin k → ℝ) × ℝ) × ℝ => ω.1.1)
          (Z := fun _ => z) (T := fun ω => ω.1.2) (S := fun ω => ω.2)
          measurable_fst.fst measurable_const measurable_fst.snd
          measurable_snd).lintegral_prod_right'
    _ = ∫⁻ z, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ y,
          ENNReal.ofReal (V t (len z)) * g (y + s • z) t ^ p := by
        congr 1; funext z; congr 1; funext t
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact DT8_X_meas (α := α) hg (Y := fun ω : (Fin k → ℝ) × ℝ => ω.1)
          (Z := fun _ => z) (T := fun _ => t) (S := fun ω => ω.2)
          measurable_fst measurable_const measurable_const measurable_snd
    _ = ∫⁻ z, ∫⁻ t in Ioo (0 : ℝ) (1 / 2),
          ENNReal.ofReal (V t (len z)) * ∫⁻ y, g y t ^ p := by
        congr 1; funext z; congr 1; funext t
        have e : ∀ s : ℝ, ∫⁻ y, ENNReal.ofReal (V t (len z)) * g (y + s • z) t ^ p =
            ENNReal.ofReal (V t (len z)) * ∫⁻ y, g y t ^ p := by
          intro s
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_add_right_eq_self (fun y => g y t ^ p) (s • z)
        simp_rw [e]
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    _ = ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ∫⁻ z,
          ENNReal.ofReal (V t (len z)) * ∫⁻ y, g y t ^ p := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        refine Measurable.mul ?_ (hGt.comp measurable_snd)
        refine ENNReal.measurable_ofReal.comp ?_
        exact (measurable_snd.pow_const α).mul (Measurable.ite
          (measurableSet_lt (measurable_snd.div_const 2)
            (PLaplace.continuous_len.measurable.comp measurable_fst))
          ((PLaplace.continuous_len.measurable.comp measurable_fst).pow_const _) measurable_const)
    _ = ∫⁻ t in Ioo (0 : ℝ) (1 / 2), (∫⁻ z, ENNReal.ofReal (V t (len z))) *
          ∫⁻ y, g y t ^ p := by
        congr 1; funext t
        exact lintegral_mul_const _ (hVz t)
    _ = ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (Ct * (2 ^ α / α)) *
          ∫⁻ y, g y t ^ p := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [htail t ht]
    _ = ENNReal.ofReal (Ct * (2 ^ α / α)) * ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) (1 / 2), g y t ^ p := by
        rw [lintegral_const_mul _ hGt]
        congr 1
        exact lintegral_lintegral_swap ((hg.comp measurable_swap).pow_const p).aemeasurable
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono fun y =>
        lintegral_mono_set (Ioo_subset_Ioo le_rfl (by norm_num)))

/-- The flat estimate: the near part of the Slobodeckij integral on the face is controlled by
the `p`-th power integral of the segment majorant `g`. -/
theorem DT8_flat {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (D : Set (Fin k → ℝ)) (v : (Fin k → ℝ) → ℝ → ℝ)
      (g : (Fin k → ℝ) → ℝ → ℝ≥0∞), MeasurableSet D → Measurable (Function.uncurry g) →
      (∀ y ∈ D, ∀ t ∈ Ioo (0 : ℝ) 1, ‖v y t - v y 0‖ₑ ≤ ∫⁻ τ in Ioo 0 t, g y τ) →
      (∀ y ∈ D, ∀ y' ∈ D, ∀ t ∈ Ioo (0 : ℝ) 1, ‖v y' t - v y t‖ₑ ≤
        ENNReal.ofReal (len (y' - y)) * ∫⁻ s in Ioo (0 : ℝ) 1, g (y + s • (y' - y)) t) →
      ∫⁻ y in D, ∫⁻ y' in D, (if len (y' - y) < 1 / 4 then
          ENNReal.ofReal (|v y 0 - v y' 0| ^ p / len (y' - y) ^ ((k : ℝ) - 1 + p)) else 0) ≤
        C * ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) 1, g y t ^ p := by
  obtain ⟨CA, hCA, hA⟩ := DT8_flat_A hk hp
  obtain ⟨CB, hCB, hB⟩ := DT8_flat_B hk hp
  have h4 : (4 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  refine ⟨4 ^ (p - 1) * (CA + CA + CB), ENNReal.mul_ne_top h4
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hCA, hCA⟩, hCB⟩),
    fun D v g hD hg hV hH => ?_⟩
  have hq : 0 < (k : ℝ) - 1 + p := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpt : ∀ y ∈ D, ∀ y' ∈ D, (if len (y' - y) < 1 / 4 then
      ENNReal.ofReal (|v y 0 - v y' 0| ^ p / len (y' - y) ^ ((k : ℝ) - 1 + p)) else 0) ≤
      4 ^ (p - 1) * (DT8_TA k p g y y' + DT8_TA k p g y' y + DT8_TB k p g y y') := by
    intro y hy y' hy'
    split_ifs with h1
    · rcases (PLaplace.len_nonneg (y' - y)).lt_or_eq with h0 | h0
      · have hs : len (y - y') = len (y' - y) := len_sub_comm _ _
        refine (DT8_flat_pt hp hg hV hH hy hy' rfl h0 h1).trans (le_of_eq ?_)
        simp only [DT8_TA, DT8_TB, hs, h0, h1, and_self, ↓reduceIte]
        ring
      · rw [← h0, Real.zero_rpow hq.ne', div_zero, ENNReal.ofReal_zero]
        positivity
    · positivity
  have hTA := DT8_TA_meas (p := p) hg
  have hTA1 : ∀ y, Measurable fun y' => DT8_TA k p g y y' := fun y =>
    hTA.comp (measurable_const.prodMk measurable_id)
  have hTA2 : ∀ y, Measurable fun y' => DT8_TA k p g y' y := fun y =>
    hTA.comp (measurable_id.prodMk measurable_const)
  have hO1 : Measurable fun y => ∫⁻ y' in D, DT8_TA k p g y y' := hTA.lintegral_prod_right'
  have hO2 : Measurable fun y => ∫⁻ y' in D, DT8_TA k p g y' y :=
    (hTA.comp measurable_swap).lintegral_prod_right'
  have hfull : ∀ F : (Fin k → ℝ) → (Fin k → ℝ) → ℝ≥0∞,
      ∫⁻ y in D, ∫⁻ y' in D, F y y' ≤ ∫⁻ y, ∫⁻ y', F y y' := fun F =>
    lintegral_mono' Measure.restrict_le_self fun y =>
      lintegral_mono' Measure.restrict_le_self le_rfl
  calc ∫⁻ y in D, ∫⁻ y' in D, (if len (y' - y) < 1 / 4 then
          ENNReal.ofReal (|v y 0 - v y' 0| ^ p / len (y' - y) ^ ((k : ℝ) - 1 + p)) else 0)
      ≤ ∫⁻ y in D, ∫⁻ y' in D,
          4 ^ (p - 1) * (DT8_TA k p g y y' + DT8_TA k p g y' y + DT8_TB k p g y y') := by
        refine setLIntegral_mono' hD fun y hy => setLIntegral_mono' hD fun y' hy' => ?_
        exact hpt y hy y' hy'
    _ = 4 ^ (p - 1) * ((∫⁻ y in D, ∫⁻ y' in D, DT8_TA k p g y y') +
          (∫⁻ y in D, ∫⁻ y' in D, DT8_TA k p g y' y) +
          ∫⁻ y in D, ∫⁻ y' in D, DT8_TB k p g y y') := by
        have e : ∀ y, ∫⁻ y' in D, 4 ^ (p - 1) *
            (DT8_TA k p g y y' + DT8_TA k p g y' y + DT8_TB k p g y y') =
            4 ^ (p - 1) * ((∫⁻ y' in D, DT8_TA k p g y y') +
              (∫⁻ y' in D, DT8_TA k p g y' y) + ∫⁻ y' in D, DT8_TB k p g y y') := by
          intro y
          rw [lintegral_const_mul' _ _ h4,
            lintegral_add_left (f := fun y' => DT8_TA k p g y y' + DT8_TA k p g y' y)
              ((hTA1 y).add (hTA2 y)), lintegral_add_left (hTA1 y)]
        simp_rw [e]
        rw [lintegral_const_mul' _ _ h4,
          lintegral_add_left (f := fun y => (∫⁻ y' in D, DT8_TA k p g y y') +
            ∫⁻ y' in D, DT8_TA k p g y' y) (hO1.add hO2), lintegral_add_left hO1]
    _ ≤ 4 ^ (p - 1) * (CA * (∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) 1, g y τ ^ p) +
          CA * (∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) 1, g y τ ^ p) +
          CB * ∫⁻ y, ∫⁻ τ in Ioo (0 : ℝ) 1, g y τ ^ p) := by
        gcongr
        · exact (hfull _).trans (hA g hg)
        · rw [lintegral_lintegral_swap (f := fun y y' => DT8_TA k p g y' y)
            (hTA.comp measurable_swap).aemeasurable]
          exact (hfull _).trans (hA g hg)
        · exact (hfull _).trans (hB g hg)
    _ = _ := by ring

end PLaplace
