/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

meta import LeanPool.TrilinearHilbertTransform.Auto.ProofTools -- shake: keep

public import LeanPool.TrilinearHilbertTransform.Auto.Sec112bFiniteBaseDataPairs.Setup

/-!
# Pair control for the replaced tuple

The replaced tuple on one cell, its pair estimates, and the local bounds for its basic side.
-/

@[expose] public section

section
namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

/-! ### Pair control for the replaced tuple -/

/-- Residual smallness against an `L^q` input of size at most `C`. -/
theorem FormSmall.apply_pair_Lq {a₀ r : ℝ} {w : ℝ × ℝ → ℂ} {p p' : Fin 4} (hpp : p ≠ p') {q : ℝ}
    {R : ℝ → ℂ} {η : ℝ}
    (h : FormSmall a₀ r w p q R η) (hR : Measurable R) {V : ℝ → ℂ} (hV : Measurable V) {C : ℝ}
    (hC : 0 < C) (hVq : eLpNorm V (ENNReal.ofReal q) (normalizedIntervalMeasure a₀ r) ≤
      ENNReal.ofReal C) {z : Fin 4 → ℝ → ℂ} (hz : ∀ l, Measurable (z l))
    (hz2 : ∀ l, l ≠ p → l ≠ p' → eLpNorm (z l) 2 (normalizedIntervalMeasure a₀ r) ≤ 1) :
    ‖localProgressionForm r w (slotPair z p p' R V)‖ ≤ C * η := by
  have hV' : Measurable ((C⁻¹ : ℂ) • V) := hV.const_smul _
  have hVq' : eLpNorm ((C⁻¹ : ℂ) • V) (ENNReal.ofReal q) (normalizedIntervalMeasure a₀ r) ≤ 1 := by
    rw [eLpNorm_const_smul]
    calc ‖((C : ℂ))⁻¹‖ₑ * eLpNorm V (ENNReal.ofReal q) (normalizedIntervalMeasure a₀ r)
        ≤ ENNReal.ofReal C⁻¹ * ENNReal.ofReal C := by
          gcongr
          rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), inv_mul_cancel₀ hC.ne',
            ENNReal.ofReal_one]
  have h1 := h.apply_pair hpp hR hV' hVq' hz hz2
  have he : V = (C : ℂ) • ((C⁻¹ : ℂ) • V) := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hC.ne'), one_smul]
  rw [he, slotPair_const_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left h1 hC.le

/-- The data of the replaced tuple at one cell (blueprint prop:base, eq:Y and proof lines
1641-1642): low arguments bounded by `S`, high arguments `X_e = f_e - g_e` and their
replacements `Y_e = P_e - g_e` with `d_{e,I}(f_e - P_e) ≤ δ_e`. -/
structure YCell (κ : LocalKernelClass) where
  /-- Left endpoint of the cell in the tuple-replacement estimate. -/
  a₀ : ℝ
  /-- Positive length of the cell in the tuple-replacement estimate. -/
  r : ℝ
  /-- Admissible kernel used by the tuple-replacement local form. -/
  w : ℝ × ℝ → ℂ
  /-- Integrability exponent of the normalized original inputs. -/
  q : ℝ
  /-- First low slot, whose input is uniformly bounded. -/
  i : Fin 4
  /-- Second low slot, distinct from the first low slot. -/
  j : Fin 4
  /-- First high slot, replaced using the approximation `Pa`. -/
  a : Fin 4
  /-- Second high slot, replaced using the approximation `Pb`. -/
  b : Fin 4
  /-- Tuple before replacement, with high entries represented as residuals. -/
  X : Fin 4 → ℝ → ℂ
  /-- Original normalized input functions in the high-slot residuals. -/
  f : Fin 4 → ℝ → ℂ
  /-- Projected approximations subtracted from the original inputs. -/
  g : Fin 4 → ℝ → ℂ
  /-- Accurate approximation replacing the first high-slot input. -/
  Pa : ℝ → ℂ
  /-- Accurate approximation replacing the second high-slot input. -/
  Pb : ℝ → ℂ
  /-- Uniform norm bound for the low inputs and the subtracted projections. -/
  S : ℝ
  /-- Uniform norm bound for the first accurate high-slot approximation. -/
  Sa : ℝ
  /-- Uniform norm bound for the second accurate high-slot approximation. -/
  Sb : ℝ
  /-- Pair-smallness threshold for distinct entries of the original tuple. -/
  η₀ : ℝ
  /-- Residual-smallness tolerance for the first high-slot replacement. -/
  δa : ℝ
  /-- Residual-smallness tolerance for the second high-slot replacement. -/
  δb : ℝ
  r_pos : 0 < r
  adm : IsAdmissibleLocalKernel κ a₀ r w
  two_le_q : 2 ≤ q
  hij : i ≠ j
  hia : i ≠ a
  hib : i ≠ b
  hja : j ≠ a
  hjb : j ≠ b
  hab : a ≠ b
  X_meas : ∀ l, Measurable (X l)
  low_bound : ∀ y, ‖X i y‖ ≤ S ∧ ‖X j y‖ ≤ S
  f_meas : ∀ l, Measurable (f l)
  f_norm : ∀ l, eLpNorm (f l) (ENNReal.ofReal q) (normalizedIntervalMeasure a₀ r) ≤ 1
  g_meas : ∀ l, Measurable (g l)
  g_bound : ∀ y, ‖g a y‖ ≤ S ∧ ‖g b y‖ ≤ S
  Xa : X a = f a - g a
  Xb : X b = f b - g b
  Pa_meas : Measurable Pa
  Pb_meas : Measurable Pb
  Pa_bound : ∀ y, ‖Pa y‖ ≤ Sa
  Pb_bound : ∀ y, ‖Pb y‖ ≤ Sb
  S_pos : 0 < S
  Sa_pos : 0 < Sa
  δa_nonneg : 0 ≤ δa
  δb_nonneg : 0 ≤ δb
  small_a : FormSmall a₀ r w a q (f a - Pa) δa
  small_b : FormSmall a₀ r w b q (f b - Pb) δb
  pairs : ∀ s s', s ≠ s' → PairSmall a₀ r w s s' (X s) (X s') η₀

namespace YCell
variable {κ : LocalKernelClass} (C : YCell κ)

/-- The normalized measure of the cell. -/
noncomputable abbrev μ : Measure ℝ := normalizedIntervalMeasure C.a₀ C.r

/-- The local form. -/
noncomputable abbrev H (F : Fin 4 → ℝ → ℂ) : ℂ := localProgressionForm C.r C.w F

open scoped Classical in
/-- The replaced tuple `Y` (blueprint eq:Y). -/
noncomputable def Y (l : Fin 4) : ℝ → ℂ :=
  if l = C.a then C.Pa - C.g C.a else if l = C.b then C.Pb - C.g C.b else C.X l

/-- The residual of a high argument. -/
noncomputable def Rres (l : Fin 4) : ℝ → ℂ := if l = C.a then C.f C.a - C.Pa else C.f C.b - C.Pb

theorem Y_a : C.Y C.a = C.X C.a - C.Rres C.a := by
  funext y; simp [Y, Rres, C.Xa]

theorem Y_b : C.Y C.b = C.X C.b - C.Rres C.b := by
  funext y; simp [Y, Rres, C.Xb, Ne.symm C.hab]

theorem Y_low {l : Fin 4} (ha : l ≠ C.a) (hb : l ≠ C.b) : C.Y l = C.X l := by
  simp [Y, ha, hb]

theorem f_L2 (l : Fin 4) : FinL2 C.a₀ C.r (C.f l) := by
  have : IsProbabilityMeasure C.μ := normalizedIntervalMeasure_probability C.a₀ C.r_pos
  refine ⟨C.f_meas l, ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans (eLpNorm_le_eLpNorm_of_exponent_le ?_) (C.f_norm l))⟩
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal C.two_le_q

theorem low_L2 {l : Fin 4} (hl : l = C.i ∨ l = C.j) : FinL2 C.a₀ C.r (C.X l) := by
  rcases hl with rfl | rfl
  · exact FinL2.of_bound C.r_pos (C.X_meas _) fun y => (C.low_bound y).1
  · exact FinL2.of_bound C.r_pos (C.X_meas _) fun y => (C.low_bound y).2

theorem high_L2 {l : Fin 4} (hl : l = C.a ∨ l = C.b) : FinL2 C.a₀ C.r (C.X l) := by
  rcases hl with rfl | rfl
  · rw [C.Xa]; exact (C.f_L2 _).sub (FinL2.of_bound C.r_pos (C.g_meas _) fun y => (C.g_bound y).1)
  · rw [C.Xb]; exact (C.f_L2 _).sub (FinL2.of_bound C.r_pos (C.g_meas _) fun y => (C.g_bound y).2)

theorem R_L2 {l : Fin 4} (hl : l = C.a ∨ l = C.b) : FinL2 C.a₀ C.r (C.Rres l) := by
  rcases hl with rfl | rfl
  · simp only [Rres, ↓reduceIte]
    exact (C.f_L2 _).sub (FinL2.of_bound C.r_pos C.Pa_meas C.Pa_bound)
  · simp only [Rres, Ne.symm C.hab, ↓reduceIte]
    exact (C.f_L2 _).sub (FinL2.of_bound C.r_pos C.Pb_meas C.Pb_bound)

theorem R_small {l : Fin 4} (hl : l = C.a ∨ l = C.b) :
    FormSmall C.a₀ C.r C.w l C.q (C.Rres l) (if l = C.a then C.δa else C.δb) ∧
      Measurable (C.Rres l) := by
  rcases hl with rfl | rfl
  · simp only [Rres, ↓reduceIte]
    exact ⟨C.small_a, (C.f_meas _).sub C.Pa_meas⟩
  · simp only [Rres, Ne.symm C.hab, ↓reduceIte]
    exact ⟨C.small_b, (C.f_meas _).sub C.Pb_meas⟩

theorem high_Lq {l : Fin 4} (hl : l = C.a ∨ l = C.b) :
    eLpNorm (C.X l) (ENNReal.ofReal C.q) C.μ ≤ ENNReal.ofReal (1 + C.S) := by
  have : IsProbabilityMeasure C.μ := normalizedIntervalMeasure_probability C.a₀ C.r_pos
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal C.q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [C.two_le_q])
  have hg : ∀ {g : ℝ → ℂ}, Measurable g → (∀ y, ‖g y‖ ≤ C.S) →
      eLpNorm g (ENNReal.ofReal C.q) C.μ ≤ ENNReal.ofReal C.S := fun hgm hgb =>
    (eLpNorm_le_of_ae_bound hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall hgb)).trans (by simp)
  have key : ∀ {fl gl : ℝ → ℂ}, eLpNorm fl (ENNReal.ofReal C.q) C.μ ≤ 1 →
      eLpNorm gl (ENNReal.ofReal C.q) C.μ ≤ ENNReal.ofReal C.S →
      eLpNorm (fl - gl) (ENNReal.ofReal C.q) C.μ ≤ ENNReal.ofReal (1 + C.S) := by
    intro fl gl h1 h2
    refine (eLpNorm_sub_le hq1).trans ?_
    rw [ENNReal.ofReal_add zero_le_one C.S_pos.le, ENNReal.ofReal_one]
    exact add_le_add h1 h2
  rcases hl with rfl | rfl
  · rw [C.Xa]; exact key (C.f_norm _) (hg (C.g_meas _) fun y => (C.g_bound y).1)
  · rw [C.Xb]; exact key (C.f_norm _) (hg (C.g_meas _) fun y => (C.g_bound y).2)

end YCell

/-! ### Local sizes, the basic side and the two-`U` term -/

/-- Scaling one spectator slot of a local form. -/
theorem localProgressionForm_scale_slot (r : ℝ) (w : ℝ × ℝ → ℂ) (F : Fin 4 → ℝ → ℂ) (l : Fin 4)
    (c : ℂ) : localProgressionForm r w (Function.update F l (c • F l)) =
      c * localProgressionForm r w F := by
  rw [localProgressionForm_update_const_smul, Function.update_eq_self]

/-- A pair estimate against spectators of arbitrary normalized `L²` size:
`|H(X, Y, z_a, z_b)| ≤ η ‖z_a‖ ‖z_b‖`. -/
theorem PairSmall.le_mul {a₀ r : ℝ} {w : ℝ × ℝ → ℂ} {p p' : Fin 4}
    (hpp : p ≠ p') {X Y : ℝ → ℂ} {η : ℝ}
    (h : PairSmall a₀ r w p p' X Y η) {F : Fin 4 → ℝ → ℂ} (hF : ∀ l, Measurable (F l))
    {a b : Fin 4} (hab : a ≠ b) (hap : a ≠ p) (hap' : a ≠ p') (hbp : b ≠ p) (hbp' : b ≠ p')
    {ca cb : ℝ} (hca : 0 < ca) (hcb : 0 < cb)
    (hFa : eLpNorm (F a) 2 (normalizedIntervalMeasure a₀ r) ≤ ENNReal.ofReal ca)
    (hFb : eLpNorm (F b) 2 (normalizedIntervalMeasure a₀ r) ≤ ENNReal.ofReal cb) :
    ‖localProgressionForm r w (slotPair F p p' X Y)‖ ≤ ca * cb * η := by
  have! hcov := fin_four_cover hpp (Ne.symm hap) (Ne.symm hbp) (Ne.symm hap') (Ne.symm hbp') hab
  set z : Fin 4 → ℝ → ℂ := fun l =>
    if l = a then ((ca : ℂ)⁻¹) • F a else if l = b then ((cb : ℂ)⁻¹) • F b else F l with hz
  have! hca0 : (ca : ℂ) ≠ 0 := by exact_mod_cast hca.ne'
  have! hcb0 : (cb : ℂ) ≠ 0 := by exact_mod_cast hcb.ne'
  have! hzm : ∀ l, Measurable (z l) := by
    intro l; simp only [hz]; split_ifs
    · exact (hF a).const_smul _
    · exact (hF b).const_smul _
    · exact hF l
  have! hscale : ∀ {c : ℝ}, 0 < c → ∀ {g : ℝ → ℂ},
      eLpNorm g 2 (normalizedIntervalMeasure a₀ r) ≤ ENNReal.ofReal c →
      eLpNorm (((c : ℂ)⁻¹) • g) 2 (normalizedIntervalMeasure a₀ r) ≤ 1 := by
    intro c hc g hg
    rw [eLpNorm_const_smul]
    calc ‖((c : ℂ))⁻¹‖ₑ * eLpNorm g 2 (normalizedIntervalMeasure a₀ r)
        ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal c := by
          gcongr
          rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
            ENNReal.ofReal_one]
  have! hz2 : ∀ l, l ≠ p → l ≠ p' → eLpNorm (z l) 2 (normalizedIntervalMeasure a₀ r) ≤ 1 := by
    intro l h1 h2
    rcases hcov l with rfl | rfl | rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    · simp only [hz, ↓reduceIte]; exact hscale hca hFa
    · simp only [hz, hab.symm, ↓reduceIte]; exact hscale hcb hFb
  have! hsmall := h z hzm hz2
  set Gz := slotPair z p p' X Y
  have! he : slotPair F p p' X Y = Function.update (Function.update Gz a ((ca : ℂ) • Gz a)) b
      ((cb : ℂ) • (Function.update Gz a ((ca : ℂ) • Gz a)) b) := by
    funext l
    have! hGa : Gz a = z a := slotPair_other hap hap' X Y
    have! hGb : Gz b = z b := slotPair_other hbp hbp' X Y
    rcases hcov l with rfl | rfl | rfl | rfl
    · simp [Gz, slotPair_left hpp, Function.update_of_ne hap.symm, Function.update_of_ne hbp.symm]
    · simp [Gz, slotPair_right, Function.update_of_ne hap'.symm, Function.update_of_ne hbp'.symm]
    · rw [Function.update_of_ne hab, Function.update_self, hGa, hz]
      simp only [↓reduceIte, smul_smul, mul_inv_cancel₀ hca0, one_smul]
      exact slotPair_other hap hap' X Y
    · rw [Function.update_self, Function.update_of_ne hab.symm, hGb, hz]
      simp only [hab.symm, ↓reduceIte, smul_smul, mul_inv_cancel₀ hcb0, one_smul]
      exact slotPair_other hbp hbp' X Y
  rw [he, localProgressionForm_scale_slot, localProgressionForm_scale_slot, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hca,
    abs_of_pos hcb]
  have : 0 ≤ ca * cb := by positivity
  nlinarith [norm_nonneg (localProgressionForm r w Gz)]

/-- The pair estimate with the spectators' exact normalized sizes. -/
theorem PairSmall.le_norm_mul {a₀ r : ℝ} {w : ℝ × ℝ → ℂ} {p p' : Fin 4}
    (hpp : p ≠ p') {X Y : ℝ → ℂ} {η : ℝ} (hη : 0 ≤ η)
    (h : PairSmall a₀ r w p p' X Y η) {F : Fin 4 → ℝ → ℂ} (hF : ∀ l, Measurable (F l))
    {a b : Fin 4} (hab : a ≠ b) (hap : a ≠ p) (hap' : a ≠ p') (hbp : b ≠ p) (hbp' : b ≠ p')
    (hfa : eLpNorm (F a) 2 (normalizedIntervalMeasure a₀ r) ≠ ⊤)
    (hfb : eLpNorm (F b) 2 (normalizedIntervalMeasure a₀ r) ≠ ⊤) :
    ‖localProgressionForm r w (slotPair F p p' X Y)‖ ≤
      (eLpNorm (F a) 2 (normalizedIntervalMeasure a₀ r)).toReal *
        (eLpNorm (F b) 2 (normalizedIntervalMeasure a₀ r)).toReal * η := by
  set na := (eLpNorm (F a) 2 (normalizedIntervalMeasure a₀ r)).toReal
  set nb := (eLpNorm (F b) 2 (normalizedIntervalMeasure a₀ r)).toReal
  have hna : 0 ≤ na := ENNReal.toReal_nonneg
  have hnb : 0 ≤ nb := ENNReal.toReal_nonneg
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set! t := min 1 (ε / (2 * ((na + nb + 1) * (η + 1))))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hbound := h.le_mul hpp hF hab hap hap' hbp hbp' (ca := na + t) (cb := nb + t)
    (by linarith) (by linarith)
    (by rw [← ENNReal.ofReal_toReal hfa]; exact ENNReal.ofReal_le_ofReal (by linarith))
    (by rw [← ENNReal.ofReal_toReal hfb]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have hte : t * ((na + nb + 1) * (η + 1)) ≤ ε / 2 := by
    have := min_le_right 1 (ε / (2 * ((na + nb + 1) * (η + 1))))
    calc t * ((na + nb + 1) * (η + 1)) ≤ ε / (2 * ((na + nb + 1) * (η + 1))) *
          ((na + nb + 1) * (η + 1)) := by gcongr
      _ = ε / 2 := by field_simp
  have : (na + t) * (nb + t) * η ≤ na * nb * η + t * ((na + nb + 1) * (η + 1)) := by
    have : t * t ≤ t := by nlinarith
    nlinarith [mul_nonneg hna hη, mul_nonneg hnb hη]
  calc _ ≤ (na + t) * (nb + t) * η := hbound
    _ ≤ na * nb * η + t * ((na + nb + 1) * (η + 1)) := this
    _ ≤ na * nb * η + ε / 2 := by linarith
    _ < na * nb * η + ε := by linarith

end TrilinearHT.Auto

end
