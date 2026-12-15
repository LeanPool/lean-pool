/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Riemann
public import LeanPool.DeBruijnNewman.KernelIBP

/-!
# Riemann's identity, part 2 (milestone A3)

The Mellin side and the assembly: `Λ₀(s) = 8 ∫₀^∞ q(u) cos(zu) du` for `s = (1 + iz)/2`, and
hence `H_0(z) = ξ(s)/8`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology HurwitzZeta

noncomputable section

namespace DBN

lemma ofReal_exp_cpow (x : ℝ) (y : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ y = cexp (x * y) := by
  rw [ofReal_exp, cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
  · simpa using Real.pi_pos
  · simpa using Real.pi_pos.le

/-- Mathlib's `f_modif` for the theta function, made explicit. -/
lemma fmodif_apply (x : ℝ) : (hurwitzEvenFEPair 0).f_modif x =
    (Ioi 1).indicator (fun t : ℝ ↦ ((evenKernel 0 t : ℝ) : ℂ) - 1) x +
    (Ioo 0 1).indicator
      (fun t : ℝ ↦ ((evenKernel 0 t : ℝ) : ℂ) - ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) x := by
  simp [WeakFEPair.f_modif, hurwitzEvenFEPair]

/-- The part of `f_modif` on `(1, ∞)`, in terms of `ψ`. -/
def fA (t : ℝ) : ℂ := (Ioi 1).indicator (fun t : ℝ ↦ ((2 * ψ t : ℝ) : ℂ)) t

/-- The part of `f_modif` on `(0, 1)`, in terms of `ψ`. -/
def fB (t : ℝ) : ℂ :=
  (Ioo 0 1).indicator (fun t : ℝ ↦ ((2 * t ^ (-(1 / 2 : ℝ)) * ψ (1 / t) : ℝ) : ℂ)) t

lemma fmodif_eq (x : ℝ) : (hurwitzEvenFEPair 0).f_modif x = fA x + fB x := by
  rw [fmodif_apply, fA, fB]
  congr! 1
  · refine congrFun (Set.indicator_congr (fun t ht ↦ ?_)) x
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [evenKernel_zero_eq ht0]
    push_cast
    ring
  · refine congrFun (Set.indicator_congr (fun t ht ↦ ?_)) x
    have ht0 : (0 : ℝ) < t := ht.1
    have hfe := evenKernel_functional_equation 0 t
    rw [← evenKernel_eq_cosKernel_of_zero, evenKernel_zero_eq (one_div_pos.mpr ht0)] at hfe
    rw [hfe, Real.rpow_neg ht0.le, ← one_div]
    push_cast
    ring

lemma mellinConvergent_fmodif (w : ℂ) : MellinConvergent (hurwitzEvenFEPair 0).f_modif w :=
  ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin w).1

lemma smul_fA_eq (w : ℂ) (t : ℝ) : (t : ℂ) ^ (w - 1) • fA t =
    (Ioi 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) • (hurwitzEvenFEPair 0).f_modif t) t := by
  by_cases ht : t ∈ Ioi 1
  · rw [Set.indicator_of_mem ht, fmodif_eq]
    have : fB t = 0 := Set.indicator_of_notMem (fun h ↦ by
      have := h.2; have := ht.out; linarith) _
    rw [this, add_zero]
  · rw [Set.indicator_of_notMem ht, fA, Set.indicator_of_notMem ht, smul_zero]

lemma smul_fB_eq (w : ℂ) (t : ℝ) : (t : ℂ) ^ (w - 1) • fB t =
    (Ioo 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) • (hurwitzEvenFEPair 0).f_modif t) t := by
  by_cases ht : t ∈ Ioo 0 1
  · rw [Set.indicator_of_mem ht, fmodif_eq]
    have : fA t = 0 := Set.indicator_of_notMem (fun h ↦ by
      have := h.out; have := ht.2; linarith) _
    rw [this, zero_add]
  · rw [Set.indicator_of_notMem ht, fB, Set.indicator_of_notMem ht, smul_zero]

lemma mellin_fmodif_split (w : ℂ) :
    mellin (hurwitzEvenFEPair 0).f_modif w = mellin fA w + mellin fB w := by
  have hc := mellinConvergent_fmodif w
  have hA : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) • fA t) (Ioi 0) := by
    have := hc.indicator (measurableSet_Ioi (a := (1 : ℝ)))
    exact this.congr_fun (fun t _ ↦ (smul_fA_eq w t).symm) measurableSet_Ioi
  have hB : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) • fB t) (Ioi 0) := by
    have := hc.indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    exact this.congr_fun (fun t _ ↦ (smul_fB_eq w t).symm) measurableSet_Ioi
  rw [mellin, mellin, mellin, ← integral_add hA hB]
  congr! 1
  funext t
  rw [fmodif_eq, smul_add]

/-- Part `A`: an integral over `(1, ∞)`. -/
lemma mellin_fA (w : ℂ) :
    mellin fA w = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (w - 1) * ((2 * ψ t : ℝ) : ℂ) := by
  rw [mellin]
  have : (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) • fA t) =
      (Ioi 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * ((2 * ψ t : ℝ) : ℂ)) := by
    funext t
    by_cases ht : t ∈ Ioi 1
    · rw [Set.indicator_of_mem ht, fA, Set.indicator_of_mem ht, smul_eq_mul]
    · rw [Set.indicator_of_notMem ht, fA, Set.indicator_of_notMem ht, smul_zero]
  rw [this, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one]

/-- Part `B`: by the inversion `t ↦ 1/t`, also an integral over `(1, ∞)`. -/
lemma mellin_fB (w : ℂ) : mellin fB w =
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-w - 1) * ((2 * t ^ (1 / 2 : ℝ) * ψ t : ℝ) : ℂ) := by
  have h := mellin_comp_inv fB (-w)
  rw [neg_neg] at h
  rw [← h, mellin]
  have : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (-w - 1) • fB t⁻¹ =
      (Ioi 1).indicator (fun t : ℝ ↦
        (t : ℂ) ^ (-w - 1) * ((2 * t ^ (1 / 2 : ℝ) * ψ t : ℝ) : ℂ)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    by_cases ht1 : t ∈ Ioi 1
    · have hmem : t⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_lt_one_of_one_lt₀ ht1⟩
      have e1 : (1 : ℝ) / t⁻¹ = t := by field_simp
      have e2 : t⁻¹ ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
        rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, neg_neg]
      rw [Set.indicator_of_mem ht1, fB, Set.indicator_of_mem hmem, smul_eq_mul, e1, e2]
    · have hnot : t⁻¹ ∉ Ioo (0 : ℝ) 1 := by
        rintro ⟨-, h2⟩
        exact ht1 ((inv_lt_one₀ ht0).mp h2)
      rw [Set.indicator_of_notMem ht1, fB, Set.indicator_of_notMem hnot, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi this, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right zero_le_one]

/-- The change of variables `t = e^{4u}` on `(1, ∞)`. -/
lemma integral_Ioi_one_eq (F : ℝ → ℂ) : ∫ t in Ioi (1 : ℝ), F t =
    4 * ∫ u in Ioi (0 : ℝ), ((Real.exp (4 * u) : ℝ) : ℂ) * F (Real.exp (4 * u)) := by
  have h1 := integral_comp_exp_Ioi F 0
  rw [Real.exp_zero] at h1
  have h2 := integral_comp_mul_left_Ioi (fun x ↦ Real.exp x • F (Real.exp x)) 0 four_pos
  rw [mul_zero] at h2
  rw [← h1]
  have h3 : ∫ x in Ioi (0 : ℝ), Real.exp x • F (Real.exp x) =
      (4 : ℝ) • ∫ u in Ioi (0 : ℝ), Real.exp (4 * u) • F (Real.exp (4 * u)) := by
    rw [h2, smul_smul, mul_inv_cancel₀ four_pos.ne', one_smul]
  rw [h3]
  simp only [Complex.real_smul]
  push_cast
  ring_nf

lemma ψ_exp (u : ℝ) : ψ (Real.exp (4 * u)) = Real.exp (-u) * q u := by
  rw [q_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma mellin_fA_eq (w : ℂ) :
    mellin fA w = 8 * ∫ u in Ioi (0 : ℝ), cexp ((4 * w - 1) * u) * (q u : ℂ) := by
  rw [mellin_fA, integral_Ioi_one_eq]
  have : ∀ u : ℝ, ((Real.exp (4 * u) : ℝ) : ℂ) *
      (((Real.exp (4 * u) : ℝ) : ℂ) ^ (w - 1) * ((2 * ψ (Real.exp (4 * u)) : ℝ) : ℂ)) =
      2 * (cexp ((4 * w - 1) * u) * (q u : ℂ)) := by
    intro u
    rw [ofReal_exp_cpow, ψ_exp]
    have e : cexp ((4 * w - 1) * u) =
        cexp ((4 * u : ℝ) : ℂ) * cexp (((4 * u : ℝ) : ℂ) * (w - 1)) * cexp ((-u : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr! 1
      push_cast
      ring
    rw [e]
    push_cast [Complex.ofReal_exp]
    ring
  simp_rw [this]
  rw [integral_const_mul]
  ring

lemma mellin_fB_eq (w : ℂ) :
    mellin fB w = 8 * ∫ u in Ioi (0 : ℝ), cexp ((1 - 4 * w) * u) * (q u : ℂ) := by
  rw [mellin_fB, integral_Ioi_one_eq]
  have : ∀ u : ℝ, ((Real.exp (4 * u) : ℝ) : ℂ) *
      (((Real.exp (4 * u) : ℝ) : ℂ) ^ (-w - 1) *
        ((2 * Real.exp (4 * u) ^ (1 / 2 : ℝ) * ψ (Real.exp (4 * u)) : ℝ) : ℂ)) =
      2 * (cexp ((1 - 4 * w) * u) * (q u : ℂ)) := by
    intro u
    have hr : Real.exp (4 * u) ^ (1 / 2 : ℝ) = Real.exp (2 * u) := by
      rw [← Real.exp_mul]
      ring_nf
    rw [ofReal_exp_cpow, ψ_exp, hr]
    have e : cexp ((1 - 4 * w) * u) =
        cexp ((4 * u : ℝ) : ℂ) * cexp (((4 * u : ℝ) : ℂ) * (-w - 1)) * cexp ((2 * u : ℝ) : ℂ) *
          cexp ((-u : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr! 1
      push_cast
      ring
    rw [e]
    push_cast [Complex.ofReal_exp]
    ring
  simp_rw [this]
  rw [integral_const_mul]
  ring

lemma integrableOn_cexp_mul_q (c : ℂ) :
    IntegrableOn (fun u : ℝ ↦ cexp (c * u) * (q u : ℂ)) (Ioi 0) := by
  refine (admissible_q.2 c.re).mono' ?_ ?_
  · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp continuous_q)).aestronglyMeasurable
  · filter_upwards with u
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have : (c * (u : ℂ)).re = c.re * u := by simp [Complex.mul_re]
    rw [this]

/-- **The Mellin side:** `Λ₀((1 + iz)/2) = 8 ∫₀^∞ q(u) cos(zu) du`. -/
theorem completedRiemannZeta₀_eq_cosT_q (z : ℂ) :
    completedRiemannZeta₀ ((1 + I * z) / 2) = 8 * cosT q z := by
  have hΛ : completedRiemannZeta₀ ((1 + I * z) / 2) =
      mellin (hurwitzEvenFEPair 0).f_modif ((1 + I * z) / 2 / 2) / 2 := rfl
  rw [hΛ, mellin_fmodif_split, mellin_fA_eq, mellin_fB_eq]
  have e1 : 4 * ((1 + I * z) / 2 / 2) - 1 = I * z := by ring
  have e2 : 1 - 4 * ((1 + I * z) / 2 / 2) = -(I * z) := by ring
  rw [e1, e2]
  have hcos : cosT q z = (1 / 2 : ℂ) * ((∫ u in Ioi (0 : ℝ), cexp ((I * z) * u) * (q u : ℂ)) +
      ∫ u in Ioi (0 : ℝ), cexp ((-(I * z)) * u) * (q u : ℂ)) := by
    rw [← integral_add (integrableOn_cexp_mul_q _) (integrableOn_cexp_mul_q _),
      ← integral_const_mul, cosT]
    congr! 1
    funext u
    rw [Complex.cos]
    have h1 : z * (u : ℂ) * I = (I * z) * u := by ring
    have h2 : -(z * (u : ℂ)) * I = (-(I * z)) * u := by ring
    rw [h1, h2]
    ring
  rw [hcos]
  ring

/-- **A3 (Riemann's identity):** `H_0(z) = ξ((1 + iz)/2)/8`. -/
theorem H_zero_eq_riemannXi (z : ℂ) : H 0 z = riemannXi ((1 + I * z) / 2) / 8 := by
  -- The `H_0` side: `8 H_0 = cosT (q'' − q) = 1/2 − (1 + z²) cosT q`.
  have hIBP := cosT_of_hasDerivAt_two admissible_q admissible_q₁ admissible_q₂ hasDerivAt_q
    hasDerivAt_q₁ z
  rw [q₁_zero] at hIBP
  have h8 : 8 * H 0 z = cosT q₂ z - cosT q z := by
    rw [cosT, cosT, ← integral_sub (integrableOn_cos_kernel admissible_q₂ z)
      (integrableOn_cos_kernel admissible_q z), H, ← integral_const_mul]
    congr! 1
    funext u
    have := q₂_sub_q u
    rw [show Real.exp (0 * u ^ 2) * Φ u = Φ u by simp]
    rw [← sub_mul, ← ofReal_sub, this]
    push_cast
    ring
  -- The `ξ` side.
  have hxi : riemannXi ((1 + I * z) / 2) = 1 / 2 - (1 + z ^ 2) * cosT q z := by
    rw [riemannXi, completedRiemannZeta₀_eq_cosT_q]
    have : (1 + I * z) / 2 * ((1 + I * z) / 2 - 1) / 2 * (8 * cosT q z) =
        -(1 + z ^ 2) * cosT q z := by
      ring_nf
      rw [I_sq]
      ring
    rw [this]
    ring
  rw [hxi]
  have : H 0 z = (cosT q₂ z - cosT q z) / 8 := by
    rw [← h8]
    ring
  rw [this, hIBP]
  push_cast
  ring

end DBN
