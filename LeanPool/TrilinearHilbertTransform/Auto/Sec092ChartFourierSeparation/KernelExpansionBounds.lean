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

public import LeanPool.TrilinearHilbertTransform.Auto.Sec092ChartFourierSeparation.SepOneAtomLattice

/-!
# Bounds for separated kernel expansions

Coordinate-line derivative estimates, integrable correlations, and Fourier truncation budgets.
-/

@[expose] public section

section
open scoped FourierTransform
namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform

theorem iteratedDeriv_comp_affine {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : ℕ)
    (L c t : ℝ) :
    iteratedDeriv m (fun s => φ (L * s + c)) t = L ^ m • iteratedDeriv m φ (L * t + c) := by
  have h := iteratedDeriv_comp_const_smul (n := m) (f := fun y => φ (y + c))
    ((hφ.comp (contDiff_id.add contDiff_const)).of_le (by simp)) L
  have h2 := congrFun h t
  rw [h2, iteratedDeriv_comp_add_const]

theorem contDiff_insertNth_line {d : ℕ} (i : Fin (d + 1)) (y : Fin d → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (Fin.insertNth i s y : Fin (d + 1) → ℝ)) := by
  apply contDiff_pi.mpr; intro k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
  · simp only [Fin.insertNth_apply_same]; exact contDiff_id
  · simp only [Fin.insertNth_apply_succAbove]; exact contDiff_const

/-- Coordinate-line derivatives of a cube periodization. -/
theorem cubePeriodization_line_le {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {R L : ℝ} (hL : 0 < L) (hRL : 4 * R ≤ L)
    (hsupp : ∀ w, F w ≠ 0 → ∀ l, |w l| ≤ R) (m : ℕ) {A : ℝ}
    (hA : ∀ (i : Fin (d + 1)) (x : Fin d → ℝ) (t : ℝ),
      ‖iteratedDeriv m (fun s => F (i.insertNth s x)) t‖ ≤ A)
    (i : Fin (d + 1)) (x : Fin d → ℝ) (t : ℝ) :
    ‖iteratedDeriv m (fun s => cubePeriodization F L (i.insertNth s x)) t‖ ≤
      4 ^ (d + 1) * (L ^ m * A) := by
  set x₀ : Fin (d + 1) → ℝ := Fin.insertNth i t x
  set B := chartLatticeBox (1 / 2) (-x₀)
  have hcont : Continuous (fun s : ℝ => (Fin.insertNth i s x : Fin (d + 1) → ℝ)) := by
    fun_prop
  have hev : (fun s => cubePeriodization F L (i.insertNth s x)) =ᶠ[nhds t]
      fun s => ∑ j ∈ B, F (L • (i.insertNth s x + fun l => (j l : ℝ))) :=
    (cubePeriodization_eventuallyEq F hL hRL hsupp x₀).comp_tendsto (hcont.tendsto t)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA i x 0)
  have hid (j : Fin (d + 1) → ℤ) (s : ℝ) :
      L • (i.insertNth s x + fun l => (j l : ℝ)) =
        i.insertNth (L * s + L * j i) (fun k => L * (x k + j (i.succAbove k))) := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    · simp [mul_add]
    · simp [mul_add]
  have hterm (j : Fin (d + 1) → ℤ) :
      ‖iteratedDeriv m (fun s => F (L • (i.insertNth s x + fun l => (j l : ℝ)))) t‖ ≤
        L ^ m * A := by
    simp_rw [hid j]
    have hφ : ContDiff ℝ (⊤ : ℕ∞)
        (fun s => F (i.insertNth s (fun k => L * (x k + j (i.succAbove k))))) :=
      hF.comp (contDiff_insertNth_line i _)
    rw [iteratedDeriv_comp_affine hφ, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (hA _ _ _) (by positivity)
  have hs (j : Fin (d + 1) → ℤ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun s => F (L • (i.insertNth s x + fun l => (j l : ℝ)))) := by
    simp_rw [hid j]
    exact hF.comp ((contDiff_insertNth_line i _).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))
  rw [hev.iteratedDeriv_eq m,
    iteratedDeriv_fun_sum (fun j _ => ((hs j).of_le (by simp)).contDiffAt)]
  calc _ ≤ ∑ j ∈ B, ‖iteratedDeriv m (fun s => F (L • (i.insertNth s x +
          fun l => (j l : ℝ)))) t‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ B, L ^ m * A := Finset.sum_le_sum fun j _ => hterm j
    _ = (B.card : ℝ) * (L ^ m * A) := by simp
    _ ≤ 4 ^ (d + 1) * (L ^ m * A) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := chartLatticeBox_card_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (-x₀)
        norm_num at this ⊢
        exact this

theorem integrable_correlation_norm {A B : ℝ → ℂ} (hA : Integrable A) (hB : Integrable B) :
    Integrable (fun s => ∫ y, ‖A y‖ * ‖B (y + s)‖) := by
  have hmp := measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) :=
    (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding
  have h0 : Integrable (fun z : ℝ × ℝ => ‖A z.1‖ * ‖B z.2‖) (volume.prod volume) :=
    hA.norm.mul_prod hB.norm
  have h1 : Integrable ((fun z : ℝ × ℝ => ‖A z.1‖ * ‖B z.2‖) ∘
      (fun z : ℝ × ℝ => (z.1, z.1 + z.2))) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr h0
  exact h1.integral_prod_right

theorem integral_progression_section {A B : ℝ → ℂ} (a b t : ℝ) :
    ∫ x, A (x + a * t) * B (x + b * t) = ∫ y, A y * B (y + (b - a) * t) := by
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun y => A y * B (y + (b - a) * t)) (a * t)
  rw [← h]
  congr 1; funext x; congr 2; ring

/-- Integrability of a pair of `L¹ ∩ L²` inputs along two distinct progression slots. -/
theorem integrable_progression_pair {A B : ℝ → ℂ} (hAm : Measurable A) (hBm : Measurable B)
    (hA1 : Integrable A) (hA2 : MemLp A 2) (hB1 : Integrable B) (hB2 : MemLp B 2)
    {a b : ℝ} (hab : a ≠ b) :
    Integrable (fun z : ℝ × ℝ => A (z.1 + a * z.2) * B (z.1 + b * z.2)) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => A (z.1 + a * z.2) * B (z.1 + b * z.2))
      (volume.prod volume) :=
    ((hAm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).mul
      (hBm.comp (measurable_fst.add (measurable_const.mul measurable_snd)))).aestronglyMeasurable
  change Integrable _ (volume.prod volume)
  refine (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
  · have h1 : MemLp (fun x => A (x + a * t)) 2 :=
      hA2.comp_measurePreserving (measurePreserving_add_right volume (a * t))
    have h2 : MemLp (fun x => B (x + b * t)) 2 :=
      hB2.comp_measurePreserving (measurePreserving_add_right volume (b * t))
    exact h1.integrable_mul h2
  · have hc := (integrable_correlation_norm hA1 hB1).comp_mul_left' (sub_ne_zero.mpr hab.symm)
    refine hc.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [norm_mul]
    have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y => ‖A y‖ * ‖B (y + (b - a) * t)‖) (a * t)
    rw [← this]
    congr 1; funext x
    have : x + a * t + (b - a) * t = x + b * t := by ring
    rw [this]

/-- Fubini and the change of variables to a correlation along two progression slots. -/
theorem integral_progression_pair_eq {A B K : ℝ → ℂ} (hAm : Measurable A) (hBm : Measurable B)
    (hA1 : Integrable A) (hA2 : MemLp A 2) (hB1 : Integrable B) (hB2 : MemLp B 2)
    (hKm : Measurable K) (hK1 : ∀ t, ‖K t‖ ≤ 1) {a b : ℝ} (hab : a ≠ b) :
    ∫ z : ℝ × ℝ, A (z.1 + a * z.2) * B (z.1 + b * z.2) * K z.2 =
      ∫ s, ((|b - a|⁻¹ : ℝ) : ℂ) * K (s / (b - a)) * ∫ u, A u * B (u + s) := by
  have hI := integrable_progression_pair hAm hBm hA1 hA2 hB1 hB2 hab
  have hI' : Integrable (fun z : ℝ × ℝ => A (z.1 + a * z.2) * B (z.1 + b * z.2) * K z.2)
      (volume.prod volume) := by
    have := hI.bdd_mul (c := 1) (hKm.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hK1 z.2)
    exact this.congr (Filter.Eventually.of_forall fun z => by
      simp only [Function.comp]; ring)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  change ∫ z : ℝ × ℝ, _ ∂(volume.prod volume) = _
  rw [integral_prod_symm _ hI']
  have e1 : ∀ t, ∫ x, A (x + a * t) * B (x + b * t) * K t =
      K t * ∫ u, A u * B (u + (b - a) * t) := fun t => by
    rw [← integral_progression_section, ← integral_const_mul]
    congr 1; funext x; ring
  simp_rw [e1]
  have h := Measure.integral_comp_mul_left
    (fun s => K (s / (b - a)) * ∫ u, A u * B (u + s)) (b - a)
  simp only [mul_div_cancel_left₀ _ hba] at h
  rw [h, Complex.real_smul, ← integral_const_mul]
  congr 1; funext s
  have e2 : (∫ u, A u * B (u + s)) = ∫ u, A u * B (s + u) := by
    congr 1; funext u; rw [add_comm]
  rw [e2, abs_inv, div_eq_inv_mul]
  push_cast; ring

theorem approx_budget_K₁ {s0 EJ ε E1 Cκ : ℝ} {K : ℕ} (hs0 : 0 ≤ s0) (hEJ1 : 1 ≤ EJ)
    (hε : 0 < ε) (hε' : 1 ≤ ε⁻¹) (hE11 : 1 ≤ E1) (hC : 5 * (4 * s0 + 1) ≤ Cκ)
    (hK : (2 : ℝ) ^ K ≤ 2 * (4 * s0 * EJ / ε + 1)) :
    2 * (2 : ℝ) ^ K + 1 ≤ Cκ * E1 * EJ * ε⁻¹ := by
  have hEε : 1 ≤ EJ * ε⁻¹ := one_le_mul_of_one_le_of_one_le hEJ1 hε'
  have e1 : 4 * s0 * EJ / ε = 4 * s0 * (EJ * ε⁻¹) := by rw [div_eq_mul_inv]; ring
  rw [e1] at hK
  have h1 : 2 * (2 : ℝ) ^ K + 1 ≤ 5 * (4 * s0 + 1) * (EJ * ε⁻¹) := by nlinarith only [hs0, hK, hEε]
  have h2 : 5 * (4 * s0 + 1) ≤ Cκ * E1 := by nlinarith only [hs0, hE11, hC]
  calc 2 * (2 : ℝ) ^ K + 1 ≤ 5 * (4 * s0 + 1) * (EJ * ε⁻¹) := h1
    _ ≤ Cκ * E1 * (EJ * ε⁻¹) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = Cκ * E1 * EJ * ε⁻¹ := by ring

theorem approx_budget_K₂ {A Ct L ε E1 EJ Cκ : ℝ} {K : ℕ} (hA : A ≤ E1)
    (hCt : 0 ≤ Ct) (hL1 : 1 ≤ L) (hL : L ≤ 2 * E1) (hε : 0 < ε) (hε' : 1 ≤ ε⁻¹)
    (hE11 : 1 ≤ E1) (hEJ1 : 1 ≤ EJ) (hC : 5 * (16 * Ct + 1) ≤ Cκ)
    (hK : (2 : ℝ) ^ K ≤ 2 * (2 * A * (Ct * L ^ 3) / ε + 1)) :
    2 * (2 : ℝ) ^ K + 1 ≤ (Cκ * E1 * EJ * ε⁻¹) ^ 4 := by
  have hL3 : L ^ 3 ≤ (2 * E1) ^ 3 := pow_le_pow_left₀ (by linarith) hL 3
  have e1 : 2 * A * (Ct * L ^ 3) / ε = 2 * A * (Ct * L ^ 3) * ε⁻¹ := div_eq_mul_inv _ _
  have h1 : 2 * A * (Ct * L ^ 3) ≤ 16 * Ct * E1 ^ 4 := by
    have : A * L ^ 3 ≤ E1 * (2 * E1) ^ 3 := mul_le_mul hA hL3 (by positivity) (by linarith)
    nlinarith only [hCt, this]
  have hE4 : 1 ≤ E1 ^ 4 := one_le_pow₀ hE11
  have h2 : 2 * (2 : ℝ) ^ K + 1 ≤ 5 * (16 * Ct + 1) * (E1 ^ 4 * ε⁻¹) := by
    rw [e1] at hK
    have : 2 * A * (Ct * L ^ 3) * ε⁻¹ ≤ 16 * Ct * E1 ^ 4 * ε⁻¹ :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have : 1 ≤ E1 ^ 4 * ε⁻¹ := one_le_mul_of_one_le_of_one_le hE4 hε'
    nlinarith only [hCt, hε', hK, h1, this]
  refine h2.trans ?_
  have hCκ1 : 1 ≤ Cκ := by linarith
  have hb : 5 * (16 * Ct + 1) * (E1 ^ 4 * ε⁻¹) ≤ Cκ ^ 4 * E1 ^ 4 * EJ ^ 4 * ε⁻¹ ^ 4 := by
    have h3 : 5 * (16 * Ct + 1) ≤ Cκ ^ 4 := hC.trans (le_self_pow₀ hCκ1 (by norm_num))
    have h4 : ε⁻¹ ≤ ε⁻¹ ^ 4 := le_self_pow₀ hε' (by norm_num)
    have h5 : 1 ≤ EJ ^ 4 := one_le_pow₀ hEJ1
    calc 5 * (16 * Ct + 1) * (E1 ^ 4 * ε⁻¹) ≤ Cκ ^ 4 * (E1 ^ 4 * ε⁻¹ ^ 4) := by
          gcongr
      _ ≤ Cκ ^ 4 * (E1 ^ 4 * ε⁻¹ ^ 4) * EJ ^ 4 :=
          le_mul_of_one_le_right (by positivity) h5
      _ = _ := by ring
  rw [mul_pow, mul_pow, mul_pow]; linarith

theorem approx_budget_mass {Cc L E1 EJ ε Cκ : ℝ} (hCc : 0 ≤ Cc) (hL1 : 1 ≤ L)
    (hL : L ≤ 2 * E1) (hε' : 1 ≤ ε⁻¹) (hE11 : 1 ≤ E1) (hEJ1 : 1 ≤ EJ) (hC : 8 * Cc ≤ Cκ)
    (hCκ1 : 1 ≤ Cκ) :
    E1 * (Cc * L ^ 3) ≤ (Cκ * E1 * EJ * ε⁻¹) ^ 4 := by
  have hL3 : L ^ 3 ≤ (2 * E1) ^ 3 := pow_le_pow_left₀ (by linarith) hL 3
  have h1 : E1 * (Cc * L ^ 3) ≤ 8 * Cc * E1 ^ 4 := by
    have := mul_le_mul_of_nonneg_left hL3 (mul_nonneg (by linarith : (0:ℝ) ≤ E1) hCc)
    nlinarith
  refine h1.trans ?_
  have h3 : 8 * Cc ≤ Cκ ^ 4 := hC.trans (le_self_pow₀ hCκ1 (by norm_num))
  have h5 : 1 ≤ EJ ^ 4 * ε⁻¹ ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hEJ1)
    (one_le_pow₀ hε')
  rw [mul_pow, mul_pow, mul_pow]
  calc 8 * Cc * E1 ^ 4 ≤ Cκ ^ 4 * E1 ^ 4 := by gcongr
    _ ≤ Cκ ^ 4 * E1 ^ 4 * (EJ ^ 4 * ε⁻¹ ^ 4) := le_mul_of_one_le_right (by positivity) h5
    _ = _ := by ring

theorem phase_split_sum {α' β' : Type*} (S : Finset α') (V : Finset β') (f : α' → β' → ℂ)
    (φ c α β : α' → β' → ℝ) (ya yb : ℝ)
    (h : ∀ p v, φ p v = c p v + α p v * ya + β p v * yb) :
    ∑ p ∈ S, ∑ v ∈ V, f p v * (Real.fourierChar (φ p v) : ℂ) =
      ∑ ν : ↥S × ↥V, f ν.1.val ν.2.val * (Real.fourierChar (c ν.1.val ν.2.val) : ℂ) *
        (Real.fourierChar (α ν.1.val ν.2.val * ya) : ℂ) *
        (Real.fourierChar (β ν.1.val ν.2.val * yb) : ℂ) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl; intro p _
  rw [← Finset.sum_coe_sort V]
  apply Finset.sum_congr rfl; intro v _
  rw [h, mul_assoc, mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 3; ring

end TrilinearHT.Auto

end
