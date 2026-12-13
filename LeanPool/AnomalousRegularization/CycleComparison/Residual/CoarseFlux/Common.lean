/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool to share the coarse-flux estimates.
module

import LeanPool.AnomalousRegularization.CycleComparison.Residual.Antidivergence.Main
import LeanPool.AnomalousRegularization.CycleComparison.Residual.Jets.Lift
import LeanPool.AnomalousRegularization.CycleComparison.Residual.Sampling.Diagonal
public import LeanPool.AnomalousRegularization.CycleComparison.Residual.MixedTail.Energy
public import LeanPool.AnomalousRegularization.Definitions.CycleComparison.IsLiftSequenceFrom
import LeanPool.AnomalousRegularization.CycleComparison.Residual.BoundPointwise
import LeanPool.AnomalousRegularization.CycleComparison.Residual.QuietMean.FastIndep
public import LeanPool.AnomalousRegularization.CycleComparison.Residual.ChainProject
public import LeanPool.AnomalousRegularization.CycleComparison.Residual.TailJets.Main

/-! Shared estimates for the differentiated and undifferentiated coarse flux. -/

section
@[expose] public section
namespace AVRegularity.CoarseFluxCommon

theorem sqrt_add_le_add_sqrt' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  nlinarith

theorem sqrt_sq_mul {x y : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ 2 * y) = x * Real.sqrt y := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx]

/-- The combination of the flux and scalar bounds. -/
theorem final_real {ν B ρ e ℓ εc L C₀ Θh N cf cr indr c1 : ℝ} {A : ℕ} (hν : 0 < ν) (hB : 0 < B)
    (hρ : 0 < ρ) (he : 0 < e) (hℓ : ℓ = e / Real.sqrt ν) (hε : εc = ℓ * Real.sqrt B / ρ)
    (hC₀ : 0 ≤ C₀) (hΘ : 0 ≤ Θh) (hN : 0 ≤ N) (hcf : 0 ≤ cf)
    (hc1 : 0 ≤ c1) (hind : indr = 0 ∨ indr = 1) :
    (Real.sqrt ν)⁻¹ * Real.sqrt (c1 * indr + 2 * N * (e / ρ) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cf) +
        Real.sqrt (N * (ρ⁻¹ * (e / ρ) ^ A) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cr) * Real.sqrt L ≤
      max (Real.sqrt c1) (max (C₀ * Real.sqrt (2 * N * cf)) (C₀ * Real.sqrt (N * cr))) *
        (indr * Real.sqrt (B / ν) + Θh * εc ^ 2 * (1 + Real.sqrt L / ℓ * (e / ρ) ^ A)) *
          (Real.sqrt B)⁻¹ := by
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  have hℓpos : 0 < ℓ := by rw [hℓ]; positivity
  have hεpos : 0 < εc := by rw [hε]; positivity
  have hϑ : 0 < e / ρ := by positivity
  set M := max (Real.sqrt c1) (max (C₀ * Real.sqrt (2 * N * cf)) (C₀ * Real.sqrt (N * cr))) with hM
  have hM1 : Real.sqrt c1 ≤ M := le_max_left _ _
  have hM2 : C₀ * Real.sqrt (2 * N * cf) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : C₀ * Real.sqrt (N * cr) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM1
  have hθ : 0 ≤ C₀ * Θh := mul_nonneg hC₀ hΘ
  -- identities
  have hI1 : (Real.sqrt ν)⁻¹ * (e / ρ) = εc / Real.sqrt B := by
    rw [hε, hℓ]; field_simp
  have hI2 : ℓ * Real.sqrt B = ρ * εc := by
    rw [hε]; field_simp
  have hI3 : (Real.sqrt ν)⁻¹ = Real.sqrt (B / ν) / Real.sqrt B := by
    rw [Real.sqrt_div hB.le]; field_simp
  -- the flux part
  have hK1 : Real.sqrt (c1 * indr + 2 * N * (e / ρ) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cf) ≤
      Real.sqrt c1 * indr + (e / ρ) * εc * (C₀ * Θh) * Real.sqrt (2 * N * cf) := by
    have e1 : c1 * indr + 2 * N * (e / ρ) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cf =
        c1 * indr + ((e / ρ) * εc * (C₀ * Θh)) ^ 2 * (2 * N * cf) := by ring
    rw [e1]
    have hind0 : 0 ≤ c1 * indr := by rcases hind with h | h <;> simp [h, hc1]
    refine (sqrt_add_le_add_sqrt' hind0 (by positivity)).trans ?_
    rw [sqrt_sq_mul (by positivity)]
    refine add_le_add (le_of_eq ?_) le_rfl
    rcases hind with h | h
    · rw [h]; simp
    · rw [h]; simp
  have hflux : (Real.sqrt ν)⁻¹ *
      Real.sqrt (c1 * indr + 2 * N * (e / ρ) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cf) ≤
      M * (indr * Real.sqrt (B / ν) + Θh * εc ^ 2) * (Real.sqrt B)⁻¹ := by
    have hind' : 0 ≤ indr := by rcases hind with h | h <;> simp [h]
    calc (Real.sqrt ν)⁻¹ * Real.sqrt (c1 * indr + 2 * N * (e / ρ) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cf)
        ≤ (Real.sqrt ν)⁻¹ * (Real.sqrt c1 * indr + (e / ρ) * εc * (C₀ * Θh) *
            Real.sqrt (2 * N * cf)) := by gcongr
      _ = Real.sqrt c1 * indr * (Real.sqrt (B / ν) / Real.sqrt B) +
          (εc / Real.sqrt B) * εc * (C₀ * Θh) * Real.sqrt (2 * N * cf) := by
          rw [← hI3, ← hI1]; ring
      _ = (Real.sqrt c1 * (indr * Real.sqrt (B / ν)) + (C₀ * Real.sqrt (2 * N * cf)) *
            (Θh * εc ^ 2)) * (Real.sqrt B)⁻¹ := by ring
      _ ≤ (M * (indr * Real.sqrt (B / ν)) + M * (Θh * εc ^ 2)) * (Real.sqrt B)⁻¹ := by
          gcongr
      _ = _ := by ring
  -- the scalar part
  have hK2 : Real.sqrt (N * (ρ⁻¹ * (e / ρ) ^ A) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cr) =
      ρ⁻¹ * (e / ρ) ^ A * εc * (C₀ * Θh) * Real.sqrt (N * cr) := by
    have e1 : N * (ρ⁻¹ * (e / ρ) ^ A) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cr =
        (ρ⁻¹ * (e / ρ) ^ A * εc * (C₀ * Θh)) ^ 2 * (N * cr) := by ring
    rw [e1, sqrt_sq_mul (by positivity)]
  have hscal : Real.sqrt (N * (ρ⁻¹ * (e / ρ) ^ A) ^ 2 * εc ^ 2 * (C₀ * Θh) ^ 2 * cr) *
      Real.sqrt L ≤ M * (Θh * εc ^ 2 * (Real.sqrt L / ℓ * (e / ρ) ^ A)) * (Real.sqrt B)⁻¹ := by
    rw [hK2]
    have hq : Θh * εc ^ 2 * (Real.sqrt L / ℓ * (e / ρ) ^ A) * (Real.sqrt B)⁻¹ =
        ρ⁻¹ * (e / ρ) ^ A * εc * Θh * Real.sqrt L := by
      have : ℓ * Real.sqrt B = ρ * εc := hI2
      field_simp
      have e2 : Θh * Real.sqrt L * ℓ * Real.sqrt B = Θh * Real.sqrt L * (ℓ * Real.sqrt B) := by ring
      rw [e2, this]
      ring
    calc ρ⁻¹ * (e / ρ) ^ A * εc * (C₀ * Θh) * Real.sqrt (N * cr) * Real.sqrt L
        = (C₀ * Real.sqrt (N * cr)) * (ρ⁻¹ * (e / ρ) ^ A * εc * Θh * Real.sqrt L) := by ring
      _ ≤ M * (ρ⁻¹ * (e / ρ) ^ A * εc * Θh * Real.sqrt L) := by gcongr
      _ = M * (Θh * εc ^ 2 * (Real.sqrt L / ℓ * (e / ρ) ^ A)) * (Real.sqrt B)⁻¹ := by
          rw [mul_assoc M, hq]
  calc _ ≤ M * (indr * Real.sqrt (B / ν) + Θh * εc ^ 2) * (Real.sqrt B)⁻¹ +
        M * (Θh * εc ^ 2 * (Real.sqrt L / ℓ * (e / ρ) ^ A)) * (Real.sqrt B)⁻¹ :=
        add_le_add hflux hscal
    _ = _ := by ring

end AVRegularity.CoarseFluxCommon
end
end

section
@[expose] public section
open scoped ENNReal
namespace AVRegularity.CoarseFluxCommon

/-! Coarse flux bound: elementary squared-norm inequalities in `ℝ≥0∞` for finite weighted
combinations. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ennreal_sq_sum_le_card_mul_sum_sq (Finset.range 2) (fun i => if i = 0 then a else b)
  simpa [Finset.sum_range_succ] using h

/-- The squared norm of a weighted finite combination. -/
theorem enorm_sq_sum_smul_le (S : Finset ℕ) (c : ℝ) (d : ℕ → ℝ) (s : ℕ → E) :
    ‖c • ∑ n ∈ S, d n • s n‖ₑ ^ 2 ≤
      ∑ n ∈ S, ENNReal.ofReal (S.card * c ^ 2 * (d n) ^ 2) * ‖s n‖ₑ ^ 2 := by
  have h1 : ‖c • ∑ n ∈ S, d n • s n‖ₑ ≤ ∑ n ∈ S, ‖c * d n‖ₑ * ‖s n‖ₑ := by
    rw [eNorm_smul]
    calc ‖c‖ₑ * ‖∑ n ∈ S, d n • s n‖ₑ ≤ ‖c‖ₑ * ∑ n ∈ S, ‖d n • s n‖ₑ := by
          gcongr; exact eNorm_sum_le _ _
      _ = ∑ n ∈ S, ‖c * d n‖ₑ * ‖s n‖ₑ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [eNorm_smul, eNorm_mul, mul_assoc]
  calc ‖c • ∑ n ∈ S, d n • s n‖ₑ ^ 2 ≤ (∑ n ∈ S, ‖c * d n‖ₑ * ‖s n‖ₑ) ^ 2 := by gcongr
    _ ≤ (S.card : ℝ≥0∞) * ∑ n ∈ S, (‖c * d n‖ₑ * ‖s n‖ₑ) ^ 2 := by
        simpa using ennreal_sq_sum_le_card_mul_sum_sq S (fun n => ‖c * d n‖ₑ * ‖s n‖ₑ)
    _ = ∑ n ∈ S, ENNReal.ofReal (S.card * c ^ 2 * (d n) ^ 2) * ‖s n‖ₑ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have e1 : ‖c * d n‖ₑ ^ 2 = ENNReal.ofReal ((c * d n) ^ 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
        have e2 : ENNReal.ofReal (S.card * c ^ 2 * (d n) ^ 2) =
            (S.card : ℝ≥0∞) * ENNReal.ofReal ((c * d n) ^ 2) := by
          rw [show (S.card : ℝ) * c ^ 2 * (d n) ^ 2 = S.card * (c * d n) ^ 2 by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        rw [e2, mul_pow, e1]
        ring

/-- The squared norm of a term plus a weighted finite combination. -/
theorem enorm_sq_add_sum_smul_le (S : Finset ℕ) (a : E) (c : ℝ) (d : ℕ → ℝ) (s : ℕ → E) :
    ‖a + c • ∑ n ∈ S, d n • s n‖ₑ ^ 2 ≤
      2 * ‖a‖ₑ ^ 2 + ∑ n ∈ S, ENNReal.ofReal (2 * S.card * c ^ 2 * (d n) ^ 2) * ‖s n‖ₑ ^ 2 := by
  calc ‖a + c • ∑ n ∈ S, d n • s n‖ₑ ^ 2
      ≤ (‖a‖ₑ + ‖c • ∑ n ∈ S, d n • s n‖ₑ) ^ 2 := by gcongr; exact eNorm_add_le _ _
    _ ≤ 2 * (‖a‖ₑ ^ 2 + ‖c • ∑ n ∈ S, d n • s n‖ₑ ^ 2) := add_sq_le _ _
    _ ≤ 2 * (‖a‖ₑ ^ 2 + ∑ n ∈ S, ENNReal.ofReal (S.card * c ^ 2 * (d n) ^ 2) * ‖s n‖ₑ ^ 2) := by
        gcongr; exact enorm_sq_sum_smul_le S c d s
    _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring

end AVRegularity.CoarseFluxCommon
end
end

section
@[expose] public noncomputable section
open MeasureTheory Homogenization AVRegularity.Sobolev
open scoped ENNReal
namespace AVRegularity.CoarseFluxCommon

/-! Coarse flux bound: the factorial-norm analogues of the slow-cell jet bounds.  A positive slow
jet of the dilated field on the slow cell is controlled by the classical factorial norm. -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The zeroth term of the factorial norm. -/
theorem lintegral_sq_le_classicalFactorialSq (ρ : ℝ) (m : ℕ) (g : Vec 2 → F) :
    ∫⁻ x in AVenhance.unitCube, ‖g x‖ₑ ^ 2 ≤ classicalFactorialSq ρ m g := by
  unfold classicalFactorialSq
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ENNReal.ofReal (ρ ^ (2 * j) /
    ((j.factorial : ℝ)) ^ 2) * ∑ w : DerivativeWord2 j,
      ∫⁻ x in AVenhance.unitCube, ‖orderedDerivative w g x‖ₑ ^ 2) (fun _ _ => bot_le)
    (Finset.mem_range.2 (Nat.succ_pos m)))
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one,
    ENNReal.ofReal_one, one_mul]
  refine le_of_eq ?_
  rw [Finset.sum_eq_single (fun i => (Fin.elim0 i : Fin 2))]
  · rw [orderedDerivative_zero]
  · intro w _ hw; exact absurd (Subsingleton.elim _ _) hw
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The full derivative of order `j` is controlled by the factorial norm. -/
theorem lintegral_iteratedFDeriv_sq_le_classicalFactorialSq (m j : ℕ) (hjm : j ≤ m)
    {g : Vec 2 → F} (hg : ContDiff ℝ (m : ℕ∞) g) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal (ρ ^ (2 * j)) * ∫⁻ x in AVenhance.unitCube, ‖iteratedFDeriv ℝ j g x‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 ^ j * ((j.factorial : ℝ)) ^ 2) * classicalFactorialSq ρ m g := by
  have hjm' : j ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
  have hg' : ContDiff ℝ (j : ℕ∞) g := hg.of_le (by exact_mod_cast hjm)
  have h1 := lintegral_iteratedFDeriv_sq_le_words hg'
  have h2 : ENNReal.ofReal (ρ ^ (2 * j) / ((j.factorial : ℝ)) ^ 2) *
      ∑ w : DerivativeWord2 j, ∫⁻ x in AVenhance.unitCube, ‖orderedDerivative w g x‖ₑ ^ 2 ≤
      classicalFactorialSq ρ m g :=
    Finset.single_le_sum (f := fun j => ENNReal.ofReal (ρ ^ (2 * j) / ((j.factorial : ℝ)) ^ 2) *
      ∑ w : DerivativeWord2 j, ∫⁻ x in AVenhance.unitCube, ‖orderedDerivative w g x‖ₑ ^ 2)
      (fun _ _ => bot_le) hjm'
  have hfac : (0 : ℝ) < ((j.factorial : ℝ)) ^ 2 := by positivity
  have hcoef : ρ ^ (2 * j) * 2 ^ j =
      (2 ^ j * ((j.factorial : ℝ)) ^ 2) * (ρ ^ (2 * j) / ((j.factorial : ℝ)) ^ 2) := by
    field_simp
  calc ENNReal.ofReal (ρ ^ (2 * j)) * ∫⁻ x in AVenhance.unitCube, ‖iteratedFDeriv ℝ j g x‖ₑ ^ 2
      ≤ ENNReal.ofReal (ρ ^ (2 * j)) * (ENNReal.ofReal (2 ^ j) *
          ∑ w : DerivativeWord2 j,
            ∫⁻ x in AVenhance.unitCube, ‖orderedDerivative w g x‖ₑ ^ 2) := by gcongr
    _ = ENNReal.ofReal ((2 ^ j * ((j.factorial : ℝ)) ^ 2) *
          (ρ ^ (2 * j) / ((j.factorial : ℝ)) ^ 2)) *
          ∑ w : DerivativeWord2 j,
            ∫⁻ x in AVenhance.unitCube, ‖orderedDerivative w g x‖ₑ ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hcoef]
    _ = ENNReal.ofReal (2 ^ j * ((j.factorial : ℝ)) ^ 2) *
          (ENNReal.ofReal (ρ ^ (2 * j) / ((j.factorial : ℝ)) ^ 2) *
          ∑ w : DerivativeWord2 j,
            ∫⁻ x in AVenhance.unitCube, ‖orderedDerivative w g x‖ₑ ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ _ := by gcongr

/-- A slow jet of the dilated field on the slow cell is controlled by the factorial norm. -/
theorem lintegral_slowCell_dilate_le_classicalFactorialSq (m j : ℕ) (hjm : j ≤ m)
    {g : Vec 2 → F} (hg : ContDiff ℝ (m : ℕ∞) g) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ X in slowCell ρ, ‖iteratedFDeriv ℝ j (fun X' => g (ρ • X')) X‖ₑ ^ 2
      ≤ ENNReal.ofReal (ρ⁻¹ ^ 2 * (2 ^ j * ((j.factorial : ℝ)) ^ 2)) *
        classicalFactorialSq ρ m g := by
  have hgq : ContDiff ℝ (j : ℕ∞) g := hg.of_le (by exact_mod_cast hjm)
  have hpt : ∀ X : Vec 2, ‖iteratedFDeriv ℝ j (fun X' => g (ρ • X')) X‖ₑ ^ 2 =
      ENNReal.ofReal (ρ ^ (2 * j)) * ‖iteratedFDeriv ℝ j g (ρ • X)‖ₑ ^ 2 := by
    intro X
    rw [enorm_sq_eq_ofReal', enorm_sq_eq_ofReal', iteratedFDeriv_comp_smul_norm j g hgq ρ X,
      ← ENNReal.ofReal_mul (by positivity), abs_of_pos hρ]
    congr 1
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_slowCell_comp_smul' (fun x => iteratedFDeriv ℝ j g x) hρ]
  have hJ := lintegral_iteratedFDeriv_sq_le_classicalFactorialSq m j hjm hg hρ
  calc ENNReal.ofReal (ρ ^ (2 * j)) * (ENNReal.ofReal (ρ⁻¹ ^ 2) *
        ∫⁻ x in AVenhance.unitCube, ‖iteratedFDeriv ℝ j g x‖ₑ ^ 2)
      = ENNReal.ofReal (ρ⁻¹ ^ 2) * (ENNReal.ofReal (ρ ^ (2 * j)) *
          ∫⁻ x in AVenhance.unitCube, ‖iteratedFDeriv ℝ j g x‖ₑ ^ 2) := by ring
    _ ≤ ENNReal.ofReal (ρ⁻¹ ^ 2) * (ENNReal.ofReal (2 ^ j * ((j.factorial : ℝ)) ^ 2) *
          classicalFactorialSq ρ m g) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
end

/-! Coarse flux bound: the coarse field `g(s,X) = ∑_k ∂_{X_k} (F_c(ℓ² s, ρ X))_k`, its regularity,
its slow jets in terms of the jets of `F_c`, and the slow-cell integral of the mass-weighted jet
density by the factorial norms of `F_c`. -/

section
variable {ι : Type*} [Fintype ι] {h : ι → Type*} [∀ i, NormedAddCommGroup (h i)]
  [∀ i, NormedSpace ℝ (h i)]

/-- The coarse field `g(s,X) = ∑_k ∂_{X_k} (F_c(ℓ² s, ρ X))_k`. -/
def coarseField (Fc : ℝ → Vec 2 → Fin 2 → ∀ i, h i) (ℓ ρ : ℝ) : ℝ → Vec 2 → ∀ i, h i :=
  fun s X => ∑ k : Fin 2, fderiv ℝ (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k) X (basisVec k)

theorem contDiff_coarseField {Fc : ℝ → Vec 2 → Fin 2 → ∀ i, h i} {ℓ ρ : ℝ} {r : ℕ} (s : ℝ)
    (hF : ∀ k, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun x => Fc (ℓ ^ 2 * s) x k)) :
    ContDiff ℝ (r : ℕ∞) (coarseField Fc ℓ ρ s) := by
  unfold coarseField
  refine ContDiff.sum fun k _ => ?_
  have hG : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k) :=
    (hF k).comp (contDiff_const_smul ρ)
  exact (hG.fderiv_right (by simp)).clm_apply contDiff_const

/-- The component of the coarse field. -/
theorem coarseField_apply (Fc : ℝ → Vec 2 → Fin 2 → ∀ i, h i) (ℓ ρ : ℝ) (s : ℝ) (u : ι)
    {r : ℕ} (hF : ∀ k, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun x => Fc (ℓ ^ 2 * s) x k)) :
    (fun X => coarseField Fc ℓ ρ s X u) = fun X => ∑ k : Fin 2,
      orderedDerivative (fun _ : Fin 1 => k) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X := by
  funext X
  simp only [coarseField, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hG : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k) :=
    (hF k).comp (contDiff_const_smul ρ)
  have hd : DifferentiableAt ℝ (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k) X :=
    hG.differentiable (by simp) X
  have := fderiv_comp X (ContinuousLinearMap.proj (R := ℝ) (φ := h) u).differentiableAt hd
  have h2 : (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := h) u) ∘ (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k) :=
    rfl
  simp only [orderedDerivative, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  rw [h2, this, ContinuousLinearMap.fderiv]
  rfl

/-- The slow jets of the coarse field are controlled by those of `F_c`. -/
theorem norm_iteratedFDeriv_coarseField_le (Fc : ℝ → Vec 2 → Fin 2 → ∀ i, h i) (ℓ ρ : ℝ)
    (s : ℝ) (u : ι) {r q : ℕ} (hq : q ≤ r)
    (hF : ∀ k, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun x => Fc (ℓ ^ 2 * s) x k)) (X : Vec 2) :
    ‖iteratedFDeriv ℝ q (fun X' => coarseField Fc ℓ ρ s X' u) X‖ ≤
      ∑ k : Fin 2, ‖iteratedFDeriv ℝ (q + 1)
        (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X‖ := by
  rw [coarseField_apply Fc ℓ ρ s u hF]
  have hH : ∀ k : Fin 2, ContDiff ℝ ((q + 1 : ℕ) : ℕ∞)
      (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) := fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := h) u).contDiff.comp
      ((hF k).comp (contDiff_const_smul ρ))).of_le (by exact_mod_cast Nat.succ_le_succ hq)
  refine (norm_iteratedFDeriv_sum_le' (p := q) _ (fun k _ => ?_) X).trans ?_
  · exact contDiff_orderedDerivative (p := q) (q := 1) (fun _ : Fin 1 => k)
      (by simpa using hH k)
  · refine Finset.sum_le_sum fun k _ => ?_
    exact norm_iteratedFDeriv_orderedDerivative_le (p := q) (q := 1) (fun _ : Fin 1 => k)
      (hH k) X

/-- The mass-weighted factorial norms of the flux at one time: the integrand of
`classicalFluxL2H`. -/
def fluxDensity (ρ : ℝ) (kres : ℕ) (π : ι → ℝ) (Fc : ℝ → Vec 2 → Fin 2 → ∀ i, h i) (t : ℝ) :
    ℝ≥0∞ :=
  ∑ v : ι, ENNReal.ofReal (π v)⁻¹ * ∑ k : Fin 2, classicalFactorialSq ρ kres (fun x => Fc t x k v)

/-- The slow-cell integral of the mass-weighted jet density of the coarse field. -/
theorem lintegral_slowCell_coarseJet_le (π : ι → ℝ) (Fc : ℝ → Vec 2 → Fin 2 → ∀ i, h i)
    (ℓ ρ s : ℝ) {kres q : ℕ} (hρ : 0 < ρ) (hq : q + 1 ≤ kres)
    (hF : ∀ k, ContDiff ℝ ((kres + 1 : ℕ) : ℕ∞) (fun x => Fc (ℓ ^ 2 * s) x k)) :
    ∫⁻ X in slowCell ρ, ∑ u, ENNReal.ofReal (π u)⁻¹ *
        ‖iteratedFDeriv ℝ q (fun X' => coarseField Fc ℓ ρ s X' u) X‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * (ρ⁻¹ ^ 2 * (2 ^ (q + 1) * (((q + 1).factorial : ℝ)) ^ 2))) *
        fluxDensity ρ kres π Fc (ℓ ^ 2 * s) := by
  have hF' : ∀ k, ContDiff ℝ ((kres + 1 : ℕ) : ℕ∞) (fun x => Fc (ℓ ^ 2 * s) x k) := hF
  have hu : ∀ (k : Fin 2) (u : ι), ContDiff ℝ (kres : ℕ∞) (fun x => Fc (ℓ ^ 2 * s) x k u) :=
    fun k u => ((ContinuousLinearMap.proj (R := ℝ) (φ := h) u).contDiff.comp
      ((hF k).of_le (by exact_mod_cast Nat.le_succ kres)))
  have hmeas : ∀ (k : Fin 2) (u : ι), Measurable fun X : Vec 2 =>
      ‖iteratedFDeriv ℝ (q + 1) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X‖ₑ ^ 2 := by
    intro k u
    have hH : ContDiff ℝ ((q + 1 : ℕ) : ℕ∞) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) :=
      ((hu k u).comp (contDiff_const_smul ρ)).of_le (by exact_mod_cast hq)
    exact (hH.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).eNorm.measurable.pow_const 2
  have hpt : ∀ (u : ι) (X : Vec 2),
      ‖iteratedFDeriv ℝ q (fun X' => coarseField Fc ℓ ρ s X' u) X‖ₑ ^ 2 ≤
        2 * ∑ k : Fin 2, ‖iteratedFDeriv ℝ (q + 1)
          (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X‖ₑ ^ 2 := by
    intro u X
    have h1 := norm_iteratedFDeriv_coarseField_le Fc ℓ ρ s u (r := kres) (q := q)
      (by omega) hF' X
    have h2 : ‖iteratedFDeriv ℝ q (fun X' => coarseField Fc ℓ ρ s X' u) X‖ₑ ≤
        ∑ k : Fin 2, ‖iteratedFDeriv ℝ (q + 1) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X‖ₑ := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      exact le_of_eq (Finset.sum_congr rfl fun k _ => ofReal_norm _)
    calc ‖iteratedFDeriv ℝ q (fun X' => coarseField Fc ℓ ρ s X' u) X‖ₑ ^ 2
        ≤ (∑ k : Fin 2, ‖iteratedFDeriv ℝ (q + 1)
            (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X‖ₑ) ^ 2 := by gcongr
      _ ≤ _ := by
          simpa using ennreal_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin 2))
            (fun k => ‖iteratedFDeriv ℝ (q + 1) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X‖ₑ)
  calc ∫⁻ X in slowCell ρ, ∑ u, ENNReal.ofReal (π u)⁻¹ *
        ‖iteratedFDeriv ℝ q (fun X' => coarseField Fc ℓ ρ s X' u) X‖ₑ ^ 2
      ≤ ∫⁻ X in slowCell ρ, ∑ u, ENNReal.ofReal (π u)⁻¹ * (2 * ∑ k : Fin 2,
          ‖iteratedFDeriv ℝ (q + 1) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X‖ₑ ^ 2) :=
        lintegral_mono fun X => Finset.sum_le_sum fun u _ => by gcongr; exact hpt u X
    _ = ∑ u, ENNReal.ofReal (π u)⁻¹ * (2 * ∑ k : Fin 2, ∫⁻ X in slowCell ρ,
          ‖iteratedFDeriv ℝ (q + 1) (fun X' => Fc (ℓ ^ 2 * s) (ρ • X') k u) X‖ₑ ^ 2) := by
        rw [lintegral_finsetSum _ fun u _ => Measurable.const_mul
          (Measurable.const_mul (Finset.measurable_sum _ fun k _ => hmeas k u) _) _]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (by simp),
          lintegral_finsetSum _ fun k _ => hmeas k u]
    _ ≤ ∑ u, ENNReal.ofReal (π u)⁻¹ * (2 * ∑ k : Fin 2,
          ENNReal.ofReal (ρ⁻¹ ^ 2 * (2 ^ (q + 1) * (((q + 1).factorial : ℝ)) ^ 2)) *
            classicalFactorialSq ρ kres (fun x => Fc (ℓ ^ 2 * s) x k u)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        gcongr with k
        exact lintegral_slowCell_dilate_le_classicalFactorialSq kres (q + 1) hq (hu k u) hρ
    _ = _ := by
        unfold fluxDensity
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum]
        ring
end

end AVRegularity.CoarseFluxCommon
end
end

section
@[expose] public noncomputable section
open MeasureTheory Homogenization AVRegularity.Sobolev
open scoped ENNReal
namespace AVRegularity.CoarseFluxCommon

/-- The lift-jet constant at degree `n` and jet order `p`. -/
def liftJetConst (n p : ℕ) : ℝ :=
  2 ^ p * tailJetConst n p * (((n + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ))

theorem liftJetConst_nonneg (n p : ℕ) : 0 ≤ liftJetConst n p := by
  unfold liftJetConst tailJetConst; positivity

/-- The coarse-field jet constant at order `q`. -/
def coarseConst (q : ℕ) : ℝ := 2 * (2 ^ (q + 1) * (((q + 1).factorial : ℝ)) ^ 2)

theorem coarseConst_nonneg (q : ℕ) : 0 ≤ coarseConst q := by unfold coarseConst; positivity

/-- The per-degree weight `J_{n,p} = liftJetConst · ∑_q coarseConst`. -/
def jetWeight (n p : ℕ) : ℝ := liftJetConst n p * ∑ q ∈ Finset.Icc 1 (p + n), coarseConst q

theorem jetWeight_nonneg (n p : ℕ) : 0 ≤ jetWeight n p :=
  mul_nonneg (liftJetConst_nonneg n p) (Finset.sum_nonneg fun q _ => coarseConst_nonneg q)

theorem ite_enorm_sq {E : Type*} [NormedAddCommGroup E] (p : Prop) [Decidable p] (a : E) :
    ‖(if p then a else 0)‖ₑ ^ 2 = if p then ‖a‖ₑ ^ 2 else 0 := by
  split_ifs <;> simp

theorem lintegral_bound_split (P : Prop) [Decidable P] (S : Finset ℕ) (a : Vec 2 → ℝ≥0∞)
    (ha : Measurable a) (w : ℕ → ℝ≥0∞) (b : ℕ → Vec 2 → ℝ≥0∞) (hb : ∀ n ∈ S, Measurable (b n))
    (U : Vec 2 → ℝ≥0∞)
    (hU : ∀ x, U x ≤ 2 * (if P then a x else 0) + ∑ n ∈ S, w n * b n x) :
    ∫⁻ x in AVenhance.unitCube, U x ≤
      2 * (if P then ∫⁻ x in AVenhance.unitCube, a x else 0) +
        ∑ n ∈ S, w n * ∫⁻ x in AVenhance.unitCube, b n x := by
  have hm1 : Measurable fun x => 2 * (if P then a x else 0) := by
    by_cases hP : P
    · simp only [hP, ite_true]; exact ha.const_mul _
    · simp only [hP, ite_false]; exact measurable_const
  calc ∫⁻ x in AVenhance.unitCube, U x
      ≤ ∫⁻ x in AVenhance.unitCube, (2 * (if P then a x else 0) + ∑ n ∈ S, w n * b n x) :=
        lintegral_mono hU
    _ = (∫⁻ x in AVenhance.unitCube, 2 * (if P then a x else 0)) +
          ∫⁻ x in AVenhance.unitCube, ∑ n ∈ S, w n * b n x := lintegral_add_left hm1 _
    _ = _ := by
        congr 1
        · rw [lintegral_const_mul' _ _ (by simp)]
          congr 1
          by_cases hP : P <;> simp [hP]
        · rw [lintegral_finsetSum _ fun n hn => (hb n hn).const_mul _]
          exact Finset.sum_congr rfl fun n hn => lintegral_const_mul _ (hb n hn)

end AVRegularity.CoarseFluxCommon
end
end
