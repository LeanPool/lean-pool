/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseAmplitude
public import LeanPool.C182DirectionalRank.C182Rank.TransverseLeakage

/-! Explicit coefficient-linear compact-frequency packet spaces with
uniform exponentially small transverse leakage. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Set FourierTransform MeasureTheory
open scoped FourierTransform Real ENNReal

theorem inverse_frequency_translate (f : ℝ → ℂ) (ν y : ℝ) :
    (𝓕⁻ (fun ξ : ℝ => f (ξ-ν)) : ℝ → ℂ) y = carrier ν y * (𝓕⁻ f : ℝ → ℂ) y := by
  simp only [Real.fourierInv_eq', Real.inner_apply, smul_eq_mul, ← mul_assoc (2*Real.pi)]
  change (∫ ξ, carrier ξ y * f (ξ-ν)) = carrier ν y * ∫ ξ, carrier ξ y * f ξ
  calc
    _ = ∫ ξ, carrier (ξ+ν) y * f ξ := by
      simpa only [sub_add_cancel] using
        (integral_sub_right_eq_self (μ := volume) (fun ξ => carrier (ξ+ν) y * f ξ) ν)
    _ = _ := by
      simp only [← carrier_mul ν, add_comm _ ν, ← integral_const_mul, mul_assoc]

/-- Synthesis of a transverse frequency amplitude from translates spaced by `4 * a`. -/
def transverseAmplitude (a : ℝ) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) (ξ : ℝ) : ℂ :=
  ∑ j, c j * powerAmplitude a M (ξ-(4*a*(j.val:ℝ)))

theorem transverseAmplitude_L1 (a : ℝ) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) :
    Integrable (transverseAmplitude a M c) :=
  integrable_finsetSum _ fun _j _ => ((powerAmplitude_L1 a M).comp_sub_right _).const_mul _

theorem transverseAmplitude_L2 (a : ℝ) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) :
    MemLp (transverseAmplitude a M c) 2 := by
  apply memLp_finsetSum
  intro j _
  apply MemLp.const_mul
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (powerAmplitude_L2 a M).comp_measurePreserving (measurePreserving_add_right volume
        (-(4*a*(j.val:ℝ))))

theorem transverseAmplitude_support {a B : ℝ} (ha : 0 < a) (M : ℕ) {J : ℕ} (c : Fin J → ℂ)
    (hB : a * ((M : ℝ) + 1) + 4 * a * (J : ℝ) ≤ B) :
    ∀ ξ ∉ Icc (-B) B, transverseAmplitude a M c ξ = 0 := by
  intro ξ hξ
  apply Finset.sum_eq_zero
  intro j _
  rw [powerAmplitude_support, mul_zero]
  intro h
  apply hξ
  have hν : 0 ≤ 4*a*(j.val:ℝ) := by positivity
  have hj : (j.val:ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt j.isLt
  have hνU := mul_le_mul_of_nonneg_left hj (show 0 ≤ 4*a by positivity)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem transverseAmplitude_inverse {a : ℝ} (ha : 0 < a) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) (y : ℝ) :
    (𝓕⁻ (transverseAmplitude a M c) : ℝ → ℂ) y = transversePacket a M c y := by
  simp only [Real.fourierInv_eq', Real.inner_apply, smul_eq_mul, transverseAmplitude,
      Finset.mul_sum]
  have hh (j : Fin J) : Integrable (fun v : ℝ => carrier v y *
      (c j * powerAmplitude a M (v - 4*a*(j.val:ℝ)))) := by
    apply (((powerAmplitude_L1 a M).comp_sub_right _).const_mul (c j)).bdd_mul (c := 1)
    · unfold carrier
      fun_prop
    · exact ae_of_all _ fun _ => (carrier_norm _ _).le
  simp only [← mul_assoc (2*Real.pi)]
  change (∫ v, ∑ j, carrier v y * (c j * powerAmplitude a M (v-(4*a*(j.val:ℝ))))) = _
  rw [integral_finsetSum _ (fun j _ => hh j)]
  have he (j : Fin J) : (∫ v, carrier v y * (c j * powerAmplitude a M (v-(4*a*(j.val:ℝ))))) =
      c j * ((𝓕⁻ (fun v : ℝ => powerAmplitude a M (v-(4*a*(j.val:ℝ)))) : ℝ → ℂ) y) := by
    rw [Real.fourierInv_eq']
    simp only [Real.inner_apply, smul_eq_mul, ← mul_assoc (2*Real.pi)]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    change carrier v y * (c j * powerAmplitude a M (v-(4*a*(j.val:ℝ)))) =
      c j * (carrier v y * powerAmplitude a M (v-(4*a*(j.val:ℝ))))
    ring
  simp_rw [he, inverse_frequency_translate, powerAmplitude_inverse ha]
  simp only [transversePacket, transversePoly, transverseMode, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Linear map from coefficients to spatial transverse packets. -/
def transversePacketLinear (a : ℝ) (M J : ℕ) : (Fin J → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun := transversePacket a M
  map_add' c d := by
    funext y
    simp [transversePacket,transversePoly,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' r c := by
    funext y
    simp only [RingHom.id_apply, transversePacket,transversePoly,Pi.smul_apply,smul_eq_mul,
        mul_assoc]
    rw [← Finset.mul_sum]
    ring

theorem transverse_packet_injective {a : ℝ} (ha : 0 < a) (M J : ℕ) :
    Function.Injective (transversePacketLinear a M J) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  exact transverse_packets_zero_coeff ha M

theorem actual_transverse_packets {a B : ℝ} (ha : 0 < a) (M : ℕ)
    (hb : 5 * a * ((M : ℝ) + 1) ≤ B) :
    Function.Injective (transversePacketLinear a M (M+1)) ∧
    ∀ c : Fin (M+1) → ℂ,
      Integrable (transverseAmplitude a M c) ∧ MemLp (transverseAmplitude a M c) 2 ∧
      (∀ ξ ∉ Icc (-B) B, transverseAmplitude a M c ξ = 0) ∧
      (∀ y, (𝓕⁻ (transverseAmplitude a M c) : ℝ → ℂ) y = transversePacket a M c y) ∧
      transverseEnergy (transversePacket a M c) (transverseTail a) ≤
        (16*a*transverseMass a) * (1/2:ℝ)^M * transverseEnergy (transversePacket a M
            c) (transverseCore a) := by
  refine ⟨transverse_packet_injective ha M (M+1),?_⟩
  intro c
  refine ⟨transverseAmplitude_L1 a M c,transverseAmplitude_L2 a M c,
    transverseAmplitude_support ha M c ?_,transverseAmplitude_inverse ha M
        c,transverse_leakage_relative ha M c⟩
  push_cast
  linarith

end C182Rank
