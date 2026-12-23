/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import Mathlib.Analysis.Normed.Module.Dual
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Paper.Prelim.Poincare

/-! # Energylem: Stability -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- Growth and Hölder's inequality give integrability for the flux paired with any energy test. -/
private theorem integrable_energy_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (n : ℝ))
    {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (U w : SobolevSpace Ω p) :
    Integrable (fun x => dot (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp1 : 1 < p := by linarith
  have hgrow : ∀ᵐ x ∂μ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [hg] with x hx z
    exact (hx z z z).1
  have hflux := memLp_flux hp1 ha.1 ha.2 (memLp_const (μ := μ) (1 : ℝ)) hgrow
    (Lp.memLp U.grad)
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp1).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hprod := hflux.norm.integrable_mul (Lp.memLp w.grad).norm
  have hgrad (v : SobolevSpace Ω p) :
      AEStronglyMeasurable (fun x => WithLp.ofLp (v.grad x)) μ :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.grad)
  refine hprod.mono' (continuous_dot.comp_aestronglyMeasurable
    ((aestronglyMeasurable_caratheodory_comp ha (hgrad U)).prodMk (hgrad w))) ?_
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Pi.mul_apply, Real.norm_eq_abs, norm_ofLp_eq_len, WithLp.ofLp_toLp] using
      abs_dot_le (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp (w.grad x))

/-- Cancel the Sobolev norm after applying Poincaré to the energy inequality. -/
private theorem rpow_le_of_energy {p ν K X G L : ℝ} (hp : 2 < p)
    (hν : 0 < ν) (hK : 0 ≤ K) (hX : 0 ≤ X) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hNorm : X ≤ K * G) (hEnergy : ν * G ^ p ≤ L * X) :
    X ^ (p - 1) ≤ (K ^ p / ν) * L := by
  rcases hX.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    positivity
  have hgradBound : G ^ p ≤ L * X / ν := by
    apply (le_div_iff₀ hν).2
    rw [mul_comm]
    exact hEnergy
  have hPower : X ^ p ≤ (K ^ p / ν * L) * X := calc
    X ^ p ≤ (K * G) ^ p := Real.rpow_le_rpow hX hNorm (by linarith)
    _ = K ^ p * G ^ p := Real.mul_rpow hK hG
    _ ≤ K ^ p * (L * X / ν) := mul_le_mul_of_nonneg_left hgradBound (Real.rpow_nonneg hK _)
    _ = _ := by ring
  have hSplit : X ^ p = X ^ (p - 1) * X := by
    rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  rw [hSplit] at hPower
  exact le_of_mul_le_mul_right hPower hpos

/-- Testing the difference of the equations and using Poincaré gives the same estimate
in either test space. -/
private theorem stability_of_difference {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (n : ℝ))
    {ν Λ C : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ) (hC : 1 ≤ C)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (V : Submodule ℝ (SobolevSpace Ω p)) (F₁ F₂ : V →L[ℝ] ℝ)
    (U₁ U₂ : SobolevSpace Ω p) (w : V)
    (hw : (w : SobolevSpace Ω p) = U₁ - U₂)
    (hPoincare : eLpNorm (⇑(w : SobolevSpace Ω p).value) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal C * eLpNorm (⇑(w : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hInt : ∀ U : SobolevSpace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h₁ : ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp (U₁.grad x))) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) = F₁ w)
    (h₂ : ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp (U₂.grad x))) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) = F₂ w) :
    ‖U₁ - U₂‖ ^ (p - 1) ≤ ((1 + C) ^ p / ν) * ‖F₁ - F₂‖ := by
  let ambientNormedSpace : NormedSpace ℝ (SobolevSpace Ω p) := inferInstance
  let testNormedSpace : NormedSpace ℝ ↥V := Submodule.normedSpace V
  let W : SobolevSpace Ω p := w
  have hW : ‖W‖ = ‖w‖ := rfl
  have hGrad : W.grad = U₁.grad - U₂.grad := by
    rw [show W = U₁ - U₂ from hw]
    rfl
  have hLower : ν * ‖W.grad‖ ^ p ≤ (F₁ - F₂) w := by
    rw [sub_apply, ← h₁, ← h₂, ← integral_sub (hInt _) (hInt _),
      ← integral_Lp_norm_rpow, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_rpow W.grad).const_mul ν) ((hInt _).sub (hInt _)) ?_
    have hAe : W.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => U₁.grad x - U₂.grad x := by
      rw [hGrad]
      exact Lp.coeFn_sub _ _
    filter_upwards [hAe, hg] with x hx ha
    have h := (ha 0 (WithLp.ofLp (U₁.grad x)) (WithLp.ofLp (U₂.grad x))).2
    change ν * ‖W.grad x‖ ^ p ≤
      dot (a x (WithLp.ofLp (U₁.grad x))) (WithLp.ofLp (W.grad x)) -
        dot (a x (WithLp.ofLp (U₂.grad x))) (WithLp.ofLp (W.grad x))
    rw [hx, norm_ofLp_eq_len, WithLp.ofLp_sub]
    rwa [dot_sub_left] at h
  have hUpper : (F₁ - F₂) w ≤ ‖F₁ - F₂‖ * ‖W‖ := by
    rw [hW]
    apply (Real.le_norm_self _).trans
    exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥V ℝ _ _ _ _ testNormedSpace _ _ _ (F₁ - F₂) w
  have hValue : ‖W.value‖ ≤ C * ‖W.grad‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top W.grad)) hPoincare
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC), ← Lp.norm_def]
      using h
  have hNorm : ‖W‖ ≤ (1 + C) * ‖W.grad‖ := calc
    ‖W‖ ≤ ‖W.value‖ + ‖W.grad‖ := sobolev_norm_le_add W
    _ ≤ C * ‖W.grad‖ + ‖W.grad‖ := add_le_add_left hValue _
    _ = (1 + C) * ‖W.grad‖ := by ring
  change W = U₁ - U₂ at hw
  rw [← hw]
  exact rpow_le_of_energy hp hν (by linarith : 0 ≤ 1 + C) (norm_nonneg _) (norm_nonneg _)
    (@ContinuousLinearMap.opNorm_nonneg ℝ ℝ ↥V ℝ _ _ _ _ testNormedSpace _ _ (F₁ - F₂))
    hNorm (hLower.trans hUpper)

/-- `energylem#stability`: dual-norm stability of
energy solutions with equal Dirichlet traces or with zero Neumann means. One constant, depending
only on `Ω`, `p`, and `ν`, works in both cases. -/
theorem energylem.stability {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) (ν : ℝ) (hν : 0 < ν) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∃ c : ℝ, 0 < c ∧
      ∀ (Λ : ℝ) (hνΛ : ν < Λ) (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
        let solves (P : Problem) (F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
            (U : SobolevSpace Ω p) : Prop :=
          ∀ φ : ↥(P.testSubmodule Ω p),
            ∫ x in (Ω : Set (Fin n → ℝ)),
              dot (a x (WithLp.ofLp (U.grad x)))
                (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = F φ
        (∀ (F₁ F₂ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
            (U₁ U₂ : SobolevSpace Ω p),
          solves .dirichlet F₁ U₁ → solves .dirichlet F₂ U₂ →
          (Submodule.Quotient.mk U₁ : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk U₂ →
          ‖U₁ - U₂‖ ^ (p - 1) ≤ c * ‖F₁ - F₂‖) ∧
        (∀ (F₁ F₂ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
            (U₁ U₂ : SobolevSpace Ω p),
          solves .neumann F₁ U₁ → solves .neumann F₂ U₂ →
          (∫ x in (Ω : Set (Fin n → ℝ)), U₁.value x) = 0 →
          (∫ x in (Ω : Set (Fin n → ℝ)), U₂.value x) = 0 →
          ‖U₁ - U₂‖ ^ (p - 1) ≤ c * ‖F₁ - F₂‖) := by
  have : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨C, hC, hPoincare⟩ := eq_poincare Ω hΩb hΩc hΩL p
  obtain ⟨hDirichlet, hNeumann⟩ := hPoincare p hp hpn le_rfl
  refine ⟨(1 + C) ^ p / ν, div_pos (Real.rpow_pos_of_pos (by linarith) _) hν, ?_⟩
  intro Λ hνΛ a ha hg
  have hInt := integrable_energy_test hΩb hp hpn hν hνΛ ha hg
  constructor
  · intro F₁ F₂ U₁ U₂ h₁ h₂ hTrace
    have hZero : U₁ - U₂ ∈ zeroTraceSubspace Ω p := (Submodule.Quotient.eq _).1 hTrace
    let w : ↥(Problem.dirichlet.testSubmodule Ω p) := ⟨U₁ - U₂, hZero⟩
    exact stability_of_difference hp hpn hν hνΛ hC hg (Problem.dirichlet.testSubmodule Ω p)
      F₁ F₂ U₁ U₂ w rfl (hDirichlet _ hZero) (fun U => hInt U _) (h₁ w) (h₂ w)
  · intro F₁ F₂ U₁ U₂ h₁ h₂ hMean₁ hMean₂
    have hValue : (U₁ - U₂).value = U₁.value - U₂.value := rfl
    have hMean : ∫ x in (Ω : Set (Fin n → ℝ)), (U₁ - U₂).value x = 0 := by
      have hIntegrable (U : SobolevSpace Ω p) :
          Integrable (⇑U.value) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        (Lp.memLp U.value).integrable (ENNReal.one_le_ofReal.2 Fact.out)
      calc
        _ = ∫ x in (Ω : Set (Fin n → ℝ)), U₁.value x - U₂.value x :=
          integral_congr_ae (by rw [hValue]; exact Lp.coeFn_sub _ _)
        _ = 0 := by rw [integral_sub (hIntegrable _) (hIntegrable _), hMean₁, hMean₂, sub_zero]
    let w : ↥(Problem.neumann.testSubmodule Ω p) := ⟨U₁ - U₂, Submodule.mem_top⟩
    exact stability_of_difference hp hpn hν hνΛ hC hg (Problem.neumann.testSubmodule Ω p)
      F₁ F₂ U₁ U₂ w rfl (hNeumann _ hMean) (fun U => hInt U _) (h₁ w) (h₂ w)

end PLaplace.Paper

end
