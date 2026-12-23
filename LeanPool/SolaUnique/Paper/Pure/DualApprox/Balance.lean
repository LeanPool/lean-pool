/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
public import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
import LeanPool.SolaUnique.Library.Classical.DualSeparation.SmoothLoads
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Dual Approx: Balance -/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace PLaplace.Paper

private theorem neumann_pairing_one {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (α : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (Lα : StrongDual ℝ (Problem.neumann.testSubmodule Ω p))
    (hLα : IsEnergyPairing .neumann Ω hΩb hΩL p α Lα) :
    Lα ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = α Set.univ := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have htest : Problem.neumann.IsSmoothTest Ω (fun _ => 1) := by
    change ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ))
    exact contDiff_const
  obtain ⟨w, hw, _, hLw⟩ := hLα _ htest
  have hone : (oneSobolev Ω hΩb p).value =ᵐ[μ] fun _ => (1 : ℝ) :=
    MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have heq : w = ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ := by
    apply Subtype.ext
    have hae := hw.trans hone.symm
    exact Subtype.ext (WithLp.ofLp_injective _
      (Prod.ext (Lp.ext hae) (Lp.ext (sobolev_grad_ae_eq hae))))
  let : IsFiniteMeasure α.variation := α.totalVariation_eq_variation ▸
    inferInstanceAs (IsFiniteMeasure α.totalVariation)
  rw [← heq, hLw, VectorMeasure.integral_const]
  simp

private theorem norm_oneSobolev_eq_volume {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] :
    ‖oneSobolev Ω hΩb p‖ = (volume (Ω : Set (Fin n → ℝ)) ^ (1 / p)).toReal := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp : 1 ≤ p := Fact.out
  have hLp : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  let h := (memLp_const (μ := μ) (p := ENNReal.ofReal p) (1 : ℝ))
  change ‖WithLp.toLp (ENNReal.ofReal p)
    (h.toLp (fun _ => 1), (0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ))‖ = _
  rw [WithLp.norm_toLp_fst, Lp.norm_toLp,
    eLpNorm_const' _ (ENNReal.ofReal_ne_zero_iff.2 (by linarith)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith), Measure.restrict_apply_univ]
  simp

private theorem norm_bump_load_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {η₀ : (Fin n → ℝ) → ℝ}
    (hd : ContDiff ℝ ∞ η₀) (hc : HasCompactSupport η₀)
    {V : Submodule ℝ (SobolevSpace Ω p)} (G : StrongDual ℝ V)
    (hG : ∀ v : V, G v = ∫ x in (Ω : Set (Fin n → ℝ)), η₀ x * (v : SobolevSpace Ω p).value x) :
    ‖G‖ ≤ (eLpNorm η₀ (ENNReal.ofReal p).conjExponent volume).toReal := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let iN : NormedAddCommGroup V := inferInstance
  let iS : NormedSpace ℝ V := inferInstance
  let q := (ENNReal.ofReal p).conjExponent
  have hη : MemLp η₀ q volume := hd.continuous.memLp_of_hasCompactSupport hc
  refine @ContinuousLinearMap.opNorm_le_bound ℝ ℝ V ℝ _ _ _ _ iS _ (RingHom.id ℝ)
    G _ ENNReal.toReal_nonneg fun v => ?_
  let u := (v : SobolevSpace Ω p).value
  have hui := Lp.memLp u
  have hmeas := (hη.restrict (Ω : Set (Fin n → ℝ))).aestronglyMeasurable
  have hprod : MemLp (fun x => u x * η₀ x) 1 μ :=
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hui (hη.restrict (Ω : Set (Fin n → ℝ)))
  have hb : eLpNorm (fun x => u x * η₀ x) 1 μ ≤
      eLpNorm u (ENNReal.ofReal p) μ * eLpNorm η₀ q volume := by
    have hh := eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (p := ENNReal.ofReal p) (q := q) (r := 1)
      (ContinuousLinearMap.mul ℝ ℝ) hui.aestronglyMeasurable hmeas
    rw [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one, one_mul] at hh
    exact hh.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  have hEval : G v = ∫ x, u x * η₀ x ∂μ :=
    (hG v).trans (integral_congr_ae (ae_of_all _ fun x => mul_comm (η₀ x) (u x)))
  rw [hEval]
  calc ‖∫ x, u x * η₀ x ∂μ‖ ≤ ∫ x, ‖u x * η₀ x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x => u x * η₀ x) 1 μ).toReal := by
      have hi := memLp_one_iff_integrable.1 hprod
      rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hi, ENNReal.toReal_ofReal
          (integral_nonneg fun _ => norm_nonneg _)]
    _ ≤ (eLpNorm u (ENNReal.ofReal p) μ * eLpNorm η₀ q volume).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hui.eLpNorm_ne_top hη.eLpNorm_ne_top) hb
    _ ≤ _ := by
      rw [ENNReal.toReal_mul, ← Lp.norm_def, mul_comm]
      exact mul_le_mul_of_nonneg_left (sobolev_norm_value_le _) ENNReal.toReal_nonneg

private theorem correction_bounds {D B ε ε' d : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hε' : 0 ≤ ε') (hd : |d| ≤ ε' * D) (htol : ε' * (1 + D + D * B) = ε) :
    |d| ≤ ε ∧ ε' + |d| * B ≤ ε := by
  have hDB := mul_nonneg hD hB
  constructor
  · rw [← htol]
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) hε')
  · calc ε' + |d| * B ≤ ε' + (ε' * D) * B :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hB)
      _ ≤ ε' * (1 + D + D * B) := by
          nlinarith [mul_nonneg hε' hD]
      _ = ε := htol

private theorem norm_corrected_load_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₀ G Lα : E →L[ℝ] ℝ) {d B ε ε' : ℝ} (hG : ‖G‖ ≤ B) (hF₀ : ‖F₀ - Lα‖ ≤ ε')
    (h : ε' + |d| * B ≤ ε) : ‖F₀ + d • G - Lα‖ ≤ ε := by
  rw [add_sub_right_comm]
  calc ‖F₀ - Lα + d • G‖ ≤ ‖F₀ - Lα‖ + ‖d • G‖ := norm_add_le _ _
    _ ≤ ε' + |d| * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hF₀ (mul_le_mul_of_nonneg_left hG (abs_nonneg _))
    _ ≤ ε := h

private theorem corrected_mass_and_l1 {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {η₀ f₀ : (Fin n → ℝ) → ℝ} (hη₀ : IsUnitBump Ω η₀)
    (hf₀ : Problem.dirichlet.IsSmoothTest Ω f₀) {M : ℝ≥0∞}
    (hf₀M : eLpNorm f₀ 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ M) {a ε : ℝ}
    (hd : |a - ∫ x in (Ω : Set (Fin n → ℝ)), f₀ x| ≤ ε) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let f := f₀ + (a - ∫ x, f₀ x ∂μ) • η₀
    eLpNorm f 1 μ ≤ M + ENNReal.ofReal ε ∧ ∫ x, f x ∂μ = a := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let d := a - ∫ x, f₀ x ∂μ
  have hη : Problem.dirichlet.IsSmoothTest Ω η₀ := ⟨hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have hf₀i := memLp_one_iff_integrable.1 (H3_memLp_test hf₀ 1)
  have hηi := memLp_one_iff_integrable.1 (H3_memLp_test hη 1)
  have hηL1 : eLpNorm η₀ 1 μ = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hηi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hηi]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hη₀.2.2.2.1 _)]
    rw [hη₀.2.2.2.2, ENNReal.ofReal_one]
  change eLpNorm (f₀ + d • η₀) 1 μ ≤ _ ∧ ∫ x, (f₀ + d • η₀) x ∂μ = _
  constructor
  · calc eLpNorm (f₀ + d • η₀) 1 μ ≤ eLpNorm f₀ 1 μ + eLpNorm (d • η₀) 1 μ :=
          eLpNorm_add_le le_rfl
      _ ≤ M + ENNReal.ofReal ε := by
          apply add_le_add hf₀M
          rw [eLpNorm_const_smul d η₀ 1 μ, hηL1, mul_one, ← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal hd
  · change (∫ x, f₀ x + d * η₀ x ∂μ) = a
    rw [integral_add hf₀i (hηi.const_mul d), integral_const_mul, hη₀.2.2.2.2, mul_one]
    dsimp [d]
    ring

private theorem load_add_bump {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {V : Submodule ℝ (SobolevSpace Ω p)}
    {η₀ f₀ : (Fin n → ℝ) → ℝ} (hη : Problem.dirichlet.IsSmoothTest Ω η₀)
    (hf₀ : Problem.dirichlet.IsSmoothTest Ω f₀) (F₀ G : StrongDual ℝ V)
    (hF₀ : ∀ φ : V,
      F₀ φ = ∫ x in (Ω : Set (Fin n → ℝ)), f₀ x * (φ : SobolevSpace Ω p).value x)
    (hG : ∀ φ : V,
      G φ = ∫ x in (Ω : Set (Fin n → ℝ)), η₀ x * (φ : SobolevSpace Ω p).value x)
    (d : ℝ) (φ : V) :
    (F₀ + d • G) φ =
      ∫ x in (Ω : Set (Fin n → ℝ)), (f₀ + d • η₀) x * (φ : SobolevSpace Ω p).value x := by
  change F₀ φ + d * G φ = _
  rw [hF₀ φ, hG φ, ← integral_const_mul, ← integral_add (H3_integrable_mul hf₀ _)
    ((H3_integrable_mul hη _).const_mul d)]
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]

/-- `lem:dual-approx#balance`: for the fixed unit bump, choose the dual
tolerance before the smooth approximant. Correcting its mass with the bump keeps both errors
within the prescribed tolerance and gives the exact Neumann mass. -/
theorem lem_dual_approx.balance {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (_hp : 2 < p) (_hpn : p < n)
    (m : ℝ≥0∞) (η₀ : (Fin n → ℝ) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧
      ∀ (Ω : TopologicalSpace.Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_ : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
        (_ : volume (Ω : Set (Fin n → ℝ)) = m) (_ : IsUnitBump Ω η₀)
        (α : SignedMeasure ↥(Problem.neumann.carrier Ω))
        (_ : IsEnergyMeasure .neumann Ω hΩb p α)
        (Lα : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
        (_ : IsEnergyPairing .neumann Ω hΩb hΩL p α Lα)
        (f₀ : (Fin n → ℝ) → ℝ) (_ : Problem.dirichlet.IsSmoothTest Ω f₀)
        (_ : eLpNorm f₀ 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ α.totalVariation Set.univ)
        (F₀ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
        (_ : ∀ φ : ↥(Problem.neumann.testSubmodule Ω p),
          F₀ φ = ∫ x in (Ω : Set (Fin n → ℝ)), f₀ x * (φ : SobolevSpace Ω p).value x)
        (_ : ‖F₀ - Lα‖ ≤ ε'),
        let f := fun x => f₀ x + (α Set.univ - ∫ y in (Ω : Set (Fin n → ℝ)), f₀ y) * η₀ x
        Problem.dirichlet.IsSmoothTest Ω f ∧
          eLpNorm f 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
            α.totalVariation Set.univ + ENNReal.ofReal ε ∧
          (∃ F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
            (∀ φ : ↥(Problem.neumann.testSubmodule Ω p),
              F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x) ∧
            ‖F - Lα‖ ≤ ε) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), f x = α Set.univ := by
  let D := (m ^ (1 / p)).toReal
  let B := (eLpNorm η₀ (ENNReal.ofReal p).conjExponent volume).toReal
  let C := 1 + D + D * B
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε' := ε / C
  have hε'C : ε' * C = ε := div_mul_cancel₀ _ hC.ne'
  have hε' : 0 < ε' := div_pos hε hC
  refine ⟨ε', hε', ?_⟩
  intro Ω hΩb _ hΩL hm hη₀ α _ Lα hLα f₀ hf₀ hf₀M F₀ hF₀ hF₀err
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let V := Problem.neumann.testSubmodule Ω p
  let iN : NormedAddCommGroup V := inferInstance
  let iS : NormedSpace ℝ V := inferInstance
  let one : V := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hone : (one : SobolevSpace Ω p).value =ᵐ[μ] fun _ => (1 : ℝ) :=
    MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have honeN : ‖one‖ = D := by
    change ‖oneSobolev Ω hΩb p‖ = D
    rw [norm_oneSobolev_eq_volume, hm]
  have hη : Problem.dirichlet.IsSmoothTest Ω η₀ := ⟨hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  obtain ⟨G, hG⟩ := H3_exists_load V hη
  have hGnorm : ‖G‖ ≤ B := norm_bump_load_le hη.1 hη.2.1 G hG
  let d := α Set.univ - ∫ x, f₀ x ∂μ
  let f : (Fin n → ℝ) → ℝ := f₀ + d • η₀
  have hf : Problem.dirichlet.IsSmoothTest Ω f :=
    H3_isSmoothTest_add hf₀ (H3_isSmoothTest_const_mul hη d)
  have hFone : F₀ one = ∫ x, f₀ x ∂μ := by
    rw [hF₀ one]
    apply integral_congr_ae
    filter_upwards [hone] with x hx
    change f₀ x * (one : SobolevSpace Ω p).value x = f₀ x
    rw [hx, mul_one]
  let R : StrongDual ℝ V := F₀ - Lα
  have hR : ‖R‖ ≤ ε' := hF₀err
  have hdle : |d| ≤ ε' * D := by
    have heq : d = -(R one) := by
      change d = -(F₀ one - Lα one)
      rw [hFone, neumann_pairing_one Ω hΩb hΩL p α Lα hLα]
      exact neg_sub _ _ |>.symm
    rw [heq, abs_neg, ← Real.norm_eq_abs, ← honeN]
    exact (@ContinuousLinearMap.le_opNorm ℝ ℝ V ℝ _ _ _ _ iS _ (RingHom.id ℝ)
      _ R one).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have ⟨hL1, hdual⟩ := correction_bounds hD hB hε'.le hdle hε'C
  have ⟨hmassbound, hmass⟩ := corrected_mass_and_l1 hη₀ hf₀ hf₀M hL1
  have hload := load_add_bump hη hf₀ F₀ G hF₀ hG d
  have herror := @norm_corrected_load_le V iN iS F₀ G Lα d B ε ε' hGnorm hF₀err hdual
  exact ⟨hf, hmassbound, ⟨F₀ + d • G, hload, herror⟩, hmass⟩

end PLaplace.Paper

end
