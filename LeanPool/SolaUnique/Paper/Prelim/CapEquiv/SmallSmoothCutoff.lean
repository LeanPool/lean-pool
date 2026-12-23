/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests

import LeanPool.SolaUnique.Library.Capacity.Outer.Compact
import LeanPool.SolaUnique.Library.Capacity.Outer.Null
import LeanPool.SolaUnique.Library.Classical.SobolevDual.Gradient
import LeanPool.SolaUnique.Library.Common.ScalarComposition

/-! # Cap Equiv: Small Smooth Cutoff -/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PLaplace.Paper.lem_cap_equiv

private theorem transition_energy_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (D : Set (Fin n → ℝ)) {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {L : ℝ} (hL : 0 ≤ L) (hderiv : ∀ t, |deriv Real.smoothTransition t| ≤ L) :
    (∫⁻ x in D, ENNReal.ofReal
      (len (fun i => fderiv ℝ (Real.smoothTransition ∘ φ) x (Pi.single i 1)) ^ p)) ≤
      ENNReal.ofReal (L ^ p) *
        ∫⁻ x in D, ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL _)]
  apply ENNReal.ofReal_le_ofReal
  have hfd : fderiv ℝ (Real.smoothTransition ∘ φ) x =
      deriv Real.smoothTransition (φ x) • fderiv ℝ φ x :=
    (HasDerivAt.comp_hasFDerivAt x
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (φ x)).hasDerivAt
      (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  have hcoords : (fun i => fderiv ℝ (Real.smoothTransition ∘ φ) x (Pi.single i 1)) =
      deriv Real.smoothTransition (φ x) • (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    rw [hfd]
    rfl
  rw [hcoords, len_smul, Real.mul_rpow (abs_nonneg _) (len_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hderiv _) hp)
    (Real.rpow_nonneg (len_nonneg _) _)

/-- `lem:cap-equiv#small-smooth-cutoff`.
A compact polar set has a smooth cutoff of arbitrarily small whole-space Sobolev norm
supported in any prescribed open neighborhood. -/
theorem small_smooth_cutoff {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ {K : Set (Fin n → ℝ)}, IsCompact K → IsPolar p K →
    ∀ {O : Set (Fin n → ℝ)}, IsOpen O → K ⊆ O →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∃ G : Set (Fin n → ℝ), IsOpen G ∧ K ⊆ G ∧ Set.EqOn ψ (fun _ => 1) G) ∧
        ∃ v : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p,
          v.value =ᵐ[volume] ψ ∧ ‖v‖ ≤ ε := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro K hK hpolar O hO hKO ε hε
  have hp₁ : 1 < p := by linarith
  have hp₀ : 0 < p := by linarith
  have hn : 0 < n := by exact_mod_cast hp₀.trans hpn
  obtain ⟨r, hr, hrO⟩ := hK.exists_thickening_subset_open hO hKO
  let D : Opens (Fin n → ℝ) := ⟨Metric.thickening r K, Metric.isOpen_thickening⟩
  have hD : Bornology.IsBounded (D : Set (Fin n → ℝ)) := hK.isBounded.thickening
  have hKD : K ⊆ (D : Set (Fin n → ℝ)) := Metric.self_subset_thickening hr K
  have hcost : Capacity.smoothCost D p K = 0 := by
    rw [← Capacity.condenser_eq_smoothCost hp₁ D hK hKD]
    exact (Capacity.condenser_eq_zero_iff hn hp₁ D hD hKD).2 hpolar
  obtain ⟨C, hC, hnorm⟩ := N2_norm_le_grad (p := p) hn hD
  obtain ⟨L, hL, hderiv⟩ := exists_bound_deriv_smoothTransition
  let δ := ε / (C + 1)
  let t := δ / (L + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hlt : Capacity.smoothCost D p K < ENNReal.ofReal (t ^ p) := by
    rw [hcost]
    exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht p)
  unfold Capacity.smoothCost at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨φ, hφ, hφc, hφs, ⟨G, hG, hKG, -, hφG⟩, henergy⟩ := hlt
  let ψ := Real.smoothTransition ∘ φ
  have hψ : ContDiff ℝ ∞ ψ := (Real.smoothTransition.contDiff (n := ⊤)).comp hφ
  have hψc : HasCompactSupport ψ := hφc.comp_left Real.smoothTransition.zero
  have hψs : tsupport ψ ⊆ (D : Set (Fin n → ℝ)) :=
    (tsupport_comp_subset Real.smoothTransition.zero φ).trans hφs
  obtain ⟨w, hw, hwv, hwg⟩ := exists_zeroTrace_of_smooth_compactSupport D p ψ hψ hψc hψs
  have hgrad : ‖w.grad‖ ≤ δ := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) hδ.le hp₀).1
    apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hδ.le _)).1
    rw [Capacity.Q4_ofReal_norm_grad_rpow w hwg]
    calc
      _ ≤ ENNReal.ofReal ((L + 1) ^ p) *
          ∫⁻ x in (D : Set (Fin n → ℝ)),
            ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) :=
        transition_energy_le hp₀.le D hφ (by positivity)
          (fun x => (hderiv x).trans (le_add_of_nonneg_right zero_le_one))
      _ ≤ ENNReal.ofReal ((L + 1) ^ p) * ENNReal.ofReal (t ^ p) :=
        mul_le_mul' le_rfl henergy.le
      _ = ENNReal.ofReal (δ ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) ht.le]
        congr 2
        change (L + 1) * (δ / (L + 1)) = δ
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨Z, hZ⟩ := exists_zeroExtension D p
  let z : zeroTraceSubspace D p := ⟨w, hw⟩
  refine ⟨ψ, hψ, hψc, hψs.trans hrO,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ⟨G, hG, hKG, fun x hx => Real.smoothTransition.one_of_one_le (hφG x hx)⟩,
    Z z, ?_, ?_⟩
  · filter_upwards [(hZ z).1, (ae_restrict_iff' D.isOpen.measurableSet).1 hwv] with x hx hwx
    rw [hx]
    by_cases hmem : x ∈ (D : Set (Fin n → ℝ))
    · exact (indicator_of_mem hmem _).trans (hwx hmem)
    · exact (indicator_of_notMem hmem _).trans
        (image_eq_zero_of_notMem_tsupport (fun hs => hmem (hψs hs))).symm
  · calc
      ‖Z z‖ = ‖z‖ := Z.norm_map z
      _ ≤ C * ‖w.grad‖ := hnorm z
      _ ≤ (C + 1) * δ := mul_le_mul (by linarith) hgrad (norm_nonneg _) (by positivity)
      _ = ε := by
        change (C + 1) * (ε / (C + 1)) = ε
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]

end PLaplace.Paper.lem_cap_equiv

end
