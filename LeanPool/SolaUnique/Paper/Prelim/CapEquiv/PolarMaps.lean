/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Defs

import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import LeanPool.SolaUnique.Paper.Appendix.A1

/-! # Cap Equiv: Polar Maps -/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace PLaplace.Paper.lem_cap_equiv

universe u

private theorem isPolar_preimage_of_compact {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 0 < p) {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (hΨ : LipPair Ψ L₁ L₂) {E K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hKT : K ⊆ Ψ.target) (hEK : E ⊆ K) (hE : IsPolar p E) :
    IsPolar p (Ψ.source ∩ Ψ ⁻¹' E) := by
  let S : Opens (Fin n → ℝ) := ⟨Ψ.source, Ψ.open_source⟩
  let T : Opens (Fin n → ℝ) := ⟨Ψ.target, Ψ.open_target⟩
  let K' : Set (Fin n → ℝ) := Ψ.symm '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn (Ψ.continuousOn_symm.mono hKT)
  have hK'S : K' ⊆ Ψ.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact Ψ.map_target (hKT hx)
  obtain ⟨χ, hχ, hχc, hχs, -, U, hUo, hKU, hUS, hχU⟩ :=
    exists_smooth_cutoff_eq_one Ψ.open_source hK' hK'S
  obtain ⟨R, hR⟩ := exists_sobolev_restrict
    (U := (⊤ : Opens (Fin n → ℝ))) (V := T) (by simp) p
  obtain ⟨_, _, hB⟩ := exists_pullbackEquiv (n := n) p L₁ L₂
  obtain ⟨B, hBv, _, _, _⟩ := hB Ψ hΨ
  obtain ⟨Z, hZ⟩ := X8_exists_localize S p hχ hχc hχs
  let A := Z ∘L B.toContinuousLinearMap ∘L R
  let C := ‖A‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  change capacity p (Ψ.source ∩ Ψ ⁻¹' E) = 0
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  rw [zero_add]
  let ε : ℝ := (δ : ℝ) ^ p⁻¹
  have hε : 0 < ε := Real.rpow_pos_of_pos (by exact_mod_cast hδ) _
  have ht : 0 < ε / C := div_pos hε hC
  have hlt : capacity p E < ENNReal.ofReal ((ε / C) ^ p) := by
    rw [show capacity p E = 0 from hE]
    exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht p)
  obtain ⟨w, hw⟩ := iInf_lt_iff.1 hlt
  obtain ⟨⟨G, hGo, hEG, hwG⟩, hwlt⟩ := iInf_lt_iff.1 hw
  have hwn : ‖w‖ < ε / C :=
    (Real.rpow_lt_rpow_iff (norm_nonneg _) ht.le hp).1
      ((ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos ht p)).1 hwlt)
  have hAn : ‖A w‖ ≤ ε := by
    calc
      ‖A w‖ ≤ ‖A‖ * ‖w‖ := A.le_opNorm w
      _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
      _ ≤ ε := by
        rw [mul_comm C]
        exact (le_div_iff₀ hC).1 hwn.le
  let V := (Ψ.source ∩ Ψ ⁻¹' G) ∩ U
  have hVo : IsOpen V := (Ψ.isOpen_inter_preimage hGo).inter hUo
  have hVS : V ⊆ Ψ.source := fun _ hx => hx.1.1
  have hEV : Ψ.source ∩ Ψ ⁻¹' E ⊆ V := by
    intro x hx
    refine ⟨⟨hx.1, hEG hx.2⟩, hKU ?_⟩
    exact ⟨Ψ x, hEK hx.2, Ψ.left_inv hx.1⟩
  have hGimp : ∀ᵐ y ∂volume.restrict Ψ.source, Ψ y ∈ G → 1 ≤ w.value (Ψ y) := by
    have hg := (ae_restrict_iff' hGo.measurableSet).1 hwG
    exact X3_ae_comp hΨ (hg.filter_mono ae_restrict_le)
  have hAV : ∀ᵐ x ∂volume.restrict V, 1 ≤ (A w).value x := by
    filter_upwards [(hZ (B (R w))).filter_mono (ae_restrict_le (s := V)),
      ae_restrict_of_ae_restrict_of_subset hVS (hBv (R w)).1,
      ae_restrict_of_ae_restrict_of_subset hVS (X3_ae_comp hΨ (hR w)),
      ae_restrict_of_ae_restrict_of_subset hVS hGimp,
      ae_restrict_mem hVo.measurableSet] with x hz hb hr hg hx
    change 1 ≤ (Z (B (R w))).value x
    rw [hz, hχU x hx.2, one_mul, hb, hr]
    exact hg hx.1.2
  calc
    capacity p (Ψ.source ∩ Ψ ⁻¹' E) ≤ ENNReal.ofReal (‖A w‖ ^ p) :=
      iInf₂_le (A w) ⟨V, hVo, hEV, hAV⟩
    _ ≤ ENNReal.ofReal (ε ^ p) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hAn hp.le)
    _ = δ := by
      rw [show ε = (δ : ℝ) ^ p⁻¹ from rfl, ← Real.rpow_mul δ.coe_nonneg,
        inv_mul_cancel₀ hp.ne', Real.rpow_one, ENNReal.ofReal_coe_nnreal]

private theorem isPolar_preimage {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (hΨ : LipPair Ψ L₁ L₂) {E : Set (Fin n → ℝ)}
    (hET : E ⊆ Ψ.target) (hE : IsPolar p E) : IsPolar p (Ψ.source ∩ Ψ ⁻¹' E) := by
  obtain ⟨K, hK, hKT, -, hcover⟩ := W2_exists_exhaustion ⟨Ψ.target, Ψ.open_target⟩
  refine isPolar_mono (F := ⋃ j, Ψ.source ∩ Ψ ⁻¹' (E ∩ K j)) ?_ (isPolar_iUnion hp ?_)
  · intro x hx
    obtain ⟨j, hj⟩ := hcover (Ψ x) (hET hx.2)
    exact mem_iUnion.2 ⟨j, hx.1, hx.2, hj⟩
  · intro j
    exact isPolar_preimage_of_compact (zero_lt_one.trans hp) hΨ (hK j) (hKT j)
      inter_subset_right (isPolar_mono inter_subset_left hE)

/-- `lem:cap-equiv#polar-maps`: monotonicity,
countable subadditivity, the Lebesgue outer-measure bound and preservation of polar sets
by bi-Lipschitz homeomorphisms of open sets. -/
theorem polar_maps {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    Monotone (capacity (n := n) p) ∧
    (∀ (ι : Type u) [Countable ι] (E : ι → Set (Fin n → ℝ)),
      capacity p (⋃ i, E i) ≤ ∑' i, capacity p (E i)) ∧
    (∀ E : Set (Fin n → ℝ), volume E ≤ capacity p E) ∧
    ∀ (Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (L₁ L₂ : ℝ≥0),
      LipPair Ψ L₁ L₂ →
      (∀ E ⊆ Ψ.target, IsPolar p E → IsPolar p (Ψ.source ∩ Ψ ⁻¹' E)) ∧
      (∀ E ⊆ Ψ.source, IsPolar p E → IsPolar p (Ψ '' E)) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp' : 1 < p := by linarith
  refine ⟨(A1.{u} hp hpn).1.1, ?_, Capacity.volume_le_wholeCap hp', ?_⟩
  · intro ι _ E
    exact (A1.{u} hp hpn).1.2.1 ι E
  · intro Ψ L₁ L₂ hΨ
    refine ⟨fun E hET hE => isPolar_preimage hp' hΨ hET hE, fun E hES hE => ?_⟩
    rw [Ψ.image_eq_target_inter_inv_preimage hES]
    exact isPolar_preimage hp' (X3_lipPair_symm hΨ) hES hE

end PLaplace.Paper.lem_cap_equiv

end
