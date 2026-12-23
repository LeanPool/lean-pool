/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.Classical.DualSeparation.Closure
import LeanPool.SolaUnique.Library.Classical.DualSeparation.SmoothLoads
import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Budget
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
import LeanPool.SolaUnique.Paper.Prelim.Qc

/-! # Dual Approx: Separation -/

public section

open MeasureTheory Filter
open scoped ContDiff ENNReal

namespace PLaplace.Paper

private theorem abs_bound_of_smooth_budget {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {u : (Fin n → ℝ) → ℝ}
    (hum : Measurable u) (hui : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M : NNReal) (hM : 0 < M) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f →
      (∫ x in (Ω : Set (Fin n → ℝ)), |f x|) ≤ M →
      (∫ x in (Ω : Set (Fin n → ℝ)), f x * u x) ≤ a) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |u x| ≤ a / M := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have one_sided {v : (Fin n → ℝ) → ℝ} (hvm : Measurable v) (hvi : Integrable v μ)
      (hv : ∀ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f →
        (∫ x in (Ω : Set (Fin n → ℝ)), |f x|) ≤ M →
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * v x) ≤ a) :
      ∀ᵐ x ∂μ, v x ≤ a / M := by
    by_contra hfail
    have hpos : μ {x | a / M < v x} ≠ 0 := by
      simpa only [ae_iff, not_le] using hfail
    have hMr : (0 : ℝ) < M := NNReal.coe_pos.2 hM
    have hthreshold : ∃ t : ℝ, a < M * t ∧ μ {x | t < v x} ≠ 0 := by
      by_contra! hnull
      have hcover : {x | a / M < v x} ⊆
          ⋃ j : ℕ, {x | a / M + 1 / ((j : ℝ) + 1) < v x} := by
        intro x hx
        have hx' : a / (M : ℝ) < v x := hx
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hx')
        exact Set.mem_iUnion.2 ⟨j, by dsimp; linarith⟩
      refine hpos (measure_mono_null hcover (measure_iUnion_null fun j => hnull _ ?_))
      have hlt : a / (M : ℝ) < a / (M : ℝ) + 1 / ((j : ℝ) + 1) :=
        lt_add_of_pos_right _ (by positivity)
      exact mul_comm (M : ℝ) _ ▸ (div_lt_iff₀ hMr).1 hlt
    obtain ⟨t, ht, hvt⟩ := hthreshold
    obtain ⟨f, hf, hfM, hfa⟩ := Y2_exists_smooth_gt Ω hΩb.measure_lt_top.ne hvm hvi
      M hM ha ht hvt
    exact hfa.not_ge (hv f hf hfM)
  have hplus := one_sided hum hui h
  have hminus := one_sided (v := fun x => -u x) hum.neg hui.neg fun f hf hfM => by
    have hh := h (fun x => -f x) (Y2_isSmoothTest_neg hf) (by simpa only [abs_neg] using hfM)
    simpa only [mul_neg, neg_mul] using hh
  filter_upwards [hplus, hminus] with x hx hx'
  exact abs_le.2 ⟨neg_le.mp hx', hx⟩

private theorem pairing_le_of_ae_bound {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (α : SignedMeasure ↥(P.carrier Ω)) (hα : IsEnergyMeasure P Ω hΩb p α)
    (Lα : StrongDual ℝ (P.testSubmodule Ω p)) (hLα : IsEnergyPairing P Ω hΩb hΩL p α Lα)
    (v : P.testSubmodule Ω p) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |(v : SobolevSpace Ω p).value x| ≤ A) :
    Lα v ≤ A * α.totalVariation.real Set.univ := by
  let w : SobolevSpace Ω p := v
  have hp₁ := one_lt_two.trans hp
  have hm := (Lp.memLp w.value).aestronglyMeasurable
  have hnorm : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ‖w.value x‖ ≤ A := by
    simpa only [Real.norm_eq_abs] using hA
  have hmem := memLp_top_of_bound hm A hnorm
  have hess := eLpNormEssSup_le_of_ae_bound hnorm
  rw [← eLpNorm_exponent_top hm] at hess
  have ⟨g, hg, _⟩ := ((lem_qc p hp hpn).2.1 Ω hΩb hΩc hΩL).1 w
  have hqe := (((lem_qc p hp hpn).2.2.2.2.2.1 Ω hΩb hΩc hΩL) w w g g hg hg).2.2.2.1 hmem
  have hsub : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact Set.Subset.rfl
  have hgP : IsQuasiRepOn p P Ω hΩb hΩL w g := by
    cases P with
    | neumann => exact hg
    | dirichlet =>
      refine ⟨?_, hg.2.1, ?_⟩
      · intro ε hε
        obtain ⟨U, hUo, hUcap, hcont⟩ := hg.1 ε hε
        exact ⟨U, hUo, hUcap, hcont.mono (Set.sdiff_subset_sdiff_left subset_closure)⟩
      · intro W F hW hF
        have h : IsPolar p {x | x ∈ closure (Ω : Set (Fin n → ℝ)) ∧ ¬ g x = F x} :=
          hg.2.2 W F hW hF
        have hsubset : {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ ¬ g x = F x} ⊆
            {x | x ∈ closure (Ω : Set (Fin n → ℝ)) ∧ ¬ g x = F x} :=
          fun _ hx => ⟨subset_closure hx.1, hx.2⟩
        exact isPolar_mono hsubset h
  have ⟨hdiffuse, _, hpair⟩ := (energylem_measure Ω hΩb hΩc hΩL p hp hpn).1 P α hα
  have hS : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hae := PLaplace.Capacity.ae_of_qe_of_diffuse hp₁ (P.carrier Ω) hS hdiffuse
    (P₀ := fun x => |g x| ≤ (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal)
    (isPolar_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hsub x.2, hx⟩) hqe)
  obtain ⟨_, heq⟩ := hpair Lα hLα v hmem g hgP
  rw [heq]
  have hbound : ∀ᵐ x : ↥(P.carrier Ω) ∂α.variation, ‖g (x : Fin n → ℝ)‖ ≤ A := by
    rw [← α.totalVariation_eq_variation]
    simpa only [Real.norm_eq_abs] using hae.mono fun _ hx =>
      hx.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq
        (ENNReal.toReal_ofReal hA0))
  let : IsFiniteMeasure α.variation := α.totalVariation_eq_variation ▸
    inferInstanceAs (IsFiniteMeasure α.totalVariation)
  have hB : ‖((ContinuousLinearMap.lsmul ℝ ℝ).flip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  calc _ ≤ ‖∫ᵛ x, g (x : Fin n → ℝ) ∂<•α‖ := le_abs_self _
    _ ≤ A * ‖((ContinuousLinearMap.lsmul ℝ ℝ).flip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        α.variation.real Set.univ := VectorMeasure.norm_integral_le_of_norm_le_const hbound
    _ ≤ _ := by
      rw [← α.totalVariation_eq_variation]
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB hA0) (show 0 ≤ α.totalVariation.real Set.univ from
            measureReal_nonneg)

/-- `lem:dual-approx#separation`: a nonzero energy measure lies in the
norm closure of the smooth density loads whose mass is at most its total variation. -/
theorem lem_dual_approx.separation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (α : SignedMeasure ↥(P.carrier Ω)) (hα : IsEnergyMeasure P Ω hΩb p α) (hα₀ : α ≠ 0)
    (Lα : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hLα : IsEnergyPairing P Ω hΩb hΩL p α Lα)
    (ε' : ℝ) (hε' : 0 < ε') :
    ∃ f₀ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f₀ ∧
      eLpNorm f₀ 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ α.totalVariation Set.univ ∧
      ∃ F₀ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
        (∀ φ : ↥(P.testSubmodule Ω p),
          F₀ φ = ∫ x in (Ω : Set (Fin n → ℝ)), f₀ x * (φ : SobolevSpace Ω p).value x) ∧
        ‖F₀ - Lα‖ ≤ ε' := by
  let V := P.testSubmodule Ω p
  let iN : NormedAddCommGroup V := inferInstance
  let iS : NormedSpace ℝ V := inferInstance
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let M : NNReal := (α.totalVariation Set.univ).toNNReal
  have hM : 0 < M := by
    apply NNReal.coe_pos.1
    change 0 < (α.totalVariation Set.univ).toReal
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro hzero
    apply hα₀
    ext E hE
    exact α.null_of_totalVariation_zero (measure_mono_null (Set.subset_univ E) hzero)
  let C : Set (StrongDual ℝ V) := { F | ∃ f : (Fin n → ℝ) → ℝ,
    Problem.dirichlet.IsSmoothTest Ω f ∧ (∫ x, |f x| ∂μ) ≤ M ∧
    ∀ v : V, F v = ∫ x, f x * (v : SobolevSpace Ω p).value x ∂μ }
  have hzero : (0 : StrongDual ℝ V) ∈ C :=
    ⟨0, isSmoothTest_zero Problem.dirichlet Ω, by simp, fun _ => by simp⟩
  have hconv : Convex ℝ C := by
    rintro F ⟨f, hf, hfM, hF⟩ G ⟨g, hg, hgM, hG⟩ a b ha hb hab
    have hf' := H3_isSmoothTest_const_mul hf a
    have hg' := H3_isSmoothTest_const_mul hg b
    refine ⟨_, H3_isSmoothTest_add hf' hg', ?_, fun v => ?_⟩
    · have hfi := (memLp_one_iff_integrable.1 (H3_memLp_test hf 1)).abs.const_mul a
      have hgi := (memLp_one_iff_integrable.1 (H3_memLp_test hg 1)).abs.const_mul b
      calc (∫ x, |a * f x + b * g x| ∂μ)
          ≤ ∫ x, a * |f x| + b * |g x| ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hfi.add hgi)
              (ae_of_all _ fun x => by
                simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
                  using abs_add_le (a * f x) (b * g x))
        _ = a * (∫ x, |f x| ∂μ) + b * (∫ x, |g x| ∂μ) := by
            rw [integral_add hfi hgi, integral_const_mul, integral_const_mul]
        _ ≤ a * M + b * M :=
            add_le_add (mul_le_mul_of_nonneg_left hfM ha) (mul_le_mul_of_nonneg_left hgM hb)
        _ = M := by rw [← add_mul, hab, one_mul]
    · change a * F v + b * G v = _
      rw [hF v, hG v, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((H3_integrable_mul hf _).const_mul a)
          ((H3_integrable_mul hg _).const_mul b)]
      congr 1
      funext x
      simp only [Pi.add_apply]
      ring
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) := by
    cases P with
    | dirichlet => exact reflexive_w1pZero Ω p (one_lt_two.trans hp)
    | neumann =>
      exact reflexive_of_isClosed_submodule (reflexive_w1p Ω p (one_lt_two.trans hp))
        ⊤ (by simp)
  have hclosure : Lα ∈ closure C := by
    by_contra hnot
    obtain ⟨Φ, a, hΦ, ha⟩ := geometric_hahn_banach_closed_point (E := StrongDual ℝ V)
        hconv.closure isClosed_closure hnot
    obtain ⟨v, rfl⟩ := hrefl Φ
    have ha₀ : 0 ≤ a := by simpa using (hΦ 0 (subset_closure hzero)).le
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    let u : (Fin n → ℝ) → ℝ := (v : SobolevSpace Ω p).value
    have hA := abs_bound_of_smooth_budget Ω hΩb (u := u)
      (Lp.stronglyMeasurable _).measurable
      ((Lp.memLp (v : SobolevSpace Ω p).value).integrable
        (ENNReal.one_le_ofReal.2 (one_lt_two.trans hp).le)) M hM ha₀ fun f hf hfM => by
      obtain ⟨F, hF⟩ := H3_exists_load V hf
      rw [← hF v]
      exact (hΦ F (subset_closure (show F ∈ C from ⟨f, hf, hfM, hF⟩))).le
    have hle := pairing_le_of_ae_bound Ω hΩb hΩc hΩL p hp hpn P α hα Lα hLα v (div_nonneg ha₀
        (NNReal.coe_nonneg M)) hA
    have hMr : (0 : ℝ) < M := NNReal.coe_pos.2 hM
    change a < Lα v at ha
    exact ha.not_ge (hle.trans_eq (div_mul_cancel₀ _ hMr.ne'))
  obtain ⟨F, ⟨f, hf, hfM, hF⟩, hdist⟩ := (Metric.mem_closure_iff (α := StrongDual ℝ V)).1
      hclosure ε' hε'
  refine ⟨f, hf, ?_, F, hF, ?_⟩
  · have hfi := memLp_one_iff_integrable.1 (H3_memLp_test hf 1)
    rw [eLpNorm_one_eq_lintegral_eNorm hfi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hfi]
    simp only [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal hfM).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  · calc ‖F - Lα‖ = dist F (Lα : StrongDual ℝ V) := (dist_eq_norm F Lα).symm
      _ = dist Lα F := dist_comm _ _
      _ ≤ ε' := hdist.le

end PLaplace.Paper

end
