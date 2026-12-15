/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
public import LeanPool.C179Clock.C179Fold.QuotientFold
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Almost-everywhere on the *actual quotient ports* under any s-finite
chart law absolutely continuous to Lebesgue. Includes positive-height
hyperbolic-area chart density restricted to any measurable fundamental
patch of finite mass. No measurability of an uncountable adaptive
quantifier is presumed: compact inner approximation proves the transfer. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify Matrix UpperHalfPlane MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane ENNReal
noncomputable section

private theorem ae_push_finite {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {f : X → Y} (hf : Continuous f) {P : Y → Prop} (H : ∀ᵐ x ∂μ, P (f x)) :
    ∀ᵐ y ∂μ.map f, P y := by
  rw [ae_iff] at H ⊢
  let B := {y | ¬ P y}
  change μ (f ⁻¹' B)=0 at H
  change μ.map f B=0
  by_contra h
  obtain ⟨N,hsub,hNm,hN⟩ := exists_measurable_superset_of_null H
  obtain ⟨K,hK,hc,hsmall⟩ := hNm.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) h
  have disj : B ⊆ (f '' K)ᶜ := by
    intro y hy
    rintro ⟨x,hx,rfl⟩
    exact hK hx (hsub hy)
  have M := measure_mono (μ := μ.map f) disj
  rw [Measure.map_apply hf.measurable (hc.image hf).isClosed.measurableSet.compl] at M
  have bound : μ (f ⁻¹' (f '' K)ᶜ) ≤ μ Kᶜ :=
    measure_mono (fun x hx hKx => hx ⟨x,hKx,rfl⟩)
  have E : μ Kᶜ = μ (Nᶜ \ K) := by
    rw [show Nᶜ \ K = Kᶜ \ N by ext; simp [and_comm],measure_sdiff_null hN]
  exact (not_lt_of_ge (M.trans (bound.trans E.le))) hsmall

theorem chart_open : IsOpen chartSet :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt continuous_const
    (continuous_apply 3))

theorem decode_exact (x : Chart) : portTuple (leftPort x) (rightPort x)=x.val := by
  funext i; fin_cases i <;> rfl

theorem quotientPorts_continuous (Γ : Subgroup PGL(2, ℝ)) : Continuous (quotientPorts Γ) := by
  have co (i : Fin 4) : Continuous (fun x : Chart => ((x.val i : ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have hL : Continuous leftPort := by
    apply Continuous.upperHalfPlaneMk
    simp only [Complex.mk_eq_add_mul_I]
    exact (co 0).add ((co 1).mul continuous_const)
  have hR : Continuous rightPort := by
    apply Continuous.upperHalfPlaneMk
    simp only [Complex.mk_eq_add_mul_I]
    exact (co 2).add ((co 3).mul continuous_const)
  exact (continuous_quotient_mk'.comp hL).prodMk (continuous_quotient_mk'.comp hR)

attribute [local instance] surfaceMS surfaceBS

local instance surfaceC (Γ : Subgroup PGL(2, ℝ)) : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => (Isometry.of_dist_eq (subgroup_dist Γ g)).continuous⟩

/-- For almost every quotient pair, every pair of representatives obeys
the chart-free trace obstruction. The projection need not be injective;
neither a Borel section nor measurability of the adaptive predicate is assumed. -/
theorem ae_surface_ports (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)]
    (μ : Measure Chart) [SFinite μ] (hac : μ ≪ chartLeb) :
    ∀ᵐ y ∂μ.map (quotientPorts Γ), QuotientFree Γ y := by
  have : LocallyCompactSpace Chart := chart_open.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (HostSurface Γ) := ContinuousConstSMul.secondCountableTopology
  have raw := ae_quotient_trace Γ
  have hc := (ae_restrict_iff_subtype chart_open.measurableSet).mp (ae_restrict_of_ae raw)
  have here : ∀ᵐ x ∂μ, QuotientFree Γ (quotientPorts Γ x) := by
    apply hac.ae_le
    filter_upwards [hc] with x hx
    exact all_representatives Γ (hx _ _ (decode_exact x).symm)
  have hq := quotientPorts_continuous Γ
  rw [←sum_sfiniteSeq μ] at here ⊢
  rw [Measure.map_sum hq.measurable.aemeasurable,Measure.ae_sum_iff]
  exact fun n => ae_push_finite _ hq (Measure.ae_sum_iff.mp here n)

/-- Hyperbolic product-area weight in the two upper-half-plane charts. -/
def pairAreaWeight (x : Chart) : ℝ≥0∞ :=
  ENNReal.ofReal (((x.val 1*x.val 3)^2)⁻¹)

/-- Pushed-forward weighted restricted charts. A chosen fundamental region
is allowed, but not needed by the theorem. No assertion about the normalization
of a separately constructed quotient Riemannian volume is made. -/
theorem ae_surface_area_patch (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)]
    (s : Set Chart) (μ : Measure Chart) [SFinite μ]
    (density : ∀ t : Set Chart, MeasurableSet t →
      μ t = ∫⁻ x in t ∩ s, pairAreaWeight x ∂chartLeb) :
    ∀ᵐ y ∂μ.map (quotientPorts Γ), QuotientFree Γ y := by
  apply ae_surface_ports Γ μ
  intro t ht
  obtain ⟨N,hsub,hNm,hN⟩ := exists_measurable_superset_of_null ht
  apply measure_mono_null hsub
  rw [density N hNm,Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left hN)]
  simp


end
end A62U5.Deck
