/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.NativeLaw

/-! # Quotient Chart

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open C179 A62U5.Deck A62U5.Verify UpperHalfPlane MeasureTheory MeasureTheory.Measure Set Matrix
open scoped MatrixGroups UpperHalfPlane
noncomputable section
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
/-- The local Borel measurable structure on the host surface. -/
local instance surfaceMS (Γ : Subgroup PGL(2, ℝ)) : MeasurableSpace (HostSurface Γ) := borel _
local instance surfaceBS (Γ : Subgroup PGL(2, ℝ)) : BorelSpace (HostSurface Γ) := ⟨rfl⟩
local instance surfaceC (Γ : Subgroup PGL(2, ℝ)) : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => (Isometry.of_dist_eq (subgroup_dist Γ g)).continuous⟩
/-- Generic compact pushforward lemma reproduced with attribution from the frozen
SurfacePortLaw (where the helper was private); no new mathematics is claimed for this helper. -/
theorem push_aegood {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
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

/-- The conjunction of fold exclusion and host radical certificates for a pair of lifts. -/
def Qualified (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) := FoldFree Γ u v ∧ HostRadicals Γ u v
/-- Qualification of every pair of representatives of the quotient ports. -/
def QuotientQualified (Γ : Subgroup PGL(2, ℝ)) (y : HostSurface Γ × HostSurface Γ) : Prop :=
  ∀ u v : ℍ, Quotient.mk _ u=y.1 → Quotient.mk _ v=y.2 → Qualified Γ u v
theorem radical_relabel (Γ : Subgroup PGL(2, ℝ)) {u v : ℍ} (H : HostRadicals Γ u v) (a b : Γ) :
    HostRadicals Γ (a • u) (b • v) := by
  intro k hm
  let k' (i : Cell) := a⁻¹*k i*b
  have eq : (fun i => dist (a • u) (k i • (b • v)))=(fun i => dist u (k' i • v)) := by
    funext i
    rw [←subgroup_dist Γ a u (k' i • v)]
    simp [k',mul_smul]
  rw [eq] at hm ⊢
  exact H k' hm

theorem qualified_reps (Γ : Subgroup PGL(2, ℝ)) {u v : ℍ} (H : Qualified Γ u v) :
    QuotientQualified Γ (Quotient.mk _ u,Quotient.mk _ v) := by
  intro u' v' hu hv
  obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hu))
  obtain ⟨b,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hv))
  exact ⟨change_lifts Γ H.1 a b,radical_relabel Γ H.2 a b⟩

/-- On the actual quotient, every pair of lifts simultaneously supports all
proper-denominator and sign charts, as well as the frozen integer fold obstruction. -/
theorem ae_qualified (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)]
    (μ : Measure A62U5.Deck.Chart) [SFinite μ] (hac : μ ≪ chartLeb) :
    ∀ᵐ y ∂μ.map (quotientPorts Γ), QuotientQualified Γ y := by
  have : LocallyCompactSpace A62U5.Deck.Chart :=
    chart_open.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (HostSurface Γ) := ContinuousConstSMul.secondCountableTopology
  have raw : ∀ᵐ x : Fin 4 → ℝ, ∀ u v, x=portTuple u v → Qualified Γ u v := by
    filter_upwards [ae_quotient_trace Γ,ae_native_radicals Γ] with x h₁ h₂
    exact fun u v hu => ⟨h₁ _ _ hu,h₂ _ _ hu⟩
  have hc := (ae_restrict_iff_subtype chart_open.measurableSet).mp (ae_restrict_of_ae raw)
  have here : ∀ᵐ x ∂μ, QuotientQualified Γ (quotientPorts Γ x) := by
    apply hac.ae_le
    filter_upwards [hc] with x hx
    exact qualified_reps Γ (hx _ _ (decode_exact x).symm)
  have hq := quotientPorts_continuous Γ
  rw [←sum_sfiniteSeq μ] at here ⊢
  rw [Measure.map_sum hq.measurable.aemeasurable,Measure.ae_sum_iff]
  exact fun n => push_aegood _ hq (Measure.ae_sum_iff.mp here n)
end
end C179F
