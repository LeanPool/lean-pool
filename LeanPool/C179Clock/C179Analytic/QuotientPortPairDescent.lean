/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.DeckPairNullSaturation
public import Mathlib.MeasureTheory.Measure.Regular

/-! # Quotient Port Pair Descent

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.QuotientPortPairDescent
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix RecurrenceCountableAtlas
  NativeUpperHalfClock MeasuredLiftHyperbolicArea DeckPairNullSaturation
    FourHostOriginalFitSections QuadraticClockSameMeasurement
open scoped UpperHalfPlane MatrixGroups ENNReal
attribute [local instance] upperBorel

/-- A continuous pushforward from a sigma-compact metrizable source to a
Hausdorff Borel target preserves a.s. predicates even if the predicate is
not itself known measurable. Project compact pieces of a Borel conull
subset. This avoids assuming a measurable fundamental-domain selector. -/
theorem ae_push_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : Measure X) [SFinite m] (f : X → Y) (hf : Continuous f) (P : Y → Prop)
    (ha : ∀ᵐ x ∂m, P (f x)) : ∀ᵐ z ∂(m.map f), P z := by
  classical
  obtain ⟨N,hsub,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  obtain ⟨ν,hν,hforward,hback⟩ := exists_isFiniteMeasure_absolutelyContinuous m
  let : IsFiniteMeasure ν := hν
  obtain ⟨e,_,he,ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  choose K hKN hKc _ hsmall using fun n =>
    hm.compl.exists_isCompact_isClosed_sdiff_lt (measure_ne_top ν _) (he n).1.ne'
  let T := ⋃ n, K n
  have hmiss : ν (Nᶜ \ T) = 0 := nonpos_iff_eq_zero.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n =>
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))).trans (hsmall n).le)
  have hbad : m Tᶜ = 0 := measure_mono_null (by
    intro z hz
    by_cases h : z ∈ N
    · exact Or.inl h
    · exact Or.inr ⟨h,hz⟩) (measure_union_null hn (hforward hmiss))
  let C := ⋃ n, f '' K n
  have hC : MeasurableSet C := MeasurableSet.iUnion fun n => ((hKc n).image
    hf).isClosed.measurableSet
  have hmap : (m.map f) Cᶜ = 0 := by
    rw [Measure.map_apply hf.measurable hC.compl]
    apply measure_mono_null _ hbad
    intro x hx hT
    obtain ⟨n,hnK⟩ := mem_iUnion.mp hT
    exact hx (mem_iUnion.mpr ⟨n,x,hnK,rfl⟩)
  apply ae_iff.mpr
  apply measure_mono_null _ hmap
  intro y hnot hy
  obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp hy
  exact hKN n hx (hsub hnot)

/-- Hyperbolic points modulo the subgroup action. -/
abbrev Surface (Γ : Subgroup PGL(2, ℝ)) := Quotient (MulAction.orbitRel Γ ℍ)
/-- The Borel measurable structure on the quotient surface. -/
abbrev surfaceBorel (Γ : Subgroup PGL(2, ℝ)) : MeasurableSpace (Surface Γ) := borel (Surface Γ)
attribute [local instance] surfaceBorel
private local instance (Γ : Subgroup PGL(2, ℝ)) : BorelSpace (Surface Γ) := ⟨rfl⟩
private local instance : BorelSpace ℍ := ⟨borel_comap.symm⟩
private local instance (Γ : Subgroup PGL(2, ℝ)) : ContinuousConstSMul Γ ℍ where
  continuous_const_smul g := by
    obtain ⟨A,hA⟩ := ProjGenLinGroup.mk_surjective g.val
    have he : (fun x : ℍ => g • x) = fun x => A • x := by
      funext x
      change g.val • x = A • x
      rw [← hA,UpperHalfPlane.pglMk_smul]
    rw [he]
    exact continuous_const_smul A
private local instance (Γ : Subgroup PGL(2, ℝ)) : SecondCountableTopology (Surface Γ) :=
  ContinuousConstSMul.secondCountableTopology (Γ := Γ) (T := ℍ)

/-- Send an upper-half-plane representative to its quotient orbit. -/
@[expose] def project (Γ : Subgroup PGL(2, ℝ)) : ℍ → Surface Γ := @Quotient.mk' ℍ
  (MulAction.orbitRel Γ ℍ)

/-- The quotient projection is measurable for the Borel structures on both surfaces. -/
theorem project_measurable (Γ : Subgroup PGL(2, ℝ)) : Measurable (project Γ) :=
  (continuous_quotient_mk' (s := MulAction.orbitRel Γ ℍ)).measurable

/-- Push hyperbolic area restricted to the given port region onto the quotient. -/
@[expose] def restrictedPortArea (Γ : Subgroup PGL(2, ℝ)) (D : Set ℍ) : Measure (Surface Γ) :=
  (portArea.restrict D).map (project Γ)

private theorem deckCount (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] : Countable Γ :=
  by
  let o := UpperHalfPlane.I
  let T (n : ℕ) := {g : Γ | ((g • ·) '' {o} ∩ compactCovering ℍ n).Nonempty}
  have hf (n : ℕ) : (T n).Finite :=
    finite_disjoint_inter_image (Γ := Γ) isCompact_singleton (isCompact_compactCovering ℍ n)
  apply countable_univ_iff.mp
  apply (countable_iUnion (fun n => (hf n).countable)).mono
  intro g _
  obtain ⟨n,hn⟩ := exists_mem_compactCovering (g • o)
  exact mem_iUnion.mpr ⟨n,g • o,⟨o,mem_singleton _,rfl⟩,hn⟩

private local instance : SFinite portArea := by
  have hb : MeasurableEmbedding UpperHalfPlane.coe :=
    UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
  have : IsFiniteMeasureOnCompacts (volume.comap UpperHalfPlane.coe) :=
    .comap' _ UpperHalfPlane.continuous_coe hb
  have : IsLocallyFiniteMeasure (volume.comap UpperHalfPlane.coe) := inferInstance
  unfold portArea
  infer_instance

/-- Completely quotient-side statement for every pair of area restriction
regions (in particular a fundamental region, without having to choose or
assume a selector). All actual lifted representatives carry their own
original measured clocks. Neither countability nor the saturated null set
is supplied. -/
theorem quotient_product_all_representatives (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ
  ℍ]
    (D₁ D₂ : Set ℍ) :
    ∀ᵐ z ∂((restrictedPortArea Γ D₁).prod (restrictedPortArea Γ D₂)),
      ∀ (u w : ℍ), project Γ u = z.1 → project Γ w = z.2 →
        ∀ (k : Fin 13 → Γ) (v : Coord 8) (y : Fin 13 → ℝ) (τ : ℝ),
          let g := fun j => (k j).val
          let X := fun j => nativeDist (g j)
          host v = liftCoord (u,w) → host v ∈ nativeDomain g → 0 ≤ v 7 → (∀ j, 0 ≤ y j) →
          (∀ j, rhs X j v = y j+v 7*(y j)^2) → 0 < Real.cosh (y 2)-Real.cosh (y 1) →
          (∀ n, outer (Real.cosh ∘ y) n=τ*middle (Real.cosh ∘ y) n) → sameFit X v y := by
  classical
  let : Countable Γ := deckCount Γ
  have hc : Continuous (project Γ) := continuous_quotient_mk' (s := MulAction.orbitRel Γ ℍ)
  unfold restrictedPortArea
  rw [map_prod_map _ _ hc.measurable hc.measurable]
  apply ae_push_continuous _ _ (hc.prodMap hc)
  rw [Measure.prod_restrict]
  apply ae_restrict_of_ae
  filter_upwards [upstairs_all_representatives Γ] with p hp
  intro u w hu hw
  obtain ⟨a,ha⟩ : ∃ a : Γ, a • p.1 = u :=
    MulAction.orbitRel_apply.mp (@Quotient.exact ℍ (MulAction.orbitRel Γ ℍ) u p.1 hu)
  obtain ⟨b,hb⟩ : ∃ b : Γ, b • p.2 = w :=
    MulAction.orbitRel_apply.mp (@Quotient.exact ℍ (MulAction.orbitRel Γ ℍ) w p.2 hw)
  simpa only [ha,hb] using hp a b

end C179Analytic.QuotientPortPairDescent
