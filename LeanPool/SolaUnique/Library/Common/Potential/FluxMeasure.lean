/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Flux
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Smooth test spaces, their positive cone, and flux measures
-/

public section

open MeasureTheory Filter Topology Metric Set Function ContinuousLinearMap
open scoped CompactlySupported ContDiff

namespace PLaplace

/-- The submodule of smooth ambient functions with compact support inside the domain. -/
@[expose] def smoothCompactTests {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) :
    Submodule ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Q : Set (Fin n → ℝ))}
  add_mem' := fun {φ ψ} hφ hψ => ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    (tsupport_add φ ψ).trans (Set.union_subset hφ.2.2 hψ.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' := fun c φ hφ => ⟨hφ.1.const_smul c, hφ.2.1.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2.2⟩

/-- A compactly supported function with support inside the domain has compact support on the open
subtype. -/
theorem hasCompactSupport_comp_val {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) :
    HasCompactSupport fun y : Q => φ y := by
  have hK : IsCompact (Subtype.val ⁻¹' tsupport φ : Set Q) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hφQ hx⟩, rfl⟩]
    exact hφc
  exact HasCompactSupport.intro hK fun y hy => image_eq_zero_of_notMem_tsupport hy

/-- The cone of nonnegative elements of the smooth compactly supported test space. -/
@[expose] def nonnegSmoothTestCone {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) :
    PointedCone ℝ C_c(Q, ℝ) where
  carrier := {g | 0 ≤ g}
  add_mem' := fun {a b} ha hb => by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    exact add_nonneg ha hb
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
  smul_mem' := fun c g hg => by
    rw [Set.mem_ofPred_eq] at hg ⊢
    refine CompactlySupportedContinuousMap.le_def.2 fun z => ?_
    have h := CompactlySupportedContinuousMap.le_def.1 hg z
    simp only [CompactlySupportedContinuousMap.coe_zero, Pi.zero_apply] at h ⊢
    exact smul_nonneg c.val_nonneg h

/-- Membership in the test submodule is smoothness and compact support inside the domain. -/
theorem mem_smoothCompactTests {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} :
    φ ∈ smoothCompactTests Q ↔
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Q : Set (Fin n → ℝ)) :=
  Iff.rfl

/-- A compactly supported continuous function belongs to the cone exactly when it is nonnegative. -/
theorem mem_nonnegSmoothTestCone {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {g : C_c(Q, ℝ)} :
    g ∈ nonnegSmoothTestCone Q ↔ 0 ≤ g := by
  change g ∈ {g : C_c(Q, ℝ) | 0 ≤ g} ↔ 0 ≤ g
  rw [Set.mem_ofPred_eq]

/-- The linear map taking an ambient smooth compactly supported test to its restriction. -/
@[expose] def restrictSmoothTest {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) :
    smoothCompactTests Q →ₗ[ℝ] C_c(Q, ℝ) where
  toFun φ := ⟨⟨fun y => (φ : (Fin n → ℝ) → ℝ) y,
      (mem_smoothCompactTests.1 φ.property).1.continuous.comp continuous_subtypeVal⟩,
    hasCompactSupport_comp_val (mem_smoothCompactTests.1 φ.property).2.1 (mem_smoothCompactTests.1
        φ.property).2.2⟩
  map_add' φ ψ := by ext y; rfl
  map_smul' c φ := by ext y; rfl

/-- The linear flux functional defined on compactly supported smooth tests in the domain. -/
@[expose] noncomputable def smoothTestFlux {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : MemLpLoc Q 1 le_rfl F) :
    smoothCompactTests Q →ₗ[ℝ] ℝ where
  toFun φ := ∫ x in (Q : Set (Fin n → ℝ)),
    dot (F x) (fun i => fderiv ℝ (φ : (Fin n → ℝ) → ℝ) x (Pi.single i 1))
  map_add' φ ψ := by
    have hφ := mem_smoothCompactTests.1 φ.property
    have hψ := mem_smoothCompactTests.1 ψ.property
    rw [← integral_add (PLaplace.integrable_flux hF hφ.1 hφ.2.1 hφ.2.2)
      (PLaplace.integrable_flux hF hψ.1 hψ.2.1 hψ.2.2)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : fderiv ℝ ((φ + ψ : smoothCompactTests Q) : (Fin n → ℝ) → ℝ) x =
        fderiv ℝ (φ : (Fin n → ℝ) → ℝ) x + fderiv ℝ (ψ : (Fin n → ℝ) → ℝ) x :=
      fderiv_add (hφ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x)
    simp only [e, add_apply, dot, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    have hφ := mem_smoothCompactTests.1 φ.property
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : fderiv ℝ ((c • φ : smoothCompactTests Q) : (Fin n → ℝ) → ℝ) x =
        c • fderiv ℝ (φ : (Fin n → ℝ) → ℝ) x :=
      fderiv_const_smul (hφ.1.differentiable (by simp) x) c
    simp only [e, smul_apply, smul_eq_mul, dot]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Compactly supported continuous tests admit pointwise domination by a nonnegative smooth test. -/
theorem exists_nonneg_smoothTest_dominating {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (y : C_c(Q, ℝ)) :
    ∃ φ : (Fin n → ℝ) → ℝ, φ ∈ smoothCompactTests Q ∧ ∀ z : Q, 0 ≤ φ z + y z := by
  have hK : IsCompact (Subtype.val '' tsupport y) :=
    y.hasCompactSupport.isCompact.image continuous_subtypeVal
  have hKQ : Subtype.val '' tsupport y ⊆ (Q : Set (Fin n → ℝ)) := by
    rintro _ ⟨z, -, rfl⟩
    exact z.property
  obtain ⟨V, hKV, hVc, hVQ⟩ := PLaplace.exists_open_between_compact_and_open hK hKQ
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) V.isOpen hK.isClosed hKV
  obtain ⟨C, hC⟩ := y.continuous.bounded_above_of_compact_support y.hasCompactSupport
  have hχts : tsupport χ = closure (V : Set (Fin n → ℝ)) := by
    rw [← hχs]
    rfl
  refine ⟨fun x => C * χ x, mem_smoothCompactTests.2 ⟨contDiff_const.mul hχ, ?_, ?_⟩, fun z => ?_⟩
  · have hχc : HasCompactSupport χ := by
      rw [HasCompactSupport, hχts]
      exact hVc
    exact hχc.mul_left
  · exact tsupport_mul_subset_right.trans (hχts ▸ hVQ)
  · have hχ0 : 0 ≤ χ z := (hχr ⟨z, rfl⟩).1
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z)
    change 0 ≤ C * χ z + y z
    by_cases hz : z ∈ tsupport y
    · rw [(hχ1 z).1 ⟨z, hz, rfl⟩, mul_one]
      have h : ‖y z‖ ≤ C := hC z
      rw [Real.norm_eq_abs] at h
      linarith [neg_abs_le (y z)]
    · rw [image_eq_zero_of_notMem_tsupport hz, add_zero]
      exact mul_nonneg hC0 hχ0

/-- The restriction map evaluates a test at the underlying ambient point. -/
theorem restrictSmoothTest_apply {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (φ : smoothCompactTests Q) (y : Q) : restrictSmoothTest Q φ y = (φ : (Fin n → ℝ) → ℝ) y :=
  rfl

/-- The flux functional on an ambient smooth test is the integral against its gradient. -/
theorem smoothTestFlux_apply {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {hF : MemLpLoc Q 1 le_rfl F} (φ : smoothCompactTests Q) :
    smoothTestFlux Q F hF φ = ∫ x in (Q : Set (Fin n → ℝ)),
      dot (F x) (fun i => fderiv ℝ (φ : (Fin n → ℝ) → ℝ) x (Pi.single i 1)) :=
  rfl

/-- A nonnegative supersolution flux functional is represented by a regular measure on the open
subtype. -/
theorem exists_measure_of_nonneg_flux {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : MemLpLoc Q 1 le_rfl F)
    (hpos : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in (Q : Set (Fin n → ℝ)), dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1))) :
    ∃ μ : Measure Q, μ.Regular ∧ IsLocallyFiniteMeasure μ ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
        ∫ x in (Q : Set (Fin n → ℝ)), dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ y : Q, φ y ∂μ := by
  have : LocallyCompactSpace Q := Q.isOpen.locallyCompactSpace
  have hR : Function.Injective (restrictSmoothTest Q) := by
    intro φ ψ h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ (Q : Set (Fin n → ℝ))
    · exact DFunLike.congr_fun h ⟨x, hx⟩
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx ((mem_smoothCompactTests.1 φ.property).2.2
          h'),
        image_eq_zero_of_notMem_tsupport fun h' => hx ((mem_smoothCompactTests.1 ψ.property).2.2
            h')]
  let e := LinearEquiv.ofInjective (restrictSmoothTest Q) hR
  let f : C_c(Q, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range (restrictSmoothTest Q), (smoothTestFlux Q F hF).comp e.symm.toLinearMap⟩
  have hfe : ∀ x : f.domain, restrictSmoothTest Q (e.symm x) = x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply x)
  have hnonneg : ∀ x : f.domain, (x : C_c(Q, ℝ)) ∈ nonnegSmoothTestCone Q → 0 ≤ f x := by
    intro x hx
    have hx' := CompactlySupportedContinuousMap.le_def.1 (mem_nonnegSmoothTestCone.1 hx)
    have hψ := mem_smoothCompactTests.1 (e.symm x).property
    change 0 ≤ smoothTestFlux Q F hF (e.symm x)
    rw [smoothTestFlux_apply]
    refine hpos _ hψ.1 hψ.2.1 hψ.2.2 fun y => ?_
    by_cases hy : y ∈ (Q : Set (Fin n → ℝ))
    · have h := hx' ⟨y, hy⟩
      rw [← hfe x, restrictSmoothTest_apply] at h
      simpa using h
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hψ.2.2 h)]
  have hdense : ∀ y : C_c(Q, ℝ), ∃ x : f.domain, (x : C_c(Q, ℝ)) + y ∈ nonnegSmoothTestCone Q := by
    intro y
    obtain ⟨φ, hφ, hφy⟩ := exists_nonneg_smoothTest_dominating y
    refine ⟨⟨restrictSmoothTest Q ⟨φ, hφ⟩, LinearMap.mem_range_self _ _⟩,
      mem_nonnegSmoothTestCone.2 (CompactlySupportedContinuousMap.le_def.2 fun z => ?_)⟩
    simpa [restrictSmoothTest_apply] using hφy z
  obtain ⟨g, hgf, hgs⟩ := riesz_extension (nonnegSmoothTestCone Q) f hnonneg hdense
  let T : C_c(Q, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ g fun x hx => hgs x
      (mem_nonnegSmoothTestCone.2 hx)
  refine ⟨RealRMK.rieszMeasure T, inferInstance, inferInstance, fun φ hφ hφc hφQ => ?_⟩
  have hmem : φ ∈ smoothCompactTests Q := mem_smoothCompactTests.2 ⟨hφ, hφc, hφQ⟩
  have h1 : ∫ y : Q, φ y ∂(RealRMK.rieszMeasure T) = T (restrictSmoothTest Q ⟨φ, hmem⟩) :=
    RealRMK.integral_rieszMeasure T (restrictSmoothTest Q ⟨φ, hmem⟩)
  have he : e.symm ⟨restrictSmoothTest Q ⟨φ, hmem⟩, LinearMap.mem_range_self _ _⟩ = ⟨φ, hmem⟩ :=
    e.symm_apply_apply ⟨φ, hmem⟩
  have h2 : T (restrictSmoothTest Q ⟨φ, hmem⟩) = smoothTestFlux Q F hF ⟨φ, hmem⟩ := by
    have hx := hgf ⟨restrictSmoothTest Q ⟨φ, hmem⟩, LinearMap.mem_range_self _ _⟩
    change g _ = _
    rw [hx]
    change smoothTestFlux Q F hF (e.symm _) = _
    rw [he]
  rw [h1, h2, smoothTestFlux_apply]

end PLaplace
