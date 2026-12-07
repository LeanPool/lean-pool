/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.LinearNormalCrop

/-! Bounded physical spatial restriction to the exterior, and linear assembly
of true cropped rows into the full spatial L² Hilbert space. A.e. choices in
L² representatives do not affect linearity. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
variable {μ : Measure Y} [SFinite μ]

/-- Contractive linear restriction of an L² class to a restricted measure. -/
def restrictL2 (ν : Measure X) (B : Set X) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (ν.restrict B) :=
  let F : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (ν.restrict B) := {
    toFun := fun f => ((Lp.memLp f).restrict B).toLp _
    map_add' := fun f g => by
      rw [←MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_add f g))
    map_smul' := fun a f => by
      rw [RingHom.id_apply,←MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_smul a f)) }
  F.mkContinuous 1 fun f => by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [normSq_of_rep (F f) ((Lp.memLp f).restrict B).coeFn_toLp,
      normSq_of_rep f (Filter.EventuallyEq.rfl)]
    exact setIntegral_le_integral
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f))
      (.of_forall (fun _ => sq_nonneg _))

theorem restrictL2_rep (ν : Measure X) (B : Set X) (f : Lp ℂ 2 ν) :
    ⇑(restrictL2 ν B f) =ᵐ[ν.restrict B] (f : X → ℂ) := ((Lp.memLp f).restrict B).coeFn_toLp

/-- Linear synthesis of normal rows against fixed transverse factors in product L². -/
def rowAssemble (u : ι → Lp ℂ 2 μ) : (ι → NormalL2) →ₗ[ℂ] Lp ℂ 2 (μ.prod (volume : Measure ℝ)) where
  toFun a := (rowField_memLp u (fun i => Lp.memLp (a i))).toLp _
  map_add' a b := by
    rw [←MemLp.toLp_add]; apply MemLp.toLp_congr
    have he's : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i, (a i+b i) x=a i x+b i x :=
      ae_all_iff.mpr (fun i => Lp.coeFn_add _ _)
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae he's] with p hp
    change ∀ i, (a i+b i) p.2=a i p.2+b i p.2 at hp
    simp only [rowField,rowMix,Pi.add_apply,hp,add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    rw [RingHom.id_apply,←MemLp.toLp_const_smul]; apply MemLp.toLp_congr
    have he's : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i, (a • b i) x=a*b i x :=
      ae_all_iff.mpr (fun i => Lp.coeFn_smul _ _)
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae he's] with p hp
    change ∀ i, (a • b i) p.2=a*b i p.2 at hp
    simp only [rowField,rowMix,Pi.smul_apply,hp,smul_eq_mul,mul_assoc,Finset.mul_sum]

/-- Linear spatial synthesis of the array after applying the normal Fourier crop to each row. -/
def spatialApprox (u : ι → Lp ℂ 2 μ) (n N : ℕ) {R b : ℝ} (hR : 0 < R) (hb : 0 < b)
    (η σ H : ℝ) : (ι → Fin (n+1) → ℂ) →ₗ[ℂ] Lp ℂ 2 (μ.prod (volume : Measure ℝ)) :=
  (rowAssemble u).comp (LinearMap.pi (fun i => (normalCropMap n N hR hb η σ H).comp
      (LinearMap.proj i)))

omit [SFinite μ] in
theorem spatialApprox_rep (u : ι → Lp ℂ 2 μ) (n N : ℕ) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (η σ H
    : ℝ)
    (C : ι → Fin (n + 1) → ℂ) :
    ⇑(spatialApprox u n N hR hb η σ H C) =ᵐ[μ.prod (volume : Measure ℝ)]
      rowField u (fun i => ⇑(normalCropMap n N hR hb η σ H (C i))) :=
  (rowField_memLp u (fun i => Lp.memLp (normalCropMap n N hR hb η σ H (C i)))).coeFn_toLp

omit [SFinite μ] in
theorem exterior_sq_error (u : ι → Lp ℂ 2 μ) (n N : ℕ) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (η σ H
    : ℝ)
    (B : Set (Y × ℝ)) (C : ι → Fin (n + 1) → ℂ) :
    ‖restrictL2 (μ.prod (volume : Measure ℝ)) B (spatialApprox u n N hR hb η σ H
        C)-commonTargetMap u n hR hb η B C‖^2 =
    massOn (μ.prod (volume : Measure ℝ)) B (fun p => rowField u (fun i => ⇑(normalCropMap n N hR
        hb η σ H (C i))) p-productTarget u C R b η p) := by
  let V := restrictL2 (μ.prod (volume : Measure ℝ)) B (spatialApprox u n N hR hb η σ H C)
  let T := commonTargetMap u n hR hb η B C
  have hV := (restrictL2_rep _ B (spatialApprox u n N hR hb η σ H C)).trans (ae_restrict_of_ae
      (spatialApprox_rep u n N hR hb η σ H C))
  have hT : ⇑T =ᵐ[(μ.prod (volume : Measure ℝ)).restrict B] productTarget u C R b η := by
    exact (((rowField_memLp u (fun i => normalTarget_memLp (C i) hR hb η)).indicator
      (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet).restrict B).coeFn_toLp
  apply normSq_of_rep (V-T)
  filter_upwards [hV,hT,Lp.coeFn_sub V T] with x hv ht h
  change V x=_ at hv
  rw [h]; change V x-T x=_; rw [hv,ht]

end U22P
