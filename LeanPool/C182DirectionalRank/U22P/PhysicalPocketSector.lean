/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.PocketTrialSpectrum

/-! Exact physical L² pocket: the closed kernel of the complement
restriction of the actual unitary Fourier transform. The packet proof is
in Cartesian product coordinates; the isometric Euclidean chart preserves
Lebesgue measure and uses the same 2π inverse Fourier convention. -/

@[expose] public section
noncomputable section
namespace U22P
open C182Rank MeasureTheory Set FourierTransform
open scoped FourierTransform
/-- The cap coordinates with their Euclidean product norm. -/
abbrev capChart (d : ℕ) := WithLp 2 (TensorSpace (d+1) × ℝ)
/-- The complex L² space for the cap measure. -/
abbrev capHilbert (d : ℕ) := Lp ℂ 2 (capMeasure d)
/-- The complex L² space on the Euclidean cap chart with its volume measure. -/
abbrev chartHilbert (d : ℕ) := Lp ℂ 2 (volume : Measure (capChart d))

/-- The isometric transport from the cap measure to the Euclidean chart. -/
def chartPhysical (d : ℕ) : capHilbert d →ₗᵢ[ℂ] chartHilbert d :=
  Lp.compMeasurePreservingₗᵢ ℂ WithLp.ofLp (WithLp.volume_preserving_ofLp _ _)
/-- The chart transport followed by the unitary Fourier transform. -/
def chartFourier (d : ℕ) : capHilbert d →ₗᵢ[ℂ] chartHilbert d :=
  (Lp.fourierTransformₗᵢ (capChart d) ℂ).toLinearIsometry.comp (chartPhysical d)

theorem chart_kernel_eq (d : ℕ) (q : TensorSpace (d + 1) × ℝ → ℂ) (z : capChart d) :
    (𝓕⁻ (q ∘ (WithLp.ofLp : capChart d → _)) : capChart d → ℂ) z =
      cartesianAngular q ((2*Real.pi) • z.ofLp.1) ((2*Real.pi)*z.ofLp.2) := by
  let e := MeasurableEquiv.toLp 2 (TensorSpace (d+1) × ℝ)
  have hm : MeasurePreserving e (capMeasure d) volume := WithLp.volume_preserving_toLp _ _
  rw [Real.fourierInv_eq',←hm.integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  change Complex.exp (_*Complex.I) • q x = angularKernel _ * q x
  rw [smul_eq_mul,angularKernel]
  congr 3
  apply congrArg Complex.ofReal
  change 2*Real.pi*inner ℝ (WithLp.toLp 2 x) z = _
  rw [WithLp.prod_inner_apply,real_inner_smul_right,Real.inner_apply]
  ring

theorem chartFourier_density {d : ℕ} (v : capHilbert d) (q : TensorSpace (d + 1) × ℝ → ℂ)
    (h1 : Integrable q (capMeasure d)) (h2 : MemLp q 2 (capMeasure d))
    (he : ⇑v =ᵐ[capMeasure d] (fun x => cartesianAngular q ((2 * Real.pi) • x.1) ((2 * Real.pi) *
        x.2))) :
    ⇑(chartFourier d v) =ᵐ[volume] q ∘ WithLp.ofLp := by
  let e := (MeasurableEquiv.toLp 2 (TensorSpace (d+1) × ℝ)).symm
  have hm : MeasurePreserving e volume (capMeasure d) := WithLp.volume_preserving_ofLp _ _
  have q1 : Integrable (q ∘ e) := (hm.integrable_comp_emb e.measurableEmbedding).mpr h1
  have q2 : MemLp (q ∘ e) 2 := h2.comp_measurePreserving hm
  have eq : chartPhysical d v = 𝓕⁻ (q2.toLp _) := by
    apply Lp.ext
    have hb := Lp.coeFn_compMeasurePreserving v hm
    have hc := hm.quasiMeasurePreserving.tendsto_ae he
    have hi := C182Rank.unitary_eq_classical_inverse_ae q1 q2
    filter_upwards [hb,hc,hi] with z hb hc hi
    change chartPhysical d v z = v (e z) at hb
    change v (e z) = _ at hc
    rw [hb,hc,hi]; exact (chart_kernel_eq d q z).symm
  change ⇑(𝓕 (chartPhysical d v) : chartHilbert d) =ᵐ[volume] _
  rw [eq,fourier_fourierInv_eq]; exact q2.coeFn_toLp

/-- The Fourier subspace whose chart representatives vanish outside the pocket. -/
def pocketSector (d : ℕ) (Ω : Set (TensorSpace (d + 1) × ℝ)) : Submodule ℂ (capHilbert d) :=
  ((restrictL2 (volume : Measure (capChart d)) (WithLp.ofLp ⁻¹' Ωᶜ)).comp
     (chartFourier d).toContinuousLinearMap).ker

instance pocketSector_complete (d : ℕ) (Ω : Set (TensorSpace (d + 1) × ℝ)) :
    CompleteSpace (pocketSector d Ω) :=
  (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

theorem density_in_sector {d : ℕ} {Ω Ω' : Set (TensorSpace (d + 1) × ℝ)} (hΩ : MeasurableSet Ω')
    (sub : Ω ⊆ Ω') {v : capHilbert d} (hv : hasPocketDensity d Ω v) : v∈pocketSector d Ω' := by
  obtain ⟨q,h1,h2,hs,he⟩ := hv
  let S : Set (capChart d) := WithLp.ofLp ⁻¹' Ω'ᶜ
  have hS : MeasurableSet S := (WithLp.volume_preserving_ofLp (TensorSpace (d+1))
      ℝ).measurable hΩ.compl
  change restrictL2 volume S (chartFourier d v)=0
  apply Lp.ext
  filter_upwards [restrictL2_rep volume S (chartFourier d v),
      ae_restrict_of_ae (chartFourier_density v q h1 h2 he),
    ae_restrict_mem hS,(Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume.restrict S))] with z hz eq hzS h0
  rw [hz,eq,h0]; exact hs _ (fun h => hzS (sub h))

end U22P
