/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Absorb
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Iteration

/-!
# Riesz testing and local bounds

Mollification extends the Riesz identity to compactly supported Sobolev tests.
A local supremum bound controls the high levels used in the level increment.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section Distance

/-- The sup-norm distance is at most the Euclidean length. -/
theorem WU2_dist_le_len {n : ℕ} (y x : Fin n → ℝ) : dist y x ≤ len (y - x) := by
  have h0 : 0 ≤ len (y - x) := Real.sqrt_nonneg _
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact PLaplace.abs_apply_le_len (y - x) i

end Distance

section RieszTesting

open Metric
open scoped Convolution ENNReal NNReal ContDiff

/-- A weak gradient vanishes a.e. off the closed support of the function. -/
theorem WU2_grad_ae_zero_off {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolevLoc Ω r hr φ Gφ) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), x ∉ tsupport φ → Gφ x = 0 := by
  set U : TopologicalSpace.Opens (Fin n → ℝ) := ⟨(Ω : Set (Fin n → ℝ)) ∩ (tsupport φ)ᶜ,
    Ω.isOpen.inter (isClosed_tsupport φ).isOpen_compl⟩ with hU
  have hUΩ : (U : Set (Fin n → ℝ)) ⊆ Ω := Set.inter_subset_left
  have hloc := (PLaplace.locallyIntegrableOn_of_memLpLoc hφ.2.1).mono_set hUΩ
  have h0 : Gφ =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] fun _ => 0 := by
    refine weakGradient_ae_eq (fun i => ?_) (fun i => ?_) fun i ψ hψ hψc hψU => ?_
    · intro x hx
      obtain ⟨s, hs, hint⟩ := hloc x hx
      exact ⟨s, hs,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hint⟩
    · simpa using (locallyIntegrableOn_const (0 : ℝ) (μ := volume)
        (s := (U : Set (Fin n → ℝ))))
    · obtain ⟨-, -, h1⟩ := hφ.2.2 i ψ hψ hψc (hψU.trans hUΩ)
      have hz : ∀ x, φ x * fderiv ℝ ψ x (Pi.single i 1) = 0 := by
        intro x
        by_cases hx : x ∈ tsupport φ
        · have hx' : x ∉ tsupport (fderiv ℝ ψ) := fun h =>
            (hψU (tsupport_fderiv_subset ℝ h)).2 hx
          simp [image_eq_zero_of_notMem_tsupport hx']
        · simp [image_eq_zero_of_notMem_tsupport hx]
      simp only [hz, integral_zero] at h1
      have e := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
        (f := fun x => Gφ x i * ψ x) Ω.isOpen.measurableSet hUΩ fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hψU h)]
      simp only [Pi.zero_apply, zero_mul, integral_zero]
      linarith
  have h0' := (ae_restrict_iff' U.isOpen.measurableSet).1 h0
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [h0'] with x hx hxΩ hxK
  exact hx ⟨hxΩ, hxK⟩

/-- The Riesz identity for continuous compactly supported `W^{1,p}` tests, by mollification:
both sides are integrable and `∫_Ω b(x, ∇h) · ∇φ = ∫_Ω φ dm`. -/
theorem WU2_riesz_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} (hp : 1 < p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {h φ : (Fin n → ℝ) → ℝ} {Gh Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    {m : Measure Ω}
    (hb : Positive.StructureOn Ω p ν Λ b)
    (hh : MemSobolevLoc Ω p hp.le h Gh)
    (hm : Positive.IsRieszMeasure Ω b (fun y => (h y : EReal)) m)
    (hφ : MemSobolevLoc Ω p hp.le φ Gφ)
    (hc : ContinuousOn φ (Ω : Set (Fin n → ℝ)))
    (hs : HasCompactSupport φ) (hΩ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) :
    Integrable (fun y => dot (b y (Gh y)) (Gφ y))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun y : Ω => φ y) m ∧
      (∫ y in (Ω : Set (Fin n → ℝ)), dot (b y (Gh y)) (Gφ y)) =
        ∫ y : Ω, φ y ∂m := by
  obtain ⟨-, -, hlf, G, hGs, -, hid⟩ := hm
  have hhs : (fun x => ((h x : EReal)).toReal) = h := funext fun x => EReal.toReal_coe _
  rw [hhs] at hGs
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hs
  -- `φ` is continuous on the whole space
  have hφc : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (Ω : Set (Fin n → ℝ))
    · exact hc.continuousAt (Ω.isOpen.mem_nhds hx)
    · have hxK : x ∉ K := fun h => hx (hΩ h)
      have hev : φ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxK] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact continuousAt_const.congr hev.symm
  -- a nonnegative growth constant
  have hb' : Positive.StructureOn Ω p ν (max Λ 0) b := ⟨hb.1, hb.2.1, hb.2.2.mono fun x hx ξ =>
    ⟨(hx ξ).1, (hx ξ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (PLaplace.len_nonneg ξ) _))⟩⟩
  -- the two weak gradients of `h` agree a.e. on `Ω`
  have hGG : G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] Gh := by
    have hl1 := PLaplace.locallyIntegrableOn_of_memLpLoc hGs.2.1
    have hl2 := PLaplace.locallyIntegrableOn_of_memLpLoc hh.2.1
    refine weakGradient_ae_eq (fun i => ?_) (fun i => ?_) fun i ψ hψ hψc hψΩ => ?_
    · intro x hx
      obtain ⟨s, hs, hint⟩ := hl1 x hx
      exact ⟨s, hs,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hint⟩
    · intro x hx
      obtain ⟨s, hs, hint⟩ := hl2 x hx
      exact ⟨s, hs,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hint⟩
    · have h1 := (hGs.2.2 i ψ hψ hψc hψΩ).2.2
      have h2 := (hh.2.2 i ψ hψ hψc hψΩ).2.2
      linarith
  -- the gradient of `φ` cut to the support
  set Ψ : (Fin n → ℝ) → (Fin n → ℝ) := K.indicator Gφ with hΨdef
  have hΨK : ∀ s, s ∉ K → Ψ s = 0 := fun s hs => Set.indicator_of_notMem hs _
  have hφK : ∀ s, s ∉ K → φ s = 0 := fun s hs => image_eq_zero_of_notMem_tsupport hs
  have hΨae : Ψ =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] Gφ := by
    filter_upwards [WU2_grad_ae_zero_off hφ] with x hx
    by_cases hxK : x ∈ K
    · exact Set.indicator_of_mem hxK _
    · rw [hΨK x hxK, hx hxK]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hΨ : MemLp Ψ (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
        (PLaplace.memLp_of_isCompact hφ.2.1 hK hΩ)
  have hΨloc : LocallyIntegrable Ψ volume := hΨ.locallyIntegrable hp1
  have hφloc : LocallyIntegrable φ volume := hφc.locallyIntegrable
  have hW : HasWeakGradient Ω φ Ψ := by
    intro i ψ hψ hψc hψΩ
    obtain ⟨h1, h2, h3⟩ := hφ.2.2 i ψ hψ hψc hψΩ
    have hcongr : (fun x => Ψ x i * ψ x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => Gφ x i * ψ x := by
      filter_upwards [hΨae] with x hx
      rw [hx]
    exact ⟨h1, h2.congr hcongr.symm, by rw [h3, integral_congr_ae hcongr]⟩
  have hφΩ : ∀ s, s ∉ (Ω : Set (Fin n → ℝ)) → φ s = 0 := fun s hs => hφK s fun h => hs (hΩ h)
  have hΨΩ : ∀ s, s ∉ (Ω : Set (Fin n → ℝ)) → Ψ s = 0 := fun s hs => hΨK s fun h => hs (hΩ h)
  -- a compact neighbourhood `L` of the support inside `Ω`
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open Ω.isOpen hΩ
  set L := cthickening (δ / 2) K with hLdef
  have hLc : IsCompact L := hK.cthickening
  have hLΩ : L ⊆ (Ω : Set (Fin n → ℝ)) :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hδΩ
  have hKL : K ⊆ L := self_subset_cthickening K
  obtain ⟨ρ, hρ, hρδ, -⟩ := PLaplace.exists_bumps (n := n) (half_pos hδ)
  set ψ : ℕ → (Fin n → ℝ) → ℝ := fun j =>
    (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ with hψdef
  have hsm : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j =>
    (ρ j).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) ((ρ j).contDiff_normed (n := ⊤)) hφloc
  have hthick : ∀ j, cthickening (ρ j).rOut K ⊆ thickening (δ / 2) K := fun j =>
    cthickening_subset_thickening' (half_pos hδ) (hρδ j) K
  have hts' : ∀ j, tsupport (ψ j) ⊆ cthickening (ρ j).rOut K := fun j =>
    tsupport_mollify_subset (ρ j) hφK
  have hts : ∀ j, tsupport (ψ j) ⊆ L := fun j =>
    (hts' j).trans ((hthick j).trans (thickening_subset_cthickening _ _))
  have hcs : ∀ j, HasCompactSupport (ψ j) := fun j =>
    hLc.of_isClosed_subset (isClosed_tsupport _) (hts j)
  have hgrad : ∀ j x, (fun i => fderiv ℝ (ψ j) x (Pi.single i 1)) =
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x := by
    intro j x
    by_cases hx : x ∈ thickening (δ / 2) K
    · funext i
      refine fderiv_mollify hW hφΩ hΨΩ hφloc hΨloc (ρ j) x ?_ i
      intro y hy
      obtain ⟨z, hzK, hxz⟩ := mem_thickening_iff.1 hx
      apply hδΩ
      refine mem_thickening_iff.2 ⟨z, hzK, ?_⟩
      have hy' : dist y x ≤ (ρ j).rOut := mem_closedBall.1 hy
      have := hρδ j
      calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
        _ < δ := by linarith
    · have hx1 : x ∉ tsupport (fderiv ℝ (ψ j)) :=
        fun h => hx ((hthick j) ((hts' j) (tsupport_fderiv_subset ℝ h)))
      rw [image_eq_zero_of_notMem_tsupport hx1,
        mollify_eq_zero_of_notMem_cthickening (ρ j) hΨK le_rfl fun h => hx ((hthick j) h)]
      funext i
      simp
  -- the flux is in `L^{p'}` on `L`
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have hBL : MemLp (fun x => b x (Gh x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) :=
    PLaplace.memLp_flux_on_compact hb' (le_max_right _ _) hh.2.1 hLc hLΩ
  have hΨL : MemLp Ψ (ENNReal.ofReal p) (volume.restrict L) := hΨ.restrict _
  have hdotm : AEStronglyMeasurable (fun x => dot (b x (Gh x)) (Ψ x)) (volume.restrict L) :=
    PLaplace.continuous_dot.comp_aestronglyMeasurable
      (hBL.aestronglyMeasurable.prodMk hΨL.aestronglyMeasurable)
  have hIL : Integrable (fun x => dot (b x (Gh x)) (Ψ x)) (volume.restrict L) :=
    PLaplace.integrable_dot hBL hΨL
  have hmolc : ∀ j, Continuous ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) :=
    fun j => (ρ j).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (ρ j).continuous_normed hΨloc
  have hmolL : ∀ j, MemLp ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ)
      (ENNReal.ofReal p) volume := by
    intro j
    exact memLp_iff.2 <| lt_of_le_of_lt (eLpNorm_mollify_le hp1 ENNReal.ofReal_ne_top (ρ j)
      hΨ.aestronglyMeasurable) hΨ.eLpNorm_lt_top
  have hILj : ∀ j, Integrable (fun x => dot (b x (Gh x))
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x))
      (volume.restrict L) := fun j => PLaplace.integrable_dot hBL ((hmolL j).restrict _)
  have hzero : ∀ x, x ∉ L → dot (b x (Gh x)) (Ψ x) = 0 := fun x hx => by
    rw [hΨK x (fun h => hx (hKL h)), PLaplace.dot_zero]
  have hzeroj : ∀ j x, x ∉ L → dot (b x (Gh x))
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) = 0 :=
    fun j x hx => by rw [mollify_eq_zero_of_notMem_cthickening (ρ j) hΨK (hρδ j).le hx,
        PLaplace.dot_zero]
  have hIΩ : Integrable (fun x => dot (b x (Gh x)) (Ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    IntegrableOn.of_forall_sdiff_eq_zero hIL Ω.isOpen.measurableSet fun x hx => hzero x hx.2
  have hdotae : (fun x => dot (b x (Gh x)) (Ψ x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => dot (b x (Gh x)) (Gφ x) := by
    filter_upwards [hΨae] with x hx
    rw [hx]
  -- the identity for the smooth tests
  have hidj : ∀ j, ∫ x in L, dot (b x (Gh x))
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) =
      ∫ y : Ω, ψ j y ∂m := by
    intro j
    have h := hid (ψ j) (hsm j) (hcs j) ((hts j).trans hLΩ)
    rw [← h]
    have e1 : ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (b x (G x)) (fun i => fderiv ℝ (ψ j) x (Pi.single i 1)) =
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (b x (Gh x))
          (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [hGG] with x hx
      rw [hx, hgrad j x]
    rw [e1]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hLΩ
      fun x hx => hzeroj j x hx.2).symm
  -- convergence of the flux side
  have hconv : Tendsto (fun j => ∫ x in L, dot (b x (Gh x))
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x)) atTop
      (𝓝 (∫ x in L, dot (b x (Gh x)) (Ψ x))) := by
    refine tendsto_integral_of_L1 _ hdotm (Eventually.of_forall hILj) ?_
    have hlim := tendsto_mollify hp1 ENNReal.ofReal_ne_top hρ hΨ
    have hlim2 : Tendsto (fun j => ((n : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun x => b x (Gh x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) *
        eLpNorm ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ - Ψ)
          (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ((n : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun x => b x (Gh x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L)) hlim
        (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hBL.eLpNorm_lt_top.ne))
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2
      (fun _ => zero_le) (fun j => ?_)
    have hDm : AEStronglyMeasurable
        ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ - Ψ)
        (volume.restrict L) :=
      (hmolc j).aestronglyMeasurable.sub hΨL.aestronglyMeasurable
    calc ∫⁻ x in L, ‖dot (b x (Gh x))
          (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) -
          dot (b x (Gh x)) (Ψ x)‖ₑ
        = eLpNorm (fun x => dot (b x (Gh x))
            (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ - Ψ) x)) 1
            (volume.restrict L) := by
          rw [eLpNorm_one_eq_lintegral_eNorm
            (PLaplace.continuous_dot.comp_aestronglyMeasurable
              (hBL.aestronglyMeasurable.prodMk hDm))]
          congr 1
          funext x
          rw [PLaplace.dot_sub_right]
          rfl
      _ ≤ ((n : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun x => b x (Gh x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) *
          eLpNorm ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ - Ψ)
            (ENNReal.ofReal p) (volume.restrict L) :=
          PLaplace.eLpNorm_dot_le hBL.aestronglyMeasurable hDm
      _ ≤ _ := by
          gcongr
          exact Measure.restrict_le_self
  -- the measure side
  have hLm : IsCompact ((Subtype.val : Ω → Fin n → ℝ) ⁻¹' L) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset fun y hy => ⟨⟨y, hLΩ hy⟩, rfl⟩]
    exact hLc
  have hmL : m ((Subtype.val : Ω → Fin n → ℝ) ⁻¹' L) < ⊤ := hLm.measure_lt_top
  obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hs
  have hψb : ∀ j x, ‖ψ j x‖ ≤ 3 * M := by
    intro j x
    have hd : dist (ψ j x) (φ x) ≤ 2 * M :=
      (ρ j).dist_normed_convolution_le hφc.aestronglyMeasurable fun y _ => by
        rw [dist_eq_norm]
        have := norm_sub_le (φ y) (φ x)
        linarith [hM y, hM x]
    have := norm_le_norm_add_norm_sub' (ψ j x) (φ x)
    rw [dist_eq_norm] at hd
    linarith [hM x]
  have hψL : ∀ j x, x ∉ L → ψ j x = 0 := fun j x hx =>
    mollify_eq_zero_of_notMem_cthickening (ρ j) hφK (hρδ j).le hx
  have hφint : Integrable (fun y : Ω => φ y) m := by
    have hcont : Continuous fun y : Ω => φ y := hφc.comp continuous_subtype_val
    refine Integrable.mono' (g := ((Subtype.val : Ω → Fin n → ℝ) ⁻¹' L).indicator
      fun _ => M) ?_ hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    · exact (integrable_indicator_iff hLm.measurableSet).2
        (integrableOn_const hmL.ne)
    · by_cases hy : (y : Fin n → ℝ) ∈ L
      · rw [Set.indicator_of_mem (show y ∈ (Subtype.val : Ω → Fin n → ℝ) ⁻¹' L from hy)]
        exact hM y
      · rw [Set.indicator_of_notMem (show y ∉ (Subtype.val : Ω → Fin n → ℝ) ⁻¹' L from hy),
          hφK y fun h => hy (hKL h), norm_zero]
  have hmconv : Tendsto (fun j => ∫ y : Ω, ψ j y ∂m) atTop (𝓝 (∫ y : Ω, φ y ∂m)) := by
    refine tendsto_integral_of_dominated_convergence
      (((Subtype.val : Ω → Fin n → ℝ) ⁻¹' L).indicator fun _ => 3 * M) (fun j => ?_) ?_
      (fun j => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · exact ((hsm j).continuous.comp continuous_subtype_val).aestronglyMeasurable
    · exact (integrable_indicator_iff hLm.measurableSet).2 (integrableOn_const hmL.ne)
    · by_cases hy : (y : Fin n → ℝ) ∈ L
      · rw [Set.indicator_of_mem (show y ∈ (Subtype.val : Ω → Fin n → ℝ) ⁻¹' L from hy)]
        exact hψb j y
      · rw [Set.indicator_of_notMem (show y ∉ (Subtype.val : Ω → Fin n → ℝ) ⁻¹' L from hy),
          hψL j y hy, norm_zero]
    · exact ContDiffBump.convolution_tendsto_right_of_continuous hρ hφc (y : Fin n → ℝ)
  refine ⟨hIΩ.congr hdotae, hφint, ?_⟩
  have hQL0 : ∫ x in (Ω : Set (Fin n → ℝ)), dot (b x (Gh x)) (Ψ x) =
      ∫ x in L, dot (b x (Gh x)) (Ψ x) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hLΩ
      fun x hx => hzero x hx.2
  rw [← integral_congr_ae hdotae, hQL0]
  refine tendsto_nhds_unique hconv ?_
  simp only [hidj]
  exact hmconv

end RieszTesting

section Subsolutions

open Metric
open scoped ENNReal NNReal ContDiff

theorem WU2_len_sub_le {n : ℕ} (x y z : Fin n → ℝ) : len (z - x) ≤ len (z - y) + len (y - x) := by
  have := PLaplace.len_add_le (z - y) (y - x)
  rwa [sub_add_sub_cancel] at this

theorem WU2_len_sub_comm {n : ℕ} (y z : Fin n → ℝ) : len (y - z) = len (z - y) := by
  rw [show y - z = (-1 : ℝ) • (z - y) by simp, PLaplace.len_smul]
  simp

theorem WU2_isSubsolution_add_const {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : Positive.IsSubsolution Q p b u G) (c : ℝ) :
    Positive.IsSubsolution Q p b (fun x => u x + c) G :=
  ⟨h.1, PLaplace.add_const_locJet h.2.1 c, h.2.2⟩

theorem WU2_memSobolevLoc_mono {n : ℕ} {Ω U : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Ω r hr u G) (hUΩ : (U : Set (Fin n → ℝ)) ⊆ Ω) :
    MemSobolevLoc U r hr u G :=
  ⟨fun V hV hVU => h.1 V hV (hVU.trans hUΩ), fun V hV hVU => h.2.1 V hV (hVU.trans hUΩ),
    PLaplace.hasWeakGradient_mono h.2.2 hUΩ⟩

theorem WU2_isSubsolution_mono {n : ℕ} {Ω U : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : Positive.IsSubsolution Ω p b u G)
    (hUΩ : (U : Set (Fin n → ℝ)) ⊆ Ω) : Positive.IsSubsolution U p b u G := by
  obtain ⟨hp, hj, h4⟩ := h
  refine ⟨hp, WU2_memSobolevLoc_mono hj hUΩ, fun φ hφ hc hs h0 => ?_⟩
  obtain ⟨i1, i2⟩ := h4 φ hφ hc (hs.trans hUΩ) h0
  have z : ∀ x ∈ (Ω : Set (Fin n → ℝ)) \ U,
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := fun x hx => by
    have h0' : (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
      funext i
      rw [PLaplace.fderiv_eq_zero_of_notMem hs hx.2]
      simp
    rw [h0', PLaplace.dot_zero]
  refine ⟨IntegrableOn.mono_set i1 hUΩ, ?_⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hUΩ z]
  exact i2

theorem WU2_unitBall_pos (n : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne

end Subsolutions

section SupremumBound

open scoped ENNReal

/-- `W (Z^{p-q} D)^{1/p} = Z^{1 - 1/P} (W^P D^{1/q})^{1/P}` with `P = p/q`. -/
theorem WU2_rpow_mul_eq {W Z D p q : ℝ} (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hp : 0 < p)
    (hq : 0 < q) (hqp : q < p) :
    W * (Z ^ (p - q) * D) ^ (1 / p) =
      Z ^ (1 - (p / q)⁻¹) * (W ^ (p / q) * D ^ (1 / q)) ^ (p / q)⁻¹ := by
  have hP : 0 < p / q := div_pos hp hq
  rw [Real.mul_rpow (Real.rpow_nonneg hZ _) hD,
    Real.mul_rpow (Real.rpow_nonneg hW _) (Real.rpow_nonneg hD _),
    ← Real.rpow_mul hZ, Real.rpow_rpow_inv hW hP.ne', ← Real.rpow_mul hD]
  have e1 : (p - q) * (1 / p) = 1 - (p / q)⁻¹ := by field_simp
  have e2 : 1 / q * (p / q)⁻¹ = 1 / p := by field_simp
  rw [e1, e2]
  ring

/-- Local boundedness from an `L^q` mean, `0 < q ≤ 1`: for `2 < p < n` and `κ ≥ 1` there is
`C ≥ 1` such that for every weak subsolution `v` of a structural field in `Q` and every ball with
`{|y - x| ≤ 2r} ⊆ Q`, `v₊^q` is integrable on `B(x, 2r)` and
`ess sup_{B(x, r)} v₊ ≤ C (⨍_{B(x, 2r)} v₊^q)^{1/q}`. -/
theorem WU2_essSup_le_rpow_mean (n : ℕ) (p κ q : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ)
    (hq : 0 < q ∧ q ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), Positive.IsSubsolution Q p b v G →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
        {y : Fin n → ℝ | len (y - x) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x (2 * r) : Set (Fin n → ℝ)) volume ∧
          essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
              (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) ≤
            ((C * (⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ q) ^ (1 / q) :
              ℝ) : EReal) := by
  obtain ⟨hp2, hpn⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hqp : q < p := by linarith
  set P : ℝ := p / q with hPdef
  have hP1 : 1 < P := (one_lt_div hq0).2 hqp
  have hP0 : 0 < P := by linarith
  obtain ⟨C₃, γ, hC₃, hγ, hU3⟩ := Positive.essSup_posPart_le_rpow_mean n p κ ⟨hp2, hpn⟩ hκ
  have hC₃0 : 0 ≤ C₃ := by linarith
  have hγP : 0 < γ * P := mul_pos hγ hP0
  obtain ⟨c, hc, hU4⟩ :=
    Positive.le_mul_rpow_of_absorb (θ := 2⁻¹) (γ := γ * P) ⟨by norm_num, by norm_num⟩ hγP
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = c * (2 ^ (P - 1) * C₃ ^ P * ((2 : ℝ) ^ n) ^ (1 / q)) *
      3 ^ (γ * P) := ⟨_, rfl⟩
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro Q b ν hν hSt v G hsub x r hr hQ
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : ℝ, V₁ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨_, rfl⟩
  have hvol : ∀ s, 0 < s → volume.real (euclidBall x s : Set (Fin n → ℝ)) = s ^ n * V₁ :=
    fun s hs => hV₁ ▸ PLaplace.volume_real_euclidBall x hs
  have hfin : ∀ s, 0 < s → volume (euclidBall x s : Set (Fin n → ℝ)) < ⊤ := fun s hs => by
    rw [PLaplace.volume_euclidBall x hs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hballmono : ∀ s t : ℝ, s ≤ t →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ euclidBall x t := fun s t h y hy =>
    show len (y - x) < t from lt_of_lt_of_le (show len (y - x) < s from hy) h
  have hU3' : ∀ ρ σ : ℝ, 0 < ρ → ρ < σ → σ ≤ 2 * r →
      IntegrableOn (fun y => max (v y) 0 ^ p) (euclidBall x σ : Set (Fin n → ℝ)) volume ∧
        essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
            (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))) ≤
          ((C₃ * (σ / (σ - ρ)) ^ γ *
            (⨍ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p) ^ (1 / p) : ℝ) :
              EReal) :=
    fun ρ σ hρ hρσ hσ => hU3 Q b ν hν hSt v G hsub x ρ σ hρ hρσ
      (fun y hy => hQ (le_trans hy hσ))
  have hav0p : ∀ s : ℝ, 0 ≤ ⨍ y in (euclidBall x s : Set (Fin n → ℝ)), max (v y) 0 ^ p := by
    intro s
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => Real.rpow_nonneg (le_max_right _ _) p)
  have hbd0 : ∀ ρ σ : ℝ, 0 < ρ → ρ < σ → 0 ≤ C₃ * (σ / (σ - ρ)) ^ γ *
      (⨍ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p) ^ (1 / p) :=
    fun ρ σ hρ h => mul_nonneg (mul_nonneg hC₃0
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (Real.rpow_nonneg (hav0p σ) _)
  -- integrability of `v₊^q` on `B(x, 2r)`
  have hint : IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x (2 * r) : Set (Fin n → ℝ))
      volume := by
    obtain ⟨hint2p, -⟩ := hU3' r (2 * r) hr (by linarith) le_rfl
    have : IsFiniteMeasure (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 (hfin _ (by linarith)).ne
    have hmeas : AEStronglyMeasurable (fun y => max (v y) 0 ^ q)
        (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))) := by
      have h := (Integrable.aestronglyMeasurable hint2p).aemeasurable.pow_const (q / p)
      refine h.aestronglyMeasurable.congr (Eventually.of_forall fun y => ?_)
      simp only
      rw [← Real.rpow_mul (le_max_right _ _)]
      congr 1
      field_simp
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint2p) hmeas
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    change max (v y) 0 ^ q ≤ 1 + max (v y) 0 ^ p
    rcases le_total (max (v y) 0) 1 with h | h
    · have := Real.rpow_le_one (le_max_right (v y) 0) h hq0.le
      linarith [Real.rpow_nonneg (le_max_right (v y) 0) p]
    · have := Real.rpow_le_rpow_of_exponent_le h hqp.le
      linarith
  refine ⟨hint, ?_⟩
  -- the mean `M` of `v₊^q`
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ q := ⟨_, rfl⟩
  rw [← hM]
  have hV2 : 0 < volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) := by
    rw [hvol _ (by linarith)]
    have hV10 : 0 < V₁ := by
      rw [hV₁, measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
        measure_ball_lt_top.ne
    have : 0 < 2 * r := by linarith
    positivity
  have hIM : ∫ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ q =
      volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) * M := by
    rw [hM, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV2.ne', one_mul]
  have hM0 : 0 ≤ M := by
    rw [hM, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => Real.rpow_nonneg (le_max_right _ _) _)
  -- the function `Z`
  obtain ⟨E, hE⟩ : ∃ E : ℝ → EReal, ∀ s, E s = essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
      (volume.restrict (euclidBall x s : Set (Fin n → ℝ))) := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, ∀ s, Z s = max 0 (E s).toReal := ⟨_, fun _ => rfl⟩
  have hZ0 : ∀ s, 0 ≤ Z s := fun s => (hZ s).symm ▸ le_max_left _ _
  have hEZ : ∀ s, 0 < s → s < 2 * r → E s ≤ ((Z s : ℝ) : EReal) := by
    intro s hs hs2
    obtain ⟨-, hb⟩ := hU3' s (2 * r) hs hs2 le_rfl
    rw [← hE] at hb
    rw [hZ]
    exact PLaplace.le_coe_max_toReal hb
  have hae : ∀ s, 0 < s → s < 2 * r →
      ∀ᵐ y ∂(volume.restrict (euclidBall x s : Set (Fin n → ℝ))), max (v y) 0 ≤ Z s := by
    intro s hs hs2
    filter_upwards [ae_le_essSup (f := fun y => ((max (v y) 0 : ℝ) : EReal))
      (μ := volume.restrict (euclidBall x s : Set (Fin n → ℝ)))] with y hy
    rw [← hE] at hy
    exact EReal.coe_le_coe_iff.1 (hy.trans (hEZ s hs hs2))
  -- `Z` is bounded on `[r, 3r/2]`
  have hbdd : BddAbove (Z '' Set.Icc r (3 * r / 2)) := by
    refine ⟨C₃ * 4 ^ γ *
      (⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ p) ^ (1 / p), ?_⟩
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    obtain ⟨-, hb⟩ := hU3' s (2 * r) (by linarith) (by linarith) le_rfl
    rw [← hE] at hb
    have h4 : (2 * r / (2 * r - s)) ^ γ ≤ 4 ^ γ :=
      Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
        ((div_le_iff₀ (by linarith)).2 (by linarith)) hγ.le
    rw [hZ]
    refine (PLaplace.max_toReal_le (hbd0 s (2 * r) (by linarith) (by linarith)) hb).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC₃0)
      (Real.rpow_nonneg (hav0p _) _)
  -- the Young step
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) *
      (3 * r / 2) ^ (γ * P) := ⟨_, rfl⟩
  have hB0 : 0 ≤ 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hC₃0 _)) (Real.rpow_nonneg (by positivity) _)
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg hB0 (Real.rpow_nonneg (by linarith) _)
  have hstep : ∀ ρ σ : ℝ, r ≤ ρ → ρ < σ → σ ≤ 3 * r / 2 →
      Z ρ ≤ 2⁻¹ * Z σ + A * (σ - ρ) ^ (-(γ * P)) := by
    intro ρ σ hrρ hρσ hσR
    have hρ0 : 0 < ρ := by linarith
    have hσ0 : 0 < σ := by linarith
    have hσ2 : σ < 2 * r := by linarith
    have hs : 0 < σ - ρ := by linarith
    obtain ⟨hintσ, hbd⟩ := hU3' ρ σ hρ0 hρσ hσ2.le
    rw [← hE] at hbd
    obtain ⟨m, hm⟩ : ∃ m : ℝ,
        m = ⨍ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := hm ▸ hav0p σ
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = C₃ * (σ / (σ - ρ)) ^ γ := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := hW ▸ mul_nonneg hC₃0 (Real.rpow_nonneg (div_nonneg hσ0.le hs.le) _)
    have hZρ : Z ρ ≤ W * m ^ (1 / p) := by
      rw [hZ, hW, hm]
      exact PLaplace.max_toReal_le (hbd0 ρ σ hρ0 hρσ) hbd
    have hZσ0 := hZ0 σ
    have hZp : 0 ≤ Z σ ^ (p - q) := Real.rpow_nonneg hZσ0 _
    have hmle : m ≤ Z σ ^ (p - q) * (2 ^ n * M) := by
      have hsubσ : (euclidBall x σ : Set (Fin n → ℝ)) ⊆ euclidBall x (2 * r) :=
        hballmono σ (2 * r) hσ2.le
      have hintσ1 : IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x σ : Set (Fin n → ℝ))
          volume := hint.mono_set hsubσ
      have h1 : ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p ≤
          Z σ ^ (p - q) * ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ q := by
        rw [← integral_const_mul]
        refine integral_mono_ae hintσ (hintσ1.const_mul _) ?_
        filter_upwards [hae σ hσ0 hσ2] with y hy
        have ht := le_max_right (v y) 0
        calc max (v y) 0 ^ p = max (v y) 0 ^ (p - q) * max (v y) 0 ^ q := by
              rw [← Real.rpow_add' ht (by linarith)]
              ring_nf
          _ ≤ Z σ ^ (p - q) * max (v y) 0 ^ q :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht hy (by linarith))
                (Real.rpow_nonneg ht _)
      have h2 : ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ q ≤
          volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) * M := by
        rw [← hIM]
        exact setIntegral_mono_set hint
          (Eventually.of_forall fun y => Real.rpow_nonneg (le_max_right _ _) _)
          hsubσ.eventuallyLE
      have h3 : (volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ *
          volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) ≤ 2 ^ n := by
        have hV10 : 0 < V₁ := by
          rw [hV₁, measureReal_def]
          exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
            measure_ball_lt_top.ne
        rw [hvol σ hσ0, hvol (2 * r) (by linarith), inv_mul_le_iff₀ (by positivity), mul_pow]
        have hrσ : r ^ n ≤ σ ^ n := pow_le_pow_left₀ hr.le (by linarith) n
        have h2n : (0 : ℝ) ≤ 2 ^ n * V₁ := by positivity
        calc 2 ^ n * r ^ n * V₁ = (2 ^ n * V₁) * r ^ n := by ring
          _ ≤ (2 ^ n * V₁) * σ ^ n := mul_le_mul_of_nonneg_left hrσ h2n
          _ = σ ^ n * V₁ * 2 ^ n := by ring
      have hVσ : 0 ≤ (volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ :=
        inv_nonneg.2 measureReal_nonneg
      calc m = (volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ *
            ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p := by
            rw [hm, setAverage_eq, smul_eq_mul]
        _ ≤ (volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ *
            (Z σ ^ (p - q) * (volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) * M)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hZp)) hVσ
        _ = Z σ ^ (p - q) * (((volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ *
            volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ))) * M) := by ring
        _ ≤ Z σ ^ (p - q) * (2 ^ n * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hM0) hZp
    have hD0 : (0 : ℝ) ≤ 2 ^ n * M := by positivity
    have hY0 : 0 ≤ W ^ P * (2 ^ n * M) ^ (1 / q) :=
      mul_nonneg (Real.rpow_nonneg hW0 _) (Real.rpow_nonneg hD0 _)
    have hchain : Z ρ ≤ 2⁻¹ * Z σ + 2 ^ (P - 1) * (W ^ P * (2 ^ n * M) ^ (1 / q)) :=
      calc Z ρ ≤ W * m ^ (1 / p) := hZρ
        _ ≤ W * (Z σ ^ (p - q) * (2 ^ n * M)) ^ (1 / p) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0 hmle (by positivity)) hW0
        _ = Z σ ^ (1 - P⁻¹) * (W ^ P * (2 ^ n * M) ^ (1 / q)) ^ P⁻¹ :=
            WU2_rpow_mul_eq hW0 hZσ0 hD0 hp0 hq0 hqp
        _ ≤ 2⁻¹ * Z σ + 2 ^ (P - 1) * (W ^ P * (2 ^ n * M) ^ (1 / q)) :=
            PLaplace.young_half hZσ0 hY0 hP1
    have hq0' : 0 ≤ σ / (σ - ρ) := div_nonneg hσ0.le hs.le
    have hWp : W ^ P = C₃ ^ P * (σ ^ (γ * P) * (σ - ρ) ^ (-(γ * P))) := by
      rw [hW, Real.mul_rpow hC₃0 (Real.rpow_nonneg hq0' _), ← Real.rpow_mul hq0',
        Real.div_rpow hσ0.le hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
    have hσp : σ ^ (γ * P) ≤ (3 * r / 2) ^ (γ * P) := Real.rpow_le_rpow hσ0.le hσR hγP.le
    have hT0 : 0 ≤ (σ - ρ) ^ (-(γ * P)) := Real.rpow_nonneg hs.le _
    calc Z ρ ≤ 2⁻¹ * Z σ + 2 ^ (P - 1) * (W ^ P * (2 ^ n * M) ^ (1 / q)) := hchain
      _ = 2⁻¹ * Z σ + 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) * σ ^ (γ * P) *
          (σ - ρ) ^ (-(γ * P)) := by rw [hWp]; ring
      _ ≤ 2⁻¹ * Z σ + 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) * (3 * r / 2) ^ (γ * P) *
          (σ - ρ) ^ (-(γ * P)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσp hB0) hT0)
      _ = 2⁻¹ * Z σ + A * (σ - ρ) ^ (-(γ * P)) := by rw [hA]
  -- absorption on `[r, 3r/2]`
  have hfin' := hU4 Z r (3 * r / 2) A (by linarith) hA0 (fun t _ => hZ0 t) hbdd hstep
  have hR : 3 * r / 2 - r = r / 2 := by ring
  rw [hR] at hfin'
  have hr2 : 0 < r / 2 := by linarith
  have hcancel : c * A * (r / 2) ^ (-(γ * P)) = K * M ^ (1 / q) := by
    have hx : (r / 2) ^ (γ * P) * ((r / 2) ^ (γ * P))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hr2 _).ne'
    rw [hA, show 3 * r / 2 = 3 * (r / 2) by ring, Real.mul_rpow (by norm_num) hr2.le,
      Real.rpow_neg hr2.le, Real.mul_rpow (by positivity) hM0]
    calc c * (2 ^ (P - 1) * C₃ ^ P * (((2 : ℝ) ^ n) ^ (1 / q) * M ^ (1 / q)) *
          (3 ^ (γ * P) * (r / 2) ^ (γ * P))) * ((r / 2) ^ (γ * P))⁻¹ =
        K * M ^ (1 / q) * ((r / 2) ^ (γ * P) * ((r / 2) ^ (γ * P))⁻¹) := by rw [hK]; ring
      _ = K * M ^ (1 / q) := by rw [hx, mul_one]
  have hEr := hEZ r hr (by linarith)
  rw [hE] at hEr
  refine hEr.trans (EReal.coe_le_coe_iff.2 ?_)
  calc Z r ≤ K * M ^ (1 / q) := hfin'.trans_eq hcancel
    _ ≤ max 1 K * M ^ (1 / q) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hM0 _)

end SupremumBound

end PLaplace

end
