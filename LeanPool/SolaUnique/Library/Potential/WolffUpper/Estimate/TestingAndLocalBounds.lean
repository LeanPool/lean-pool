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
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean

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

private theorem WU2_integral_dot_tendsto {n : ℕ} {p : ℝ}
    {L : Set (Fin n → ℝ)} {F Ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    {u : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    [ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1]
    (hBL : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict L))
    (hΨ : MemLp Ψ (ENNReal.ofReal p) volume)
    (hu : ∀ j, MemLp (u j) (ENNReal.ofReal p) volume)
    (hlim : Tendsto (fun j => eLpNorm (u j - Ψ) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in L, dot (F x) (u j x)) atTop
      (𝓝 (∫ x in L, dot (F x) (Ψ x))) := by
  have hΨL : MemLp Ψ (ENNReal.ofReal p) (volume.restrict L) := hΨ.restrict _
  have hdotm : AEStronglyMeasurable (fun x => dot (F x) (Ψ x)) (volume.restrict L) :=
    PLaplace.continuous_dot.comp_aestronglyMeasurable
      (hBL.aestronglyMeasurable.prodMk hΨL.aestronglyMeasurable)
  have hILj : ∀ j, Integrable (fun x => dot (F x) (u j x)) (volume.restrict L) :=
    fun j => PLaplace.integrable_dot hBL ((hu j).restrict _)
  refine tendsto_integral_of_L1 _ hdotm (Eventually.of_forall hILj) ?_
  have hlim2 : Tendsto (fun j => ((n : ℝ≥0) : ℝ≥0∞) *
      eLpNorm F (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) *
      eLpNorm (u j - Ψ) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ((n : ℝ≥0) : ℝ≥0∞) *
        eLpNorm F (ENNReal.ofReal (p / (p - 1))) (volume.restrict L)) hlim
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hBL.eLpNorm_lt_top.ne))
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2
    (fun _ => zero_le) (fun j => ?_)
  have hDm : AEStronglyMeasurable (u j - Ψ) (volume.restrict L) :=
    ((hu j).restrict L).aestronglyMeasurable.sub hΨL.aestronglyMeasurable
  calc ∫⁻ x in L, ‖dot (F x) (u j x) - dot (F x) (Ψ x)‖ₑ
      = eLpNorm (fun x => dot (F x) ((u j - Ψ) x)) 1 (volume.restrict L) := by
        rw [eLpNorm_one_eq_lintegral_eNorm
          (PLaplace.continuous_dot.comp_aestronglyMeasurable
            (hBL.aestronglyMeasurable.prodMk hDm))]
        congr 1
        funext x
        rw [PLaplace.dot_sub_right]
        rfl
    _ ≤ ((n : ℝ≥0) : ℝ≥0∞) *
        eLpNorm F (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) *
        eLpNorm (u j - Ψ) (ENNReal.ofReal p) (volume.restrict L) :=
        PLaplace.eLpNorm_dot_le hBL.aestronglyMeasurable hDm
    _ ≤ _ := by
        gcongr
        exact Measure.restrict_le_self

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
  have hIL : Integrable (fun x => dot (b x (Gh x)) (Ψ x)) (volume.restrict L) :=
    PLaplace.integrable_dot hBL hΨL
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
  have hconv := WU2_integral_dot_tendsto hBL hΨ hmolL
    (tendsto_mollify hp1 ENNReal.ofReal_ne_top hρ hΨ)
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
  exact Positive.rpow_mul_eq_of_exponent_ratio hW hZ hD hp hq hqp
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
  exact Positive.essSup_posPart_le_small_rpow_mean n p κ q hp hκ hq

end SupremumBound

end PLaplace

end
