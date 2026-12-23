/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity.Monotonicity
public import LeanPool.SolaUnique.Library.Classical.Vitali.Strong
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs

/-!
# Convergence in measure of gradients and fluxes

Cap gradients converge in measure by the monotonicity estimate. The
full gradients then converge in measure and yield convergence of the
flux integrals against smooth tests.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

open Metric _root_.PLaplace.Positive
open scoped Convolution ENNReal NNReal Manifold

/-! ### Convergence of the cap gradients in measure -/

theorem OA3_aesm_dot {n : ℕ} {μ : Measure (Fin n → ℝ)} {A B : (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) :
    AEStronglyMeasurable (fun x => dot (A x) (B x)) μ := by
  unfold dot
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    ((continuous_apply i).comp_aestronglyMeasurable hA).mul
      ((continuous_apply i).comp_aestronglyMeasurable hB)

theorem OA3_deriv_min_of_lt {ε t : ℝ} (ht : t < ε) : deriv (fun t : ℝ => min t ε) t = 1 := by
  have hev : (fun t : ℝ => min t ε) =ᶠ[𝓝 t] fun t => t := by
    filter_upwards [Iio_mem_nhds ht] with s hs using min_eq_left hs.le
  rw [hev.deriv_eq, deriv_id'']

/-- For a fixed cap level: supersolutions `v j ≤ w` on `V` converging pointwise to `w`, with
uniformly bounded flux pairings against a cutoff `η = 1` on `D`, have gradients converging in
measure on `D`. -/
theorem OA3_capConv {n : ℕ} {V D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDV : (D : Set (Fin n → ℝ)) ⊆ V) (hDfin : volume (D : Set (Fin n → ℝ)) ≠ ⊤)
    {p ν Λ : ℝ} (hp : 2 ≤ p) (hν : 0 < ν) (hΛ : 0 ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hcar : IsCaratheodory V b)
    (hst : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ Λ * len ξ ^ (p - 1))
    (hstrict : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {w : (Fin n → ℝ) → ℝ} {v : ℕ → (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    {Hv : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : IsSupersolution V p b w H) (hv : ∀ j, IsSupersolution V p b (v j) (Hv j))
    (hvw : ∀ j, ∀ x ∈ (V : Set (Fin n → ℝ)), v j x ≤ w x)
    (hwm : AEStronglyMeasurable w (volume.restrict (V : Set (Fin n → ℝ))))
    (hvm : ∀ j, AEStronglyMeasurable (v j) (volume.restrict (V : Set (Fin n → ℝ))))
    (hHm : AEStronglyMeasurable H (volume.restrict (V : Set (Fin n → ℝ))))
    (hHvm : ∀ j, AEStronglyMeasurable (Hv j) (volume.restrict (V : Set (Fin n → ℝ))))
    (hlim : ∀ x ∈ (V : Set (Fin n → ℝ)), Tendsto (fun j => v j x) atTop (𝓝 (w x)))
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηV : tsupport η ⊆ (V : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x)
    (hηD : ∀ x ∈ (D : Set (Fin n → ℝ)), η x = 1)
    (hI : ∀ j, Integrable (fun x => (len (b x (H x)) + len (b x (Hv j x))) *
      len (fun i => fderiv ℝ η x (Pi.single i 1))) (volume.restrict (V : Set (Fin n → ℝ))))
    {Cz : ℝ≥0∞} (hCz : Cz ≠ ⊤)
    (hZ : ∀ j, ∫⁻ x in (V : Set (Fin n → ℝ)), ENNReal.ofReal ((len (b x (H x)) +
      len (b x (Hv j x))) * len (fun i => fderiv ℝ η x (Pi.single i 1))) ≤ Cz) :
    TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ))) Hv atTop H := by
  have : IsFiniteMeasure (volume.restrict (D : Set (Fin n → ℝ))) := isFiniteMeasure_restrict.2 hDfin
  have hDVm : volume.restrict (D : Set (Fin n → ℝ)) ≤ volume.restrict (V : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hDV le_rfl
  have hmono0 : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ ζ : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x ζ) (ξ - ζ) := by
    filter_upwards [hstrict] with x hx ξ ζ
    by_cases h : ξ = ζ
    · subst h
      simp [dot]
    · exact (hx ξ ζ h).le
  have hgrowth : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      len (b x ξ) ≤ Λ * len ξ ^ (p - 1) := hst.mono fun x hx ξ => (hx ξ).2
  have hbH : AEStronglyMeasurable (fun x => b x (H x)) (volume.restrict (V : Set (Fin n → ℝ))) :=
    PLaplace.aestronglyMeasurable_flux hcar hHm
  have hbHv : ∀ j, AEStronglyMeasurable (fun x => b x (Hv j x))
      (volume.restrict (V : Set (Fin n → ℝ))) := fun j => PLaplace.aestronglyMeasurable_flux
          hcar (hHvm j)
  -- the monotonicity integrands tend to zero in measure on `D`
  have he : TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ)))
      (fun j x => dot (b x (H x) - b x (Hv j x)) (H x - Hv j x)) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro γ hγ
    rw [ENNReal.tendsto_nhds_zero]
    intro τ hτ
    have hτ2 : 0 < τ / 2 := ENNReal.half_pos hτ.ne'
    have hB : Tendsto (fun ε' : ℝ => ENNReal.ofReal (2 * ε') * Cz / ENNReal.ofReal γ)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε' : ℝ => ENNReal.ofReal (2 * ε')) (𝓝[>] 0) (𝓝 0) := by
        have := (ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hCz)
      rw [zero_mul] at h2
      have h3 := ENNReal.Tendsto.div_const h2 (Or.inr (ENNReal.ofReal_pos.2 hγ).ne')
      rwa [ENNReal.zero_div] at h3
    obtain ⟨ε', hε'τ, hε'⟩ := ((hB.eventually (gt_mem_nhds hτ2)).and self_mem_nhdsWithin).exists
    have hε'0 : (0 : ℝ) < ε' := hε'
    have hd : TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ)))
        (fun j x => w x - v j x) atTop (fun _ => 0) := by
      refine tendstoInMeasure_of_tendsto_ae
        (fun j => (hwm.sub (hvm j)).mono_measure hDVm) ?_
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => w x) atTop (𝓝 (w x))).sub
        (hlim x (hDV hx))
      rwa [sub_self] at this
    have hd' := (tendstoInMeasure_iff_norm.1 hd) ε' hε'0
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hd') (τ / 2) hτ2] with j hj
    set f : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (η x * deriv (fun t : ℝ => min t ε')
      (w x - v j x) * dot (b x (H x) - b x (Hv j x)) (H x - Hv j x)) with hf
    have hfm : AEMeasurable f (volume.restrict (D : Set (Fin n → ℝ))) := by
      refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      refine ((hη.continuous.aemeasurable.mul
        ((measurable_deriv _).comp_aemeasurable
          ((hwm.sub (hvm j)).aemeasurable))).mul ?_).mono_measure hDVm
      exact (OA3_aesm_dot (hbH.sub (hbHv j)) (hHm.sub (hHvm j))).aemeasurable
    have hkey := OA3_key (by linarith : (1 : ℝ) < p) hgrowth hmono0 hw (hv j) (hvw j) hη hηc hηV
      hη0 hε'0 (hI j)
    have hZj : ENNReal.ofReal (∫ x in (V : Set (Fin n → ℝ)), (len (b x (H x)) +
        len (b x (Hv j x))) * len (fun i => fderiv ℝ η x (Pi.single i 1))) ≤ Cz := by
      rw [ofReal_integral_eq_lintegral_ofReal (hI j) (ae_of_all _ fun x => mul_nonneg
        (add_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _)) (PLaplace.len_nonneg _))]
      exact hZ j
    have hfV : ∫⁻ x in (D : Set (Fin n → ℝ)), f x ≤ ENNReal.ofReal (2 * ε') * Cz := by
      refine (lintegral_mono_set hDV).trans (hkey.trans ?_)
      rw [ENNReal.ofReal_mul (by linarith)]
      gcongr
    have hcheb : volume.restrict (D : Set (Fin n → ℝ)) {x | ENNReal.ofReal γ ≤ f x} ≤ τ / 2 := by
      refine (meas_ge_le_lintegral_div hfm (by simpa using hγ) ENNReal.ofReal_ne_top).trans ?_
      exact (ENNReal.div_le_div_right hfV _).trans hε'τ.le
    have hsub : {x | γ ≤ ‖dot (b x (H x) - b x (Hv j x)) (H x - Hv j x) - 0‖} ≤ᵐ[
        volume.restrict (D : Set (Fin n → ℝ))]
        ({x | ε' ≤ ‖w x - v j x - 0‖} ∪ {x | ENNReal.ofReal γ ≤ f x} : Set (Fin n → ℝ)) := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hDV hmono0] with x hxD hxm
      intro hxs
      simp only [sub_zero] at hxs
      simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero]
      by_cases hc : ε' ≤ ‖w x - v j x‖
      · exact Or.inl hc
      · right
        have hd0 : 0 ≤ w x - v j x := sub_nonneg.2 (hvw j x (hDV hxD))
        have hdε : w x - v j x < ε' := by
          rw [Real.norm_of_nonneg hd0] at hc
          linarith
        have he0 := hxm (H x) (Hv j x)
        rw [hf]
        simp only
        rw [hηD x hxD, OA3_deriv_min_of_lt hdε, one_mul, one_mul]
        rw [Real.norm_of_nonneg he0] at hxs
        exact ENNReal.ofReal_le_ofReal hxs
    calc volume.restrict (D : Set (Fin n → ℝ))
          {x | γ ≤ ‖dot (b x (H x) - b x (Hv j x)) (H x - Hv j x) - 0‖}
        ≤ volume.restrict (D : Set (Fin n → ℝ))
          ({x | ε' ≤ ‖w x - v j x - 0‖} ∪ {x | ENNReal.ofReal γ ≤ f x}) := measure_mono_ae hsub
      _ ≤ volume.restrict (D : Set (Fin n → ℝ)) {x | ε' ≤ ‖w x - v j x - 0‖} +
          volume.restrict (D : Set (Fin n → ℝ)) {x | ENNReal.ofReal γ ≤ f x} :=
          measure_union_le _ _
      _ ≤ τ / 2 + τ / 2 := add_le_add hj hcheb
      _ = τ := ENNReal.add_halves τ
  -- a.e. convergent subsequences and the pointwise gap lemma
  refine OA3_inMeasure_of_subseq (fun j => (hHvm j).mono_measure hDVm) fun ns hns => ?_
  have hens : TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ)))
      (fun j x => dot (b x (H x) - b x (Hv (ns j) x)) (H x - Hv (ns j) x)) atTop (fun _ => 0) :=
    fun ε hε => (he ε hε).comp hns
  obtain ⟨ms, -, hms⟩ := hens.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  filter_upwards [hms, ae_restrict_of_ae_restrict_of_subset hDV hst,
    ae_restrict_of_ae_restrict_of_subset hDV hstrict,
    ae_restrict_of_ae_restrict_of_subset hDV hcar.2] with x hx hsx hstx hcx
  exact OA3_tendsto_of_gap hp hν hΛ hcx (fun ξ => (hsx ξ).1) (fun ξ => (hsx ξ).2) hstx hx

/-- Removing the cap: if the cap gradients converge in measure on `D` for every integer level and
`u` is a.e. the finite integrable `U` on `D`, the gradients converge in measure. -/
theorem OA3_gradConv {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {h : ℕ → (Fin n → ℝ) → EReal}
    {u : (Fin n → ℝ) → EReal} {G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {Gu : (Fin n → ℝ) → (Fin n → ℝ)}
    {U : (Fin n → ℝ) → ℝ}
    (hcap : ∀ k : ℕ, TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ)))
      (fun j x => if h j x < ((k : ℝ) : EReal) then G j x else 0) atTop
      (fun x => if u x < ((k : ℝ) : EReal) then Gu x else 0))
    (hhu : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), h j x ≤ u x)
    (hU : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), u x = (U x : EReal))
    (hUm : AEMeasurable U (volume.restrict (D : Set (Fin n → ℝ))))
    (hUfin : ∫⁻ x in (D : Set (Fin n → ℝ)), ‖U x‖ₑ ≠ ⊤) :
    TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ))) G atTop Gu := by
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  have hτ2 : 0 < τ / 2 := ENNReal.half_pos hτ.ne'
  have hlimk : Tendsto (fun k : ℕ => (∫⁻ x in (D : Set (Fin n → ℝ)), ‖U x‖ₑ) / (k : ℝ≥0∞))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (Or.inr hUfin)
    rwa [ENNReal.div_top] at this
  obtain ⟨k, hk, hk0⟩ := ((hlimk.eventually (gt_mem_nhds hτ2)).and (eventually_gt_atTop 0)).exists
  have hcheb : volume.restrict (D : Set (Fin n → ℝ)) {x | (k : ℝ≥0∞) ≤ ‖U x‖ₑ} ≤ τ / 2 :=
    (meas_ge_le_lintegral_div hUm.eNorm (by exact_mod_cast hk0.ne') (ENNReal.natCast_ne_top
        k)).trans
      hk.le
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 ((tendstoInMeasure_iff_norm.1 (hcap k)) δ hδ))
    (τ / 2) hτ2] with j hj
  have hsub : {x | δ ≤ ‖G j x - Gu x‖} ≤ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      ({x | δ ≤ ‖(if h j x < ((k : ℝ) : EReal) then G j x else 0) -
        (if u x < ((k : ℝ) : EReal) then Gu x else 0)‖} ∪ {x | (k : ℝ≥0∞) ≤ ‖U x‖ₑ} :
        Set (Fin n → ℝ)) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet, hU] with x hxD hxU
    intro hxs
    simp only [Set.mem_union]
    by_cases hc : (k : ℝ≥0∞) ≤ ‖U x‖ₑ
    · exact Or.inr hc
    · left
      have hlt : |U x| < (k : ℝ) := by
        rw [not_le, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hk0)] at hc
        exact hc
      have hu : u x < ((k : ℝ) : EReal) := by
        rw [hxU]
        exact EReal.coe_lt_coe_iff.2 (lt_of_le_of_lt (le_abs_self _) hlt)
      have hh : h j x < ((k : ℝ) : EReal) := lt_of_le_of_lt (hhu j x hxD) hu
      simp only [Set.mem_ofPred_eq, hh, hu, ↓reduceIte]
      exact hxs
  calc volume.restrict (D : Set (Fin n → ℝ)) {x | δ ≤ ‖G j x - Gu x‖}
      ≤ volume.restrict (D : Set (Fin n → ℝ))
        ({x | δ ≤ ‖(if h j x < ((k : ℝ) : EReal) then G j x else 0) -
          (if u x < ((k : ℝ) : EReal) then Gu x else 0)‖} ∪ {x | (k : ℝ≥0∞) ≤ ‖U x‖ₑ}) :=
        measure_mono_ae hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ τ / 2 + τ / 2 := add_le_add hj hcheb
    _ = τ := ENNReal.add_halves τ

theorem OA3_abs_dot_le_len {n : ℕ} (a c : Fin n → ℝ) : |dot a c| ≤ len a * len c := by
  have h1 := PLaplace.dot_le a c
  have h2 := PLaplace.dot_le (-a) c
  have e1 : dot (-a) c = -dot a c := by
    unfold dot
    simp [Finset.sum_neg_distrib]
  have e2 : len (-a) = len a := by
    unfold len dot
    simp
  rw [e1, e2] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- Gradients converging in measure on `D`, uniformly bounded in `L^{s₀}(D)` with
`s₀ > p - 1`, give converging flux pairings against smooth tests supported in `D`. -/
theorem OA3_fluxConv {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q) (hDfin : volume (D : Set (Fin n → ℝ)) ≠ ⊤)
    {p Λ : ℝ} (hp1 : 1 < p) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcar : IsCaratheodory Q b)
    (hgrowth : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      len (b x ξ) ≤ Λ * len ξ ^ (p - 1))
    {G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {Gu : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGm : ∀ j, AEStronglyMeasurable (G j) (volume.restrict (D : Set (Fin n → ℝ))))
    (hconv : TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ))) G atTop Gu)
    {s0 : ℝ} (hs0 : p - 1 < s0) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbd : ∀ j, ∫⁻ x in (D : Set (Fin n → ℝ)), ‖G j x‖ₑ ^ s0 ≤ M)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ (D : Set (Fin n → ℝ))) :
    Tendsto (fun j => ∫ x in (Q : Set (Fin n → ℝ)),
        dot (b x (G j x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) atTop
      (𝓝 (∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Gu x)) (fun i => fderiv ℝ φ x (Pi.single i
          1)))) := by
  have : IsFiniteMeasure (volume.restrict (D : Set (Fin n → ℝ))) := isFiniteMeasure_restrict.2 hDfin
  have hpm : 0 < p - 1 := by linarith
  have hcarD : IsCaratheodory D b :=
    ⟨fun z => (hcar.1 z).mono_measure (Measure.restrict_mono hDQ le_rfl),
      ae_restrict_of_ae_restrict_of_subset hDQ hcar.2⟩
  have hFm : ∀ j, AEStronglyMeasurable (fun x => b x (G j x))
      (volume.restrict (D : Set (Fin n → ℝ))) := fun j => PLaplace.aestronglyMeasurable_flux
          hcarD (hGm j)
  have hFc : TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ)))
      (fun j x => b x (G j x)) atTop (fun x => b x (Gu x)) := by
    refine OA3_inMeasure_of_subseq hFm fun ns hns => ?_
    have hc' : TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ))) (fun j => G (ns j))
        atTop Gu := fun ε hε => (hconv ε hε).comp hns
    obtain ⟨ms, -, hms⟩ := hc'.exists_seq_tendsto_ae
    exact ⟨ms, by filter_upwards [hms, hcarD.2] with x hx hcx using (hcx.tendsto _).comp hx⟩
  -- the uniform `L^r` bound of the fluxes, `r = s₀/(p-1) > 1`
  set r := s0 / (p - 1) with hr_def
  have hr : 1 < r := (one_lt_div hpm).2 hs0
  have hr0 : 0 < r := by linarith
  have hs00 : 0 < s0 := by linarith
  set c := Λ ^ r * (n : ℝ) ^ s0 with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ j, ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))),
      ‖len (b x (G j x))‖ₑ ^ (ENNReal.ofReal r).toReal ≤ ENNReal.ofReal c * ‖G j x‖ₑ ^ s0 := by
    intro j
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDQ hgrowth] with x hx
    have hl := hx (G j x)
    have hl0 := PLaplace.len_nonneg (b x (G j x))
    have hg0 := PLaplace.len_nonneg (G j x)
    have hreal : len (b x (G j x)) ^ r ≤ c * ‖G j x‖ ^ s0 := by
      calc len (b x (G j x)) ^ r ≤ (Λ * len (G j x) ^ (p - 1)) ^ r :=
            Real.rpow_le_rpow hl0 hl hr0.le
        _ = Λ ^ r * len (G j x) ^ s0 := by
            rw [Real.mul_rpow hΛ (Real.rpow_nonneg hg0 _), ← Real.rpow_mul hg0, hr_def,
              mul_div_cancel₀ _ hpm.ne']
        _ ≤ Λ ^ r * ((n : ℝ) * ‖G j x‖) ^ s0 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg0 (PLaplace.len_le _) hs00.le)
              (by positivity)
        _ = c * ‖G j x‖ ^ s0 := by
            rw [Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg _), hc_def]
            ring
    rw [ENNReal.toReal_ofReal hr0.le, Real.eNorm_of_nonneg hl0,
      ENNReal.ofReal_rpow_of_nonneg hl0 hr0.le, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs00.le, ← ENNReal.ofReal_mul hc0]
    exact ENNReal.ofReal_le_ofReal hreal
  have hfinC : (ENNReal.ofReal c * M) ^ (1 / (ENNReal.ofReal r).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)
  have hbC : ∀ j, eLpNorm (fun x => len (b x (G j x))) (ENNReal.ofReal r)
      (volume.restrict (D : Set (Fin n → ℝ))) ≤
      ((((ENNReal.ofReal c * M) ^ (1 / (ENNReal.ofReal r).toReal)).toNNReal : NNReal) :
        ℝ≥0∞) := by
    intro j
    rw [ENNReal.coe_toNNReal hfinC, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simpa using hr0) ENNReal.ofReal_ne_top
      (PLaplace.continuous_len.comp_aestronglyMeasurable (hFm j))]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ x in (D : Set (Fin n → ℝ)), ‖len (b x (G j x))‖ₑ ^ (ENNReal.ofReal r).toReal
        ≤ ∫⁻ x in (D : Set (Fin n → ℝ)), ENNReal.ofReal c * ‖G j x‖ₑ ^ s0 :=
          lintegral_mono_ae (hpt j)
      _ = ENNReal.ofReal c * ∫⁻ x in (D : Set (Fin n → ℝ)), ‖G j x‖ₑ ^ s0 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c * M := by gcongr; exact hbd j
  obtain ⟨hFj, hFu, hT⟩ := vec_vitali_below_exponent (D := (D : Set (Fin n → ℝ)))
    D.isOpen.measurableSet.nullMeasurableSet
    (by rw [Measure.restrict_apply_univ]; exact hDfin.lt_top)
    (fun j x => b x (G j x)) (fun x => b x (Gu x)) hFm hFc r hr _ hbC 1 le_rfl hr
  -- the test gradient
  have hDc : Continuous fun x => len (fun i => fderiv ℝ φ x (Pi.single i 1)) :=
    PLaplace.continuous_len.comp (continuous_pi fun i =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hDs : HasCompactSupport fun x => len (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    refine (hφc.fderiv ℝ).mono fun x hx h0 => hx ?_
    simp [h0, len, dot]
  obtain ⟨cφ, hcφ⟩ := hDc.bounded_above_of_compact_support hDs
  have hcφ' : ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ cφ := fun x =>
    (Real.le_norm_self _).trans (hcφ x)
  have hcφ0 : 0 ≤ cφ := (PLaplace.len_nonneg _).trans (hcφ' 0)
  have hdotb : ∀ (A : Fin n → ℝ) x, |dot A (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
      cφ * len A := fun A x =>
    (OA3_abs_dot_le_len _ _).trans (by
      rw [mul_comm cφ]
      exact mul_le_mul_of_nonneg_left (hcφ' x) (PLaplace.len_nonneg _))
  have hGradm : AEStronglyMeasurable (fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) :
      Fin n → ℝ)) (volume.restrict (D : Set (Fin n → ℝ))) :=
    (continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
  have hintD : ∀ (F : (Fin n → ℝ) → (Fin n → ℝ)),
      AEStronglyMeasurable F (volume.restrict (D : Set (Fin n → ℝ))) →
      MemLp (fun x => len (F x)) (ENNReal.ofReal 1) (volume.restrict (D : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (D : Set (Fin n → ℝ))) := by
    intro F hFm' hFl
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at hFl
    refine (hFl.const_mul cφ).mono' (OA3_aesm_dot hFm' hGradm) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hdotb _ x
  have hQD : ∀ (F : (Fin n → ℝ) → (Fin n → ℝ)), ∫ x in (Q : Set (Fin n → ℝ)),
      dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x in (D : Set (Fin n → ℝ)), dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    intro F
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ
      fun x hx => ?_
    have h0 : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφD (tsupport_fderiv_subset ℝ h))
    simp [h0, dot]
  simp_rw [hQD]
  rw [tendsto_iff_edist_tendsto_0]
  have hT' : Tendsto (fun j => ENNReal.ofReal cφ * eLpNorm (fun x => len (b x (G j x) -
      b x (Gu x))) 1 (volume.restrict (D : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal cφ)
      (by simpa [ENNReal.ofReal_one] using hT) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT' (fun _ => zero_le)
    fun j => ?_
  rw [eDist_eq_eNorm_sub, ← integral_sub (hintD _ (hFm j) (hFj j).2) (hintD _ hFu.1 hFu.2)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hlm : AEStronglyMeasurable (fun x => len (b x (G j x) - b x (Gu x)))
      (volume.restrict (D : Set (Fin n → ℝ))) :=
    PLaplace.continuous_len.comp_aestronglyMeasurable ((hFm j).sub hFu.1)
  rw [eLpNorm_one_eq_lintegral_eNorm hlm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [OA3_sub_dot, Real.eNorm_eq_ofReal_abs, Real.eNorm_of_nonneg (PLaplace.len_nonneg _),
    ← ENNReal.ofReal_mul hcφ0]
  exact ENNReal.ofReal_le_ofReal (hdotb _ x)

end PLaplace

end
