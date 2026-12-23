/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Potential.SobolevPairing
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs

/-!
# Measurability and integrability of fluxes
-/

public section

namespace PLaplace

section

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A coercive field which is continuous in `z` vanishes at `z = 0`: if `0 ≤ a(z) · z` for all
`z` and `a` is continuous, then `a(0) = 0`. -/
theorem eq_zero_of_continuous_coercive {n : ℕ} {b : (Fin n → ℝ) → (Fin n → ℝ)} (hb : Continuous b)
    (hc : ∀ z : Fin n → ℝ, 0 ≤ dot (b z) z) : b 0 = 0 := by
  funext i
  set f : ℝ → ℝ := fun t => b (Pi.single i t) i with hf
  have hs : Continuous fun t : ℝ => (Pi.single i t : Fin n → ℝ) :=
    continuous_single (A := fun _ : Fin n => ℝ) i
  have hfc : Continuous f := (continuous_apply i).comp (hb.comp hs)
  have hf0 : f 0 = b 0 i := by simp [hf]
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ f t := fun t ht => by
    have h := hc (Pi.single i t)
    rw [dot_single_right] at h
    exact nonneg_of_mul_nonneg_left h ht
  have hneg : ∀ t : ℝ, t < 0 → f t ≤ 0 := fun t ht => by
    have h := hc (Pi.single i t)
    rw [dot_single_right] at h
    by_contra hcon
    linarith [mul_neg_of_pos_of_neg (lt_of_not_ge hcon) ht]
  have h1 : 0 ≤ f 0 :=
    ge_of_tendsto ((hfc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht => hpos t ht)
  have h2 : f 0 ≤ 0 :=
    le_of_tendsto ((hfc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Iio (0 : ℝ)) fun t ht => hneg t ht)
  rw [← hf0]
  exact le_antisymm h2 h1

/-- A Carathéodory field composed with an a.e.-strongly measurable field is a.e.-strongly
measurable. -/
theorem aestronglyMeasurable_comp_of_caratheodory {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb1 : ∀ z, AEMeasurable (fun x => b x z) μ) (hb2 : ∀ᵐ x ∂μ, Continuous (b x))
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun x => b x (G x)) μ := by
  have hfi : ∀ m, AEStronglyMeasurable
      (fun x => b x (hG.stronglyMeasurable_mk.approx m x)) μ := by
    intro m
    set s := hG.stronglyMeasurable_mk.approx m
    have heq : (fun x => b x (s x)) =
        fun x => ∑ z ∈ s.range, (s ⁻¹' {z}).indicator (fun y => b y z) x := by
      funext x
      rw [Finset.sum_eq_single (s x)]
      · rw [Set.indicator_of_mem (by simp)]
      · intro z _ hz
        rw [Set.indicator_of_notMem]
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact fun h => hz h.symm
      · intro h
        exact absurd (s.mem_range_self x) h
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun z _ =>
      (hb1 z).aestronglyMeasurable.indicator (s.measurableSet_fiber z)
  refine aestronglyMeasurable_of_tendsto_ae atTop hfi ?_
  filter_upwards [hb2, hG.ae_eq_mk] with x hx hGx
  rw [hGx]
  exact (hx.tendsto _).comp (hG.stronglyMeasurable_mk.tendsto_approx x)

end

section

open MeasureTheory Filter Topology
open scoped ContDiff
variable {n : ℕ}

/-- Carathéodory composition: `x ↦ a(x, G x)` is a.e. strongly measurable when `G` is. -/
theorem aestronglyMeasurable_caratheodory_comp {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    AEStronglyMeasurable (fun x => a x (G x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  aestronglyMeasurable_comp_of_caratheodory ha.1 ha.2 hG

end

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- The growth bound `|a(x, z)| ≤ Λ (k₀(x) + |z|^{p-1})` with `k₀ ∈ Lᵖ'` puts `a(·, g)` in `Lᵖ'`
for every `g ∈ Lᵖ`. -/
theorem memLp_flux {n : ℕ} {μ : Measure (Fin n → ℝ)} {p : ℝ} (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (ha1 : ∀ z, AEMeasurable (fun x => a x z) μ) (ha2 : ∀ᵐ x ∂μ, Continuous (a x))
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) μ)
    (hgrowth : ∀ᵐ x ∂μ, ∀ z, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (hg : MemLp g (ENNReal.ofReal p) μ) :
    MemLp (fun x => WithLp.toLp 2 (a x (WithLp.ofLp (g x)))) (ENNReal.ofReal (p / (p - 1)))
      μ := by
  have hmeas : AEStronglyMeasurable (fun x => a x (WithLp.ofLp (g x))) μ :=
    aestronglyMeasurable_comp_of_caratheodory ha1 ha2
      ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hg.aestronglyMeasurable)
  have hpow : MemLp (fun x => ‖g x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ := by
    have h := hg.norm_rpow_div (ENNReal.ofReal (p - 1))
    rwa [ENNReal.toReal_ofReal (by linarith), ← ENNReal.ofReal_div_of_pos (by linarith)] at h
  have hB : MemLp (fun x => Λ * (k₀ x + ‖g x‖ ^ (p - 1))) (ENNReal.ofReal (p / (p - 1))) μ :=
    (hk₀.add hpow).const_mul Λ
  refine hB.of_le ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hmeas) ?_
  filter_upwards [hgrowth] with x hx
  have h1 := hx (WithLp.ofLp (g x))
  rw [← norm_ofLp_eq_len (g x)] at h1
  have e1 : ‖WithLp.toLp 2 (a x (WithLp.ofLp (g x)))‖ = len (a x (WithLp.ofLp (g x))) :=
    norm_ofLp_eq_len _
  rw [e1]
  exact h1.trans (Real.le_norm_self _)

end

section

open MeasureTheory Filter Topology

/-- The coercive lower bound for the monotonicity defect of a Leray–Lions field, with constants
depending only on `p`, `c₀`, `c₁`. -/
theorem exists_fluxDefect_lower_bound {p c₀ c₁ : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ {n : ℕ} (A : (Fin n → ℝ) → (Fin n → ℝ)) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
      (∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - α₀ ≤ dot (A ξ) ξ ∧
        len (A ξ) ≤ c₁ * len ξ ^ (p - 1) + α₁) →
      ∀ ξ η : Fin n → ℝ, c₀ / 2 * len ξ ^ p ≤
        dot (A ξ - A η) (ξ - η) + (2 * α₀ + K₁ * len η ^ p + K₂ * α₁ ^ (p / (p - 1))) := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp1 : p - 1 ≠ 0 := by linarith
  set ε : ℝ := c₀ / (2 * (2 * c₁ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεc : ε * (2 * c₁ + 1) = c₀ / 2 := by
    rw [hε]
    field_simp
  obtain ⟨K₁, hK₁, hY₁⟩ := young_mul_le_with_constant hpq.symm hε0
  obtain ⟨K₂, hK₂, hY₂⟩ := young_mul_le_with_constant hpq hε0
  have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ (p - 1)) ^ (p / (p - 1)) = x ^ p := fun x hx => by
    rw [← Real.rpow_mul hx]
    congr 1
    field_simp
  refine ⟨c₁ * K₁ + ε + c₁ * K₂, 2 * K₂, by positivity, by positivity,
    fun A α₀ α₁ h₀ h₁ hA ξ η => ?_⟩
  have ht : 0 ≤ len ξ := Real.sqrt_nonneg _
  have hs : 0 ≤ len η := Real.sqrt_nonneg _
  obtain ⟨hξ1, hξ2⟩ := hA ξ
  obtain ⟨hη1, hη2⟩ := hA η
  have e := dot_sub_sub (A ξ) (A η) ξ η
  have d1 : dot (A ξ) η ≤ (c₁ * len ξ ^ (p - 1) + α₁) * len η :=
    (dot_le _ _).trans (mul_le_mul_of_nonneg_right hξ2 hs)
  have d2 : dot (A η) ξ ≤ (c₁ * len η ^ (p - 1) + α₁) * len ξ :=
    (dot_le _ _).trans (mul_le_mul_of_nonneg_right hη2 ht)
  have y1 : len ξ ^ (p - 1) * len η ≤ ε * len ξ ^ p + K₁ * len η ^ p := by
    have := hY₁ (len ξ ^ (p - 1)) (len η) (Real.rpow_nonneg ht _) hs
    rwa [hpow _ ht] at this
  have y2 : len ξ * len η ^ (p - 1) ≤ ε * len ξ ^ p + K₂ * len η ^ p := by
    have := hY₂ (len ξ) (len η ^ (p - 1)) ht (Real.rpow_nonneg hs _)
    rwa [hpow _ hs] at this
  have y3 : len ξ * α₁ ≤ ε * len ξ ^ p + K₂ * α₁ ^ (p / (p - 1)) := hY₂ _ _ ht h₁
  have y4 : len η * α₁ ≤ ε * len η ^ p + K₂ * α₁ ^ (p / (p - 1)) := hY₂ _ _ hs h₁
  have hsp : 0 ≤ c₀ * len η ^ p := mul_nonneg hc₀.le (Real.rpow_nonneg hs _)
  have hc1y1 := mul_le_mul_of_nonneg_left y1 hc₁.le
  have hc1y2 := mul_le_mul_of_nonneg_left y2 hc₁.le
  have hεt : ε * len ξ ^ p * (2 * c₁ + 1) = c₀ / 2 * len ξ ^ p := by
    rw [mul_assoc, mul_comm (len ξ ^ p), ← mul_assoc, hεc]
  linarith

end

end

section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped ContDiff Convolution ENNReal NNReal

/-- A flux measurable in position and almost everywhere continuous in the vector argument preserves
measurability on measurable fields. -/
theorem aestronglyMeasurable_flux_of_aeContinuous {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb1 : ∀ z, AEMeasurable (fun x => b x z) μ) (hb2 : ∀ᵐ x ∂μ, Continuous (b x))
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun x => b x (G x)) μ := by
  have hfi : ∀ m, AEStronglyMeasurable
      (fun x => b x (hG.stronglyMeasurable_mk.approx m x)) μ := by
    intro m
    set s := hG.stronglyMeasurable_mk.approx m
    have heq : (fun x => b x (s x)) =
        fun x => ∑ z ∈ s.range, (s ⁻¹' {z}).indicator (fun y => b y z) x := by
      funext x
      rw [Finset.sum_eq_single (s x)]
      · rw [Set.indicator_of_mem (by simp)]
      · intro z _ hz
        rw [Set.indicator_of_notMem]
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact fun h => hz h.symm
      · intro h
        exact absurd (s.mem_range_self x) h
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun z _ =>
      (hb1 z).aestronglyMeasurable.indicator (s.measurableSet_fiber z)
  refine aestronglyMeasurable_of_tendsto_ae atTop hfi ?_
  filter_upwards [hb2, hG.ae_eq_mk] with x hx hGx
  rw [hGx]
  exact (hx.tendsto _).comp (hG.stronglyMeasurable_mk.tendsto_approx x)

/-- A Carathéodory field evaluated on a measurable gradient is almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_flux {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    AEStronglyMeasurable (fun x => a x (G x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  set G' := hG.mk G
  have hG' : StronglyMeasurable G' := hG.stronglyMeasurable_mk
  have hsimple : ∀ s : SimpleFunc (Fin n → ℝ) (Fin n → ℝ),
      AEStronglyMeasurable (fun x => a x (s x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro s
    have e : (fun x => a x (s x)) = fun x =>
        ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun y => a y c) x := by
      funext x
      rw [Finset.sum_eq_single (s x)]
      · rw [Set.indicator_of_mem (by simp)]
      · intro c _ hc
        rw [Set.indicator_of_notMem (by simpa [eq_comm] using hc)]
      · intro h
        exact absurd (s.mem_range_self x) h
    rw [e]
    refine Finset.aestronglyMeasurable_fun_sum _ fun c _ => ?_
    exact (ha.1 c).aestronglyMeasurable.indicator (s.measurableSet_fiber c)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun m => hsimple (hG'.approx m)) ?_
  filter_upwards [ha.2, hG.ae_eq_mk] with x hx hxe
  rw [hxe]
  exact (hx.tendsto _).comp (hG'.tendsto_approx x)

/-- A locally integrable flux paired with the gradient of an interior smooth test is integrable. -/
theorem integrable_flux {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : MemLpLoc Q 1 le_rfl F) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) :
    Integrable (fun x => dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
  have hK : IsCompact (tsupport φ) := hφc
  have hterm : ∀ i : Fin n, IntegrableOn (fun x => F x i * fderiv ℝ φ x (Pi.single i 1))
      (tsupport φ) := fun i =>
    ((PLaplace.locallyIntegrable_gradient hF i).integrableOn_compact_subset hφQ hK).mul_continuousOn
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn hK
  have hsum : Integrable (fun x => ∑ i, F x i * fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (tsupport φ)) := integrable_finsetSum _ fun i _ => hterm i
  have hsum' : IntegrableOn (fun x => dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (tsupport φ) := hsum
  refine hsum'.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => ?_
  have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hx.2 (tsupport_fderiv_subset ℝ h)
  rw [image_eq_zero_of_notMem_tsupport hx']
  simp [dot]

/-- A nonpositive weak flux sign on smooth tests extends to nonnegative compactly supported Sobolev
tests. -/
theorem integral_dot_nonpos_of_jet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p) {B : (Fin n → ℝ) → (Fin n → ℝ)}
    (hB : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        ∫ x in (Q : Set (Fin n → ℝ)), dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ 0)
    (hBq : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) →
      MemLp B (ENNReal.ofReal (p / (p - 1))) (volume.restrict L))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ)))
    {ψ : (Fin n → ℝ) → ℝ} {Ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψK : ∀ x, x ∉ K → ψ x = 0) (hΨK : ∀ x, x ∉ K → Ψ x = 0)
    (hψ : LocallyIntegrable ψ volume) (hΨ : MemLp Ψ (ENNReal.ofReal p) volume)
    (hw : HasWeakGradient Q ψ Ψ) :
    Integrable (fun x => dot (B x) (Ψ x)) (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      ∫ x in (Q : Set (Fin n → ℝ)), dot (B x) (Ψ x) ≤ 0 := by
  obtain ⟨δ, hδ, hδQ⟩ := hK.exists_thickening_subset_open Q.isOpen hKQ
  have hLc : IsCompact (cthickening (δ / 2) K) := hK.cthickening
  have hLQ : cthickening (δ / 2) K ⊆ (Q : Set (Fin n → ℝ)) :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hδQ
  have hKL : K ⊆ cthickening (δ / 2) K := self_subset_cthickening K
  obtain ⟨ρ, hρ, hρδ, -⟩ := PLaplace.exists_bumps (n := n) (half_pos hδ)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hΨloc : LocallyIntegrable Ψ volume := hΨ.locallyIntegrable hp1
  have hψQ : ∀ s, s ∉ (Q : Set (Fin n → ℝ)) → ψ s = 0 := fun s hs => hψK s fun h => hs (hKQ h)
  have hΨQ : ∀ s, s ∉ (Q : Set (Fin n → ℝ)) → Ψ s = 0 := fun s hs => hΨK s fun h => hs (hKQ h)
  have hsm : ∀ j, ContDiff ℝ ∞
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) := fun j =>
    (ρ j).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) ((ρ j).contDiff_normed (n := ⊤)) hψ
  have hthick : ∀ j, cthickening (ρ j).rOut K ⊆ thickening (δ / 2) K := fun j =>
    cthickening_subset_thickening' (half_pos hδ) (hρδ j) K
  have hts' : ∀ j, tsupport ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) ⊆
      cthickening (ρ j).rOut K := fun j => tsupport_mollify_subset (ρ j) hψK
  have hts : ∀ j, tsupport ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) ⊆
      cthickening (δ / 2) K := fun j =>
    (hts' j).trans ((hthick j).trans (thickening_subset_cthickening _ _))
  have hcs : ∀ j, HasCompactSupport
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) := fun j =>
    hLc.of_isClosed_subset (isClosed_tsupport _) (hts j)
  have hnn : ∀ j x,
      0 ≤ ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x := by
    intro j x
    rw [convolution_def]
    exact integral_nonneg fun t => by
      rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact mul_nonneg ((ρ j).nonneg_normed t) (hψ0 _)
  have hgrad : ∀ j x, (fun i => fderiv ℝ
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x (Pi.single i 1)) =
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x := by
    intro j x
    by_cases hx : x ∈ thickening (δ / 2) K
    · funext i
      refine fderiv_mollify hw hψQ hΨQ hψ hΨloc (ρ j) x ?_ i
      intro y hy
      obtain ⟨z, hzK, hxz⟩ := mem_thickening_iff.1 hx
      apply hδQ
      refine mem_thickening_iff.2 ⟨z, hzK, ?_⟩
      have hy' : dist y x ≤ (ρ j).rOut := mem_closedBall.1 hy
      have := hρδ j
      calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
        _ < δ := by linarith
    · have hx1 : x ∉ tsupport (fderiv ℝ
          ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ)) :=
        fun h => hx ((hthick j) ((hts' j) (tsupport_fderiv_subset ℝ h)))
      rw [image_eq_zero_of_notMem_tsupport hx1,
        mollify_eq_zero_of_notMem_cthickening (ρ j) hΨK le_rfl fun h => hx ((hthick j) h)]
      funext i
      simp
  have htest : ∀ j, Integrable (fun x => dot (B x)
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      ∫ x in (Q : Set (Fin n → ℝ)), dot (B x)
        (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) ≤ 0 := by
    intro j
    have h := hB _ (hsm j) (hcs j) ((hts j).trans hLQ) (hnn j)
    have e : (fun x => dot (B x) (fun i => fderiv ℝ
        ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x (Pi.single i 1))) =
        fun x => dot (B x)
          (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) := by
      funext x
      rw [hgrad j x]
    rw [e] at h
    exact h
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have hBL := hBq _ hLc hLQ
  have hΨL : MemLp Ψ (ENNReal.ofReal p) (volume.restrict (cthickening (δ / 2) K)) :=
    hΨ.restrict _
  have hdotm : AEStronglyMeasurable (fun x => dot (B x) (Ψ x))
      (volume.restrict (cthickening (δ / 2) K)) :=
    PLaplace.continuous_dot.comp_aestronglyMeasurable
      (hBL.aestronglyMeasurable.prodMk hΨL.aestronglyMeasurable)
  have hIL : Integrable (fun x => dot (B x) (Ψ x)) (volume.restrict (cthickening (δ / 2) K)) := by
    rw [← memLp_one_iff_integrable, memLp_iff]
    calc eLpNorm (fun x => dot (B x) (Ψ x)) 1 (volume.restrict (cthickening (δ / 2) K))
        ≤ _ := PLaplace.eLpNorm_dot_le hBL.aestronglyMeasurable hΨL.aestronglyMeasurable
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hBL.eLpNorm_lt_top)
          hΨL.eLpNorm_lt_top
  have hzero : ∀ x, x ∉ cthickening (δ / 2) K → dot (B x) (Ψ x) = 0 := fun x hx => by
    rw [hΨK x (fun h => hx (hKL h)), PLaplace.dot_zero]
  have hzeroj : ∀ j x, x ∉ cthickening (δ / 2) K → dot (B x)
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) = 0 :=
    fun j x hx => by rw [mollify_eq_zero_of_notMem_cthickening (ρ j) hΨK (hρδ j).le hx,
        PLaplace.dot_zero]
  have hIQ : Integrable (fun x => dot (B x) (Ψ x)) (volume.restrict (Q : Set (Fin n → ℝ))) :=
    IntegrableOn.of_forall_sdiff_eq_zero hIL Q.isOpen.measurableSet fun x hx => hzero x hx.2
  have hQL : ∀ j, ∫ x in (Q : Set (Fin n → ℝ)), dot (B x)
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) =
      ∫ x in cthickening (δ / 2) K, dot (B x)
        (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) := fun j =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hLQ
      fun x hx => hzeroj j x hx.2
  have hQL0 : ∫ x in (Q : Set (Fin n → ℝ)), dot (B x) (Ψ x) =
      ∫ x in cthickening (δ / 2) K, dot (B x) (Ψ x) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hLQ
      fun x hx => hzero x hx.2
  have hconv : Tendsto (fun j => ∫ x in cthickening (δ / 2) K, dot (B x)
      (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x)) atTop
      (𝓝 (∫ x in cthickening (δ / 2) K, dot (B x) (Ψ x))) := by
    refine tendsto_integral_of_L1 _ hdotm (Eventually.of_forall fun j =>
      (htest j).1.mono_measure (Measure.restrict_mono hLQ le_rfl)) ?_
    have hlim := tendsto_mollify hp1 ENNReal.ofReal_ne_top hρ hΨ
    have hlim2 : Tendsto (fun j => ((n : ℝ≥0) : ℝ≥0∞) *
        eLpNorm B (ENNReal.ofReal (p / (p - 1))) (volume.restrict (cthickening (δ / 2) K)) *
        eLpNorm ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ - Ψ)
          (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ((n : ℝ≥0) : ℝ≥0∞) *
          eLpNorm B (ENNReal.ofReal (p / (p - 1))) (volume.restrict (cthickening (δ / 2) K))) hlim
        (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hBL.eLpNorm_lt_top.ne))
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2
      (fun _ => zero_le) (fun j => ?_)
    have hDm : AEStronglyMeasurable
        ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ - Ψ)
        (volume.restrict (cthickening (δ / 2) K)) :=
      ((ρ j).hasCompactSupport_normed.continuous_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (ρ j).continuous_normed
          hΨloc).aestronglyMeasurable.sub hΨL.aestronglyMeasurable
    calc ∫⁻ x in cthickening (δ / 2) K, ‖dot (B x)
          (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ) x) -
          dot (B x) (Ψ x)‖ₑ
        = eLpNorm (fun x => dot (B x)
            (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ - Ψ) x)) 1
            (volume.restrict (cthickening (δ / 2) K)) := by
          rw [eLpNorm_one_eq_lintegral_eNorm
            (PLaplace.continuous_dot.comp_aestronglyMeasurable
              (hBL.aestronglyMeasurable.prodMk hDm))]
          congr 1
          funext x
          rw [PLaplace.dot_sub_right]
          rfl
      _ ≤ ((n : ℝ≥0) : ℝ≥0∞) *
          eLpNorm B (ENNReal.ofReal (p / (p - 1))) (volume.restrict (cthickening (δ / 2) K)) *
          eLpNorm ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ - Ψ)
            (ENNReal.ofReal p) (volume.restrict (cthickening (δ / 2) K)) :=
          PLaplace.eLpNorm_dot_le hBL.aestronglyMeasurable hDm
      _ ≤ _ := by
          gcongr
          exact Measure.restrict_le_self
  refine ⟨hIQ, ?_⟩
  rw [hQL0]
  refine le_of_tendsto' hconv fun j => ?_
  rw [← hQL j]
  exact (htest j).2

/-- The structural growth bound puts a flux of an Lᵖ gradient in the conjugate Lᵖ space. -/
theorem memLp_flux_on_compact {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b) (hΛ : 0 ≤ Λ)
    {hp1 : 1 ≤ p} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLpLoc Q p hp1 G)
    {L : Set (Fin n → ℝ)} (hL : IsCompact L) (hLQ : L ⊆ (Q : Set (Fin n → ℝ))) :
    MemLp (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) := by
  obtain ⟨hp, ⟨hbm, hbc⟩, hbs⟩ := hb
  have hq : ENNReal.ofReal p / ENNReal.ofReal (p - 1) = ENNReal.ofReal (p / (p - 1)) :=
    (ENNReal.ofReal_div_of_pos (by linarith)).symm
  have hμ : volume.restrict L ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hLQ le_rfl
  have hGL : MemLp G (ENNReal.ofReal p) (volume.restrict L) := PLaplace.memLp_of_isCompact hG hL hLQ
  have hBm : AEStronglyMeasurable (fun x => b x (G x)) (volume.restrict L) :=
    aestronglyMeasurable_flux_of_aeContinuous (fun z => (hbm z).mono_measure hμ) (ae_mono hμ hbc)
      hGL.aestronglyMeasurable
  have hg := hGL.norm_rpow_div (ENNReal.ofReal (p - 1))
  rw [hq, ENNReal.toReal_ofReal (by linarith)] at hg
  refine (hg.const_mul (Λ * Real.sqrt n ^ (p - 1))).mono' hBm ?_
  filter_upwards [ae_mono hμ hbs] with x hx
  calc ‖b x (G x)‖ ≤ len (b x (G x)) := PLaplace.norm_le_len _
    _ ≤ Λ * len (G x) ^ (p - 1) := (hx (G x)).2
    _ ≤ Λ * (Real.sqrt n * ‖G x‖) ^ (p - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (PLaplace.len_nonneg _) (PLaplace.len_le_sqrt_mul_norm _) (by
              linarith)) hΛ
    _ = Λ * Real.sqrt n ^ (p - 1) * ‖G x‖ ^ (p - 1) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
        ring

/-- The Lᵖ seminorm of the gradient controls the conjugate Lᵖ seminorm of its flux. -/
theorem eLpNorm_flux_le {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b) (hΛ : 0 ≤ Λ)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {L : Set (Fin n → ℝ)} (hLQ : L ⊆ (Q : Set (Fin n → ℝ)))
    (hG : AEStronglyMeasurable G (volume.restrict L)) :
    eLpNorm (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) ≤
      ENNReal.ofReal (Λ * Real.sqrt n ^ (p - 1)) *
        eLpNorm G (ENNReal.ofReal p) (volume.restrict L) ^ (p - 1) := by
  obtain ⟨hp, ⟨hbm, hbc⟩, hbs⟩ := hb
  have hμ : volume.restrict L ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hLQ le_rfl
  have hBm : AEStronglyMeasurable (fun x => b x (G x)) (volume.restrict L) :=
    aestronglyMeasurable_flux_of_aeContinuous (fun z => (hbm z).mono_measure hμ) (ae_mono hμ hbc) hG
  have hc : 0 ≤ Λ * Real.sqrt n ^ (p - 1) := by positivity
  have hq : ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
  calc eLpNorm (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L)
      ≤ eLpNorm (fun x => (Λ * Real.sqrt n ^ (p - 1)) * ‖G x‖ ^ (p - 1))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) := by
        refine eLpNorm_mono_ae (g := fun x => (Λ * Real.sqrt n ^ (p - 1)) * ‖G x‖ ^ (p - 1))
          hBm ?_
        filter_upwards [ae_mono hμ hbs] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg (G x)) _))]
        calc ‖b x (G x)‖ ≤ len (b x (G x)) := PLaplace.norm_le_len _
          _ ≤ Λ * len (G x) ^ (p - 1) := (hx (G x)).2
          _ ≤ Λ * (Real.sqrt n * ‖G x‖) ^ (p - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (PLaplace.len_nonneg _) (PLaplace.len_le_sqrt_mul_norm _) (by
                    linarith)) hΛ
          _ = Λ * Real.sqrt n ^ (p - 1) * ‖G x‖ ^ (p - 1) := by
              rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
              ring
    _ = ENNReal.ofReal (Λ * Real.sqrt n ^ (p - 1)) *
          eLpNorm (fun x => ‖G x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict L) := by
        have e : (fun x => (Λ * Real.sqrt n ^ (p - 1)) * ‖G x‖ ^ (p - 1)) =
            (Λ * Real.sqrt n ^ (p - 1)) • fun x => ‖G x‖ ^ (p - 1) := rfl
        rw [e, eLpNorm_const_smul, Real.eNorm_of_nonneg hc]
    _ = _ := by
        rw [eLpNorm_norm_rpow _ hG (by linarith : (0 : ℝ) < p - 1), hq]

/-- A nonnegative weak flux sign on smooth tests extends to nonnegative compactly supported Sobolev
tests. -/
theorem integral_dot_nonneg_of_jet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p) {B : (Fin n → ℝ) → (Fin n → ℝ)}
    (hB : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        0 ≤ ∫ x in (Q : Set (Fin n → ℝ)), dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (hBq : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) →
      MemLp B (ENNReal.ofReal (p / (p - 1))) (volume.restrict L))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ)))
    {ψ : (Fin n → ℝ) → ℝ} {Ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψK : ∀ x, x ∉ K → ψ x = 0) (hΨK : ∀ x, x ∉ K → Ψ x = 0)
    (hψ : LocallyIntegrable ψ volume) (hΨ : MemLp Ψ (ENNReal.ofReal p) volume)
    (hw : HasWeakGradient Q ψ Ψ) :
    Integrable (fun x => dot (B x) (Ψ x)) (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      0 ≤ ∫ x in (Q : Set (Fin n → ℝ)), dot (B x) (Ψ x) := by
  have hneg : ∀ a d : Fin n → ℝ, dot (-a) d = -dot a d := fun a d => by
    simp [dot, Finset.sum_neg_distrib]
  obtain ⟨h1, h2⟩ := integral_dot_nonpos_of_jet hp (B := fun x => -B x)
    (fun φ hφ hc hs h0 => by
      obtain ⟨i1, i2⟩ := hB φ hφ hc hs h0
      simp only [hneg]
      refine ⟨i1.neg, ?_⟩
      rw [integral_neg]
      linarith)
    (fun L hL hLQ => (hBq L hL hLQ).neg) hK hKQ hψ0 hψK hΨK hψ hΨ hw
  simp only [hneg] at h1 h2
  refine ⟨by simpa using h1.neg, ?_⟩
  rw [integral_neg] at h2
  linarith

/-- The flux corresponding to the sum of the obstacle gradient and a zero-trace gradient is in the
conjugate Lᵖ space. -/
theorem memLp_shiftFlux {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) {ν Λ : ℝ} (hΛ : 0 ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn B p ν Λ b)
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (w : SobolevSpace B p) :
    MemLp (fun x => b x (F0 x + (EuclideanSpace.equiv (Fin n) ℝ) (w.grad x)))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (B : Set (Fin n → ℝ))) := by
  have hG := hF0.add (PLaplace.memLp_gradField w)
  exact (eLpNorm_flux_le hb hΛ subset_rfl hG.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hG.eLpNorm_ne_top))

end

end PLaplace
