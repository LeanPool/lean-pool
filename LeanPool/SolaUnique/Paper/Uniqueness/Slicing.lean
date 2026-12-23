/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Slicing.HeightDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import LeanPool.SolaUnique.Paper.Uniqueness.Slicing.SpatialRecovery

/-!
# Slicing (`lem:slicing`)

The objects are those of the proved step
`PLaplace.Paper.lem_slicing.height_density`: the weight `ρ` lives on the subtype `↥Ω` with
Lebesgue measure `domainVolume Ω`, `u ∈ W^{1,1}(Ω)` has weak gradient `G`, and the normalized
strip integral `h⁻¹ ∫_{k < σu < k+h} φ ρ dx` is `stripAverage`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

namespace PLaplace.Paper

open lem_slicing

private theorem extend_height_locallyIntegrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {v r : X → ℝ} {θ : positiveHeights → ℝ}
    (hd : IsSlicingDensity μ v r θ) :
    LocallyIntegrableOn (extendHeight θ) (Ioi 0) volume := by
  intro t ht
  let m := t + 1
  have htm : t < m := lt_add_one t
  have hm : 0 < m := lt_trans ht htm
  have he := MeasurableEmbedding.subtype_coe positiveHeights.isOpen.measurableSet
  refine ⟨Ioo 0 m, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨ht, htm⟩), ?_⟩
  rw [IntegrableOn, ← Radon.J3_map_restrict positiveHeights measurableSet_Ioo (fun _ hx => hx.1)]
  refine he.integrable_map_iff.2 ?_
  have h := hd.2.1 m hm
  change Integrable θ ((Radon.heightVol positiveHeights).restrict
    ((Subtype.val : positiveHeights → ℝ) ⁻¹' Ioo 0 m)) at h
  simpa only [Function.comp_def, extendHeight, Subtype.val_injective.extend_apply] using h

/-- `lem:slicing`. Let `u ∈ W^{1,1}(Ω)`, `σ ∈ {-1, 1}`, and let `ρ` be a
measurable function with `ρ ∈ L¹({|u| < k})` for every `k > 0` and `ρ = 0` a.e. on `{Du = 0}`.
There are a Lebesgue null set `Z ⊆ (0, ∞)`, a function `Θ ∈ L¹_loc((0, ∞))`, `Θ ≥ 0`, and for every
`k ∈ (0, ∞) ∖ Z` a finite signed measure `q_k` on `Ω` with (eq:slice-lim) for all `φ ∈ C_b(Ω)` and
`|q_k|(Ω) ≤ Θ(k)`; and `∫_{k₁}^{k₂} Θ = ∫_{k₁ < σu < k₂} |ρ| dx` whenever `0 < k₁ < k₂`
(eq:slice-mass). Every strip integral is the integral of an integrable function, since `φ` is
bounded and the strip lies in `{|u| < k + h}`. -/
theorem lem_slicing {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : MemSobolev Ω 1 le_rfl u G) (σ : ℝ) (hσ : σ = -1 ∨ σ = 1)
    (ρ : Ω → ℝ) (hρ : AEMeasurable ρ (lem_slicing.domainVolume Ω))
    (hρi : ∀ k > 0, IntegrableOn ρ {x : Ω | |u x| < k} (lem_slicing.domainVolume Ω))
    (hρzero : ∀ᵐ (x : Ω) ∂lem_slicing.domainVolume Ω, G x = 0 → ρ x = 0) :
    ∃ (Z : Set ℝ) (Θ : ℝ → ℝ),
      Z ⊆ Ioi 0 ∧ volume Z = 0 ∧
      LocallyIntegrableOn Θ (Ioi 0) volume ∧ (∀ k ∈ Ioi (0 : ℝ), 0 ≤ Θ k) ∧
      (∀ k ∈ Ioi (0 : ℝ) \ Z, ∃ q : SignedMeasure Ω,
        -- (eq:slice-lim)
        (∀ φ : Ω →ᵇ ℝ,
          Tendsto (lem_slicing.stripAverage (lem_slicing.domainVolume Ω)
              (fun x : Ω => σ * u x) (fun x => φ x * ρ x) k)
            (𝓝[>] 0) (𝓝 (∫ᵛ x, φ x ∂<•q))) ∧
        -- (eq:slice-mass), first part
        q.totalVariation univ ≤ ENNReal.ofReal (Θ k)) ∧
      -- (eq:slice-mass), second part
      ∀ k₁ k₂ : ℝ, 0 < k₁ → k₁ < k₂ →
        (∫ k in k₁..k₂, Θ k) =
          ∫ x in (fun x : Ω => σ * u x) ⁻¹' Ioo k₁ k₂, |ρ x| ∂lem_slicing.domainVolume Ω := by
  classical
  let μ := domainVolume Ω
  let v : Ω → ℝ := fun x => σ * u x
  let p : Ω → ℝ := fun x => max (ρ x) 0
  let m : Ω → ℝ := fun x => max (-ρ x) 0
  have hp0 (x : Ω) : 0 ≤ p x := le_max_right _ _
  have hm0 (x : Ω) : 0 ≤ m x := le_max_right _ _
  have hpi (a : ℝ) (ha : 0 < a) : IntegrableOn p {x : Ω | |u x| < a} μ :=
    (hρi a ha).pos_part
  have hmi (a : ℝ) (ha : 0 < a) : IntegrableOn m {x : Ω | |u x| < a} μ :=
    (hρi a ha).neg.pos_part
  have hpz : ∀ᵐ (x : Ω) ∂μ, G x = 0 → p x = 0 := by
    filter_upwards [hρzero] with x hx h
    simp [p, hx h]
  have hmz : ∀ᵐ (x : Ω) ∂μ, G x = 0 → m x = 0 := by
    filter_upwards [hρzero] with x hx h
    simp [m, hx h]
  obtain ⟨θp, hθp, hΘp, hmassp, ψp, ζp, hψp, hζp, Zp, _, hZp, hgp⟩ :=
    height_density Ω u G hu σ hσ p (hρ.max aemeasurable_const) hpi hpz
      (Eventually.of_forall hp0)
  obtain ⟨θm, hθm, hΘm, hmassm, ψm, ζm, hψm, hζm, Zm, _, hZm, hgm⟩ :=
    height_density Ω u G hu σ hσ m (hρ.neg.max aemeasurable_const) hmi hmz
      (Eventually.of_forall hm0)
  let Θp := θp (massTest Ω)
  let Θm := θm (massTest Ω)
  let Z := (Subtype.val : positiveHeights → ℝ) '' (Zp ∪ Zm)
  have he := MeasurableEmbedding.subtype_coe positiveHeights.isOpen.measurableSet
  have hZnull : volume Z = 0 := by
    change volume ((Subtype.val : positiveHeights → ℝ) '' (Zp ∪ Zm)) = 0
    exact (he.comap_apply volume (Zp ∪ Zm)).symm.trans (measure_union_null hZp hZm)
  have hΘpi : LocallyIntegrableOn (extendHeight Θp) (Ioi 0) volume :=
    extend_height_locallyIntegrable (hθp (massTest Ω)).1
  have hΘmi : LocallyIntegrableOn (extendHeight Θm) (Ioi 0) volume :=
    extend_height_locallyIntegrable (hθm (massTest Ω)).1
  have hstrip {a b : ℝ} (ha : 0 ≤ a) :
      v ⁻¹' Ioo a b ⊆ {x : Ω | |u x| < b} := by
    have habs : |σ| = 1 := hσ.elim (fun h => by simp [h]) (fun h => by simp [h])
    intro x hx
    change |u x| < b
    change a < σ * u x ∧ σ * u x < b at hx
    have hv : |σ * u x| = |u x| := by rw [abs_mul, habs, one_mul]
    rw [← hv, abs_of_nonneg (ha.trans hx.1.le)]
    exact hx.2
  refine ⟨Z, extendHeight Θp + extendHeight Θm, ?_, hZnull, hΘpi.add hΘmi, ?_, ?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    exact t.property
  · intro t ht
    let k : positiveHeights := ⟨t, ht⟩
    change 0 ≤ extendHeight Θp (k : ℝ) + extendHeight Θm (k : ℝ)
    simp only [extendHeight, Subtype.val_injective.extend_apply]
    exact add_nonneg (hΘp k) (hΘm k)
  · intro t ht
    let k : positiveHeights := ⟨t, ht.1⟩
    have hk : k ∉ Zp ∪ Zm := fun h => ht.2 ⟨k, h, rfl⟩
    obtain ⟨hp, hdp, hcp, _, hpΘ⟩ := hgp k (fun h => hk (Or.inl h))
    obtain ⟨hm, hdm, hcm, _, hmΘ⟩ := hgm k (fun h => hk (Or.inr h))
    let ψ (s : Bool) := if s then ψp else ψm
    let ζ (s : Bool) := if s then ζp else ζm
    let Θ (s : Bool) := if s then Θp k else Θm k
    let a (s : Bool) i := if s then θp (compactTest (ψp i)) k else θm (compactTest (ψm i)) k
    let b (s : Bool) i := if s then θp (compactTest (ζp i)) k else θm (compactTest (ζm i)) k
    have hi (h : ℝ) (hh : 0 < h) : IntegrableOn ρ (v ⁻¹' Ioo (k : ℝ) (k + h)) μ :=
      (hρi _ (add_pos k.property hh)).mono_set (hstrip k.property.le)
    have hψ (s : Bool) : UniformlyDenseTests (ψ s) := by
      cases s
      · exact hψm
      · exact hψp
    have hζ (s : Bool) : CompactCutoffs (ζ s) := by
      cases s
      · exact hζm
      · exact hζp
    obtain ⟨Q, _, hQ, hTV⟩ := spatial_recovery Ω v ρ k hi ψ ζ Θ a b hψ hζ
      (by
        intro s
        cases s
        · exact hm.2
        · exact hp.2)
      (by
        intro s i
        cases s
        · exact (hdm i).2
        · exact (hdp i).2)
      (by
        intro s i
        cases s
        · exact (hcm i).2
        · exact (hcp i).2)
      (by
        intro s
        cases s
        · exact hmΘ
        · exact hpΘ)
    refine ⟨_, hQ, ?_⟩
    change _ ≤ ENNReal.ofReal (extendHeight Θp (k : ℝ) + extendHeight Θm (k : ℝ))
    simpa only [extendHeight, Subtype.val_injective.extend_apply, Θ, Bool.false_eq_true,
      ite_true, ite_false] using hTV
  · intro a b ha hab
    have hint {θ : ℝ → ℝ} (hθ : LocallyIntegrableOn θ (Ioi 0) volume) :
        IntervalIntegrable θ volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
        (hθ.integrableOn_compact_subset (fun _ hx => ha.trans_le hx.1) isCompact_Icc)
    change (∫ k in a..b, extendHeight Θp k + extendHeight Θm k) = _
    rw [intervalIntegral.integral_add (hint hΘpi) (hint hΘmi), hmassp a b ha hab,
      hmassm a b ha hab]
    have hap (x : Ω) : |p x| = p x := abs_of_nonneg (hp0 x)
    have ham (x : Ω) : |m x| = m x := abs_of_nonneg (hm0 x)
    simp only [hap, ham]
    have hip : IntegrableOn p (v ⁻¹' Ioo a b) μ :=
      (hpi _ (ha.trans hab)).mono_set (hstrip ha.le)
    have him : IntegrableOn m (v ⁻¹' Ioo a b) μ :=
      (hmi _ (ha.trans hab)).mono_set (hstrip ha.le)
    change (∫ x in v ⁻¹' Ioo a b, p x ∂μ) + (∫ x in v ⁻¹' Ioo a b, m x ∂μ) = _
    rw [← integral_add hip him]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change max (ρ x) 0 + max (-ρ x) 0 = |ρ x|
    rcases le_total 0 (ρ x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

end PLaplace.Paper

end
